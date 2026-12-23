/-
Continuous functions on cube complexes.
-/
import Canon.Lemmas.Topology.CubeComplex.Combinatorial
import Mathlib.Topology.TietzeExtension

/-!
# Cube complexes are Hausdorff

A real function on a cube complex is built up one dimension at a time: on each cube it is
extended from the boundary and from finitely many prescribed interior points by Tietze's
theorem.

## Main results

* `CubeComplex.exists_continuousMap_eqOn`: a continuous function takes given values at finitely
  many points.
* `CubeComplex.t2Space`: a cube complex is Hausdorff.
-/

noncomputable section

universe u

open Set

namespace CubeComplex

variable {X : Type u} [TopologicalSpace X] (K : CubeComplex X)

/-- Every point of a cube is an interior point of a cube of no larger dimension. -/
theorem exists_interior_le : ∀ {n : ℕ} (e : K.cell n) (z : Cube n),
    ∃ m ≤ n, ∃ (e' : K.cell m) (y : Cube m), IsInterior y ∧ K.map e' y = K.map e z
  | 0, e, z => ⟨0, le_rfl, e, z, fun i => i.elim0, rfl⟩
  | n + 1, e, z => by
    by_cases hz : IsInterior z
    · exact ⟨n + 1, le_rfl, e, z, hz, rfl⟩
    obtain ⟨i, b, w, rfl⟩ := exists_faceInclusion_eq hz
    obtain ⟨e', σ, hσ⟩ := K.exists_face e i b
    obtain ⟨m, hm, e'', y, hy, h⟩ := exists_interior_le e' (σ.apply w)
    exact ⟨m, hm.trans n.le_succ, e'', y, hy, h.trans (hσ w).symm⟩

/-- The boundary of a cube is closed. -/
theorem isClosed_not_isInterior (n : ℕ) : IsClosed {z : Cube n | ¬IsInterior z} := by
  simp only [IsInterior, not_forall, not_and_or, not_lt, Set.ofPred_exists, Set.ofPred_or]
  exact isClosed_iUnion_of_finite fun i =>
    (isClosed_le (continuous_subtype_val.comp (continuous_apply i)) continuous_const).union
      (isClosed_le continuous_const (continuous_subtype_val.comp (continuous_apply i)))

/-- A function that is continuous on the cubes of dimension at most `n` is continuous on the
boundary of each cube of dimension `n + 1`. -/
theorem continuousOn_comp_map_boundary {n : ℕ} {f : X → ℝ}
    (hf : ∀ e : K.cell n, Continuous (f ∘ K.map e)) (e : K.cell (n + 1)) :
    ContinuousOn (f ∘ K.map e) {z | ¬IsInterior z} := by
  have hcont : ∀ p : Fin (n + 1) × Bool, Continuous (faceInclusion p.1 p.2 : Cube n → _) :=
    fun p => Continuous.finInsertNth p.1 continuous_const continuous_id
  have hcover : {z : Cube (n + 1) | ¬IsInterior z} ⊆
      ⋃ p : Fin (n + 1) × Bool, range (faceInclusion p.1 p.2) := fun z hz => by
    obtain ⟨i, b, w, rfl⟩ := exists_faceInclusion_eq hz
    exact mem_iUnion.2 ⟨(i, b), w, rfl⟩
  refine ((locallyFinite_of_finite _).continuousOn_iUnion
    (fun p => (isCompact_range (hcont p)).isClosed) fun p => ?_).mono hcover
  obtain ⟨e', σ, hσ⟩ := K.exists_face e p.1 p.2
  refine (((hf e').comp σ.continuous_apply).comp
    (continuous_pi fun j => continuous_apply (p.1.succAbove j))).continuousOn.congr ?_
  rintro _ ⟨w, rfl⟩
  simp only [Function.comp_apply, faceInclusion, Fin.insertNth_apply_succAbove]
  exact congrArg f (hσ w)

/-- Given values at finitely many points are taken by a function that is continuous on all the
cubes of dimension at most `n`. -/
theorem exists_continuous_comp_map_le {S : Set X} (hS : S.Finite) (v : X → ℝ) : ∀ n : ℕ,
    ∃ f : X → ℝ, (∀ k ≤ n, ∀ e : K.cell k, Continuous (f ∘ K.map e)) ∧ EqOn f v S
  | 0 => ⟨v, fun k hk e => by
      obtain rfl : k = 0 := Nat.le_zero.1 hk
      exact continuous_of_discreteTopology, eqOn_refl v S⟩
  | n + 1 => by
    classical
    obtain ⟨f, hf, hfS⟩ := exists_continuous_comp_map_le hS v n
    have hext : ∀ e : K.cell (n + 1), ∃ G : C(Cube (n + 1), ℝ),
        (∀ z, ¬IsInterior z → G z = f (K.map e z)) ∧
          ∀ z, K.map e z ∈ S → G z = v (K.map e z) := by
      intro e
      have hT : (K.map e ⁻¹' S).Finite := by
        rw [← biUnion_of_singleton S, preimage_iUnion₂]
        exact hS.biUnion fun p _ => K.finite_preimage_singleton e p
      have hB : IsClosed {z : Cube (n + 1) | ¬IsInterior z} := isClosed_not_isInterior (n + 1)
      have hg : ContinuousOn (f ∘ K.map e) ({z | ¬IsInterior z} ∪ K.map e ⁻¹' S) :=
        (K.continuousOn_comp_map_boundary (hf n le_rfl) e).union_of_isClosed
          (hT.continuousOn _) hB hT.isClosed
      obtain ⟨G, hG⟩ := ContinuousMap.exists_restrict_eq (hB.union hT.isClosed)
        ⟨_, hg.domRestrict⟩
      have hGv : ∀ z (h : z ∈ {z | ¬IsInterior z} ∪ K.map e ⁻¹' S), G z = f (K.map e z) :=
        fun z h => congrArg (fun g : C(_, ℝ) => g ⟨z, h⟩) hG
      exact ⟨G, fun z hz => hGv z (Or.inl hz),
        fun z hz => (hGv z (Or.inr hz)).trans (hfS hz)⟩
    choose G hGb hGS using hext
    let ι : {p : K.cell (n + 1) × Cube (n + 1) // IsInterior p.2} → X :=
      fun p => K.map p.1.1 p.1.2
    have hι : Function.Injective ι := by
      rintro ⟨⟨e, x⟩, hx⟩ ⟨⟨e', x'⟩, hx'⟩ h
      have := eq_of_heq (Sigma.mk.injEq .. ▸ K.eq_of_interior_eq hx hx' h).2
      exact Subtype.ext this
    let f' : X → ℝ := Function.extend ι (fun p => G p.1.1 p.1.2) f
    have hlow : ∀ m ≤ n, ∀ (e : K.cell m) (z : Cube m), f' (K.map e z) = f (K.map e z) := by
      intro m hm e z
      refine Function.extend_apply' _ _ _ ?_
      rintro ⟨⟨⟨e₁, x₁⟩, hx₁⟩, h⟩
      obtain ⟨m', hm', e', y, hy, hy'⟩ := K.exists_interior_le e z
      have := congrArg Sigma.fst (K.eq_of_interior_eq hx₁ hy (h.trans hy'.symm))
      dsimp only at this
      omega
    have htop : ∀ (e : K.cell (n + 1)), f' ∘ K.map e = G e := fun e => funext fun z => by
      by_cases hz : IsInterior z
      · exact hι.extend_apply (fun p => G p.1.1 p.1.2) f ⟨(e, z), hz⟩
      · rw [hGb e z hz, Function.comp_apply]
        obtain ⟨i, b, w, rfl⟩ := exists_faceInclusion_eq hz
        obtain ⟨e', σ, hσ⟩ := K.exists_face e i b
        rw [hσ w, hlow n le_rfl]
    refine ⟨f', fun k hk e => ?_, fun x hx => ?_⟩
    · rcases Nat.lt_or_eq_of_le hk with hk | rfl
      · exact (hf k (Nat.le_of_lt_succ hk) e).congr fun z => (hlow k (Nat.le_of_lt_succ hk) e z).symm
      · rw [htop]
        exact (G e).continuous
    · by_cases h : ∃ p, ι p = x
      · obtain ⟨p, rfl⟩ := h
        exact (hι.extend_apply _ _ p).trans (hGS _ _ hx)
      · exact (Function.extend_apply' _ _ _ h).trans (hfS hx)

include K in
/-- A continuous real function on a cube complex takes given values at finitely many points. -/
theorem exists_continuousMap_eqOn {S : Set X} (hS : S.Finite) (v : X → ℝ) :
    ∃ f : C(X, ℝ), EqOn f v S := by
  obtain ⟨N, hN⟩ := K.finiteDimensional
  obtain ⟨f, hf, hfS⟩ := K.exists_continuous_comp_map_le hS v N
  refine ⟨⟨f, continuous_iff_isClosed.2 fun s hs => K.isClosed_of_preimage _ fun n e => ?_⟩, hfS⟩
  exact hs.preimage (hf n (Nat.le_of_not_lt fun h => (hN n h).false e) e)

include K in
/-- A cube complex is Hausdorff. -/
theorem t2Space : T2Space X := by
  classical
  refine ⟨fun x y hxy => ?_⟩
  obtain ⟨f, hf⟩ := K.exists_continuousMap_eqOn (Set.toFinite {x, y})
    fun z => if z = x then 0 else 1
  have hfxy : f x ≠ f y := by
    rw [hf (mem_insert x {y}), hf (mem_insert_of_mem x rfl)]
    simp [hxy.symm]
  exact separated_by_continuous f.continuous hfxy

end CubeComplex

end
