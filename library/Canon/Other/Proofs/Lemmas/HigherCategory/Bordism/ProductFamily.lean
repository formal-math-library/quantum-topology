import Canon.Other.Proofs.HigherCategory.Bordism.PBordOfDim
import Canon.Other.Proofs.Lemmas.HigherCategory.BordismFamily
import Canon.Other.Proofs.Lemmas.HigherCategory.Manifold.SmoothAlongFibres
import Mathlib.LinearAlgebra.Dimension.Constructions
import Mathlib.Topology.OpenPartialHomeomorph.Constructions

/-!
# Closed submanifolds of Euclidean space among bordisms

A compact `d`-dimensional submanifold of `ℝ^N`, placed in `ℝ^∞`, is a bordism with no direction;
its product with the box of a grid in one direction is a `(d + 1)`-dimensional bordism: the object
of that manifold.

## Main definitions

* `Canon.Bordism.closedFamily`, `Canon.Bordism.productFamily`.
-/

open Set Filter
open scoped ContDiff Topology

namespace Canon.Bordism

variable {E F P : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F] [TopologicalSpace P]
  {d : ℕ}

/-- The product of a fibrewise submanifold with a vector space is one. -/
theorem IsFibrewiseSubmanifold.prod_univ {S : Set (E × P)} (hS : IsFibrewiseSubmanifold d S) :
    IsFibrewiseSubmanifold (d + Module.finrank ℝ F) {q : (E × F) × P | (q.1.1, q.2) ∈ S} := by
  intro p hp
  obtain ⟨Φ, L, hpΦ, hL, hfst, hs, hs', hmem⟩ := hS _ hp
  let h : (E × F) × P ≃ₜ (E × P) × F :=
    { toFun := fun q ↦ ((q.1.1, q.2), q.1.2)
      invFun := fun q ↦ ((q.1.1, q.2), q.1.2)
      left_inv := fun _ ↦ rfl
      right_inv := fun _ ↦ rfl
      continuous_toFun := by fun_prop
      continuous_invFun := by fun_prop }
  let Φ' : OpenPartialHomeomorph ((E × F) × P) ((E × F) × P) :=
    (h.toOpenPartialHomeomorph.trans (OpenPartialHomeomorph.prod Φ
        (OpenPartialHomeomorph.refl F))).trans
      h.symm.toOpenPartialHomeomorph
  have hsrc : ∀ q : (E × F) × P, q ∈ Φ'.source ↔ (q.1.1, q.2) ∈ Φ.source := fun q ↦ by simp [Φ', h]
  have htgt : ∀ q : (E × F) × P, q ∈ Φ'.target ↔ (q.1.1, q.2) ∈ Φ.target := fun q ↦ by simp [Φ', h]
  refine ⟨Φ', L.prod ⊤, (hsrc p).2 hpΦ, ?_, fun q hq ↦ hfst _ ((hsrc q).1 hq), ?_, ?_,
    fun q hq ↦ ?_⟩
  · let e : L.prod (⊤ : Submodule ℝ F) ≃ₗ[ℝ] L × F :=
      { toFun := fun x ↦ (⟨x.1.1, x.2.1⟩, x.1.2)
        map_add' := fun _ _ ↦ rfl
        map_smul' := fun _ _ ↦ rfl
        invFun := fun y ↦ ⟨(y.1.1, y.2), y.1.2, trivial⟩
        left_inv := fun _ ↦ rfl
        right_inv := fun _ ↦ rfl }
    rw [e.finrank_eq, Module.finrank_prod, hL]
  · refine (((hs.comp_right Φ.open_source (ContinuousLinearMap.fst ℝ E F)).comp_left
      (ContinuousLinearMap.inl ℝ E F)).add (IsSmoothAlongFibres.of_contDiff
        (g := fun e : E × F ↦ ((0 : E), e.2)) (by fun_prop))).mono (fun q hq ↦ (hsrc q).1 hq) |>
      fun H ↦ ?_
    convert H using 1
    funext q
    exact Prod.ext (add_zero _).symm (zero_add _).symm
  · refine (((hs'.comp_right Φ.open_target (ContinuousLinearMap.fst ℝ E F)).comp_left
      (ContinuousLinearMap.inl ℝ E F)).add (IsSmoothAlongFibres.of_contDiff
        (g := fun e : E × F ↦ ((0 : E), e.2)) (by fun_prop))).mono (fun q hq ↦ (htgt q).1 hq) |>
      fun H ↦ ?_
    convert H using 1
    funext q
    exact Prod.ext (add_zero _).symm (zero_add _).symm
  · exact (hmem _ ((hsrc q).1 hq)).trans ⟨fun h ↦ ⟨h, trivial⟩, fun h ↦ h.1⟩

variable {N l : ℕ} (K : Set (Fin N → ℝ))

/-- Points of `ℝ^N` in `ℝ^∞`. -/
def extendByZero (x : Fin N → ℝ) : ℕ → ℝ := fun j ↦ if h : j < N then x ⟨j, h⟩ else 0

theorem continuous_extendByZero : Continuous (extendByZero (N := N)) := by
  refine continuous_pi fun j ↦ ?_
  unfold extendByZero
  by_cases h : j < N
  · simp only [dif_pos h]; fun_prop
  · simp only [dif_neg h]; fun_prop

theorem extendByZero_injective : Function.Injective (extendByZero (N := N)) := fun x y h ↦
  funext fun j ↦ by simpa [extendByZero] using congrFun h (j : ℕ)

theorem isBounded_image_extendByZero (hK : IsCompact K) :
    Bornology.IsBounded (extendByZero '' K) :=
  Bornology.forall_isBounded_image_eval_iff.1 fun j ↦
    (((hK.image continuous_extendByZero).image (continuous_apply j))).isBounded

/-- A compact submanifold of `ℝ^N` as a family with no direction. -/
theorem isBordismFamilyOfDim_closed {k : Fin 0 → ℕ} (I : IntervalGrid k l) (hK : IsCompact K)
    (hS : IsFibrewiseSubmanifold d {q : (Fin N → ℝ) × Unit | q.1 ∈ K}) :
    IsBordismFamilyOfDim d I {p : Point 0 l | p.1.1 ∈ extendByZero '' K} := by
  have hcl : IsClosed {p : Point 0 l | p.1.1 ∈ extendByZero '' K} :=
    (hK.image continuous_extendByZero).isClosed.preimage (by fun_prop)
  have hbdd : Bornology.IsBounded ((fun p : Point 0 l ↦ p.1.1) ''
      {p : Point 0 l | p.1.1 ∈ extendByZero '' K}) :=
    (isBounded_image_extendByZero K hK).subset (by rintro _ ⟨p, hp, rfl⟩; exact hp)
  refine
    .intro (mem_box := fun _ _ i ↦ i.elim0)
      (exists_chart := ⟨N, fun p hp j hj ↦ ?_, ?_⟩)
      (isClosed := fun p hp _ ↦ hcl.closure_subset hp)
      (proper := fun L hL hLb ↦ isCompact_of_isClosed_of_bounded
        (fun p hp _ ↦ hcl.closure_subset hp) hbdd hL hLb)
      (bounded := hbdd)
      (submersive := fun _ _ i ↦ i.elim0)
  · obtain ⟨x, -, hx⟩ := hp
    rw [← hx]
    exact dif_neg (by omega)
  · have h := (hS.preimage (f := fun _ : TopologicalSimplex l ↦ ())
      continuous_const).image_of_retraction
      (ContinuousLinearMap.inl ℝ (Fin N → ℝ) (Fin 0 → ℝ))
      (ContinuousLinearMap.fst ℝ (Fin N → ℝ) (Fin 0 → ℝ)) fun _ ↦ rfl
    convert h using 1
    ext q
    refine ⟨fun ⟨x, hx, e⟩ ↦ ⟨(x, q.2), hx, Prod.ext (Prod.ext ?_ (Subsingleton.elim _ _)) rfl⟩,
      fun ⟨x, hx, e⟩ ↦ ⟨x.1, hx, ?_⟩⟩
    · exact extendByZero_injective e
    · rw [← e]
      rfl

/-- A compact submanifold of `ℝ^N`, times the box of a grid in one direction. -/
def productSet {k : Fin 1 → ℕ} (I : IntervalGrid k l) : Set (Point 1 l) :=
  {p | timeParam p ∈ I.box ∧ p.1.1 ∈ extendByZero '' K}

/-- It is a family of bordisms of one dimension more. -/
theorem isBordismFamilyOfDim_product {k : Fin 1 → ℕ} (I : IntervalGrid k l) (hK : IsCompact K)
    (hS : IsFibrewiseSubmanifold d {q : (Fin N → ℝ) × Unit | q.1 ∈ K}) :
    IsBordismFamilyOfDim (d + 1) I (productSet K I) := by
  have hclosed : ∀ p ∈ closure (productSet K I), timeParam p ∈ I.box → p ∈ productSet K I :=
    fun p hp hb ↦ ⟨hb, closure_minimal (s := productSet K I)
      (t := {p | p.1.1 ∈ extendByZero '' K}) (fun q hq ↦ hq.2)
      ((hK.image continuous_extendByZero).isClosed.preimage (by fun_prop)) hp⟩
  have hbdd : Bornology.IsBounded ((fun p : Point 1 l ↦ p.1.1) '' productSet K I) :=
    (isBounded_image_extendByZero K hK).subset (by rintro _ ⟨p, hp, rfl⟩; exact hp.2)
  refine
    .intro (mem_box := fun p hp ↦ hp.1)
      (exists_chart := ⟨N, fun p hp j hj ↦ ?_, IsFibrewiseSubmanifold.of_local fun q hq ↦ ?_⟩)
      (isClosed := hclosed)
      (proper := fun L hL hLb ↦ isCompact_of_isClosed_of_bounded hclosed hbdd hL hLb)
      (bounded := hbdd)
      (submersive := fun p hp i j _ w ↦ ⟨(0, w), Submodule.subset_span ?_, fun _ _ ↦ rfl⟩)
  · obtain ⟨x, -, hx⟩ := hp.2
    rw [← hx]
    exact dif_neg (by omega)
  · have h := (hS.preimage (f := fun _ : TopologicalSimplex l ↦ ()) continuous_const).prod_univ
      (F := Fin 1 → ℝ)
    rw [Module.finrank_fin_fun] at h
    refine ⟨_, _, h, ?_, I.isOpen_box.preimage (continuous_timeParam.comp (continuous_inclPoint N)),
      hq.1, fun x hx ↦ ⟨fun ⟨_, y, hy, e⟩ ↦ ?_, fun hy ↦ ⟨hx, x.1.1, hy, rfl⟩⟩⟩
    · obtain ⟨y, hy, e⟩ := hq.2
      show q.1.1 ∈ K
      exact (extendByZero_injective e : y = q.1.1) ▸ hy
    · show x.1.1 ∈ K
      exact (extendByZero_injective e : y = x.1.1) ▸ hy
  · have hc : Continuous fun t : ℝ ↦ t • ((0, w) : Ambient 1) := by fun_prop
    refine mem_tangentConeAt_of_seq (𝓝[≠] (0 : ℝ)) (fun t ↦ t⁻¹)
      (fun t ↦ t • ((0, w) : Ambient 1)) ?_ ?_ ?_
    · simpa using (hc.tendsto 0).mono_left nhdsWithin_le_nhds
    · have hc' : Continuous fun t : ℝ ↦ timeParam (p.1 + t • ((0, w) : Ambient 1), p.2) :=
        continuous_timeParam.comp ((continuous_const.add hc).prodMk continuous_const)
      have := hc'.continuousAt (x := 0) |>.eventually (I.isOpen_box.mem_nhds (by simpa using hp.1))
      filter_upwards [this.filter_mono nhdsWithin_le_nhds] with t ht
      exact ⟨ht, by simpa using hp.2⟩
    · refine (tendsto_const_nhds (x := ((0, w) : Ambient 1))).congr' ?_
      filter_upwards [self_mem_nhdsWithin] with t (ht : t ≠ 0)
      rw [smul_smul, inv_mul_cancel₀ ht, one_smul]

/-- The closed manifold as an element of the bordisms with no direction. -/
def closedFamily {k : Fin 0 → ℕ} (I : IntervalGrid k l) (hK : IsCompact K)
    (hS : IsFibrewiseSubmanifold d {q : (Fin N → ℝ) × Unit | q.1 ∈ K}) :
    BordismFamilyOfDim d 0 1 k l where
  intervals := I
  part _ := {p | p.1.1 ∈ extendByZero '' K}
  isBordismFamily _ := isBordismFamilyOfDim_closed K I hK hS
  disjoint i j h := absurd (Subsingleton.elim i j) h

/-- The closed manifold times the box, as an element of the bordisms in one direction. -/
def productFamily {k : Fin 1 → ℕ} (I : IntervalGrid k l) (hK : IsCompact K)
    (hS : IsFibrewiseSubmanifold d {q : (Fin N → ℝ) × Unit | q.1 ∈ K}) :
    BordismFamilyOfDim (d + 1) 1 1 k l where
  intervals := I
  part _ := productSet K I
  isBordismFamily _ := isBordismFamilyOfDim_product K I hK hS
  disjoint i j h := absurd (Subsingleton.elim i j) h

end Canon.Bordism
