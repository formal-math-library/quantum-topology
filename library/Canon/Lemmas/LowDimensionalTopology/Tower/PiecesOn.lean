/-
Piecewise affine maps on part of a space.
-/
import Mathlib.Analysis.Normed.Module.FiniteDimension
import Mathlib.Topology.Order.IntermediateValue

/-!
# Maps with boundedly many affine pieces on a set

A map has at most `K` pieces on a set if at every point of the set it agrees with one of `K` affine
maps.  A continuous such map is affine on the preconnected parts of the set on which the signs of
`dim W * K ^ 2` affine functions are constant.  So a path with `K` pieces is affine between
boundedly many times.

## Main definitions and results

* `LowDimensionalTopology.Tower.HasPiecesOn`.
* `LowDimensionalTopology.Tower.HasPiecesOn.comp`, `LowDimensionalTopology.Tower.HasPiecesOn.union`.
* `LowDimensionalTopology.Tower.HasPiecesOn.exists_functions`: the functions whose signs cut out the pieces.
* `LowDimensionalTopology.Tower.HasPiecesOn.exists_times`: the times of a path.
-/

open Set

noncomputable section

namespace LowDimensionalTopology.Tower

variable {U V W : Type*} [NormedAddCommGroup U] [NormedSpace ℝ U] [NormedAddCommGroup V]
  [NormedSpace ℝ V] [NormedAddCommGroup W] [NormedSpace ℝ W] {K L : ℕ} {f g : V → W} {X Y : Set V}

/-- At every point of `X` the map agrees with one of `K` affine maps. -/
def HasPiecesOn (K : ℕ) (f : V → W) (X : Set V) : Prop :=
  ∃ A : Fin K → V →ᵃ[ℝ] W, ∀ x ∈ X, ∃ i, f x = A i x

/-- An affine map has one piece. -/
theorem hasPiecesOn_affine (A : V →ᵃ[ℝ] W) (X : Set V) : HasPiecesOn 1 A X :=
  ⟨fun _ => A, fun _ _ => ⟨0, rfl⟩⟩

/-- The pieces on the members of a cover add up. -/
theorem hasPiecesOn_of_cover {ι : Type*} [Fintype ι]
    (g : ι → V → W) (Y : ι → Set V) (hg : ∀ i, HasPiecesOn K (g i) (Y i))
    (hcov : ∀ x ∈ X, ∃ i, x ∈ Y i ∧ f x = g i x) :
    HasPiecesOn (Fintype.card ι * K) f X := by
  choose A hA using hg
  refine ⟨fun p => A ((Fintype.equivFin ι).symm (finProdFinEquiv.symm p).1)
    (finProdFinEquiv.symm p).2, fun x hx => ?_⟩
  obtain ⟨i, hi, he⟩ := hcov x hx
  obtain ⟨j, hj⟩ := hA i x hi
  exact ⟨finProdFinEquiv (Fintype.equivFin ι i, j), by simp [he, hj]⟩

namespace HasPiecesOn

/-- More pieces may be allowed. -/
theorem mono (h : HasPiecesOn K f X) (hKL : K ≤ L) : HasPiecesOn L f X := by
  obtain ⟨A, hA⟩ := h
  refine ⟨fun j => if hj : (j : ℕ) < K then A ⟨j, hj⟩ else AffineMap.const ℝ V 0, fun x hx => ?_⟩
  obtain ⟨i, hi⟩ := hA x hx
  exact ⟨⟨i, i.isLt.trans_le hKL⟩, by simpa [i.isLt] using hi⟩

/-- The pieces serve on every smaller set. -/
theorem mono_set (h : HasPiecesOn K f X) (hYX : Y ⊆ X) : HasPiecesOn K f Y :=
  let ⟨A, hA⟩ := h; ⟨A, fun x hx => hA x (hYX hx)⟩

/-- The pieces serve for every map equal on the set. -/
theorem congr (h : HasPiecesOn K f X) (hfg : EqOn f g X) : HasPiecesOn K g X := by
  obtain ⟨A, hA⟩ := h
  exact ⟨A, fun x hx => hfg hx ▸ hA x hx⟩

/-- The pieces on two sets add. -/
theorem union (hX : HasPiecesOn K f X) (hY : HasPiecesOn L f Y) :
    HasPiecesOn (K + L) f (X ∪ Y) := by
  obtain ⟨A, hA⟩ := hX
  obtain ⟨B, hB⟩ := hY
  refine ⟨fun p => Sum.elim A B (finSumFinEquiv.symm p), fun x hx => ?_⟩
  rcases hx with hx | hx
  · obtain ⟨i, hi⟩ := hA x hx
    exact ⟨finSumFinEquiv (.inl i), by simpa using hi⟩
  · obtain ⟨i, hi⟩ := hB x hx
    exact ⟨finSumFinEquiv (.inr i), by simpa using hi⟩

/-- The pieces of a composition are compositions of pieces. -/
theorem comp {e : U → V} {Z : Set U} (hf : HasPiecesOn L f X) (he : HasPiecesOn K e Z)
    (hmaps : MapsTo e Z X) : HasPiecesOn (L * K) (f ∘ e) Z := by
  obtain ⟨B, hB⟩ := hf
  obtain ⟨A, hA⟩ := he
  refine ⟨fun p => (B (finProdFinEquiv.symm p).1).comp (A (finProdFinEquiv.symm p).2),
    fun x hx => ?_⟩
  obtain ⟨i, hi⟩ := hA x hx
  obtain ⟨j, hj⟩ := hB (e x) (hmaps hx)
  exact ⟨finProdFinEquiv (j, i), by simp [hj, ← hi]⟩

/-- **The functions of the pieces.**  A continuous map with pieces is affine on every preconnected
part of the set on which each of the functions is positive, negative or zero throughout. -/
theorem exists_functions [FiniteDimensional ℝ V] [FiniteDimensional ℝ W] (h : HasPiecesOn K f X) :
    ∃ ψ : Fin (Module.finrank ℝ W * K ^ 2) → V →ᵃ[ℝ] ℝ, ∀ Z ⊆ X, Z.Nonempty → IsPreconnected Z →
      ContinuousOn f Z →
      (∀ q, (∀ x ∈ Z, 0 < ψ q x) ∨ (∀ x ∈ Z, ψ q x < 0) ∨ ∀ x ∈ Z, ψ q x = 0) →
        ∃ A : V →ᵃ[ℝ] W, EqOn f A Z := by
  classical
  obtain ⟨A, hA⟩ := h
  let b := Module.finBasis ℝ W
  let e : Fin (Module.finrank ℝ W * K ^ 2) ≃ Fin (Module.finrank ℝ W) × Fin K × Fin K :=
    (Fintype.equivFinOfCardEq (by simp [sq])).symm
  refine ⟨fun q => (b.coord (e q).1).toAffineMap.comp (A (e q).2.1 - A (e q).2.2),
    fun Z hZX ⟨z, hz⟩ hZ hf hsign => ?_⟩
  have hsame : ∀ i j, ∀ x ∈ Z, A i x = A j x → EqOn (A i) (A j) Z := by
    intro i j x hx hij y hy
    refine b.ext_elem fun c => ?_
    have key : ∀ w, (b.coord (e (e.symm (c, i, j))).1).toAffineMap.comp
        (A (e (e.symm (c, i, j))).2.1 - A (e (e.symm (c, i, j))).2.2) w =
          b.repr (A i w) c - b.repr (A j w) c := fun w => by simp
    have hx0 : b.repr (A i x) c - b.repr (A j x) c = 0 := by rw [hij, sub_self]
    rw [← key] at hx0
    refine sub_eq_zero.1 ((key y).symm.trans ?_)
    rcases hsign (e.symm (c, i, j)) with h | h | h
    · exact absurd hx0 (h x hx).ne'
    · exact absurd hx0 (h x hx).ne
    · exact h y hy
  obtain ⟨i, hi⟩ := hA z (hZX hz)
  refine ⟨A i, fun x hx => ?_⟩
  by_contra hne
  have hcont : ∀ j, Continuous (A j) := fun j => (A j).continuous_of_finiteDimensional
  let S : Set Z := {w | f w = A i w}
  let R : Set Z := ⋃ j : {j // ¬ EqOn (A j) (A i) Z}, {w | f w = A j.1 w}
  have : PreconnectedSpace Z := isPreconnected_iff_preconnectedSpace.1 hZ
  have hfZ : Continuous fun w : Z => f w := continuousOn_iff_continuous_domRestrict.1 hf
  have hS : IsClosed S := isClosed_eq hfZ ((hcont i).comp continuous_subtype_val)
  have hR : IsClosed R := isClosed_iUnion_of_finite fun j =>
    isClosed_eq hfZ ((hcont j.1).comp continuous_subtype_val)
  have hcov : S ∪ R = univ := eq_univ_of_forall fun w => by
    obtain ⟨j, hj⟩ := hA w (hZX w.2)
    by_cases hEq : EqOn (A j) (A i) Z
    · exact .inl (hj.trans (hEq w.2))
    · exact .inr (mem_iUnion.2 ⟨⟨j, hEq⟩, hj⟩)
  have hdisj : Disjoint S R := disjoint_left.2 fun w hw hw' => by
    obtain ⟨j, hj⟩ := mem_iUnion.1 hw'
    exact j.2 (hsame j.1 i w w.2 (hj.symm.trans hw))
  have hSc : IsClopen S := ⟨hS, by
    rw [show S = Rᶜ from (isCompl_iff.2 ⟨hdisj, codisjoint_iff.2 hcov⟩).eq_compl]
    exact hR.isOpen_compl⟩
  rcases isClopen_iff.1 hSc with h0 | h0
  · exact (eq_empty_iff_forall_notMem.1 h0) ⟨z, hz⟩ hi
  · exact hne ((eq_univ_iff_forall.1 h0) ⟨x, hx⟩)

/-- **The times of a path.**  A continuous path with pieces is affine between boundedly many
times. -/
theorem exists_times [FiniteDimensional ℝ W] {γ : ℝ → W} {a b : ℝ}
    (h : HasPiecesOn K γ (Icc a b)) (hγ : ContinuousOn γ (Icc a b)) :
    ∃ P : Finset ℝ, P.card ≤ Module.finrank ℝ W * K ^ 2 ∧ ∀ u v, a ≤ u → u < v → v ≤ b →
      (∀ p ∈ P, p ∉ Ioo u v) → ∃ A : ℝ →ᵃ[ℝ] W, EqOn γ A (Icc u v) := by
  classical
  obtain ⟨ψ, hψ⟩ := h.exists_functions
  refine ⟨Finset.univ.image fun q => -ψ q 0 / (ψ q).linear 1, ?_, fun u v hu huv hv hP => ?_⟩
  · exact Finset.card_image_le.trans (Finset.card_fin _).le
  have hval : ∀ q x, ψ q x = x * (ψ q).linear 1 + ψ q 0 := fun q x => by
    have := congrFun (ψ q).decomp x
    simp only [Pi.add_apply] at this
    rw [this, ← smul_eq_mul, ← map_smul, smul_eq_mul, mul_one]
  have hsub : Ioo u v ⊆ Icc a b := fun x hx => ⟨hu.trans hx.1.le, hx.2.le.trans hv⟩
  obtain ⟨A, hA⟩ := hψ (Ioo u v) hsub (nonempty_Ioo.2 huv) isPreconnected_Ioo (hγ.mono hsub)
    fun q => by
      have hroot := hP _ (Finset.mem_image_of_mem _ (Finset.mem_univ q))
      rw [mem_Ioo, not_and_or, not_lt, not_lt] at hroot
      rcases lt_trichotomy ((ψ q).linear 1) 0 with hs | hs | hs
      · rw [le_div_iff_of_neg hs, div_le_iff_of_neg hs] at hroot
        rcases hroot with hr | hr
        · exact .inr (.inl fun x hx => by rw [hval]; nlinarith [hx.1])
        · exact .inl fun x hx => by rw [hval]; nlinarith [hx.2]
      · rcases lt_trichotomy (ψ q 0) 0 with hc | hc | hc
        · exact .inr (.inl fun x _ => by rw [hval, hs]; simpa using hc)
        · exact .inr (.inr fun x _ => by rw [hval, hs, hc]; simp)
        · exact .inl fun x _ => by rw [hval, hs]; simpa using hc
      · rw [div_le_iff₀ hs, le_div_iff₀ hs] at hroot
        rcases hroot with hr | hr
        · exact .inl fun x hx => by rw [hval]; nlinarith [hx.1]
        · exact .inr (.inl fun x hx => by rw [hval]; nlinarith [hx.2])
  refine ⟨A, hA.of_subset_closure (hγ.mono fun x hx => ⟨hu.trans hx.1, hx.2.trans hv⟩)
    A.continuous_of_finiteDimensional.continuousOn Ioo_subset_Icc_self ?_⟩
  rw [closure_Ioo huv.ne]

end HasPiecesOn

end LowDimensionalTopology.Tower
