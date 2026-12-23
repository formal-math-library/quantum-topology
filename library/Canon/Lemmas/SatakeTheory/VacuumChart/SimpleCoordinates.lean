import Canon.Lemmas.ClassicalLanglands.BunUnipotent.GradedHopf.Height
import Canon.Lemmas.ClassicalLanglands.BunUnipotent.GradedHopf.LeastDegree
import Mathlib.Algebra.MvPolynomial.Basic

/-!
# Functionals on the coordinates of the simple roots
-/

noncomputable section

open TensorProduct HopfAlgebra PositiveGradedBialgebra

universe u

namespace SatakeTheory.CoarseFunctor

variable {k H Λ : Type u} [Field k] [IsAlgClosed k] [CharZero k] [CommRing H] [HopfAlgebra k H]
  [Algebra.FiniteType k H] [ConnectedSpace (PrimeSpectrum H)] [AddCommGroup Λ] [Module.Free ℤ Λ]
  [Module.Finite ℤ Λ] [DecidableEq Λ] (hG : IsReductive k H) {P : BorelTorus k H Λ}
  [P.radical.IsHopfIdeal k] {deg : Λ →+ ℤ}
  (hA : IsPositiveGrading deg (CharacterAction.conjugation P.isNormalised_radical).grading)
  (hdeg : ∀ x ∈ P.positiveRoots, 0 < deg x ∧ 2 ∣ deg x)
  (hsimple : ∀ x ∈ P.positiveRoots, deg x = 2 ↔ x ∈ P.simpleRoots) {I : Type u} [Fintype I]
  [DecidableEq I]
  (G : Generators (k := k) (CharacterAction.conjugation P.isNormalised_radical).grading I)
  {A : Type u} [CommRing A] [Algebra k A]

include hG hA hdeg hsimple in
/-- Functionals on the functions of the simple roots give a linear form in triangular
coordinates. -/
theorem exists_sum_simpleRoots {N : Λ → Submodule k A} {r : ℕ} {χ : Fin r → Λ} {g : Fin r → I}
    (hg : ∀ i, G.degree (g i) = -χ i) {e : Fin r → A}
    (hspan : ∀ i, Submodule.span k
      (Set.range fun j : {j // g j = i} ↦ (N (G.degree i)).mkQ (e j)) = ⊤)
    {s : Points k (H ⧸ P.radical) (A ⊗[k] MvPolynomial (Fin r) k)}
    (hs : ∀ i, G.degree i ∈ P.simpleRoots → G.coord s i = ∑ j with g j = i, e j ⊗ₜ .X j)
    {a : P.simpleRoots → H ⧸ P.radical} (ha : ∀ α,
      a α ∈ (CharacterAction.conjugation P.isNormalised_radical).grading α.1 ∧ a α ≠ 0)
    {l : P.simpleRoots → Module.Dual k A} (hl : ∀ α, N α.1 ≤ LinearMap.ker (l α)) :
    ∃ value : Fin r → k, (∀ i, value i ≠ 0 → ∃ h : -χ i ∈ P.simpleRoots, l ⟨_, h⟩ ≠ 0) ∧
      (∀ α, l α ≠ 0 → ∃ i, -χ i = α ∧ value i ≠ 0) ∧
        ∑ᶠ α, TensorProduct.lid k _ ((l α).rTensor _ (pointHom s (a α))) =
          ∑ i, value i • (.X i : MvPolynomial (Fin r) k) := by
  classical
  have hbij := P.bijOn_degree hG hA G
  have hfin : P.simpleRoots.Finite := (Set.finite_range G.degree).subset fun x hx ↦ by
    obtain ⟨i, -, hi⟩ := hbij.surjOn (P.simpleRoots_subset hx)
    exact ⟨i, hi⟩
  have := hfin.fintype
  choose i _ hi using fun α : P.simpleRoots ↦ hbij.surjOn (P.simpleRoots_subset α.2)
  have hmin (j) : 2 ≤ deg (G.degree j) := by
    have := hdeg _ (hbij.mapsTo (Set.mem_univ j))
    omega
  have hi₂ (α) : deg (G.degree (i α)) = 2 := by
    rw [hi]
    exact (hsimple _ (P.simpleRoots_subset α.2)).2 α.2
  choose t ht using fun α ↦ G.exists_smul_elem_eq hA (fun x y h ↦ hbij.injOn trivial trivial h)
    (i := i α) (by rw [hi₂]; norm_num) (fun j ↦ by rw [hi₂]; exact hmin j)
    ((hi α).symm ▸ (ha α).1)
  have hgi (j α) : g j = i α ↔ -χ j = α := by
    rw [← hg, ← hi]
    exact ⟨fun h ↦ congrArg _ h, fun h ↦ hbij.injOn trivial trivial h⟩
  refine ⟨fun j ↦ if h : -χ j ∈ P.simpleRoots then t ⟨_, h⟩ * l ⟨_, h⟩ (e j) else 0,
    fun j hj ↦ ?_, fun α hα ↦ ?_, ?_⟩
  · have h : -χ j ∈ P.simpleRoots := by_contra fun h ↦ hj (dif_neg h)
    exact ⟨h, fun h₀ ↦ hj ((dif_pos h).trans (by rw [h₀, LinearMap.zero_apply, mul_zero]))⟩
  · by_contra! h
    refine hα (LinearMap.ext fun x ↦ ?_)
    have h₀ (j : {j // g j = i α}) : l α (e j) = 0 := by
      have hj := (hgi _ _).1 j.2
      have h₁ := h j hj
      rw [dif_pos (hj ▸ α.2)] at h₁
      simp only [hj] at h₁
      exact (mul_eq_zero.1 h₁).resolve_left fun h₀ ↦ (ha α).2 (by rw [← ht, h₀, zero_smul])
    have h₁ : (N (G.degree (i α))).liftQ (l α) (by rw [hi]; exact hl α) = 0 := by
      refine LinearMap.ext_on (hspan (i α)) ?_
      rintro _ ⟨j, rfl⟩
      exact h₀ j
    exact LinearMap.congr_fun h₁ (Submodule.Quotient.mk x)
  · rw [finsum_eq_sum_of_fintype]
    have key (α) : TensorProduct.lid k _ ((l α).rTensor _ (pointHom s (a α))) =
        ∑ j, if -χ j = α then (t α * l α (e j)) • (.X j : MvPolynomial (Fin r) k) else 0 := by
      rw [← ht, map_smul, map_smul, map_smul,
        show pointHom s (G.elem (i α)) = G.coord s (i α) from rfl, hs _ (hi α ▸ α.2), map_sum,
        map_sum, Finset.smul_sum, Finset.sum_filter]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      simp only [hgi, LinearMap.rTensor_tmul, TensorProduct.lid_tmul, mul_smul]
    simp only [key]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    by_cases h : -χ j ∈ P.simpleRoots
    · rw [dif_pos h, Finset.sum_eq_single_of_mem ⟨_, h⟩ (Finset.mem_univ _) fun α _ hα ↦
        if_neg fun h' ↦ hα (Subtype.ext h'.symm), if_pos rfl]
    · rw [dif_neg h, zero_smul]
      exact Finset.sum_eq_zero fun α _ ↦ if_neg fun h' : -χ j = α ↦ h (h' ▸ α.2)

end SatakeTheory.CoarseFunctor
