import Canon.Lemmas.ClassicalLanglands.Schubert.Bridge.RootDatum
import Canon.Lemmas.MainEquivalence.DeepCoweights.DeepTypes
import Canon.Lemmas.MainEquivalence.Groups.MaximalLevi
import Canon.Lemmas.MainEquivalence.Parabolic.OppositeLevi
import Canon.Lemmas.MainEquivalence.Reduced.FundamentalRep

/-!
# Deep types in the direction of a maximal parabolic subgroup

## Main results

* `SatakeTheory.MainEquivalence.exists_deepTypes`: a cell datum with types that become deep.
-/

universe u

open HopfAlgebra MainEquivalence RootPairing SatakeTheory.Parabolic Set

namespace SatakeTheory.MainEquivalence

/-- A coweight that is positive at one simple root and vanishes at the others is negative at one
simple root and vanishes at the others for each base at which it is not positive. -/
theorem exists_simpleRoot_neg {ι ι' X Y Y' : Type*} [Finite ι] [Finite ι'] [AddCommGroup X]
    [AddCommGroup Y] [AddCommGroup Y'] {R : RootDatum ι X Y} {S : RootDatum ι' X Y'}
    (hRS : range R.root = range S.root) {b : R.Base} {c : S.Base} {l : X →+ ℤ} {i : ι}
    (hi : i ∈ b.support) (h₀ : 0 < l (R.root i))
    (h : ∀ j ∈ b.support, j ≠ i → l (R.root j) = 0) (hc : ∀ j ∈ c.support, l (S.root j) ≤ 0) :
    ∃ i ∈ c.support, l (S.root i) < 0 ∧ ∀ j ∈ c.support, j ≠ i → l (S.root j) = 0 := by
  classical
  have h₁ := finrank_span_eq_card b (l := 0) fun _ _ ↦ le_rfl
  have h₂ := finrank_span_eq_card c (l := 0) fun _ _ ↦ le_rfl
  rw [← hRS, h₁] at h₂
  simp only [AddMonoidHom.zero_apply, Finset.filter_true] at h₂
  have h₃ := finrank_span_eq_card b (l := l) fun j hj ↦ by
    by_cases hji : j = i
    · exact hji ▸ h₀.le
    · exact (h j hj hji).ge
  have h₄ := finrank_span_eq_card c (l := -l) fun j hj ↦ neg_nonneg.2 (hc j hj)
  rw [show {α ∈ range S.root | (-l) α = 0} = {α ∈ range R.root | l α = 0} by ext; simp [hRS],
    h₃] at h₄
  simp only [AddMonoidHom.neg_apply, neg_eq_zero] at h₄
  have h₅ : b.support.filter (fun j ↦ ¬ l (R.root j) = 0) = {i} := by
    ext j
    simp only [Finset.mem_filter, Finset.mem_singleton]
    refine ⟨fun hj ↦ by_contra fun hji ↦ hj.2 (h j hj.1 hji), ?_⟩
    rintro rfl
    exact ⟨hi, h₀.ne'⟩
  have h₆ := Finset.card_filter_add_card_filter_not (s := b.support) fun j ↦ l (R.root j) = 0
  have h₇ := Finset.card_filter_add_card_filter_not (s := c.support) fun j ↦ l (S.root j) = 0
  rw [h₅, Finset.card_singleton] at h₆
  obtain ⟨j, hj⟩ := Finset.card_eq_one.1 (show (c.support.filter fun j ↦
    ¬ l (S.root j) = 0).card = 1 by omega)
  have hj' (m : ι') : m ∈ c.support ∧ ¬ l (S.root m) = 0 ↔ m = j :=
    (Finset.mem_filter.symm.trans (Finset.ext_iff.1 hj m)).trans Finset.mem_singleton
  obtain ⟨h₈, h₉⟩ := (hj' j).2 rfl
  exact ⟨j, h₈, (hc j h₈).lt_of_ne h₉, fun m hm hne ↦ by_contra fun h0 ↦ hne ((hj' m).1 ⟨hm, h0⟩)⟩

variable {k : Type u} [Field k] [IsAlgClosed k] [CharZero k] {H : Type u} [CommRing H]
  [HopfAlgebra k H] [Algebra.FiniteType k H] [ConnectedSpace (PrimeSpectrum H)]
  {Λ : Type u} [AddCommGroup Λ] [Module.Free ℤ Λ] [Module.Finite ℤ Λ]
  {Hd : Type u} [CommRing Hd] [HopfAlgebra k Hd]

/-- **Deep types** in the direction of a coweight of a maximal parabolic subgroup. -/
theorem exists_deepTypes (hG : HopfAlgebra.IsReductive k H) {P : HopfAlgebra.Pinning k H Λ}
    {Pd : HopfAlgebra.Pinning k Hd (Module.Dual ℤ Λ)} (hdual : P.IsDual Pd)
    {l : Module.Dual ℤ Λ →+ ℤ} {μ : Module.Dual ℤ Λ} (hμ : P.IsDominant μ.toAddMonoidHom)
    {α : Module.Dual ℤ Λ} (hα : α ∈ Pd.toBorelTorus.simpleRoots) (h₀ : 0 < l α)
    (h : ∀ β ∈ Pd.toBorelTorus.simpleRoots, β ≠ α → l β = 0)
    (hlμ : ∀ α ∈ Pd.positiveRoots, ∀ c, Pd.IsCoroot α c → (l α = 0 ↔ c μ = 0)) :
    ∃ (I : Type u) (_ : Finite I) (C₀ : CellDatum k H I Λ (Λ →+ ℤ)) (_ : C₀.P.IsReduced)
      (b : C₀.P.Base) (n : b.support → ℕ) (V : ∀ i : b.support, C₀.FundamentalRep b i (n i))
      (R : RootDecomposition P.torus C₀.P) (j₀ : b.support),
      (∀ x l, C₀.P.toLinearMap x l = l x) ∧ C₀.torus = P.torus ∧ μ (C₀.P.root j₀) < 0 ∧
      (∀ j ∈ b.support, j ≠ j₀ → μ (C₀.P.root j) = 0) ∧
      leviBorelTorus hG (R.toBorelTorus P.isMaximalTorus b) μ.toAddMonoidHom =
        leviBorelTorus hG P.toBorelTorus μ.toAddMonoidHom ∧
      ∀ q, Nonempty (CellDatum.DeepTypes V q μ.toAddMonoidHom j₀) := by
  obtain ⟨J, _, S, c, hS, hc, hcd⟩ := hdual
  obtain ⟨i, hi, rfl⟩ := hcd.image_support.ge hα
  have h₁ {j : J} (hj : j ∈ c.support) : l (S.coroot j) = 0 ↔ μ (S.root j) = 0 := by
    rw [← hS]
    exact hlμ _ (Pd.simpleRoots_subset (hcd.image_support.le ⟨j, hj, rfl⟩)) _ (hcd.isCoroot j)
  have h₂ : 0 < μ (S.root i) :=
    (hμ _ (P.simpleRoots_subset (hc.image_support.le ⟨i, hi, rfl⟩))).lt_of_ne'
      fun h₂ ↦ h₀.ne' ((h₁ hi).2 h₂)
  have h₃ (j) (hj : j ∈ c.support) (hji : j ≠ i) : μ (S.root j) = 0 :=
    (h₁ hj).1 (h _ (hcd.image_support.le ⟨j, hj, rfl⟩) fun h₂ ↦ hji (S.coroot.injective h₂))
  obtain ⟨I, _, C, _, R, hT, -, -, _, hev, -, -, -, hC, -⟩ := P.toBorelTorus.exists_cellDatum hG
  obtain ⟨b, hb, hL⟩ := exists_leviBorelTorus_eq hG P.toBorelTorus μ.toAddMonoidHom R
  obtain ⟨j, hj, hj₀, h₄⟩ := exists_simpleRoot_neg (hc.range_root.trans hC.range_root.symm)
    (l := μ.toAddMonoidHom) hi h₂ h₃ fun j hj ↦ hb j (b.isPos_of_mem_support hj)
  choose n V using fun j : b.support ↦ C.exists_fundamentalRep (hT ▸ R) b j.2
  exact ⟨I, _, C, _, b, n, fun j ↦ (V j).some, R, ⟨j, hj⟩, hev, hT, hj₀, h₄, hL, fun q ↦
    CellDatum.DeepTypes.nonempty _ q hj₀ fun i hi ↦ h₄ i i.2 fun h ↦ hi (Subtype.ext h)⟩

end SatakeTheory.MainEquivalence
