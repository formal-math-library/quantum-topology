import Canon.Lemmas.MainEquivalence.Groups.LeviBase

/-!
# Conjugates of maximal Levi subgroups

A dominant coweight in the orbit of a multiple of a fundamental coweight, or of the opposite of one,
is again a multiple of a fundamental coweight: the roots on which it vanishes span a space of the
same dimension.

## Main results

* `MainEquivalence.exists_simpleRoot`
-/

noncomputable section

open HopfAlgebra RootPairing SatakeTheory.Parabolic Set

universe u

namespace MainEquivalence

section Datum

variable {ι X Y : Type*} [Finite ι] [AddCommGroup X] [AddCommGroup Y] {R : RootDatum ι X Y}

/-- The roots on which a dominant coweight vanishes span a lattice whose rank is the number of
simple roots on which it vanishes. -/
theorem finrank_span_eq_card (b : R.Base) {l : X →+ ℤ} (hl : ∀ i ∈ b.support, 0 ≤ l (R.root i)) :
    Module.finrank ℤ (Submodule.span ℤ {α ∈ range R.root | l α = 0}) =
      (b.support.filter fun i => l (R.root i) = 0).card := by
  have h : {α ∈ range R.root | l α = 0} = range (leviDatum R l).root := by
    ext α
    constructor
    · rintro ⟨⟨i, rfl⟩, hi⟩
      exact ⟨⟨i, hi⟩, rfl⟩
    · rintro ⟨i, rfl⟩
      exact ⟨⟨i.1, rfl⟩, i.2⟩
  rw [h, ← (leviBase l b hl).span_int_root_support, ← Finset.card_subtype, image_eq_range]
  refine (_root_.finrank_span_eq_card (leviBase l b hl).linearIndepOn_root).trans ?_
  exact Fintype.card_coe _

/-- An automorphism of the lattice that permutes the roots keeps the rank of the roots on which a
coweight vanishes. -/
theorem finrank_span_comp (l : X →+ ℤ) {s : X ≃+ X}
    (hs : ∀ α ∈ range R.root, s α ∈ range R.root) :
    Module.finrank ℤ (Submodule.span ℤ {α ∈ range R.root | l (s α) = 0}) =
      Module.finrank ℤ (Submodule.span ℤ {α ∈ range R.root | l α = 0}) := by
  have hsurj : s '' range R.root = range R.root :=
    ((finite_range R.root).image s).eq_of_subset_of_encard_le (image_subset_iff.2 hs)
      (s.injective.encard_image _).ge
  let e : X ≃ₗ[ℤ] X := s.toIntLinearEquiv
  have h : e.toLinearMap '' {α ∈ range R.root | l (s α) = 0} =
      {α ∈ range R.root | l α = 0} := by
    ext α
    constructor
    · rintro ⟨β, ⟨hβ, h⟩, rfl⟩
      exact ⟨hs β hβ, h⟩
    · rintro ⟨hα, h⟩
      obtain ⟨β, hβ, rfl⟩ := hsurj.symm ▸ hα
      exact ⟨β, ⟨hβ, h⟩, rfl⟩
  rw [← h, ← Submodule.map_span]
  exact (LinearEquiv.finrank_map_eq e _).symm

end Datum

variable {k : Type u} [Field k] [IsAlgClosed k] [CharZero k] {H : Type u} [CommRing H]
  [HopfAlgebra k H] [ConnectedSpace (PrimeSpectrum H)] {X : Type u} [AddCommGroup X]
  [Module.Free ℤ X] [Module.Finite ℤ X]

/-- A dominant coweight conjugate to the opposite of a multiple of a fundamental coweight is a
multiple of a fundamental coweight. -/
theorem exists_simpleRoot (hH : IsReductive k H) {T : BorelTorus k H X} {l : X →+ ℤ} {α : X}
    (hα : α ∈ T.simpleRoots) (h₀ : 0 < l α) (h : ∀ β ∈ T.simpleRoots, β ≠ α → l β = 0)
    {s : X ≃+ X} (hs : ∀ α ∈ T.roots, s α ∈ T.roots) (hl : T.IsDominant ((-l).comp s)) :
    ∃ α' ∈ T.simpleRoots, 0 < (-l) (s α') ∧ ∀ β ∈ T.simpleRoots, β ≠ α' → (-l) (s β) = 0 := by
  classical
  have : Algebra.Smooth k H := hH.1
  obtain ⟨ι, _, R, -, hred, ⟨F⟩⟩ := hH.exists_rootDecomposition T.torus_surjective fun ξ hξ ↦
    hH.mem_range_torusLieHom_of_forall_lie_eq_zero T.torus_surjective T.isMaximalTorus hξ
  obtain ⟨b, -, hb⟩ := F.exists_hasBasedRootDatum
  have hsimple (i : ι) (hi : i ∈ b.support) : R.root i ∈ T.simpleRoots :=
    hb.image_support ▸ mem_image_of_mem _ hi
  obtain ⟨i, hi, rfl⟩ := hb.image_support ▸ hα
  have h₁ := finrank_span_eq_card b (l := l) fun j hj => by
    by_cases hji : j = i
    · exact hji ▸ h₀.le
    · exact (h _ (hsimple j hj) fun h => hji (R.root.injective h)).ge
  have h₂ := finrank_span_eq_card b (l := (-l).comp s) fun j hj =>
    hl _ (T.simpleRoots_subset (hsimple j hj))
  have h₃ := finrank_span_comp (R := R) (-l) (s := s) (hb.range_root ▸ hs)
  have hneg : {α ∈ range R.root | (-l) α = 0} = {α ∈ range R.root | l α = 0} := by
    ext
    simp
  have h₄ : b.support.filter (fun j => l (R.root j) = 0) = b.support.erase i := by
    ext j
    simp only [Finset.mem_filter, Finset.mem_erase]
    refine ⟨fun hj => ⟨?_, hj.1⟩, fun hj => ⟨hj.2, h _ (hsimple j hj.2) fun h =>
      hj.1 (R.root.injective h)⟩⟩
    rintro rfl
    exact h₀.ne' hj.2
  have h₅ := Finset.card_filter_add_card_filter_not (s := b.support)
    fun j => ((-l).comp s) (R.root j) = 0
  have h₆ : (b.support.filter fun j => ((-l).comp s) (R.root j) = 0).card =
      (b.support.erase i).card := by
    rw [← h₂, ← h₄, ← h₁, ← hneg]
    exact h₃
  rw [h₆, Finset.card_erase_of_mem hi] at h₅
  have h₇ := Finset.card_pos.2 ⟨i, hi⟩
  obtain ⟨j, hj⟩ := Finset.card_eq_one.1 (show (b.support.filter fun j =>
    ¬ ((-l).comp s) (R.root j) = 0).card = 1 by omega)
  have hj' (m : ι) : m ∈ b.support ∧ ¬ (-l) (s (R.root m)) = 0 ↔ m = j :=
    (Finset.mem_filter.symm.trans (Finset.ext_iff.1 hj m)).trans Finset.mem_singleton
  obtain ⟨h₈, h₉⟩ := (hj' j).2 rfl
  refine ⟨R.root j, hsimple j h₈, (hl _ (T.simpleRoots_subset (hsimple j h₈))).lt_of_ne' h₉,
    fun β hβ hne => ?_⟩
  obtain ⟨m, hm, rfl⟩ := hb.image_support ▸ hβ
  exact by_contra fun h0 => hne (congrArg R.root ((hj' m).1 ⟨hm, h0⟩))

end MainEquivalence

end
