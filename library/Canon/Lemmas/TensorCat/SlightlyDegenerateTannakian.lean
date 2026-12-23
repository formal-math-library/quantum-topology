import Canon.Lemmas.SharedLemmasB.SuperVectorCategory
import Canon.Lemmas.FurtherProofs.EmergentFermions.Deligne.SuperTannakian
import Canon.Lemmas.FurtherProofs.EmergentFermions.Simples.Fermion
import Canon.Lemmas.TensorCat.Condensation.CenterFactorization
import Canon.Lemmas.TensorCat.GroupTheoretical.SuperTannakian

/-!
# Slightly degenerate categories and their Tannakian subcategories

A degenerate braided fusion category over an algebraically closed field of characteristic zero is
slightly degenerate exactly when its Müger centre has no Tannakian subcategory besides `Vec`.

## Main result

* `TensorCat.isSlightlyDegenerate_iff_forall_isTannakian`
-/

universe v u

namespace TensorCat

open CategoryTheory MonoidalCategory HigherFusion

variable {k : Type v} [Field k] [IsAlgClosed k] [CharZero k] {C : Type u} [Category.{v} C]
  [Preadditive C] [Linear k C] [MonoidalCategory C] [BraidedCategory C] [IsFusion k C]

omit [IsAlgClosed k] in
/-- A Tannakian full monoidal subcategory of a class `K` of objects gives a fusion subcategory
inside `K` that contains its objects and is again Tannakian. -/
theorem exists_isFusionSubcategory_of_isTannakian (K : ObjectProperty C) [K.IsMonoidal]
    [K.IsClosedUnderIsomorphisms] (P : ObjectProperty K.FullSubcategory) [P.IsMonoidal]
    (hP : IsTannakian k P.FullSubcategory) :
    ∃ (Q : ObjectProperty C) (_ : IsFusionSubcategory k Q), Q ≤ K ∧
      IsTannakian k Q.FullSubcategory ∧ ∀ X : K.FullSubcategory, P X → Q X.obj := by
  obtain ⟨G, _, _, e, _, _⟩ := hP
  have := fdRep_isFusion k G
  let _ := inverseBraided e
  have : e.symm.functor.Additive := Functor.additive_of_preserves_binary_products _
  have : e.functor.Additive := inferInstanceAs e.symm.inverse.Additive
  let α : FDRep k G ⥤ C := e.inverse ⋙ P.ι ⋙ K.ι
  obtain ⟨hQ, I, _, _, _, hI, hα⟩ := exists_isBraidedEquivalent_essImage k α
  let i := I.asEquivalence
  have : i.functor.Additive := (inferInstance : I.Additive)
  have : i.functor.Linear k := (inferInstance : I.Linear k)
  let _ : i.functor.Braided := (inferInstance : I.Braided)
  refine ⟨α.essImage, IsThickMonoidal.isFusionSubcategory k _, ?_, ⟨G, inferInstance, inferInstance,
    i.symm, inverseBraided i, (inferInstance : i.inverse.Linear k)⟩, ?_⟩
  · rintro X ⟨V, ⟨i⟩⟩
    exact K.prop_of_iso i (e.inverse.obj V).obj.property
  · intro X hX
    exact ⟨e.functor.obj ⟨X, hX⟩, ⟨(P.ι ⋙ K.ι).mapIso (e.unitIso.symm.app ⟨X, hX⟩)⟩⟩

/-- **Slightly degenerate categories have no Tannakian transparent subcategory.** A braided fusion
category `C` over an algebraically closed field of characteristic zero is slightly degenerate
exactly when it is degenerate and its Müger centre `C'` has no Tannakian subcategory besides `Vec`:
every fusion subcategory inside `C'` that is braided equivalent to the representations of a finite
group has the unit object as its only simple object. -/
theorem isSlightlyDegenerate_iff_forall_isTannakian :
    IsSlightlyDegenerate k C ↔ ¬ HasTrivialMugerCenter C ∧
      ∀ (P : ObjectProperty C) [IsFusionSubcategory k P], P ≤ mugerCenter C →
        IsTannakian k P.FullSubcategory → ∀ X : C, P X → Simple X → Nonempty (X ≅ 𝟙_ C) := by
  have := IsMultitensor.monoidalPreadditiveB (k := k) (C := C)
  refine ⟨fun h ↦ ⟨h.not_hasTrivialMugerCenter two_ne_zero, fun P _ hP hT X hX hs ↦ ?_⟩,
    fun ⟨h0, h⟩ ↦ ?_⟩
  · obtain ⟨δ, -, -, hβ, -, -, hall⟩ := h.exists_simple_fermion
    refine (hall X (hP X hX) hs).resolve_right fun ⟨i⟩ ↦ ?_
    refine not_isTannakian_of_braiding_eq_neg (k := k) two_ne_zero
      (⟨X, hX⟩ : P.FullSubcategory) (fun h ↦ ?_) ?_ hT
    · exact id_nonzero X (congrArg P.ι.map h)
    · refine P.ι.map_injective ?_
      rw [P.ι.map_neg, P.ι.map_id]
      exact braiding_self_eq_neg_id_of_iso i hβ
  · have hE := IsThickMonoidal.isFusion_fullSubcategory k (mugerCenter C)
    have hu : Simple (𝟙_ C) := IsFusion.simple_unit k C
    have hS : FurtherTheory.IsSupergroupRep k (mugerCenter C).FullSubcategory :=
      FurtherProofs.EmergentFermions.isSupergroupRep_of_symmetric k fun X Y ↦
        (mugerCenter C).ι.map_injective (X.property Y.obj trivial)
    have := IsThickMonoidal.isFusionSubcategory k (mugerCenter C)
    obtain ⟨G, _, _, u, hu, hu2, e, _, _, he⟩ :=
      (FurtherTheory.isSupergroupRep_iff.1 hS).resolve_left fun hT ↦ h0 <|
        (hasTrivialMugerCenter_iff_forall_simple k).2 fun X hs hX ↦
          h (mugerCenter C) le_rfl hT X hX hs
    by_cases hG : Nat.card G = 2
    · obtain ⟨-, ψ, h1, h2, h3, h4, h5⟩ := FurtherProofs.EmergentFermions.exists_fermion
        (S := ⟨G, u, hu, (pow_two u).symm.trans (hu2 ▸ pow_orderOf_eq_one u)⟩) hG
        (fun h ↦ by simp [show u = 1 from h] at hu2) e he
      exact (SharedLemmasB.SuperVectorCategory.isBraidedEquivalent_superVec h1 h2 h3 h4 h5).symm
    · have hd : FPdimCat k (mugerCenter C).FullSubcategory = Nat.card G := by
        have := fdRep_isFusion k G
        have : e.symm.functor.Additive := Functor.additive_of_preserves_binary_products _
        have : e.functor.Additive := inferInstanceAs e.symm.inverse.Additive
        rw [← Checks.TannakianPart.FPdimCat_fdRep k G]
        exact FPdimCat_eq_of_isTensorEquivalent k
          ⟨e.functor, inferInstance, IsTensorFunctor.of_isEquivalence _, inferInstance⟩
      have h2 : 2 < Nat.card G := lt_of_le_of_ne
        (Nat.le_of_dvd Nat.card_pos (hu2 ▸ orderOf_dvd_natCard u)) (Ne.symm hG)
      obtain ⟨P, _, hP, X, hX, hs, hX1⟩ := Checks.TannakianPart.exists_isTannakian hS
        (by rw [hd]; exact_mod_cast h2)
      obtain ⟨Q, _, hQ, hT, hPQ⟩ := exists_isFusionSubcategory_of_isTannakian (mugerCenter C) P hP
      obtain ⟨i⟩ := h Q hQ hT X.obj (hPQ X hX)
        ((SemisimpleAbelian.simple_fullSubcategory_iff k (mugerCenter C) X).1 hs)
      exact (hX1.false ((mugerCenter C).isoMk i)).elim

end TensorCat
