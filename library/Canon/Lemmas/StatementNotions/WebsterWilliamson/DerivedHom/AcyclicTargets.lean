import Canon.Lemmas.Supplements.WebsterWilliamson.DerivedUnits
import Canon.Lemmas.StatementNotions.WebsterWilliamson.DerivedHom.Criterion
import Canon.Lemmas.StatementNotions.WebsterWilliamson.DerivedHom.HomologyMap

/-!
# Complexes of maps to objects without higher extensions

Let `E X` be exact functors that depend on an object `X` of a category, and let `K` be a bounded
complex. The complex of the maps from `E X K` to `L` keeps quasi-isomorphisms of complexes `L` that
are bounded below, if the objects of `L` have no higher extensions of those of `E X K`. So maps to
such complexes are as good as maps to complexes of injective objects.

## Main results

* `WebsterWilliamson.bijective_map_extAcyclic`: maps in the derived category.
* `WebsterWilliamson.quasiIso_mapsComplexMap`: the quasi-isomorphism.
-/

open CategoryTheory Limits Opposite DerivedCategory FurtherNotions.WebsterWilliamson

universe w

namespace WebsterWilliamson

variable {A : Type*} [Category* A] [Abelian A] [HasExt.{w} A] [EnoughInjectives A]
  [HasDerivedCategory A] {Φ : ObjectProperty A} (hΦ : ∀ X, ∃ (V : A) (p : V ⟶ X), Epi p ∧ Φ V)

include hΦ

/-- Let `P` be a bounded complex of objects in `Φ`, and let `L` be a bounded below complex of
objects without higher extensions of the objects in `Φ`. The maps from `P` to the shifts of `L` in
the derived category are the maps of complexes up to homotopy. -/
theorem bijective_map_extAcyclic {P : CochainComplex A ℤ} (a b : ℤ) [P.IsStrictlyGE a]
    [P.IsStrictlyLE b] (hP : ∀ i, Φ (P.X i)) {L : CochainComplex.Plus A}
    (hL : ∀ i, extAcyclic Φ (L.obj.X i)) (j : ℤ) :
    Function.Bijective (Qh.map : ((HomotopyCategory.quotient A _).obj P ⟶
      (HomotopyCategory.quotient A (.up ℤ)).obj (L.obj⟦j⟧)) → _) := by
  obtain ⟨L, c, hc⟩ := L
  have := L.isStrictlyGE_shift c j (c - j) (by lia)
  refine ⟨(injective_iff_map_eq_zero Qh.mapAddHom).2 fun f hf ↦ ?_, fun g ↦ ?_⟩
  · obtain ⟨f, rfl⟩ := (HomotopyCategory.quotient A _).map_surjective f
    exact (HomotopyCategory.quotient_map_eq_zero_iff f).2
      (Supplements.nonempty_homotopy_of_Q_map_eq_zero hΦ a b (c - j) (Y := L⟦j⟧) hP
        (fun _ ↦ hL _) hf)
  · obtain ⟨f, hf⟩ := Supplements.exists_Q_map_eq_of_extAcyclic hΦ a b (c - j) hP
      (Y := L⟦j⟧) (fun _ ↦ hL _) g
    exact ⟨(HomotopyCategory.quotient A _).map f, hf⟩

variable {C : Type 1} [Category.{0} C] {R : Type} [CommRing R] [Linear R A] [LocallySmall.{0} A]
  {E : C ⥤ A ⥤ A} [∀ X, (E.obj X).Additive] [∀ X, PreservesFiniteLimits (E.obj X)]
  [∀ X, PreservesFiniteColimits (E.obj X)] [LocallySmall.{0} (Plus A)]

/-- The complex of maps keeps quasi-isomorphisms of complexes of objects without higher
extensions. -/
theorem quasiIso_mapsComplexMap {K : CochainComplex A ℤ} (a b : ℤ) [K.IsStrictlyGE a]
    [K.IsStrictlyLE b] (hK : ∀ X i, Φ ((E.obj X).obj (K.X i))) {L L' : CochainComplex.Plus A}
    (hL : ∀ i, extAcyclic Φ (L.obj.X i)) (hL' : ∀ i, extAcyclic Φ (L'.obj.X i)) (f : L ⟶ L')
    [QuasiIso f.hom] : QuasiIso (mapsComplexMap R E (𝟙 K) f.hom) := by
  let K' : CochainComplex.Plus A := ⟨K, a, inferInstance⟩
  have h {M : CochainComplex.Plus A} (hM : ∀ i, extAcyclic Φ (M.obj.X i)) (j : ℤ) :
      IsIso (homologyToMaps (R := R) (E := E) K' M j) := isIso_homologyToMaps fun X ↦ by
    have : (((complexFamily E).obj X).obj K).IsStrictlyGE a := inferInstance
    have : (((complexFamily E).obj X).obj K).IsStrictlyLE b := inferInstance
    exact bijective_map_extAcyclic hΦ a b (hK X) hM j
  refine ⟨fun j ↦ (quasiIsoAt_iff_isIso_homologyMap _ j).2 ?_⟩
  have := h hL j
  have := h hL' j
  have : IsIso (Plus.Q.map f) :=
    Localization.inverts Plus.Q (CochainComplex.Plus.quasiIso A) f ‹QuasiIso f.hom›
  have h₁ := homologyToMaps_naturality (R := R) (E := E) (j := j) (𝟙 K') f
  rw [Plus.Q.map_id, op_id, CategoryTheory.Functor.map_id, Category.id_comp] at h₁
  exact IsIso.of_isIso_fac_right h₁

end WebsterWilliamson
