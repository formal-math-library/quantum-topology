import Mathlib.AlgebraicGeometry.Geometrically.Reduced
import Mathlib.AlgebraicGeometry.Morphisms.Etale
import Mathlib.AlgebraicGeometry.Morphisms.QuasiFinite
import Mathlib.AlgebraicGeometry.Morphisms.UniversallyOpen
import Mathlib.RingTheory.Unramified.Field
import Mathlib.RingTheory.Unramified.LocalStructure

/-!
# Properties inherited along étale morphisms
-/

universe u

open CategoryTheory AlgebraicGeometry Limits

namespace StatementNotions.GromovWitten

/-- A scheme étale over a field is reduced. -/
theorem isReduced_of_etale_field {K : Type u} [Field K] {Z : Scheme.{u}}
    (p : Z ⟶ Spec (CommRingCat.of K)) [Etale p] : IsReduced Z := by
  have key (R : CommRingCat.{u}) (q : Spec R ⟶ Spec (CommRingCat.of K)) (h : Etale q) :
      IsReduced (Spec R) := by
    obtain ⟨f, rfl⟩ := Spec.map_surjective q
    rw [HasRingHomProperty.Spec_iff (P := @Etale)] at h
    algebraize [f.hom]
    have := Algebra.FormallyUnramified.isReduced_of_field K R
    infer_instance
  have (i : Z.affineOpenCover.openCover.I₀) : IsReduced (Z.affineOpenCover.openCover.X i) :=
    have : IsOpenImmersion (Z.affineOpenCover.f i) := Z.affineOpenCover.map_prop i
    key (Z.affineOpenCover.X i) (Z.affineOpenCover.f i ≫ p) inferInstance
  exact IsReduced.of_openCover _ Z.affineOpenCover.openCover

/-- An étale morphism is geometrically reduced. -/
theorem geometricallyReduced_of_etale {X Y : Scheme.{u}} (f : X ⟶ Y) [Etale f] :
    GeometricallyReduced f :=
  ⟨fun _ _ _ _ _ snd h =>
    have : Etale snd := MorphismProperty.of_isPullback h ‹_›
    isReduced_of_etale_field snd⟩

/-- A scheme étale over a reduced, locally Noetherian one is reduced. -/
theorem isReduced_of_etale {X Y : Scheme.{u}} (f : X ⟶ Y) [Etale f] [IsReduced Y]
    [IsLocallyNoetherian Y] : IsReduced X :=
  have := geometricallyReduced_of_etale f
  GeometricallyReduced.isReduced_of_flat_of_isLocallyNoetherian f

/-- A scheme with reduced flat neighbourhoods is reduced. -/
theorem isReduced_of_forall_flat {X : Scheme.{u}}
    (h : ∀ x : X, ∃ (U : Scheme.{u}) (i : U ⟶ X), Flat i ∧ IsReduced U ∧ x ∈ Set.range i) :
    IsReduced X := by
  have (x : X) : _root_.IsReduced (X.presheaf.stalk x) := by
    obtain ⟨U, i, _, _, u, rfl⟩ := h x
    algebraize [(i.stalkMap u).hom]
    have : Module.FaithfullyFlat (X.presheaf.stalk (i u)) (U.presheaf.stalk u) :=
      @Module.FaithfullyFlat.of_flat_of_isLocalHom _ _ _ _ _ _ _
        (Flat.stalkMap i u) (i.toLRSHom.prop u)
    exact isReduced_of_injective (i.stalkMap u).hom (‹RingHom.FaithfullyFlat _›.injective)
  exact isReduced_of_isReduced_stalk X

/-- An étale morphism is locally quasi-finite. -/
theorem locallyQuasiFinite_of_etale {X Y : Scheme.{u}} (f : X ⟶ Y) [Etale f] :
    LocallyQuasiFinite f := by
  refine ⟨fun {U} hU {V} hV e => ?_⟩
  have h := f.etale_appLE hU hV e
  algebraize [(f.appLE _ _ e).hom]
  exact inferInstanceAs (Algebra.QuasiFinite _ _)

section Dimension

attribute [local instance] specializationOrder

/-- A scheme with étale, or only flat, neighbourhoods that are locally quasi-finite over schemes
of dimension at most `d` has dimension at most `d`. -/
theorem topologicalKrullDim_le_of_forall_flat {X : Scheme.{u}} {d : WithBot ℕ∞}
    (h : ∀ x : X, ∃ (U Y : Scheme.{u}) (i : U ⟶ X) (j : U ⟶ Y), Flat i ∧ LocallyQuasiFinite j ∧
      topologicalKrullDim Y ≤ d ∧ x ∈ Set.range i) : topologicalKrullDim X ≤ d := by
  unfold topologicalKrullDim
  rw [Order.krullDim_eq_of_orderIso (irreducibleSetEquivPoints (α := X))]
  refine iSup_le fun p => ?_
  obtain ⟨U, Y, i, j, _, _, hY, u, hu⟩ := h p.head
  have lift (p : LTSeries X) : ∀ u : U, i u = p.head →
      ∃ q : LTSeries U, q.length = p.length ∧ q.head = u := by
    induction p using RelSeries.inductionOn with
    | singleton x => exact fun u _ => ⟨RelSeries.singleton _ u, rfl, rfl⟩
    | cons p x hx ih =>
      intro u hu
      obtain ⟨hle, hne⟩ := lt_iff_le_and_ne.1 (show x < p.head from hx)
      rw [RelSeries.head_cons] at hu
      obtain ⟨v, hvu, hv⟩ := Flat.generalizingMap i (show p.head ⤳ i u from hu ▸ hle)
      obtain ⟨q, hq, hqv⟩ := ih v hv
      have hlt : u < q.head := lt_of_le_of_ne (hqv ▸ show u ≤ v from hvu)
        fun h => hne (hu.symm.trans ((congrArg i (h.trans hqv)).trans hv))
      exact ⟨q.cons u hlt, by simp [hq], by simp⟩
  obtain ⟨q, hq, -⟩ := lift p u hu
  have hj : StrictMono j := fun a b hab => by
    obtain ⟨hba, hne⟩ := lt_iff_le_and_ne.1 hab
    refine lt_iff_le_and_ne.2 ⟨(show b ⤳ a from hba).map j.continuous, fun h => hne ?_⟩
    have := isDiscrete_iff_discreteTopology.1 (j.isDiscrete_preimage_singleton (j a))
    have hsp : (⟨b, h.symm⟩ : ↥(j ⁻¹' {j a})) ⤳ ⟨a, rfl⟩ := (subtype_specializes_iff _ _).2 hba
    exact congrArg Subtype.val hsp.eq.symm
  rw [← hq]
  refine le_trans ?_ hY
  rw [topologicalKrullDim, Order.krullDim_eq_of_orderIso (irreducibleSetEquivPoints (α := Y))]
  exact le_iSup_of_le (q.map j hj) le_rfl

end Dimension

end StatementNotions.GromovWitten
