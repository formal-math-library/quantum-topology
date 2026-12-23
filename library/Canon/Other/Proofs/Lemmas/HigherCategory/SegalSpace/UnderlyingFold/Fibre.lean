import Canon.Other.Proofs.Lemmas.HigherCategory.Fibration.Injective
import Canon.Other.Proofs.Lemmas.HigherCategory.Fibration.InjectiveReplacement
import Canon.Other.Proofs.Lemmas.HigherCategory.MappingSpace.Adjoint
import Canon.Other.Proofs.Lemmas.HigherCategory.SegalSpace.UnderlyingFold.Restrictions
import Canon.Other.Proofs.Lemmas.HigherCategory.WeakEquivalence.BaseChange
import Mathlib.CategoryTheory.Adjunction.Whiskering

/-!
# Making a diagram constant above a vanishing entry

An injectively fibrant diagram `X` is pulled back along the products over the vertices in a
direction of an injective fibration onto its restriction to the indices vanishing there, with
source constant in the later entries. This is the universal map into `X` of a diagram essentially
constant in the later entries at these indices.
-/

open CategoryTheory MonoidalCategory Simplicial Opposite Limits HomotopicalAlgebra
open SSet.modelCategoryQuillen

universe u

namespace Canon.vertexProducts

variable {D : Type} [SmallCategory D] {n : ℕ} {i : Fin n}

/-- The values at indices vanishing in a direction are, by degeneracies, those at the indices
vanishing also above it. -/
def IsConstantAbove (W : D × (MultiSimplex n)ᵒᵖ ⥤ SSet.{u}) (i : Fin n) : Prop :=
  ∀ k : Vanishing D i,
    IsWeakEquivalence (W.map ((incl D i).map ((aboveCounit D i).app k)))

/-- Composition with a levelwise weak equivalence onto a diagram on the indices vanishing above
the direction is a weak equivalence out of a diagram constant above the direction. -/
theorem isWeakEquivalence_postcomp_of_above {A B V : Vanishing D i ⥤ SSet.{u}} {f : B ⟶ A}
    (hA : IsInjectivelyFibrant A) (hB : IsInjectivelyFibrant B)
    (hf : IsLevelwiseWeakEquivalence (Functor.whiskerLeft (aboveIncl D i) f))
    (hV : IsLevelwiseWeakEquivalence (Functor.whiskerRight (aboveCounit D i) V)) :
    IsWeakEquivalence (mapSpace.postcomp V f) := by
  have adj := (aboveAdjunction D i).whiskerLeft SSet.{u}
  let e : aboveRetraction D i ⋙ aboveIncl D i ⋙ V ⟶ V := Functor.whiskerRight (aboveCounit D i) V
  have h₁ := mapSpace.isWeakEquivalence_precomp_of_levelwise (f := e) hV hA
  have h₂ := mapSpace.isWeakEquivalence_precomp_of_levelwise (f := e) hV hB
  have h₃ : IsWeakEquivalence
      (mapSpace.postcomp (aboveRetraction D i ⋙ aboveIncl D i ⋙ V) f) :=
    (mapSpace.isWeakEquivalence_postcomp_map_iff adj (aboveIncl D i ⋙ V) f).1
      (mapSpace.isWeakEquivalence_postcomp_of_levelwise hf (hB.of_adjunction adj)
        (hA.of_adjunction adj) _)
  refine (IsWeakEquivalence.comp_iff_left h₁).1 ?_
  rw [show mapSpace.postcomp V f ≫ mapSpace.precomp e A =
      mapSpace.precomp e B ≫ mapSpace.postcomp _ f from SSet.hom_ext fun _ ↦ rfl]
  exact h₂.comp h₃

/-- A map to an injectively fibrant diagram on the indices vanishing in a direction, universal out
of diagrams constant above the direction: an injective fibration whose source is constant above it
and which is a weak equivalence where the target is. -/
theorem exists_constant_fibration {A : Vanishing D i ⥤ SSet.{u}} (hA : IsInjectivelyFibrant A) :
    ∃ (M : Vanishing D i ⥤ SSet.{u}) (p : M ⟶ A)
      (t : aboveRetraction D i ⋙ aboveIncl D i ⋙ A ⟶ M),
      IsLevelwiseWeakEquivalence t ∧ IsInjectiveFibration p ∧
      (∀ k, IsWeakEquivalence (M.map ((aboveCounit D i).app k))) ∧
      (∀ V : Vanishing D i ⥤ SSet.{u},
        IsLevelwiseWeakEquivalence (Functor.whiskerRight (aboveCounit D i) V) →
          IsWeakEquivalence (mapSpace.postcomp V p)) ∧
      ∀ k, IsWeakEquivalence (A.map ((aboveCounit D i).app k)) → IsWeakEquivalence (p.app k) := by
  let A₀ := aboveRetraction D i ⋙ aboveIncl D i ⋙ A
  let e : A₀ ⟶ A := Functor.whiskerRight (aboveCounit D i) A
  obtain ⟨A', j, hj, hA', hjw⟩ := InjectiveReplacement.exists_replacement (Y := A₀)
    fun k ↦ hA.kanComplex_obj _
  obtain ⟨e', he'⟩ := hA j hj hjw e
  obtain ⟨M, s, p, rfl, hs, hp⟩ := exists_injectiveFibration_factorization e' hA' hA
  have hM : IsInjectivelyFibrant M := hp.isInjectivelyFibrant hA
  have key : ∀ k, IsWeakEquivalence (e.app k) → IsWeakEquivalence (p.app k) := fun k h ↦ by
    rw [← he'] at h
    exact (IsWeakEquivalence.comp_iff_right (hs k)).1
      ((IsWeakEquivalence.comp_iff_right (hjw k)).1 h)
  refine ⟨M, p, j ≫ s, fun k ↦ (hjw k).comp (hs k), hp, fun k ↦ ?_, fun V hV ↦ ?_, key⟩
  · let φ := (aboveCounit D i).app k
    let k' := (aboveRetraction D i ⋙ aboveIncl D i).obj k
    have h : IsWeakEquivalence (A₀.map φ) := by
      have : IsIso ((aboveRetraction D i).map φ) := by
        have := isIso_aboveCounit D i ((aboveRetraction D i).obj k)
        have e₂ : (aboveIncl D i).map ((aboveRetraction D i).map φ) =
            (aboveCounit D i).app k' := ObjectProperty.hom_ext _
          (Prod.ext rfl (Quiver.Hom.unop_inj
            (MultiSimplicialSpace.zeroAboveMap_toZeroAbove i k.obj.2.unop)))
        have : IsIso ((aboveIncl D i).map ((aboveRetraction D i).map φ)) := by
          rw [e₂]
          exact this
        exact isIso_of_fully_faithful (aboveIncl D i) _
      have : IsIso (A₀.map φ) :=
        inferInstanceAs (IsIso ((aboveIncl D i ⋙ A).map ((aboveRetraction D i).map φ)))
      exact IsWeakEquivalence.of_isIso _
    have h₀ : IsWeakEquivalence ((j ≫ s).app k') := (hjw k').comp (hs k')
    refine (IsWeakEquivalence.comp_iff_right h₀).1 ?_
    rw [← (j ≫ s).naturality]
    exact h.comp ((hjw k).comp (hs k))
  · refine isWeakEquivalence_postcomp_of_above hA hM (fun k ↦ key _ ?_) hV
    exact IsWeakEquivalence.of_isIso (A.map ((aboveCounit D i).app k.obj))

/-- The fibre product making an injectively fibrant diagram constant above a direction, where it
vanishes: its square, its universality, and its values. -/
theorem exists_fibre_above {X : D × (MultiSimplex n)ᵒᵖ ⥤ SSet.{u}} (hX : IsInjectivelyFibrant X)
    (i : Fin n) :
    ∃ (M : Vanishing D i ⥤ SSet.{u}) (p : M ⟶ incl D i ⋙ X)
      (U : D × (MultiSimplex n)ᵒᵖ ⥤ SSet.{u}) (η : U ⟶ X) (q : U ⟶ obj M)
      (t : aboveRetraction D i ⋙ aboveIncl D i ⋙ incl D i ⋙ X ⟶ M),
      IsLevelwiseWeakEquivalence t ∧ IsPullback η q (unit D i X) (map p) ∧
      IsInjectiveFibration (map p) ∧
      IsInjectiveFibration η ∧ (∀ k, SSet.KanComplex (M.obj k)) ∧
      (∀ k, IsWeakEquivalence (X.map ((incl D i).map ((aboveCounit D i).app k))) →
        IsWeakEquivalence (p.app k)) ∧
      IsConstantAbove U i ∧
      ∀ W, IsConstantAbove W i → IsWeakEquivalence (mapSpace.postcomp W η) := by
  have adjι := (inclAdjunction D i).whiskerLeft SSet.{u}
  have hA : IsInjectivelyFibrant (incl D i ⋙ X) := hX.of_adjunction adjι
  obtain ⟨M, p, t, ht, hp, hM, hV, key⟩ := exists_constant_fibration hA
  have hMf : IsInjectivelyFibrant M := hp.isInjectivelyFibrant hA
  have hRp : IsInjectiveFibration (map p) := hp.map_of_adjunction (adjunction D i)
  have sq := IsPullback.of_hasPullback (unit D i X) (map p)
  refine ⟨M, p, _, pullback.fst _ _, pullback.snd _ _, t, ht, sq, hRp, hRp.of_isPullback sq.flip,
    hMf.kanComplex_obj, key, fun k ↦ ?_, fun W hW ↦ ?_⟩
  · let c : incl D i ⋙ pullback (unit D i X) (map p) ⟶ M :=
      Functor.whiskerLeft (incl D i) (pullback.snd _ _) ≫ counit D i M
    have hproj : ∀ (A : Vanishing D i ⥤ SSet.{u}) (l : Vanishing D i),
        IsIso (proj A l.obj 0) := fun A l ↦
      ⟨lift A l.obj fun _ ↦ 𝟙 _, hom_ext fun a ↦ by
        obtain rfl := Subsingleton.elim a 0
        rw [Category.assoc, lift_proj, Category.comp_id, Category.id_comp], lift_proj _ _ _ _⟩
    have hc : ∀ l, IsIso (c.app l) := fun l ↦ by
      have := hproj M l
      have : IsIso ((unit D i X).app l.obj) := by
        have := hproj (incl D i ⋙ X) l
        have : IsIso ((unit D i X).app l.obj ≫ proj (incl D i ⋙ X) l.obj 0) := by
          change IsIso (lift _ l.obj _ ≫ proj _ l.obj 0)
          rw [lift_proj, vertexHom_incl]
          infer_instance
        exact IsIso.of_isIso_comp_right _ (proj (incl D i ⋙ X) l.obj 0)
      have : IsIso ((pullback.snd (unit D i X) (map p)).app l.obj) :=
        MorphismProperty.of_isPullback (P := MorphismProperty.isomorphisms _)
          (sq.map ((evaluation _ _).obj l.obj)) ‹_›
      change IsIso ((pullback.snd (unit D i X) (map p)).app l.obj ≫
        proj M l.obj 0 ≫ M.map (eqToHom (retraction_obj_incl D i l)))
      infer_instance
    have := hc ((aboveRetraction D i ⋙ aboveIncl D i).obj k)
    have := hc k
    refine (IsWeakEquivalence.comp_iff_left (IsWeakEquivalence.of_isIso (c.app k))).1 ?_
    exact (c.naturality ((aboveCounit D i).app k)).symm ▸
      (IsWeakEquivalence.of_isIso (c.app _)).comp (hM k)
  · have h := (mapSpace.isWeakEquivalence_postcomp_map_iff (adjunction D i) W p).2 (hV _ hW)
    have := hRp.fibration_postcomp W
    have : SSet.KanComplex (mapSpace W (obj (incl D i ⋙ X))) :=
      mapSpace.kanComplex (hA.of_adjunction (adjunction D i))
    exact IsWeakEquivalence.of_rlp (MorphismProperty.of_isPullback
      (mapSpace.isPullback_postcomp sq W).flip (IsWeakEquivalence.rlp_of_fibration h))

end Canon.vertexProducts
