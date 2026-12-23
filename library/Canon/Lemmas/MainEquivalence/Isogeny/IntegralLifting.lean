import Mathlib.AlgebraicGeometry.Morphisms.IsIso
import Mathlib.AlgebraicGeometry.Normalization
import Mathlib.RingTheory.IntegralClosure.IntegrallyClosed

/-!
# Lifting along integral morphisms

Where the functions of a scheme are integrally closed in those of another one over it, maps lift
along integral morphisms, and so they do after smooth base change.
-/

universe u

open CategoryTheory Limits

namespace AlgebraicGeometry

variable {P X Y S T Z : Scheme.{u}}

/-- Maps lift uniquely along integral morphisms if the target is its own normalisation. -/
theorem existsUnique_lift_of_isIso_fromNormalization (f : X ⟶ Y) [QuasiCompact f]
    [QuasiSeparated f] [IsIso f.fromNormalization] (w : T ⟶ Z) [IsIntegralHom w] {t : X ⟶ T}
    {s : Y ⟶ Z} (h : t ≫ w = f ≫ s) : ∃! l : Y ⟶ T, f ≫ l = t ∧ l ≫ w = s := by
  have hf : f ≫ inv f.fromNormalization = f.toNormalization := by
    rw [IsIso.comp_inv_eq, f.toNormalization_fromNormalization]
  let d := f.normalizationDesc (pullback.lift t f h) (pullback.snd w s)
    (pullback.lift_snd _ _ _).symm
  refine ⟨inv f.fromNormalization ≫ d ≫ pullback.fst w s, ⟨?_, ?_⟩, fun l ⟨h₁, h₂⟩ => ?_⟩
  · rw [reassoc_of% hf, Scheme.Hom.toNormalization_normalizationDesc_assoc, pullback.lift_fst]
  · rw [Category.assoc, Category.assoc, pullback.condition,
      Scheme.Hom.normalizationDesc_comp_assoc, IsIso.inv_hom_id_assoc]
  · have e : f.fromNormalization ≫ pullback.lift l (𝟙 Y) (by simp [h₂]) = d := by
      refine Scheme.Hom.normalization.hom_ext f _ _ (pullback.snd w s) ?_ ?_
        (Scheme.Hom.normalizationDesc_comp ..)
      · rw [Scheme.Hom.toNormalization_normalizationDesc,
          Scheme.Hom.toNormalization_fromNormalization_assoc]
        apply pullback.hom_ext
        · rw [Category.assoc, pullback.lift_fst, pullback.lift_fst, h₁]
        · rw [Category.assoc, pullback.lift_snd, pullback.lift_snd, Category.comp_id]
      · rw [Category.assoc, pullback.lift_snd, Category.comp_id]
    rw [← e, Category.assoc, IsIso.inv_hom_id_assoc, pullback.lift_fst]

/-- An affine scheme with functions integrally closed in those of another scheme over it is its own
normalisation there. -/
theorem isIso_fromNormalization_of_isAffine (f : X ⟶ Y) [QuasiCompact f] [QuasiSeparated f]
    [IsAffine Y] (h : letI := f.appTop.hom.toAlgebra; IsIntegrallyClosedIn Γ(Y, ⊤) Γ(X, ⊤)) :
    IsIso f.fromNormalization := by
  let := (f.app ⊤).hom.toAlgebra
  have h : IsIntegrallyClosedIn Γ(Y, ⊤) Γ(X, f ⁻¹ᵁ ⊤) := h
  have := isAffine_of_isAffineHom f.fromNormalization
  have e : IsIso (CommRingCat.ofHom (algebraMap Γ(Y, ⊤) (integralClosure Γ(Y, ⊤) Γ(X, f ⁻¹ᵁ ⊤)))) :=
    (ConcreteCategory.isIso_iff_bijective _).2 ⟨fun a b hab =>
      (isIntegrallyClosedIn_iff.1 h).1 (congrArg Subtype.val hab), fun x => by
        obtain ⟨y, hy⟩ := (isIntegrallyClosedIn_iff.1 h).2 x.2
        exact ⟨y, Subtype.ext hy⟩⟩
  have : IsIso f.fromNormalization.appTop := by
    rw [Scheme.Hom.appTop, f.fromNormalization_app (isAffineOpen_top Y)]
    exact IsIso.comp_isIso' e (Iso.isIso_inv _)
  exact (MorphismProperty.arrow_mk_iso_iff (.isomorphisms _)
    (arrowIsoSpecΓOfIsAffine f.fromNormalization)).2
      (inferInstanceAs (IsIso (Spec.map f.fromNormalization.appTop)))

/-- The spectrum of a ring integrally closed in another one is its own normalisation in that of the
other. -/
theorem isIso_fromNormalization_SpecMap {R A : CommRingCat.{u}} (φ : R ⟶ A)
    (h : letI := φ.hom.toAlgebra; IsIntegrallyClosedIn R A) :
    IsIso (Spec.map φ).fromNormalization := by
  let := φ.hom.toAlgebra
  have h' := isIntegrallyClosedIn_iff.1 h
  refine isIso_fromNormalization_of_isAffine (Spec.map φ) ?_
  let := (Spec.map φ).appTop.hom.toAlgebra
  let e := (Scheme.ΓSpecIso R).commRingCatIsoToRingEquiv
  let e' := (Scheme.ΓSpecIso A).commRingCatIsoToRingEquiv
  have he (r) : e' (algebraMap Γ(Spec R, ⊤) Γ(Spec A, ⊤) r) = algebraMap R A (e r) :=
    congrArg (fun z => z.hom r) (Scheme.ΓSpecIso_naturality φ)
  refine isIntegrallyClosedIn_iff.2
    ⟨fun a b hab => e.injective (h'.1 ?_), fun {x} ⟨p, hp, hx⟩ => ?_⟩
  · rw [← he, ← he, hab]
  · obtain ⟨y, hy⟩ := h'.2 (x := e' x) ⟨p.map (e : Γ(Spec R, ⊤) →+* R), hp.map _, by
      rw [Polynomial.eval₂_map, ← map_zero (e' : Γ(Spec A, ⊤) →+* A), ← hx, Polynomial.hom_eval₂]
      exact congrArg (fun z => Polynomial.eval₂ z (e' x) p) (RingHom.ext fun r => (he r).symm)⟩
    exact ⟨e.symm y, e'.injective (by rw [he, e.apply_symm_apply, hy])⟩

/-- **Maps lift uniquely along integral morphisms after smooth base change** if the target is its
own normalisation. -/
theorem existsUnique_lift_of_isPullback {p : P ⟶ X} {q : P ⟶ Y} {f : X ⟶ S} {g : Y ⟶ S}
    (h : IsPullback p q f g) [QuasiCompact f] [QuasiSeparated f] [IsIso f.fromNormalization]
    [Smooth g] (w : T ⟶ Z) [IsIntegralHom w] {t : P ⟶ T} {s : Y ⟶ Z} (e : t ≫ w = q ≫ s) :
    ∃! l : Y ⟶ T, q ≫ l = t ∧ l ≫ w = s := by
  have : IsIso (pullback.snd f g).fromNormalization := by
    rw [← f.normalizationPullback_snd g]
    infer_instance
  have := existsUnique_lift_of_isIso_fromNormalization (pullback.snd f g) w
    (t := h.isoPullback.inv ≫ t) (s := s) (by rw [Category.assoc, e, h.isoPullback_inv_snd_assoc])
  simpa only [Iso.eq_inv_comp, h.isoPullback_hom_snd_assoc] using this

/-- Maps over a base lift uniquely along integral morphisms after smooth base change if the target
is its own normalisation. -/
theorem existsUnique_lift_of_isPullback_over {B : Scheme.{u}} {P X Y S T Z : Over B} {p : P ⟶ X}
    {q : P ⟶ Y} {f : X ⟶ S} {g : Y ⟶ S} (h : IsPullback p q f g) [QuasiCompact f.left]
    [QuasiSeparated f.left] [IsIso (Scheme.Hom.fromNormalization f.left)] (hg : Smooth g.left)
    {w : T ⟶ Z} (hw : IsIntegralHom w.left) {t : P ⟶ T} {s : Y ⟶ Z} (e : t ≫ w = q ≫ s) :
    ∃! l : Y ⟶ T, q ≫ l = t ∧ l ≫ w = s := by
  have h' : IsPullback p.left q.left f.left g.left := h.map (Over.forget B)
  obtain ⟨l, ⟨h₁, h₂⟩, hu⟩ := existsUnique_lift_of_isPullback h' w.left
    (congrArg CommaMorphism.left e)
  refine ⟨Over.homMk l ?_, ⟨Over.OverMorphism.ext h₁, Over.OverMorphism.ext h₂⟩,
    fun l' ⟨h₃, h₄⟩ => Over.OverMorphism.ext (hu _ ⟨congrArg CommaMorphism.left h₃,
      congrArg CommaMorphism.left h₄⟩)⟩
  rw [← Over.w w, reassoc_of% h₂]
  exact Over.w s

end AlgebraicGeometry
