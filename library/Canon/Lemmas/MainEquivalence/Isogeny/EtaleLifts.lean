import Mathlib.AlgebraicGeometry.Morphisms.Affine
import Mathlib.AlgebraicGeometry.Morphisms.Etale

/-!
# Nilpotent thickenings and étale maps

Closed immersions with a nilpotent ideal are stable under base change, and maps of schemes lift over
them along étale affine maps.

## Main results

* `AlgebraicGeometry.isNilpotent_ker_of_isPullback`
* `AlgebraicGeometry.exists_lift_of_etale`
-/

universe u

open CategoryTheory Limits

/-- Surjective maps with nilpotent kernel are stable under base change. -/
theorem CommRingCat.ker_pow_eq_bot_of_isPushout {A A' B B' : CommRingCat.{u}} {f : A ⟶ A'}
    {g : A ⟶ B} {g' : A' ⟶ B'} {f' : B ⟶ B'} (h : IsPushout f g g' f')
    (hf : Function.Surjective f) {n : ℕ} (hn : RingHom.ker f.hom ^ n = ⊥) :
    RingHom.ker f'.hom ^ n = ⊥ := by
  let I := (RingHom.ker f.hom).map g.hom
  have hI : RingHom.ker f'.hom ≤ I := by
    let q : B ⟶ .of (B ⧸ I) := ofHom (Ideal.Quotient.mk I)
    let p : {p : A →+* B ⧸ I // RingHom.ker f.hom ≤ RingHom.ker p} := ⟨q.hom.comp g.hom,
      fun a ha => Ideal.Quotient.eq_zero_iff_mem.2 (Ideal.mem_map_of_mem g.hom ha)⟩
    let s : A' →+* B ⧸ I := f.hom.liftOfSurjective hf p
    have hs : f ≫ ofHom s = g ≫ q := by
      ext a
      exact f.hom.liftOfSurjective_comp_apply hf p a
    intro b hb
    refine Ideal.Quotient.eq_zero_iff_mem.1
      (congr($(h.inr_desc (ofHom s) q hs).hom b).symm.trans ?_)
    exact (congrArg (h.desc (ofHom s) q hs).hom hb).trans (map_zero (h.desc (ofHom s) q hs).hom)
  refine le_bot_iff.1 ((Ideal.pow_right_mono hI n).trans ?_)
  rw [← Ideal.map_pow, hn, Ideal.map_bot]

namespace AlgebraicGeometry

variable {S S' X Y Z Z' : Scheme.{u}}

/-- A surjective map of rings with nilpotent kernel is a nilpotent thickening. -/
theorem isNilpotent_ker_SpecMap {R S : CommRingCat.{u}} {f : R ⟶ S} (hf : Function.Surjective f)
    (hn : IsNilpotent (RingHom.ker f.hom)) : IsNilpotent (Spec.map f).ker := by
  obtain ⟨n, hn⟩ := hn
  have h := CommRingCat.ker_pow_eq_bot_of_isPushout (.of_vert_isIso
    ⟨Scheme.ΓSpecIso_inv_naturality f⟩) hf hn
  refine ⟨n, Scheme.IdealSheafData.ext_of_isAffine ?_⟩
  rw [Scheme.IdealSheafData.ideal_pow, Pi.pow_apply, Scheme.Hom.ker_apply]
  exact h

/-- The ideal of a map on an affine open set, by functions. -/
theorem ker_appTop_morphismRestrict_pow (f : S' ⟶ S) [QuasiCompact f] (U : S.affineOpens) (n : ℕ) :
    RingHom.ker (f ∣_ U.1).appTop.hom ^ n = ⊥ ↔ f.ker.ideal U ^ n = ⊥ := by
  let V : U.1.toScheme.affineOpens := ⟨⊤, @isAffineOpen_top _ U.2⟩
  have e : (⟨U.1.ι ''ᵁ V, V.2.image_of_isOpenImmersion _⟩ : S.affineOpens) = U :=
    Subtype.ext U.1.ι_image_top
  have h := Scheme.ker_morphismRestrict_ideal f U.1 V
  rw [Scheme.Hom.ker_apply] at h
  have h' {U' : S.affineOpens} (e : U' = U) : f.ker.ideal U' ^ n = ⊥ ↔ f.ker.ideal U ^ n = ⊥ := by
    rw [e]
  exact (Eq.congr_left (congrArg (· ^ n) h)).trans (h' e)

/-- **Nilpotent thickenings are stable under base change.** -/
theorem isNilpotent_ker_of_isPullback {t : S' ⟶ S} [IsClosedImmersion t] {i : Z' ⟶ Z}
    {q' : Z' ⟶ S'} {q : Z ⟶ S} (h : IsPullback i q' q t) (ht : IsNilpotent t.ker) :
    IsNilpotent i.ker := by
  obtain ⟨n, hn⟩ := ht
  refine ⟨n, ?_⟩
  have : IsClosedImmersion i := MorphismProperty.of_isPullback h.flip inferInstance
  refine Scheme.IdealSheafData.ext_of_iSup_eq_top
    (ι := {p : S.affineOpens × Z.affineOpens // p.2.1 ≤ q ⁻¹ᵁ p.1.1}) (fun p => p.1.2) ?_ ?_
  · refine top_le_iff.1 fun z _ => ?_
    obtain ⟨_, ⟨U, hU, rfl⟩, hz, -⟩ :=
      S.isBasis_affineOpens.exists_subset_of_mem_open (Set.mem_univ (q z)) isOpen_univ
    obtain ⟨_, ⟨W, hW, rfl⟩, hz', hWU⟩ :=
      Z.isBasis_affineOpens.exists_subset_of_mem_open hz (q ⁻¹ᵁ U).isOpen
    exact TopologicalSpace.Opens.mem_iSup.2 ⟨⟨(⟨U, hU⟩, ⟨W, hW⟩), hWU⟩, hz'⟩
  rintro ⟨⟨U, W⟩, hWU⟩
  have : IsAffine W.1.toScheme := W.2
  have : IsAffine U.1.toScheme := U.2
  obtain ⟨_, hs⟩ := IsClosedImmersion.isAffine_surjective_of_isAffine (t ∣_ U.1)
  have hU := isPullback_morphismRestrict t U.1
  have hW := (isPullback_morphismRestrict i W.1).paste_vert h
  let r := q.resLE U.1 W.1 hWU
  have hp : IsPullback (i ∣_ W.1) (hU.lift ((i ∣_ W.1) ≫ r) ((i ⁻¹ᵁ W.1).ι ≫ q')
      (by rw [Category.assoc, Scheme.Hom.resLE_comp_ι, hW.w])) r (t ∣_ U.1) := by
    refine IsPullback.of_bot (v₂₁ := (t ⁻¹ᵁ U.1).ι) (v₂₂ := U.1.ι) ?_ ?_ hU
    · rwa [IsPullback.lift_snd, Scheme.Hom.resLE_comp_ι]
    · exact (hU.lift_fst _ _ _).symm
  exact (ker_appTop_morphismRestrict_pow i W n).1 (CommRingCat.ker_pow_eq_bot_of_isPushout
    (isPushout_appTop_of_isPullback hp.flip) hs
    ((ker_appTop_morphismRestrict_pow t U n).2 congr(($hn).ideal U)))

/-- Maps of affine schemes lift along étale maps over nilpotent thickenings. -/
theorem exists_lift_of_isAffine [IsAffine X] [IsAffine Y] [IsAffine Z] (f : X ⟶ Y) [Etale f]
    (i : Z' ⟶ Z) [IsClosedImmersion i] (hi : IsNilpotent i.ker) {g' : Z' ⟶ X} {g : Z ⟶ Y}
    (w : i ≫ g = g' ≫ f) : ∃ h : Z ⟶ X, i ≫ h = g' ∧ h ≫ f = g := by
  obtain ⟨_, hs⟩ := IsClosedImmersion.isAffine_surjective_of_isAffine i
  algebraize [f.appTop.hom, g.appTop.hom, (i ≫ g).appTop.hom]
  have : Algebra.Etale Γ(Y, ⊤) Γ(X, ⊤) := HasRingHomProperty.appTop @Etale f inferInstance
  let a : Γ(X, ⊤) →ₐ[Γ(Y, ⊤)] Γ(Z', ⊤) := ⟨g'.appTop.hom, fun r => congr(($w).appTop.hom r).symm⟩
  let b : Γ(Z, ⊤) →ₐ[Γ(Y, ⊤)] Γ(Z', ⊤) := ⟨i.appTop.hom, fun r => rfl⟩
  have hn : IsNilpotent (RingHom.ker b) := by
    obtain ⟨n, hn⟩ := hi
    exact ⟨n, (by simpa using congr(($hn).ideal ⟨⊤, isAffineOpen_top Z⟩) :
      RingHom.ker (i.app ⊤).hom ^ n = ⊥)⟩
  let c := Algebra.FormallySmooth.liftOfSurjective a b hs hn
  have h₁ : CommRingCat.ofHom c.toRingHom ≫ i.appTop = g'.appTop :=
    CommRingCat.hom_ext (RingHom.ext (Algebra.FormallySmooth.liftOfSurjective_apply a b hs hn))
  have h₂ : f.appTop ≫ CommRingCat.ofHom c.toRingHom = g.appTop :=
    CommRingCat.hom_ext (RingHom.ext c.commutes)
  refine ⟨Z.isoSpec.hom ≫ Spec.map (CommRingCat.ofHom c.toRingHom) ≫ X.isoSpec.inv, ?_, ?_⟩
  · rw [← Scheme.isoSpec_hom_naturality_assoc, ← Spec.map_comp_assoc, h₁,
      Scheme.isoSpec_hom_naturality_assoc, Iso.hom_inv_id, Category.comp_id]
  · simp only [Category.assoc]
    rw [← Scheme.isoSpec_inv_naturality, ← Spec.map_comp_assoc, h₂,
      Scheme.isoSpec_inv_naturality, Iso.hom_inv_id_assoc]

/-- **Maps lift along étale maps over nilpotent thickenings.** -/
theorem exists_lift_of_etale (f : X ⟶ Y) [IsAffineHom f] [Etale f] (i : Z' ⟶ Z)
    [IsClosedImmersion i] (hi : IsNilpotent i.ker) {g' : Z' ⟶ X} {g : Z ⟶ Y}
    (w : i ≫ g = g' ≫ f) : ∃ h : Z ⟶ X, i ≫ h = g' ∧ h ≫ f = g := by
  let 𝒰 := Z.affineCover
  have hj (j) : ∃ h : 𝒰.X j ⟶ X, (∀ ⦃T : Scheme.{u}⦄ (a : T ⟶ 𝒰.X j) (b : T ⟶ Z'),
      a ≫ 𝒰.f j = b ≫ i → a ≫ h = b ≫ g') ∧ h ≫ f = 𝒰.f j ≫ g := by
    have : IsAffine (pullback (𝒰.f j ≫ g) f) :=
      isAffine_of_isAffineHom (pullback.fst (𝒰.f j ≫ g) f)
    obtain ⟨s, hs₁, hs₂⟩ := exists_lift_of_isAffine (pullback.fst (𝒰.f j ≫ g) f)
      (pullback.fst (𝒰.f j) i) (isNilpotent_ker_of_isPullback (.of_hasPullback _ _) hi)
      (g' := pullback.lift (pullback.fst _ _) (pullback.snd _ _ ≫ g')
        (by rw [pullback.condition_assoc, w, Category.assoc])) (g := 𝟙 _)
      ((Category.comp_id _).trans (pullback.lift_fst _ _ _).symm)
    refine ⟨s ≫ pullback.snd _ _, fun T a b e => ?_, ?_⟩
    · rw [← pullback.lift_fst a b e, Category.assoc, reassoc_of% hs₁, pullback.lift_snd,
        pullback.lift_snd_assoc]
    · rw [Category.assoc, ← pullback.condition, reassoc_of% hs₂]
  choose h hh hf using hj
  have key (x y) : pullback.fst (𝒰.f x) (𝒰.f y) ≫ h x = pullback.snd _ _ ≫ h y := by
    let q := pullback.fst (𝒰.f x) (𝒰.f y) ≫ 𝒰.f x
    have hq : pullback.fst q i ≫ q = pullback.snd q i ≫ i := pullback.condition
    refine FormallyUnramified.hom_ext (pullback.fst q i)
      (isNilpotent_ker_of_isPullback (.of_hasPullback _ _) hi) f ?_ ?_
    · rw [← Category.assoc, hh x _ _ ((Category.assoc _ _ _).trans hq), ← Category.assoc, hh y]
      rw [Category.assoc, ← pullback.condition, hq]
    · rw [Category.assoc, Category.assoc, hf, hf, pullback.condition_assoc]
  refine ⟨𝒰.glueMorphisms h key, Scheme.Cover.hom_ext (𝒰.pullback₁ i) _ _ fun j => ?_,
    𝒰.hom_ext _ _ fun j => ?_⟩
  · exact (pullback.condition_assoc _).trans ((congrArg _ (𝒰.ι_glueMorphisms h key j)).trans
      (hh j _ _ pullback.condition.symm))
  · rw [Scheme.Cover.ι_glueMorphisms_assoc, hf]

end AlgebraicGeometry
