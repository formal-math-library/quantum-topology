import Canon.Lemmas.SatakeTheory.CoarseFunctor.Vanishing.Curve.PoleModules
import Canon.Lemmas.SatakeTheory.CoarseFunctor.Vanishing.Curve.Poles

/-!
# Lifting maps out of modules of operators with zeros

Let two affine opens `W₀`, `W₁` cover a smooth scheme and meet in the locus where a function `s` on
`W₁` is invertible. A section over `W₀` of a D-module extends, after multiplication by a power of
`s`, to the scheme. So maps out of the D-modules of operators with zeros of high order along the
zeros of `s` can be lifted along epimorphisms, and they vanish if the target has no sections over
`W₀`, when the order grows.

## Main results

* `SatakeTheory.CoarseFunctor.exists_glued_hom`: maps out of glued modules.
* `SatakeTheory.CoarseFunctor.exists_poleModules_lift`
* `SatakeTheory.CoarseFunctor.exists_poleModules_map_comp_eq_zero`
-/

universe u

open AlgebraicGeometry CategoryTheory Limits Opposite TopologicalSpace ClassicalLanglands
open DerivedGeometry DerivedGeometry.SmoothCrystals

noncomputable section

namespace SatakeTheory.CoarseFunctor

variable {k : Type u} [Field k] {X : Over (Spec (CommRingCat.of k))}

/-- Maps of D-modules that vanish on the sections over an affine cover are zero. -/
theorem eq_zero_of_operatorSections {ι : Type*} {W : ι → X.left.Opens}
    (hW : ∀ i, IsAffineOpen (W i)) (hcover : ∀ x : X.left, ∃ i, x ∈ W i) {M N : DModule X}
    {f : M ⟶ N} (h : ∀ i, (operatorSections (W i)).map f = 0) : f = 0 := by
  have key {i} {g : (openSections (hW i)).obj M ⟶ (openSections (hW i)).obj N} [HasKernel g]
      (hg : g = 0) : IsIso (kernel.ι g) := by
    subst hg
    infer_instance
  have : IsIso (kernel.ι f) := isIso_of_openSections hW hcover _ fun i => by
    rw [← kernelComparison_comp_ι]
    exact IsIso.comp_isIso' inferInstance
      (key ((congrArg (operatorsModulesEquiv (hW i)).functor.map (h i)).trans
        ((operatorsModulesEquiv (hW i)).functor.map_zero _ _)))
  exact (cancel_epi (kernel.ι f)).1 ((kernel.condition f).trans comp_zero.symm)

variable [X.left.IsSeparated]

section Extension

variable {W W' W'' : X.left.Opens} (hW : IsAffineOpen W) (hW' : IsAffineOpen W')
  (hW'' : IsAffineOpen W'') (h : W' ≤ W) (h' : W'' ≤ W') (M : DModule X)

/-- The map from a D-module to the extension of its restriction to an affine open. -/
def extendUnit : M ⟶ (extendAffine hW).obj M :=
  ObjectProperty.homMk ((extendFromOpenUnit W _).app M.obj)

/-- The map to the extension from a smaller affine open. -/
def extendRestrict : (extendAffine hW).obj M ⟶ (extendAffine hW').obj M :=
  ObjectProperty.homMk ((extendFromOpenMap _ h).app M.obj)

omit [X.left.IsSeparated] in
variable {M} in
/-- Restriction of sections to the same open. -/
theorem bijective_resHom {U V : X.left.Opens} (h : U ≤ V) (h' : V ≤ U) :
    Function.Bijective (resHom M.obj h) :=
  Function.bijective_iff_has_inverse.2 ⟨resHom M.obj h',
    fun x => (resHom_resHom M.obj h' h x).trans (resHom_self _ _ x),
    fun x => (resHom_resHom M.obj h h' x).trans (resHom_self _ _ x)⟩

theorem isIso_operatorSections_extendUnit {V : X.left.Opens} (hV : V ≤ W) :
    IsIso ((operatorSections V).map (extendUnit hW M)) :=
  (ConcreteCategory.isIso_iff_bijective _).2 (bijective_resHom inf_le_right (le_inf hV le_rfl))

theorem isIso_operatorSections_extendRestrict {V : X.left.Opens} (hV : W ⊓ V ≤ W') :
    IsIso ((operatorSections V).map (extendRestrict hW hW' h M)) :=
  (ConcreteCategory.isIso_iff_bijective _).2
    (bijective_resHom (inf_le_inf_right V h) (le_inf hV inf_le_right))

variable {W₀ W₁ : X.left.Opens} (h₀ : IsAffineOpen W₀) (h₁ : IsAffineOpen W₁)

/-- **D-modules are glued from two affine opens.** -/
theorem isPullback_extendUnit (hW : W₀ ⊔ W₁ = ⊤) :
    IsPullback (extendUnit h₀ M) (extendUnit h₁ M) (extendRestrict h₀ (h₀.inf h₁) inf_le_left M)
      (extendRestrict h₁ (h₀.inf h₁) inf_le_right M) := by
  let f := extendRestrict h₀ (h₀.inf h₁) inf_le_left M
  let g := extendRestrict h₁ (h₀.inf h₁) inf_le_right M
  have w : extendUnit h₀ M ≫ f = extendUnit h₁ M ≫ g :=
    ObjectProperty.hom_ext _ (SheafOfModules.hom_ext (PresheafOfModules.hom_ext fun V =>
      ModuleCat.hom_ext (LinearMap.ext fun x => (resHom_resHom M.obj _ _ x).trans
        (resHom_resHom M.obj _ _ x).symm)))
  let c := pullback.lift (extendUnit h₀ M) (extendUnit h₁ M) w
  have key {W : X.left.Opens} (hW : IsAffineOpen W)
      (h : IsPullback ((operatorSections W).map (extendUnit h₀ M))
        ((operatorSections W).map (extendUnit h₁ M)) ((operatorSections W).map f)
        ((operatorSections W).map g)) : IsIso ((openSections hW).map c) := by
    have := (preservesFiniteLimits_and_colimits_operatorSections (X := X) hW).1
    have h' := (IsPullback.of_hasPullback f g).map (operatorSections W)
    have : IsIso ((operatorSections W).map c) := by
      have e : (operatorSections W).map c = (h.isoIsPullback _ _ h').hom := h'.hom_ext
        (((operatorSections W).map_comp _ _).symm.trans
          ((congrArg _ (pullback.lift_fst _ _ _)).trans (h.isoIsPullback_hom_fst _ _ h').symm))
        (((operatorSections W).map_comp _ _).symm.trans
          ((congrArg _ (pullback.lift_snd _ _ _)).trans (h.isoIsPullback_hom_snd _ _ h').symm))
      exact e ▸ inferInstance
    exact inferInstanceAs (IsIso ((operatorsModulesEquiv hW).functor.map
      ((operatorSections W).map c)))
  have sq : CommSq (extendUnit h₀ M) (extendUnit h₁ M) f g := ⟨w⟩
  have : IsIso c := by
    refine isIso_of_openSections (W := fun b : Bool => bif b then W₀ else W₁)
      (by simpa using ⟨h₁, h₀⟩) (fun x => ?_) c (Bool.forall_bool.2 ⟨key h₁ ?_, key h₀ ?_⟩)
    · obtain hx | hx : x ∈ W₀ ∨ x ∈ W₁ := (hW.ge trivial : x ∈ W₀ ⊔ W₁)
      exacts [⟨true, hx⟩, ⟨false, hx⟩]
    · have := isIso_operatorSections_extendUnit h₁ M le_rfl
      have := isIso_operatorSections_extendRestrict h₀ (h₀.inf h₁) inf_le_left M (V := W₁) le_rfl
      exact .of_vert_isIso (sq.map (operatorSections W₁))
    · have := isIso_operatorSections_extendUnit h₀ M le_rfl
      have := isIso_operatorSections_extendRestrict h₁ (h₀.inf h₁) inf_le_right M (V := W₀)
        (le_inf inf_le_right inf_le_left)
      exact .of_horiz_isIso (sq.map (operatorSections W₀))
  exact .of_iso_pullback sq (asIso c) (pullback.lift_fst _ _ _) (pullback.lift_snd _ _ _)

end Extension

variable [CharZero k] [Smooth X.hom] {W₀ W₁ : X.left.Opens} (h₀ : IsAffineOpen W₀)
  (h₁ : IsAffineOpen W₁)

theorem timesSectionHom_extendRestrict {W W' W'' : X.left.Opens} (hW : IsAffineOpen W)
    (hW' : IsAffineOpen W') (hW'' : IsAffineOpen W'') (h : W' ≤ W) (h' : W'' ≤ W') {M : DModule X}
    (m : M.obj.val.obj (op W')) :
    timesSectionHom hW hW' h m ≫ extendRestrict hW' hW'' h' M =
      timesSectionHom hW hW'' (h'.trans h) (resHom M.obj h' m) :=
  ObjectProperty.hom_ext _ (extendUnit_hom_ext fun V r => by
    change resHom M.obj (inf_le_inf_right V h') (timesSection h m V r) =
      timesSection (h'.trans h) (resHom M.obj h' m) V r
    rw [timesSection_apply, timesSection_apply, resHom_smul, resHom_resHom, resHom_resHom]
    exact congrArg (· • _) (ringRes_ringRes _ _ r))

/-- **Maps out of glued modules** are given by compatible sections over the two opens. -/
theorem exists_glued_hom (hW : W₀ ⊔ W₁ = ⊤) {σ : OperatorsOn (W₀ ⊓ W₁)} {M : DModule X}
    (m₀ : M.obj.val.obj (op W₀)) (m₁ : M.obj.val.obj (op W₁))
    (h : resHom M.obj inf_le_left m₀ = σ • resHom M.obj inf_le_right m₁) :
    ∃ l : glued h₀ h₁ σ ⟶ M,
      l ≫ extendUnit h₀ M = gluedFst h₀ h₁ σ ≫ timesSectionHom h₀ h₀ le_rfl m₀ ∧
        l ≫ extendUnit h₁ M = gluedSnd h₀ h₁ σ ≫ timesSectionHom h₁ h₁ le_rfl m₁ := by
  have e : (gluedFst h₀ h₁ σ ≫ timesSectionHom h₀ h₀ le_rfl m₀) ≫
      extendRestrict h₀ (h₀.inf h₁) inf_le_left M =
        (gluedSnd h₀ h₁ σ ≫ timesSectionHom h₁ h₁ le_rfl m₁) ≫
          extendRestrict h₁ (h₀.inf h₁) inf_le_right M := by
    let t := timesSectionHom (h₀.inf h₁) (h₀.inf h₁) le_rfl (resHom M.obj inf_le_right m₁)
    have e₀ : timesSectionHom h₀ (h₀.inf h₁) inf_le_left (resHom M.obj inf_le_left m₀) =
        timesOperator h₀ (h₀.inf h₁) inf_le_left σ ≫ t := by
      rw [timesOperator_comp_timesSectionHom, ringRes_self, h]
    have e₁ : timesSectionHom h₁ (h₀.inf h₁) inf_le_right (resHom M.obj inf_le_right m₁) =
        timesOperator h₁ (h₀.inf h₁) inf_le_right 1 ≫ t := by
      rw [timesOperator_comp_timesSectionHom, map_one, one_smul]
    rw [Category.assoc, Category.assoc, timesSectionHom_extendRestrict,
      timesSectionHom_extendRestrict, e₀, e₁, (isPullback_glued h₀ h₁ σ).w_assoc]
  exact ⟨(isPullback_extendUnit M h₀ h₁ hW).lift _ _ e,
    (isPullback_extendUnit M h₀ h₁ hW).lift_fst _ _ e,
    (isPullback_extendUnit M h₀ h₁ hW).lift_snd _ _ e⟩

omit [X.left.IsSeparated] [CharZero k] [Smooth X.hom] in
/-- A map of D-modules that vanishes on the sections over an affine open vanishes inside it. -/
theorem app_eq_zero_of_le {W U : X.left.Opens} (hW : IsAffineOpen W) {M N : DModule X} {f : M ⟶ N}
    (h : (operatorSections W).map f = 0) (hU : U ≤ W) (x : M.obj.val.obj (op U)) :
    f.hom.val.app (op U) x = 0 :=
  have e : f.hom.over W = (0 : M.obj ⟶ N.obj).over W :=
    hom_over_ext hW M.property fun m => congr($h m)
  congr(($e).val.app (op (Over.mk (homOfLE hU))) x)

variable (hW : W₀ ⊔ W₁ = ⊤) {s : Γ(X.left, W₁)} (hs : X.left.basicOpen s = W₀ ⊓ W₁)

include hW

/-- A map out of operators with poles that vanishes over `W₀` vanishes on the operators with zeros
of high order. -/
theorem exists_map_comp_eq_zero_of_operatorSections {M : DModule X} {n : ℤ}
    {f : (poleModules hs.ge h₀ h₁).obj n ⟶ M} (hf : (operatorSections W₀).map f = 0) :
    ∃ (m : ℤ) (h : m ≤ n), (poleModules hs.ge h₀ h₁).map (homOfLE h) ≫ f = 0 := by
  have hb := (ConcreteCategory.isIso_iff_bijective _).1
    (isIso_operatorSections_gluedSnd h₀ h₁ (σ := polePower hs.ge n) (Units.isUnit _))
  obtain ⟨e, he⟩ := hb.2 (1 : OperatorsOn (W₁ ⊓ W₁))
  have hfe := PresheafOfModules.naturality_apply f.hom.val (homOfLE (X.left.basicOpen_le s)).op e
  obtain ⟨b, hb'⟩ := exists_pow_smul_eq_zero M.property h₁ s ((operatorSections W₁).map f e)
    (hfe.symm.trans (app_eq_zero_of_le h₀ hf (hs.le.trans inf_le_left) _))
  have h : n - b ≤ n := by lia
  refine ⟨n - b, h, eq_zero_of_operatorSections (W := fun b : Bool => bif b then W₀ else W₁)
    (by simpa using ⟨h₁, h₀⟩) (fun x => ?_) (Bool.forall_bool.2 ⟨?_, ?_⟩)⟩
  · obtain hx | hx : x ∈ W₀ ∨ x ∈ W₁ := (hW.ge trivial : x ∈ W₀ ⊔ W₁)
    exacts [⟨true, hx⟩, ⟨false, hx⟩]
  · refine ModuleCat.hom_ext (LinearMap.ext fun x => ?_)
    let x' : OperatorsOn (W₁ ⊓ W₁) := (operatorSections W₁).map (gluedSnd h₀ h₁ _) x
    let B : OperatorsOn W₁ := ringRes _ (le_inf le_rfl le_rfl) x'
    have hB : resOperators inf_le_right B = x' := (ringRes_ringRes _ _ _).trans (ringRes_self _)
    have e' : (operatorSections W₁).map ((poleModules hs.ge h₀ h₁).map (homOfLE h)) x =
        (B * functionOperator W₁ (s ^ b)) • e := by
      refine hb.1 (Eq.trans
        (b := x' * resOperators inf_le_right (functionOperator W₁ (s ^ b))) ?_ ?_)
      · refine congr((operatorSections W₁).map
          $(gluedMap_snd h₀ h₁ (polePower_mul hs.ge h)) x).trans ?_
        change resOperators le_rfl x' * resOperators inf_le_left (functionOperator W₁ _) = _
        rw [ringRes_self, sub_sub_cancel, Int.toNat_natCast]
        rfl
      · refine Eq.trans ?_ (map_smul ((operatorSections W₁).map _).hom _ _).symm
        refine Eq.trans ?_ (congrArg (_ • ·) he).symm
        change _ = resOperators inf_le_right (B * functionOperator W₁ (s ^ b)) * 1
        rw [mul_one, map_mul, hB]
        rfl
    refine (congrArg ((operatorSections W₁).map f) e').trans ((map_smul
      ((operatorSections W₁).map f).hom _ _).trans ((mul_smul _ _ _).trans ?_))
    exact (congrArg (B • ·) hb').trans (smul_zero (A := M.obj.val.obj (op W₁)) B)
  · exact ((operatorSections W₀).map_comp _ _).trans ((congrArg (_ ≫ ·) hf).trans comp_zero)

/-- **Maps from operators with poles to a D-module without sections over `W₀`** vanish on the
operators with zeros of high order. -/
theorem exists_poleModules_map_comp_eq_zero {M : DModule X} (hM : IsZero ((openSections h₀).obj M))
    (n : ℤ) (f : (poleModules hs.ge h₀ h₁).obj n ⟶ M) :
    ∃ (m : ℤ) (h : m ≤ n), (poleModules hs.ge h₀ h₁).map (homOfLE h) ≫ f = 0 :=
  exists_map_comp_eq_zero_of_operatorSections h₀ h₁ hW hs
    ((operatorsModulesEquiv h₀).functor.map_injective (hM.eq_of_tgt _ _))

/-- **Lifting along epimorphisms**, after the order of the zeros grows. -/
theorem exists_poleModules_lift (n : ℤ) {Q : DModule X} (q : Q ⟶ (poleModules hs.ge h₀ h₁).obj n)
    (hq : Epi q) : ∃ (m : ℤ) (h : m ≤ n) (l : (poleModules hs.ge h₀ h₁).obj m ⟶ Q),
      l ≫ q = (poleModules hs.ge h₀ h₁).map (homOfLE h) := by
  have hb := (ConcreteCategory.isIso_iff_bijective _).1
    (isIso_operatorSections_gluedFst h₀ h₁ (polePower hs.ge n))
  obtain ⟨e, he⟩ := hb.2 (1 : OperatorsOn (W₀ ⊓ W₀))
  have := (preservesFiniteLimits_and_colimits_operatorSections (X := X) h₀).2
  obtain ⟨y, hy⟩ : ∃ y : Q.obj.val.obj (op W₀), (operatorSections W₀).map q y = e :=
    (ModuleCat.epi_iff_surjective ((operatorSections W₀).map q)).1 inferInstance e
  obtain ⟨a, t, ht⟩ := exists_restrictModule_eq_pow_smul Q.property h₁ s
    (resHom Q.obj (hs.le.trans inf_le_left) y)
  obtain ⟨m, hmn, hm, c, hc⟩ : ∃ m ≤ n, m ≤ 0 ∧ ∃ c : ℕ, (0 - m).toNat = c + a :=
    ⟨min n (-a), by lia, by lia, (0 - min n (-a)).toNat - a, by lia⟩
  let t' : Q.obj.val.obj (op W₁) := functionOperator W₁ (s ^ c) • t
  let y' : Q.obj.val.obj (op (W₀ ⊓ W₁)) := resHom Q.obj inf_le_left y
  let r : OperatorsOn W₁ →+* OperatorsOn (W₀ ⊓ W₁) := resOperators inf_le_right
  have e₁ : resHom Q.obj inf_le_right t = r (functionOperator W₁ (s ^ a)) • y' := by
    refine ((resHom_resHom Q.obj hs.ge (X.left.basicOpen_le s) t).symm.trans
      (congrArg (resHom Q.obj hs.ge) ht)).trans ((resHom_smul _ _ _ _).trans
        (congrArg₂ (· • ·) ?_ (resHom_resHom _ _ _ _)))
    rw [← map_pow]
    exact (resOperators_functionOperator hs.ge _).trans ((congrArg _
      (restrictSections_restrictSections X _ _ _)).trans (resOperators_functionOperator _ _).symm)
  have h : y' = polePower hs.ge m • resHom Q.obj inf_le_right t' := by
    have e₂ := polePower_mul hs.ge hm
    rw [hc, pow_add, map_mul, map_mul, map_one, one_mul, polePower, zpow_zero, Units.val_one] at e₂
    rw [resHom_smul, e₁, smul_smul, smul_smul, mul_assoc]
    exact ((congrArg (· • y') e₂).symm.trans (one_smul _ y')).symm
  obtain ⟨l, hl, -⟩ : ∃ l : (poleModules hs.ge h₀ h₁).obj m ⟶ Q, _ :=
    exists_glued_hom h₀ h₁ hW y t' h
  have key : (operatorSections W₀).map
      (l ≫ q - (poleModules hs.ge h₀ h₁).map (homOfLE hmn)) = 0 := by
    refine ModuleCat.hom_ext (LinearMap.ext fun x => ?_)
    let x' : OperatorsOn (W₀ ⊓ W₀) := (operatorSections W₀).map (gluedFst h₀ h₁ _) x
    let B : OperatorsOn W₀ := ringRes _ (le_inf le_rfl le_rfl) x'
    have hB : resOperators inf_le_left B = x' := (ringRes_ringRes _ _ _).trans (ringRes_self _)
    have hl' : (operatorSections W₀).map l x = B • y := by
      refine (bijective_resHom (M := Q) inf_le_right (le_inf le_rfl le_rfl)).1
        (congr((operatorSections W₀).map $hl x).trans ?_)
      change timesSection le_rfl y W₀ x' = resHom Q.obj inf_le_right (B • y)
      rw [timesSection_apply, resHom_smul, ringRes_self]
      exact congrArg (· • _) hB.symm
    have he' : (operatorSections W₀).map
        ((poleModules hs.ge h₀ h₁).map (homOfLE hmn)) x = B • e := by
      refine hb.1 (congr((operatorSections W₀).map
        $(gluedMap_fst h₀ h₁ (polePower_mul hs.ge hmn)) x).trans ?_)
      rw [timesOperator_one, Category.comp_id]
      refine Eq.trans ?_ (map_smul ((operatorSections W₀).map _).hom _ _).symm
      refine Eq.trans ?_ (congrArg (_ • ·) he).symm
      exact hB.symm.trans (mul_one (M := OperatorsOn (W₀ ⊓ W₀)) _).symm
    rw [Functor.map_sub]
    refine (sub_eq_zero (G := (poleModules hs.ge h₀ h₁).obj n |>.obj.val.obj (op W₀))).2 ?_
    refine Eq.trans ?_ he'.symm
    refine (congrArg ((operatorSections W₀).map q) hl').trans ?_
    exact (map_smul ((operatorSections W₀).map q).hom _ _).trans (congrArg (B • ·) hy)
  obtain ⟨m', hm', h'⟩ := exists_map_comp_eq_zero_of_operatorSections h₀ h₁ hW hs key
  refine ⟨m', hm'.trans hmn, (poleModules hs.ge h₀ h₁).map (homOfLE hm') ≫ l, ?_⟩
  rw [Preadditive.comp_sub, sub_eq_zero, ← Functor.map_comp] at h'
  exact (Category.assoc _ _ _).trans h'

end SatakeTheory.CoarseFunctor

end
