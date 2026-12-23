import Canon.AlgebraicGeometry.AbelianVariety.Biextension
import Mathlib.Algebra.Category.ModuleCat.Presheaf.Generator
import Mathlib.CategoryTheory.Abelian.GrothendieckCategory.EnoughInjectives
import Mathlib.CategoryTheory.Abelian.GrothendieckAxioms.FunctorCategory
import Mathlib.Algebra.Category.Grp.AB
import Mathlib.AlgebraicGeometry.Modules.Tilde
import Mathlib.Algebra.Category.ModuleCat.Injective
import Mathlib.RingTheory.SimpleModule.InjectiveProjective

open CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj
open AlgebraicGeometry

universe v u

namespace NT.Witnesses.AlgebraicGeometry.AbelianVariety.Biextension

section Trivial

variable {C : Type u} [Category.{v} C] [CartesianMonoidalCategory C] [BraidedCategory C]
  (B A G : C) [GrpObj B] [IsCommMonObj B] [GrpObj A] [IsCommMonObj A] [GrpObj G] [IsCommMonObj G]

/-- The action `((b, a), g) h = ((b, a), g h)` of `G` on `(B × A) × G`. -/
@[instance_reducible]
def trivAct : RightActObj G ((B ⊗ A) ⊗ G) where
  act := lift (fst _ G ≫ fst _ _) ((fst _ G ≫ snd _ _) * snd _ G)
  act_one x := by
    ext <;> simp [comp_lift, comp_mul]
  act_mul x g h := by
    ext <;> simp [comp_lift, comp_mul, _root_.mul_assoc]

attribute [local instance] trivAct

omit [BraidedCategory C] [GrpObj B] [IsCommMonObj B] [GrpObj A] [IsCommMonObj A]
  [IsCommMonObj G] in
variable {B A G} in
/-- `((b, a), g) h = ((b, a), g h)` on `T`-points. -/
theorem lift_act {T : C} (x : T ⟶ (B ⊗ A) ⊗ G) (g : T ⟶ G) :
    lift x g ≫ RightActObj.act = lift (x ≫ fst _ _) ((x ≫ snd _ _) * g) := by
  change lift x g ≫ lift (fst _ G ≫ fst _ _) ((fst _ G ≫ snd _ _) * snd _ G) = _
  simp [comp_lift, comp_mul]

omit [GrpObj B] [IsCommMonObj B] [GrpObj A] [IsCommMonObj A] in
/-- The trivial torsor: `(B × A) × G ⟶ B × A` is a `G_{B×A}`-torsor as soon as it is a covering. -/
theorem trivIsTorsorOver (cover : MorphismProperty C) (hcov : cover (fst (B ⊗ A) G)) :
    IsTorsorOver cover G (fst (B ⊗ A) G) where
  act_comp := by
    change lift (fst _ G ≫ fst _ _) ((fst _ G ≫ snd _ _) * snd _ G) ≫ fst _ _ = _
    simp
  existsUnique {T} u v h := by
    refine ⟨(u ≫ snd _ _)⁻¹ * (v ≫ snd _ _), ?_, fun g hg => ?_⟩
    · beta_reduce
      rw [lift_act]
      refine hom_ext _ _ ?_ ?_
      · rw [lift_fst, h]
      · rw [lift_snd, mul_inv_cancel_left]
    · beta_reduce at hg
      rw [lift_act] at hg
      have := congrArg (· ≫ snd _ _) hg
      simp only [lift_snd] at this
      exact eq_inv_mul_of_mul_eq this
  isCover := hcov

/-- The partial law `((b, a), g) +_B ((b, a'), g') = ((b, a a'), g g')`, zero `b ↦ ((b, 1), 1)`. -/
def trivLawB : Biextension.PartialLaw G (fst (B ⊗ A) G ≫ fst B A) (fst (B ⊗ A) G ≫ snd B A) where
  add w w' _ := lift (lift (w ≫ fst _ _ ≫ fst _ _) ((w ≫ fst _ _ ≫ snd _ _) *
    (w' ≫ fst _ _ ≫ snd _ _))) ((w ≫ snd _ _) * (w' ≫ snd _ _))
  comp_add f w w' h h' := by ext <;> simp [comp_lift, comp_mul]
  zero := lift (lift (𝟙 B) 1) 1
  zero_p := by simp
  zero_q := by simp
  add_p w w' h := by simp
  add_q w w' h := by simp
  add_comm w w' h := by
    ext
    · simpa using h
    · simp [mul_comm]
    · simp [mul_comm]
  add_assoc w w' w'' h₁ h₂ h₃ h₄ := by ext <;> simp [_root_.mul_assoc]
  zero_add w h := by ext <;> simp [comp_lift, comp_one]
  exists_add_eq_zero w := by
    refine ⟨lift (lift (w ≫ fst _ _ ≫ fst _ _) (w ≫ fst _ _ ≫ snd _ _)⁻¹) (w ≫ snd _ _)⁻¹,
      by simp, ?_⟩
    ext <;> simp [comp_lift, comp_one]
  act_add w w' g g' h h' := by
    simp only [lift_act]
    ext <;> simp [_root_.mul_mul_mul_comm]

/-- The partial law `((b, a), g) +_A ((b', a), g') = ((b b', a), g g')`, zero `a ↦ ((1, a), 1)`. -/
def trivLawA : Biextension.PartialLaw G (fst (B ⊗ A) G ≫ snd B A) (fst (B ⊗ A) G ≫ fst B A) where
  add w w' _ := lift (lift ((w ≫ fst _ _ ≫ fst _ _) * (w' ≫ fst _ _ ≫ fst _ _))
    (w ≫ fst _ _ ≫ snd _ _)) ((w ≫ snd _ _) * (w' ≫ snd _ _))
  comp_add f w w' h h' := by ext <;> simp [comp_lift, comp_mul]
  zero := lift (lift 1 (𝟙 A)) 1
  zero_p := by simp
  zero_q := by simp
  add_p w w' h := by simp
  add_q w w' h := by simp
  add_comm w w' h := by
    ext
    · simp [mul_comm]
    · simpa using h
    · simp [mul_comm]
  add_assoc w w' w'' h₁ h₂ h₃ h₄ := by ext <;> simp [_root_.mul_assoc]
  zero_add w h := by ext <;> simp [comp_lift, comp_one]
  exists_add_eq_zero w := by
    refine ⟨lift (lift (w ≫ fst _ _ ≫ fst _ _)⁻¹ (w ≫ fst _ _ ≫ snd _ _)) (w ≫ snd _ _)⁻¹,
      by simp, ?_⟩
    ext <;> simp [comp_lift, comp_one]
  act_add w w' g g' h h' := by
    simp only [lift_act]
    ext <;> simp [_root_.mul_mul_mul_comm]

/-- The trivial biextension `(B × A) × G` of `(B, A)` by `G` (SGA 7 VII 2.5), for any covering
class containing the projection `(B × A) × G ⟶ B × A`. -/
def trivBiextension (cover : MorphismProperty C) (hcov : cover (fst (B ⊗ A) G)) :
    Biextension cover B A G where
  W := (B ⊗ A) ⊗ G
  π := fst _ _
  isTorsor := trivIsTorsorOver B A G cover hcov
  lawB := trivLawB B A G
  lawA := trivLawA B A G
  add_add w₁₁ w₁₂ w₂₁ w₂₂ h₁ h₂ h₃ h₄ h₅ h₆ := by
    simp only [trivLawA, trivLawB]
    ext <;> simp [_root_.mul_mul_mul_comm]

/-- The embedding `(a, g) ↦ ((t, a), g)` of the fibre of `+_B` over a point `t` of `B`. -/
abbrev fibreEmb (t : 𝟙_ C ⟶ B) : A ⊗ G ⟶ (B ⊗ A) ⊗ G :=
  lift (lift (toUnit _ ≫ t) (fst A G)) (snd A G)

omit [BraidedCategory C] [GrpObj B] [IsCommMonObj B] [GrpObj A] [IsCommMonObj A] [GrpObj G]
  [IsCommMonObj G] in
/-- On the fibre, `q` is the projection to `A`. -/
theorem fibreEmb_q (t : 𝟙_ C ⟶ B) : fibreEmb B A G t ≫ fst (B ⊗ A) G ≫ snd B A = fst A G := by
  simp

omit [GrpObj B] [IsCommMonObj B] in
/-- The kernel point `g` of the fibre goes to `e_B(t) g`. -/
theorem fibreEmb_incl (t : 𝟙_ C ⟶ B) :
    lift (toUnit G ≫ η[A]) (𝟙 G) ≫ fibreEmb B A G t =
      lift (toUnit G ≫ t ≫ (trivLawB B A G).zero) (𝟙 G) ≫ RightActObj.act := by
  rw [lift_act]
  refine hom_ext _ _ (hom_ext _ _ ?_ ?_) ?_
  · simp [trivLawB]
  · simp [trivLawB, Hom.one_def]
  · simp [trivLawB]

omit [GrpObj B] [IsCommMonObj B] in
/-- The fibre embedding is additive for `+_B`. -/
theorem fibreEmb_mul (t : 𝟙_ C ⟶ B) {T : C} (x y : T ⟶ A ⊗ G) (h) :
    (x * y) ≫ fibreEmb B A G t =
      (trivLawB B A G).add (x ≫ fibreEmb B A G t) (y ≫ fibreEmb B A G t) h := by
  refine hom_ext _ _ (hom_ext _ _ ?_ ?_) ?_
  · simp [trivLawB]
  · simp [trivLawB, MonObj.mul_comp]
  · simp [trivLawB, MonObj.mul_comp]

end Trivial

section Pullback

variable {C : Type u} [Category.{v} C] [CartesianMonoidalCategory C]

/-- In a cartesian monoidal category, `G` is the kernel of the first projection `A ⊗ G ⟶ A`
over a point `e` of `A`, through `g ↦ (e, g)`. -/
theorem isPullback_lift_fst (A G : C) (e : 𝟙_ C ⟶ A) :
    IsPullback (lift (toUnit G ≫ e) (𝟙 G)) (toUnit G) (fst A G) e :=
  IsPullback.of_isLimit' ⟨by simp⟩ (PullbackCone.IsLimit.mk _ (fun s => s.fst ≫ snd A G)
    (fun s => by
      ext
      · simp only [Category.assoc, lift_fst]
        calc s.fst ≫ snd A G ≫ toUnit G ≫ e = (s.fst ≫ snd A G ≫ toUnit G) ≫ e := by
              simp only [Category.assoc]
          _ = s.snd ≫ e := by rw [toUnit_unique (s.fst ≫ snd A G ≫ toUnit G) s.snd]
          _ = s.fst ≫ fst A G := s.condition.symm
      · simp)
    (fun s => toUnit_unique _ _)
    (fun s m h₁ _ => by rw [← h₁]; simp))

/-- The fibre of `(B × A) × G ⟶ B` over a point `t` of `B` is `A × G`, through
`(a, g) ↦ ((t, a), g)`. -/
theorem isPullback_fibre (B A G : C) (t : 𝟙_ C ⟶ B) :
    IsPullback (lift (lift (toUnit _ ≫ t) (fst A G)) (snd A G)) (toUnit (A ⊗ G))
      (fst (B ⊗ A) G ≫ fst B A) t :=
  IsPullback.of_isLimit' ⟨by simp⟩ (PullbackCone.IsLimit.mk _
    (fun s => lift (s.fst ≫ fst _ _ ≫ snd _ _) (s.fst ≫ snd _ _))
    (fun s => by
      ext
      · simp only [Category.assoc, lift_fst]
        rw [← Category.assoc _ (toUnit _) t, toUnit_unique (_ ≫ toUnit _) s.snd]
        exact s.condition.symm
      · simp
      · simp)
    (fun s => toUnit_unique _ _)
    (fun s m h₁ _ => by ext <;> simp [← h₁]))

end Pullback

section Gm

attribute [local instance] trivAct

/-- `𝔾_m = μ_0` over `ℚ`. -/
noncomputable abbrev Gm : Over (Spec (.of ℚ)) := (GroupScheme.mu (Spec (.of ℚ)) 0).X

/-- `ℤ = ZMod 0` is finitely generated, so `ℚ[ℤ]` is of finite type. -/
instance monoidFG_zmodZero : Monoid.FG (Multiplicative (ZMod 0)) :=
  inferInstanceAs (Monoid.FG (Multiplicative ℤ))

instance : IsNoetherianRing Γ(Spec (.of ℚ), ⊤) :=
  isNoetherianRing_of_ringEquiv _ (Scheme.ΓSpecIso (.of ℚ)).commRingCatIsoToRingEquiv.symm

theorem lfp_Gm : LocallyOfFinitePresentation Gm.hom := by
  change LocallyOfFinitePresentation (pullback.snd _ _)
  have : LocallyOfFinitePresentation ((Spec (.of (MonoidAlgebra Γ(Spec (.of ℚ), ⊤)
      (Multiplicative (ZMod 0))))).asOver (Spec Γ(Spec (.of ℚ), ⊤))).hom := by
    change LocallyOfFinitePresentation (Spec.map (CommRingCat.ofHom (algebraMap _ _)))
    rw [LocallyOfFinitePresentation.SpecMap_iff]
    exact RingHom.FinitePresentation.of_finiteType.1
      (RingHom.finiteType_algebraMap.2 MonoidAlgebra.finiteType_of_fg)
  infer_instance

/-- The structure morphism of `𝔾_m` over `Spec ℚ` is surjective: it has the section `η`. -/
theorem surjective_Gm_hom : Surjective Gm.hom := by
  have h : (η[Gm]).left ≫ Gm.hom = 𝟙 _ := Over.w _
  have : Surjective ((η[Gm]).left ≫ Gm.hom) := by rw [h]; infer_instance
  exact Surjective.of_comp (f := (η[Gm]).left) _

/-- `(𝔾_m × 𝔾_m) × 𝔾_m ⟶ 𝔾_m × 𝔾_m` is an fppf covering: flat, of finite presentation (base
change of `𝔾_m ⟶ Spec ℚ`) and surjective. -/
theorem flatCover_fst_Gm : Scheme.flatCover (Spec (.of ℚ)) (fst (Gm ⊗ Gm) Gm) := by
  have := surjective_Gm_hom
  have := lfp_Gm
  change Sieve.generate (Presieve.singleton (pullback.fst _ _)) ∈ Scheme.fppfTopology _
  apply Precoverage.generate_mem_toGrothendieck
  rw [Scheme.fppfPrecoverage, Scheme.singleton_mem_precoverage_iff]
  exact ⟨(inferInstance : Surjective (pullback.fst _ _)).surj, inferInstance, inferInstance⟩

/-- The trivial `𝔾_m`-torsor `(𝔾_m × 𝔾_m) × 𝔾_m ⟶ 𝔾_m × 𝔾_m` over `ℚ`, fppf topology, `𝔾_m`
acting on the last factor (the torsor of the trivial biextension, Milne ADT Appendix C).
Catalogue: nt-def-biextension. -/
theorem gmTrivialIsTorsorOver :
    IsTorsorOver (Scheme.flatCover (Spec (.of ℚ))) Gm (fst (Gm ⊗ Gm) Gm) :=
  trivIsTorsorOver Gm Gm Gm _ flatCover_fst_Gm

/-- The partial law `+_B` of the trivial biextension of `(𝔾_m, 𝔾_m)` by `𝔾_m` over `ℚ`:
`((b, a), g) + ((b, a'), g') = ((b, a a'), g g')`, zero section `b ↦ ((b, 1), 1)`.
Catalogue: nt-def-biextension. -/
noncomputable def gmTrivialLawB :
    Biextension.PartialLaw Gm (fst (Gm ⊗ Gm) Gm ≫ fst Gm Gm) (fst (Gm ⊗ Gm) Gm ≫ snd Gm Gm) :=
  trivLawB Gm Gm Gm

/-- The split extension `0 → 𝔾_m → 𝔾_m × 𝔾_m → 𝔾_m → 0` over `ℚ`: inclusion `g ↦ (1, g)`,
projection onto the first factor. -/
noncomputable def splitExtensionGm : GroupScheme.Extension (K := ℚ) Gm Gm where
  obj := Gm ⊗ Gm
  incl := lift (toUnit _ ≫ η) (𝟙 _)
  proj := fst _ _
  isPullback := isPullback_lift_fst _ _ _
  surjective := by
    have := surjective_Gm_hom
    change Surjective (pullback.fst _ _)
    infer_instance
  flat := by
    change Flat (pullback.fst _ _)
    infer_instance

/-- The trivial biextension of `(𝔾_m, 𝔾_m)` by `𝔾_m` over `ℚ` (SGA 7 VII 2.5), fppf topology:
`W = (𝔾_m × 𝔾_m) × 𝔾_m`, `+_B` multiplying the second and third coordinates, `+_A` the first
and third.
Catalogue: nt-def-biextension. -/
noncomputable def gmTrivialBiextension : Biextension (Scheme.flatCover (Spec (.of ℚ))) Gm Gm Gm :=
  trivBiextension Gm Gm Gm _ flatCover_fst_Gm

/-- The restriction `W(0) = W ×_B {0}` of `+_B` of the trivial biextension of `(𝔾_m, 𝔾_m)` by
`𝔾_m` over `ℚ` to the origin of `B = 𝔾_m`: the split extension `𝔾_m × 𝔾_m` of `A = 𝔾_m` by
`𝔾_m`, embedded by `(a, g) ↦ ((1, a), g)`; its class in `Ext¹_ℚ(𝔾_m, 𝔾_m)` is zero.
Catalogue: nt-con-homomorphisms-b-ext-a-g-and-a-ext-b-g-defined-by-a-biextensi. -/
noncomputable def gmTrivialRestriction :
    gmTrivialBiextension.lawB.Restriction η[Gm] where
  ext := splitExtensionGm
  emb := fibreEmb Gm Gm Gm η[Gm]
  isPullback := isPullback_fibre Gm Gm Gm η[Gm]
  comp_q := fibreEmb_q Gm Gm Gm η[Gm]
  incl_comp := fibreEmb_incl Gm Gm Gm η[Gm]
  mul_comp x y h := fibreEmb_mul Gm Gm Gm η[Gm] x y h

end Gm

section EnoughInjectives

variable {C : Type u} [SmallCategory C] {J : GrothendieckTopology C} (R : Sheaf J RingCat.{u})

/-- Filtered colimits of sheaves of modules are exact (AB5): those of presheaves of modules are,
through `toPresheaf`, and sheafification is exact. -/
theorem hasExactColimitsOfShape_sheafOfModules (K : Type u) [SmallCategory K] [IsFiltered K] :
    HasExactColimitsOfShape K (SheafOfModules.{u} R) := by
  have : HasExactColimitsOfShape K (PresheafOfModules.{u} R.obj) :=
    HasExactColimitsOfShape.domain_of_functor K (PresheafOfModules.toPresheaf.{u} R.obj)
  exact (PresheafOfModules.sheafificationAdjunction (𝟙 R.obj)).hasExactColimitsOfShape K

/-- The sheafified free module on the representable presheaf of `X`. -/
noncomputable def sheafFreeYoneda (X : C) : SheafOfModules.{u} R :=
  (PresheafOfModules.sheafification.{u} (𝟙 R.obj)).obj
    ((PresheafOfModules.free R.obj).obj (yoneda.obj X))

/-- The sheafified free modules on representables are a separating family. -/
theorem isSeparating_sheafFreeYoneda :
    ObjectProperty.IsSeparating (.ofObj (sheafFreeYoneda R)) := by
  intro M N f g hfg
  apply (SheafOfModules.forget.{u} R).map_injective
  apply PresheafOfModules.freeYoneda.isSeparating R.obj
  rintro _ ⟨X⟩ a
  apply ((PresheafOfModules.sheafificationAdjunction (𝟙 R.obj)).homEquiv _ _).symm.injective
  have := hfg _ (ObjectProperty.ofObj_apply _ X)
      (((PresheafOfModules.sheafificationAdjunction (𝟙 R.obj)).homEquiv _ _).symm a)
  erw [Adjunction.homEquiv_naturality_right_symm, Adjunction.homEquiv_naturality_right_symm]
  exact this

/-- Sheaves of modules over a sheaf of rings on a small site are a Grothendieck abelian
category. -/
theorem isGrothendieckAbelian_sheafOfModules :
    IsGrothendieckAbelian.{u} (SheafOfModules.{u} R) where
  hasSeparator := ⟨_, (isSeparating_sheafFreeYoneda R).isSeparator_coproduct⟩
  ab5OfSize := ⟨fun K _ _ => hasExactColimitsOfShape_sheafOfModules R K⟩

/-- `𝒪_X`-modules have enough injectives, for every scheme `X`. -/
instance enoughInjectives_scheme (X : Scheme.{u}) :
    EnoughInjectives (SheafOfModules.{u} X.ringCatSheaf) :=
  have := isGrothendieckAbelian_sheafOfModules X.ringCatSheaf
  inferInstance

end EnoughInjectives

section Poincare

open scoped TensorProduct

attribute [local instance] trivAct

/-- `(ℤ →* R) ≃ Rˣ`, evaluation at the generator. -/
def unitsEquiv (R : Type u) [CommRing R] : (Multiplicative ℤ →* R) ≃ Rˣ where
  toFun f := ⟨f (.ofAdd 1), f (.ofAdd (-1)),
    by rw [← map_mul]; simp only [Int.reduceNeg, ofAdd_neg, mul_inv_cancel, map_one],
    by rw [← map_mul]; simp only [Int.reduceNeg, ofAdd_neg, inv_mul_cancel, map_one]⟩
  invFun v := (Units.coeHom R).comp (zpowersHom Rˣ v)
  left_inv f := MonoidHom.ext_mint (by
    simp only [Int.reduceNeg, ofAdd_neg, MonoidHom.coe_comp, Function.comp_apply,
      zpowersHom_apply, toAdd_ofAdd, zpow_ofNat, pow_one, Units.coeHom_apply])
  right_inv v := Units.ext (by
    simp only [MonoidHom.coe_comp, Function.comp_apply, zpowersHom_apply, toAdd_ofAdd, zpow_ofNat,
      pow_one, Units.coeHom_apply])

/-- The coordinate ring `Γ(S)[ℤ]` of `𝔾_m = μ_0`. -/
noncomputable abbrev muZeroRing (S : Scheme.{u}) : CommRingCat.{u} :=
  .of (MonoidAlgebra Γ(S, ⊤) (Multiplicative (ZMod 0)))

/-- Ring maps `Γ(S)[ℤ] → Γ(T)` over `Γ(S) → Γ(T)` are the monoid maps `ℤ → Γ(T)`. -/
noncomputable def coordHomEquiv {S : Scheme.{u}} (T : Over S) :
    {f : muZeroRing S ⟶ Γ(T.left, ⊤) //
      CommRingCat.ofHom (algebraMap Γ(S, ⊤) (muZeroRing S)) ≫ f = T.hom.appTop} ≃
      (Multiplicative (ZMod 0) →* Γ(T.left, ⊤)) where
  toFun f := f.1.hom.toMonoidHom.comp (MonoidAlgebra.of Γ(S, ⊤) (Multiplicative (ZMod 0)))
  invFun g := ⟨CommRingCat.ofHom (MonoidAlgebra.liftNCRingHom T.hom.appTop.hom g
      fun _ _ => Commute.all _ _), by
    ext r
    simp [MonoidAlgebra.coe_algebraMap, MonoidAlgebra.liftNCRingHom_single]⟩
  left_inv f := by
    apply Subtype.ext
    apply CommRingCat.hom_ext
    apply MonoidAlgebra.ringHom_ext
    · intro r
      have h := congrArg (fun q => q.hom r) f.2
      simp only [CommRingCat.hom_comp, RingHom.coe_comp, Function.comp_apply,
        CommRingCat.hom_ofHom] at h
      simp only [CommRingCat.hom_ofHom, MonoidAlgebra.liftNCRingHom_single, map_one]
      rw [← h, _root_.mul_one]
      simp [MonoidAlgebra.coe_algebraMap]
    · intro m
      simp only [CommRingCat.hom_ofHom, MonoidAlgebra.liftNCRingHom_single, map_one,
        _root_.one_mul]
      rfl
  right_inv g := MonoidHom.ext fun m => by
    simp [MonoidAlgebra.liftNCRingHom_single]

/-- `S`-maps `T ⟶ μ_0 = 𝔾_m` are the units of `Γ(T, 𝒪_T)`. -/
noncomputable def muZeroEquiv {S : Scheme.{u}} (T : Over S) :
    (T ⟶ (GroupScheme.mu S 0).X) ≃ Γ(T.left, ⊤)ˣ :=
  ((GroupScheme.baseChangeHomEquiv
    (CommRingCat.ofHom (algebraMap Γ(S, ⊤) (muZeroRing S))) T).trans (coordHomEquiv T)).trans
      (unitsEquiv _)

theorem muZeroEquiv_val {S : Scheme.{u}} {T : Over S} (y : T ⟶ (GroupScheme.mu S 0).X) :
    (muZeroEquiv T y : Γ(T.left, ⊤)) =
      ((Scheme.ΓSpecIso (muZeroRing S)).inv ≫ (y.left ≫ pullback.fst _ _).appTop).hom
        (MonoidAlgebra.single (Multiplicative.ofAdd (1 : ZMod 0)) 1) :=
  rfl

theorem muZeroEquiv_comp {S : Scheme.{u}} {T T' : Over S} (φ : T' ⟶ T)
    (y : T ⟶ (GroupScheme.mu S 0).X) :
    muZeroEquiv T' (φ ≫ y) = Units.map φ.left.appTop.hom.toMonoidHom (muZeroEquiv T y) :=
  Units.ext rfl

/-- On a point of `Spec A ×_R Spec A`, the comultiplication sends a grouplike `a` to the
product of its two coordinates. -/
theorem appTop_comul_grouplike {R A : Type u} [CommRing R] [CommRing A]
    [Bialgebra R A] {X : Scheme.{u}}
    (W : X ⟶ pullback (Spec.map (CommRingCat.ofHom (algebraMap R A)))
      (Spec.map (CommRingCat.ofHom (algebraMap R A)))) (a : A)
    (ha : Bialgebra.comulAlgHom R A a = a ⊗ₜ a) :
    ((Scheme.ΓSpecIso (.of A)).inv ≫ (W ≫ (pullbackSpecIso R A A).hom ≫
      Spec.map (CommRingCat.ofHom (Bialgebra.comulAlgHom R A))).appTop).hom a =
      ((Scheme.ΓSpecIso (.of A)).inv ≫ (W ≫ pullback.fst _ _).appTop).hom a *
      ((Scheme.ΓSpecIso (.of A)).inv ≫ (W ≫ pullback.snd _ _).appTop).hom a := by
  have hC : (Scheme.ΓSpecIso (.of A)).inv ≫ (W ≫ (pullbackSpecIso R A A).hom ≫
      Spec.map (CommRingCat.ofHom (Bialgebra.comulAlgHom R A))).appTop =
      CommRingCat.ofHom (Bialgebra.comulAlgHom R A) ≫ (Scheme.ΓSpecIso (.of (A ⊗[R] A))).inv ≫
        (W ≫ (pullbackSpecIso R A A).hom).appTop := by
    rw [← Category.assoc W, Scheme.Hom.comp_appTop, ← Scheme.ΓSpecIso_inv_naturality_assoc]
  have hL : CommRingCat.ofHom (Algebra.TensorProduct.includeLeftRingHom : A →+* A ⊗[R] A) ≫
      (Scheme.ΓSpecIso (.of (A ⊗[R] A))).inv ≫ (W ≫ (pullbackSpecIso R A A).hom).appTop =
      (Scheme.ΓSpecIso (.of A)).inv ≫ (W ≫ pullback.fst _ _).appTop := by
    rw [Scheme.ΓSpecIso_inv_naturality_assoc, ← Scheme.Hom.comp_appTop, Category.assoc,
      pullbackSpecIso_hom_fst]
  have hR : CommRingCat.ofHom (RingHomClass.toRingHom
      (Algebra.TensorProduct.includeRight : A →ₐ[R] A ⊗[R] A)) ≫
      (Scheme.ΓSpecIso (.of (A ⊗[R] A))).inv ≫ (W ≫ (pullbackSpecIso R A A).hom).appTop =
      (Scheme.ΓSpecIso (.of A)).inv ≫ (W ≫ pullback.snd _ _).appTop := by
    rw [Scheme.ΓSpecIso_inv_naturality_assoc, ← Scheme.Hom.comp_appTop, Category.assoc,
      pullbackSpecIso_hom_snd]
  rw [hC, ← hL, ← hR]
  change ((Scheme.ΓSpecIso (.of (A ⊗[R] A))).inv ≫ (W ≫ (pullbackSpecIso R A A).hom).appTop).hom
      (Bialgebra.comulAlgHom R A a) =
    ((Scheme.ΓSpecIso (.of (A ⊗[R] A))).inv ≫
      (W ≫ (pullbackSpecIso R A A).hom).appTop).hom (a ⊗ₜ 1) *
    ((Scheme.ΓSpecIso (.of (A ⊗[R] A))).inv ≫
      (W ≫ (pullbackSpecIso R A A).hom).appTop).hom (1 ⊗ₜ a)
  rw [ha, ← map_mul, Algebra.TensorProduct.tmul_mul_tmul, _root_.mul_one, _root_.one_mul]

/-- The unit of a product of `T`-points of `μ_0` is the product of the units. -/
theorem muZeroEquiv_mul {S : Scheme.{u}} {T : Over S} (y z : T ⟶ (GroupScheme.mu S 0).X) :
    (muZeroEquiv T (y * z) : Γ(T.left, ⊤)) = muZeroEquiv T y * muZeroEquiv T z := by
  let F := Over.pullback S.toSpecΓ
  let M : Over (Spec Γ(S, ⊤)) := (Spec (muZeroRing S)).asOver (Spec Γ(S, ⊤))
  have hF {M₁ M₂ : Over (Spec Γ(S, ⊤))} (h : M₁ ⟶ M₂) :
      (F.map h).left ≫ pullback.fst _ _ = pullback.fst _ _ ≫ h.left := by
    simp only [F, Over.pullback_map_left]
    exact pullback.lift_fst _ _ _
  have hy : (y.left ≫ pullback.fst _ _) ≫ M.hom = T.hom ≫ S.toSpecΓ :=
    (Category.assoc _ _ _).trans ((congrArg (y.left ≫ ·) pullback.condition).trans
      ((Category.assoc _ _ _).symm.trans (congrArg (· ≫ S.toSpecΓ) (Over.w y))))
  have hz : (z.left ≫ pullback.fst _ _) ≫ M.hom = T.hom ≫ S.toSpecΓ :=
    (Category.assoc _ _ _).trans ((congrArg (z.left ≫ ·) pullback.condition).trans
      ((Category.assoc _ _ _).symm.trans (congrArg (· ≫ S.toSpecΓ) (Over.w z))))
  have hW : (lift y z).left ≫ (Functor.LaxMonoidal.μ F M M).left ≫ pullback.fst _ _ =
      pullback.lift (y.left ≫ pullback.fst _ _) (z.left ≫ pullback.fst _ _)
        (hy.trans hz.symm) := by
    apply pullback.hom_ext
    · have h2 : pullback.fst (M ⊗ M).hom S.toSpecΓ ≫ pullback.fst M.hom M.hom =
          (F.map (fst M M)).left ≫ pullback.fst M.hom S.toSpecΓ := (hF (fst M M)).symm
      have h3 := congrArg (fun q => q.left ≫ pullback.fst M.hom S.toSpecΓ)
        (Functor.Monoidal.μ_fst F M M)
      have h4 := congrArg (fun q => q.left ≫ pullback.fst M.hom S.toSpecΓ) (lift_fst y z)
      refine (Category.assoc _ _ _).trans ?_
      refine (congrArg ((lift y z).left ≫ ·) ((Category.assoc _ _ _).trans
        ((congrArg ((Functor.LaxMonoidal.μ F M M).left ≫ ·) h2).trans
        ((Category.assoc _ _ _).symm.trans h3)))).trans ?_
      exact (Category.assoc _ _ _).symm.trans (h4.trans (pullback.lift_fst _ _ _).symm)
    · have h2 : pullback.fst (M ⊗ M).hom S.toSpecΓ ≫ pullback.snd M.hom M.hom =
          (F.map (snd M M)).left ≫ pullback.fst M.hom S.toSpecΓ := (hF (snd M M)).symm
      have h3 := congrArg (fun q => q.left ≫ pullback.fst M.hom S.toSpecΓ)
        (Functor.Monoidal.μ_snd F M M)
      have h4 := congrArg (fun q => q.left ≫ pullback.fst M.hom S.toSpecΓ) (lift_snd y z)
      refine (Category.assoc _ _ _).trans ?_
      refine (congrArg ((lift y z).left ≫ ·) ((Category.assoc _ _ _).trans
        ((congrArg ((Functor.LaxMonoidal.μ F M M).left ≫ ·) h2).trans
        ((Category.assoc _ _ _).symm.trans h3)))).trans ?_
      exact (Category.assoc _ _ _).symm.trans (h4.trans (pullback.lift_snd _ _ _).symm)
  have key : (y * z).left ≫ pullback.fst _ _ =
      pullback.lift (y.left ≫ pullback.fst _ _) (z.left ≫ pullback.fst _ _)
        (hy.trans hz.symm) ≫ μ[M].left := by
    have e : (y * z).left ≫ pullback.fst M.hom S.toSpecΓ = (lift y z).left ≫
        (Functor.LaxMonoidal.μ F M M).left ≫ (F.map μ[M]).left ≫ pullback.fst M.hom S.toSpecΓ :=
      (Category.assoc _ _ _).trans (congrArg ((lift y z).left ≫ ·)
        (Category.assoc (Functor.LaxMonoidal.μ F M M).left (F.map μ[M]).left _))
    refine e.trans ?_
    refine (congrArg ((lift y z).left ≫ (Functor.LaxMonoidal.μ F M M).left ≫ ·) (hF μ[M])).trans ?_
    refine Eq.trans ?_ (congrArg (· ≫ μ[M].left) hW)
    exact (congrArg (_ ≫ ·) (Category.assoc _ _ _).symm).trans (Category.assoc _ _ _).symm
  rw [muZeroEquiv_val, muZeroEquiv_val, muZeroEquiv_val]
  rw [key, mul_spec_asOver_spec_left]
  refine (appTop_comul_grouplike (R := Γ(S, ⊤))
    (A := MonoidAlgebra Γ(S, ⊤) (Multiplicative (ZMod 0))) _ _ ?_).trans ?_
  · simp
  · erw [pullback.lift_fst, pullback.lift_snd]
    rfl

/-- The structure sheaf `𝒪_T` as a module over itself. -/
noncomputable abbrev oT (T : Scheme.{u}) : T.Modules := SheafOfModules.unit T.ringCatSheaf

/-- The global section `r|_U` of `𝒪_T`. -/
noncomputable def unitSection {T : Scheme.{u}} (r : Γ(T, ⊤)) : (oT T).sections where
  val U := T.presheaf.map (homOfLE le_top).op r
  property f := by
    change T.presheaf.map f (T.presheaf.map _ r) = _
    rw [← CommRingCat.comp_apply, ← Functor.map_comp]
    rfl

/-- Value at `⊤` on `1`. -/
noncomputable def endVal {T : Scheme.{u}} (e : oT T ⟶ oT T) : Γ(T, ⊤) :=
  e.val.app (Opposite.op ⊤) (1 : Γ(T, ⊤))

/-- Multiplication by a global section `r`, an endomorphism of `𝒪_T`. -/
noncomputable def mulBy {T : Scheme.{u}} (r : Γ(T, ⊤)) : oT T ⟶ oT T :=
  (oT T).unitHomEquiv.symm (unitSection r)

theorem sections_ext {T : Scheme.{u}} {M : T.Modules} {s s' : M.sections}
    (h : s.val (Opposite.op ⊤) = s'.val (Opposite.op ⊤)) : s = s' := by
  ext U
  rw [← s.property (homOfLE le_top).op, ← s'.property (homOfLE le_top).op, h]

theorem unit_hom_ext {T : Scheme.{u}} {M : T.Modules} {f g : oT T ⟶ M}
    (h : f.val.app (Opposite.op ⊤) (1 : Γ(T, ⊤)) = g.val.app (Opposite.op ⊤) (1 : Γ(T, ⊤))) :
    f = g :=
  M.unitHomEquiv.injective (sections_ext h)

theorem mulBy_app {T : Scheme.{u}} (r : Γ(T, ⊤)) :
    (mulBy r).val.app (Opposite.op ⊤) (1 : Γ(T, ⊤)) = r := by
  change ((oT T).unitHomEquiv (mulBy r)).val (Opposite.op ⊤) = r
  rw [mulBy, Equiv.apply_symm_apply]
  change T.presheaf.map (𝟙 _) r = r
  simp only [CategoryTheory.Functor.map_id, CommRingCat.hom_id, RingHom.id_apply]

theorem endVal_mulBy {T : Scheme.{u}} (r : Γ(T, ⊤)) : endVal (mulBy r) = r := mulBy_app r

theorem mulBy_endVal {T : Scheme.{u}} (e : oT T ⟶ oT T) : mulBy (endVal e) = e :=
  unit_hom_ext (mulBy_app _)

theorem endVal_comp {T : Scheme.{u}} (e e' : oT T ⟶ oT T) :
    endVal (e ≫ e') = endVal e * endVal e' := by
  change (e'.val.app (Opposite.op ⊤)).hom ((e.val.app (Opposite.op ⊤)).hom (1 : Γ(T, ⊤))) = _
  let φ : Γ(T, ⊤) → Γ(T, ⊤) := fun x => (e'.val.app (Opposite.op ⊤)).hom x
  have h : φ (endVal e * 1) = endVal e * φ 1 :=
    (e'.val.app (Opposite.op ⊤)).hom.map_smul (endVal e) (1 : Γ(T, ⊤))
  rw [_root_.mul_one] at h
  exact h

theorem endVal_id {T : Scheme.{u}} : endVal (𝟙 (oT T)) = 1 := rfl

theorem mulBy_mul {T : Scheme.{u}} (r s : Γ(T, ⊤)) : mulBy r ≫ mulBy s = mulBy (r * s) := by
  rw [← mulBy_endVal (mulBy r ≫ mulBy s), endVal_comp, endVal_mulBy, endVal_mulBy]

theorem mulBy_one {T : Scheme.{u}} : mulBy (1 : Γ(T, ⊤)) = 𝟙 (oT T) := by
  rw [← endVal_id, mulBy_endVal]

/-- `Aut(𝒪_T) ≃ Γ(T, 𝒪_T)ˣ`. -/
noncomputable def autEquiv (T : Scheme.{u}) : (oT T ≅ oT T) ≃ Γ(T, ⊤)ˣ where
  toFun i := ⟨endVal i.hom, endVal i.inv, by rw [← endVal_comp, i.hom_inv_id, endVal_id],
    by rw [← endVal_comp, i.inv_hom_id, endVal_id]⟩
  invFun v := ⟨mulBy v, mulBy ↑v⁻¹, by rw [mulBy_mul, Units.mul_inv, mulBy_one],
    by rw [mulBy_mul, Units.inv_mul, mulBy_one]⟩
  left_inv i := Iso.ext (mulBy_endVal _)
  right_inv v := Units.ext (endVal_mulBy _)

/-- The adjunct of `α : f^*𝒪_T ⟶ 𝒪_{T'}`, evaluated on `1` over `⊤`. -/
noncomputable def adjVal {T T' : Scheme.{u}} (f : T' ⟶ T)
    (α : (Scheme.Modules.pullback f).obj (oT T) ⟶ oT T') : Γ(T', ⊤) :=
  ((Scheme.Modules.pullbackPushforwardAdjunction f).homEquiv _ _ α).val.app (Opposite.op ⊤)
    (1 : Γ(T, ⊤))

theorem adjVal_injective {T T' : Scheme.{u}} (f : T' ⟶ T)
    {α β : (Scheme.Modules.pullback f).obj (oT T) ⟶ oT T'} (h : adjVal f α = adjVal f β) :
    α = β :=
  ((Scheme.Modules.pullbackPushforwardAdjunction f).homEquiv _ _).injective (unit_hom_ext h)

theorem homEquiv_pullbackUnitIso {T T' : Scheme.{u}} (f : T' ⟶ T) :
    (Scheme.Modules.pullbackPushforwardAdjunction f).homEquiv _ _
      (Scheme.Modules.pullbackUnitIso f).hom =
        SheafOfModules.unitToPushforwardObjUnit f.toRingCatSheafHom :=
  Equiv.apply_symm_apply _ _

theorem adjVal_pullbackUnitIso {T T' : Scheme.{u}} (f : T' ⟶ T) :
    adjVal f (Scheme.Modules.pullbackUnitIso f).hom = 1 := by
  rw [adjVal, homEquiv_pullbackUnitIso]
  exact map_one (f.app ⊤).hom

theorem adjVal_comp {T T' : Scheme.{u}} (f : T' ⟶ T)
    (α : (Scheme.Modules.pullback f).obj (oT T) ⟶ oT T') (g : oT T' ⟶ oT T') :
    adjVal f (α ≫ g) = g.val.app (Opposite.op ⊤) (adjVal f α) := by
  unfold adjVal
  rw [Adjunction.homEquiv_naturality_right]
  rfl

theorem adjVal_map_comp {T T' : Scheme.{u}} (f : T' ⟶ T) (g : oT T ⟶ oT T)
    (α : (Scheme.Modules.pullback f).obj (oT T) ⟶ oT T') :
    adjVal f ((Scheme.Modules.pullback f).map g ≫ α) =
      ((Scheme.Modules.pullbackPushforwardAdjunction f).homEquiv _ _ α).val.app (Opposite.op ⊤)
        (g.val.app (Opposite.op ⊤) (1 : Γ(T, ⊤))) := by
  unfold adjVal
  rw [Adjunction.homEquiv_naturality_left]
  rfl

theorem pullback_mulBy {T T' : Scheme.{u}} (f : T' ⟶ T) (r : Γ(T, ⊤)) :
    (Scheme.Modules.pullback f).map (mulBy r) ≫ (Scheme.Modules.pullbackUnitIso f).hom =
      (Scheme.Modules.pullbackUnitIso f).hom ≫ mulBy (f.appTop r) := by
  apply adjVal_injective f
  rw [adjVal_map_comp, adjVal_comp, adjVal_pullbackUnitIso, mulBy_app, homEquiv_pullbackUnitIso]
  exact (mulBy_app (f.appTop r)).symm

theorem pullbackUnitIso_comp {T T' T'' : Scheme.{u}} (h : T'' ⟶ T') (t : T' ⟶ T) :
    (Scheme.Modules.pullbackComp h t).inv.app (oT T) ≫
      (Scheme.Modules.pullback h).map (Scheme.Modules.pullbackUnitIso t).hom ≫
        (Scheme.Modules.pullbackUnitIso h).hom = (Scheme.Modules.pullbackUnitIso (h ≫ t)).hom := by
  apply adjVal_injective (h ≫ t)
  rw [adjVal_pullbackUnitIso]
  set δ := (Scheme.Modules.pullback h).map (Scheme.Modules.pullbackUnitIso t).hom ≫
    (Scheme.Modules.pullbackUnitIso h).hom
  have key : (Scheme.Modules.pullbackPushforwardAdjunction (h ≫ t)).homEquiv _ _
      ((Scheme.Modules.pullbackComp h t).inv.app (oT T) ≫ δ) =
      ((Scheme.Modules.pullbackPushforwardAdjunction t).comp
        (Scheme.Modules.pullbackPushforwardAdjunction h)).homEquiv _ _ δ ≫
        (Scheme.Modules.pushforwardComp h t).hom.app _ := by
    erw [Adjunction.homEquiv_unit, Adjunction.homEquiv_unit, Functor.map_comp, ← Category.assoc,
      ← unit_conjugateEquiv, Scheme.Modules.conjugateEquiv_pullbackComp_inv, Category.assoc,
      Category.assoc]
  have hδ : ((Scheme.Modules.pullbackPushforwardAdjunction t).comp
        (Scheme.Modules.pullbackPushforwardAdjunction h)).homEquiv _ _ δ =
      SheafOfModules.unitToPushforwardObjUnit t.toRingCatSheafHom ≫
        (Scheme.Modules.pushforward t).map
          (SheafOfModules.unitToPushforwardObjUnit h.toRingCatSheafHom) := by
    have e1 : (Scheme.Modules.pullbackPushforwardAdjunction h).homEquiv _ _ δ =
        (Scheme.Modules.pullbackUnitIso t).hom ≫
          SheafOfModules.unitToPushforwardObjUnit h.toRingCatSheafHom :=
      (Adjunction.homEquiv_naturality_left _ _ _).trans
        (congrArg _ (homEquiv_pullbackUnitIso h))
    have e2 : (Scheme.Modules.pullbackPushforwardAdjunction t).homEquiv _ _
        ((Scheme.Modules.pullbackUnitIso t).hom ≫
          SheafOfModules.unitToPushforwardObjUnit h.toRingCatSheafHom) =
        SheafOfModules.unitToPushforwardObjUnit t.toRingCatSheafHom ≫
          (Scheme.Modules.pushforward t).map
            (SheafOfModules.unitToPushforwardObjUnit h.toRingCatSheafHom) :=
      (Adjunction.homEquiv_naturality_right _ _ _).trans
        (congrArg (· ≫ _) (homEquiv_pullbackUnitIso t))
    rw [Adjunction.comp_homEquiv]
    exact (congrArg _ e1).trans e2
  unfold adjVal
  rw [key, hδ]
  change (h.app _) ((t.app ⊤) 1) = 1
  rw [map_one, map_one]

theorem frame_comp_aux {T T' S : Scheme.{u}} (h : T' ⟶ T) (t : T ⟶ S) (r : Γ(T, ⊤)) :
    (Scheme.Modules.pullbackUnitIso (h ≫ t)).hom ≫ mulBy (h.appTop r) =
      (Scheme.Modules.pullbackComp h t).inv.app (oT S) ≫
        (Scheme.Modules.pullback h).map ((Scheme.Modules.pullbackUnitIso t).hom ≫ mulBy r) ≫
          (Scheme.Modules.pullbackUnitIso h).hom := by
  set pc := (Scheme.Modules.pullbackComp h t).inv.app (oT S)
  set p := (Scheme.Modules.pullback h).map (Scheme.Modules.pullbackUnitIso t).hom
  set q := (Scheme.Modules.pullbackUnitIso h).hom
  calc _ = (pc ≫ p ≫ q) ≫ mulBy (h.appTop r) :=
        congrArg (· ≫ mulBy (h.appTop r)) (pullbackUnitIso_comp h t).symm
    _ = pc ≫ p ≫ q ≫ mulBy (h.appTop r) :=
        (Category.assoc _ _ _).trans (congrArg (pc ≫ ·) (Category.assoc _ _ _))
    _ = pc ≫ (p ≫ (Scheme.Modules.pullback h).map (mulBy r)) ≫ q :=
        congrArg (pc ≫ ·) (((Category.assoc _ _ _).trans
          (congrArg (p ≫ ·) (pullback_mulBy h r))).symm)
    _ = _ := congrArg (fun x => pc ≫ x ≫ q) (Functor.map_comp _ _ _).symm

/-- Precomposition with an isomorphism `P ≅ 𝒪_T`. -/
noncomputable def isoPrecomp {T : Scheme.{u}} {P : T.Modules} (i : P ≅ oT T) :
    (oT T ≅ oT T) ≃ (P ≅ oT T) where
  toFun a := i ≪≫ a
  invFun b := i.symm ≪≫ b
  left_inv a := by simp only [Iso.symm_self_id_assoc]
  right_inv b := by simp only [Iso.self_symm_id_assoc]

/-- Lifts of `t : T ⟶ X` through `fst : X ⊗ Y ⟶ X` are the maps `T ⟶ Y`. -/
noncomputable def fstLiftEquiv {X Y T : Over (Spec (.of ℚ))} (t : T ⟶ X) :
    {e : T ⟶ X ⊗ Y // e ≫ fst X Y = t} ≃ (T ⟶ Y) where
  toFun e := e.1 ≫ snd X Y
  invFun g := ⟨lift t g, lift_fst _ _⟩
  left_inv e := Subtype.ext (CartesianMonoidalCategory.hom_ext _ _
    (by rw [lift_fst, e.2]) (by rw [lift_snd]))
  right_inv g := lift_snd _ _

/-- The frames of the trivial `𝔾_m`-torsor `X × 𝔾_m ⟶ X`: a lift `e` of `t : T ⟶ X` is
`ψ_e : 𝒪_T ≅ 𝒪_T ≅ t^*𝒪_X`, multiplication by the unit `e ≫ snd ∈ μ_0(T)` followed by
`pullbackUnitIso⁻¹`, recorded by its frame `ψ_e⁻¹ = pullbackUnitIso ≫ (· (e ≫ snd)⁻¹)`. -/
noncomputable def gmFrame (X : Over (Spec (.of ℚ))) {T : Over (Spec (.of ℚ))} (t : T ⟶ X) :
    {e : T ⟶ X ⊗ Gm // e ≫ fst X Gm = t} ≃
      ((Scheme.Modules.pullback t.left).obj (oT X.left) ≅ oT T.left) :=
  (fstLiftEquiv t).trans <| (muZeroEquiv T).trans <| (Equiv.inv _).trans <|
    (autEquiv T.left).symm.trans (isoPrecomp (Scheme.Modules.pullbackUnitIso t.left))

theorem gmFrame_hom (X : Over (Spec (.of ℚ))) {T : Over (Spec (.of ℚ))} (t : T ⟶ X)
    (e : {e : T ⟶ X ⊗ Gm // e ≫ fst X Gm = t}) :
    (gmFrame X t e).hom = (Scheme.Modules.pullbackUnitIso t.left).hom ≫
      mulBy (↑(muZeroEquiv T (e.1 ≫ snd X Gm))⁻¹ : Γ(T.left, ⊤)) :=
  rfl

theorem gmFrame_inv (X : Over (Spec (.of ℚ))) {T : Over (Spec (.of ℚ))} (t : T ⟶ X)
    (e : {e : T ⟶ X ⊗ Gm // e ≫ fst X Gm = t}) :
    (gmFrame X t e).inv = mulBy (↑(muZeroEquiv T (e.1 ≫ snd X Gm))⁻¹⁻¹ : Γ(T.left, ⊤)) ≫
      (Scheme.Modules.pullbackUnitIso t.left).inv :=
  rfl

/-- The library's `Scheme.Modules.mulBy` is the local `mulBy`. -/
theorem mulBy_eq {T : Scheme.{u}} (r : Γ(T, ⊤)) : Scheme.Modules.mulBy r = mulBy r := rfl

/-- The library's `GroupScheme.muZeroEquiv` is the local `muZeroEquiv`. -/
theorem muZeroEquiv_eq {S : Scheme.{u}} {T : Over S} (y : T ⟶ (GroupScheme.mu S 0).X) :
    GroupScheme.muZeroEquiv T y = muZeroEquiv T y :=
  Units.ext rfl

/-- The zero-dimensional abelian variety `Spec ℚ`, the unit of `Over (Spec ℚ)`. -/
noncomputable abbrev ptQ : Over (Spec (.of ℚ)) := 𝟙_ (Over (Spec (.of ℚ)))

/-- The one-point group scheme `Spec ℚ` is an abelian variety (of dimension zero). -/
instance isAbelianVariety_ptQ : IsAbelianVariety ptQ := by
  have : GeometricallyReduced (𝟙 (Spec (.of ℚ))) := ⟨fun K _ y Z fst snd h ↦ by
    have := h.isIso_snd_of_isIso
    exact isReduced_of_isOpenImmersion snd⟩
  have : IsPrevariety (𝟙 (Spec (.of ℚ))) := by constructor
  have : IsAlgebraicVariety (𝟙 (Spec (.of ℚ))) := by constructor
  have hG : IsGroupVariety ptQ := { toIsAlgebraicVariety := this }
  have hP : IsProper (𝟙 (Spec (.of ℚ))) := inferInstance
  have hC : ConnectedSpace (Spec (.of ℚ)) := inferInstance
  exact { hG, hP with connectedSpace := hC }

/-- `𝒪`-modules on isomorphic schemes are equivalent, by pushforward. -/
noncomputable def modulesEquivOfIso {X Y : Scheme.{u}} (e : X ≅ Y) : X.Modules ≌ Y.Modules :=
  CategoryTheory.Equivalence.mk (Scheme.Modules.pushforward e.hom)
    (Scheme.Modules.pushforward e.inv)
    ((Scheme.Modules.pushforwardId X).symm ≪≫ eqToIso (by rw [e.hom_inv_id]) ≪≫
      (Scheme.Modules.pushforwardComp e.hom e.inv).symm)
    (Scheme.Modules.pushforwardComp e.inv e.hom ≪≫ eqToIso (by rw [e.inv_hom_id]) ≪≫
      Scheme.Modules.pushforwardId Y)

/-- `ℚ` as a commutative ring. -/
abbrev QQ : CommRingCat.{0} := .of ℚ

theorem bijective_map_of_eq_top (M : TopCat.Sheaf (ModuleCat QQ) (Spec QQ))
    (U : (Spec QQ).Opens) (h : U = ⊤) : Function.Bijective (M.obj.map U.leTop.op).hom := by
  subst h
  rw [show (⊤ : (Spec QQ).Opens).leTop.op = 𝟙 _ from Subsingleton.elim _ _, M.obj.map_id]
  exact Function.bijective_id

/-- Every `𝒪`-module on `Spec ℚ` is localizing (`D(f)` is `⊤` or `∅`). -/
theorem isLocalizing_specQ (M : (Spec QQ).Modules) : IsLocalizing (modulesSpecToSheaf.obj M) := by
  intro f
  by_cases hf : f = 0
  · subst hf
    have hs : Subsingleton ((modulesSpecToSheaf.obj M).obj.obj
        (Opposite.op (PrimeSpectrum.basicOpen 0))) :=
      ((modulesSpecToSheaf.obj M).isTerminalOfEqEmpty PrimeSpectrum.basicOpen_zero).isZero
        |> ModuleCat.subsingleton_of_isZero
    exact
      { map_units _ := isUnit_of_subsingleton _
        surj y := ⟨(0, 1), Subsingleton.elim _ _⟩
        exists_of_eq _ := ⟨⟨0, 1, pow_one _⟩, by
          simp only [Submonoid.smul_def, zero_smul]⟩ }
  · have hb := bijective_map_of_eq_top (modulesSpecToSheaf.obj M) _
      (top_unique fun p _ => (PrimeSpectrum.mem_basicOpen _ _).2 fun h =>
        p.2.ne_top (Ideal.eq_top_of_isUnit_mem _ h (isUnit_iff_ne_zero.2 hf)))
    exact
      { map_units s := by
          obtain ⟨n, hn⟩ := s.2
          have : IsUnit (s : ℚ) := isUnit_iff_ne_zero.2 (by rw [← hn]; exact pow_ne_zero _ hf)
          exact this.map _
        surj y := by
          obtain ⟨x, rfl⟩ := hb.2 y
          exact ⟨(x, 1), one_smul _ _⟩
        exists_of_eq h := ⟨1, by rw [hb.1 h]⟩ }

instance isIso_counit_specQ : IsIso (tilde.adjunction (R := QQ)).counit := by
  rw [NatTrans.isIso_iff_isIso_app]
  intro M
  exact (isIso_fromTildeΓ_iff_isLocalizing M).2 (isLocalizing_specQ M)

instance isIso_unit_specQ : IsIso (tilde.adjunction (R := QQ)).unit := by
  dsimp [tilde.adjunction]; infer_instance

/-- `Γ : (Spec ℚ).Modules ≌ ModuleCat ℚ`. -/
noncomputable def specQEquiv : (Spec QQ).Modules ≌ ModuleCat QQ :=
  (tilde.adjunction (R := QQ)).toEquivalence.symm

/-- `Spec ℚ × Spec ℚ ≅ Spec ℚ`, the left unitor. -/
noncomputable def ptPtIso : (ptQ ⊗ ptQ).left ≅ Spec QQ := (Over.forget _).mapIso (λ_ ptQ)

/-- Every `𝒪`-module on `Spec ℚ × Spec ℚ` is injective: `≌ ModuleCat ℚ`. -/
instance injective_ptPt (M : (ptQ ⊗ ptQ).left.Modules) : Injective M := by
  let E := (modulesEquivOfIso ptPtIso).trans specQEquiv
  have : Injective (E.functor.obj M) :=
    Module.injective_object_of_injective_module (R := QQ) (M := E.functor.obj M)
      (inj := Module.injective_of_isSemisimpleRing _ _)
  exact (E.map_injective_iff M).1 this

/-- `χ(L) = dim_κ Γ(X, L)` for an injective `L`. -/
theorem eulerChar_of_injective {κ : Type u} [Field κ] (X : Over (Spec (.of κ)))
    [EnoughInjectives (SheafOfModules.{u} X.left.ringCatSheaf)]
    (L : SheafOfModules.{u} X.left.ringCatSheaf) [Injective L] :
    Scheme.Modules.eulerChar X L = Module.finrank κ ((ModuleCat.restrictScalars
      (Scheme.structureRingHom X)).obj
        ((SheafOfModules.evaluation X.left.ringCatSheaf (Opposite.op ⊤)).obj L)) := by
  rw [Scheme.Modules.eulerChar, GradedObject.eulerChar, finsum_eq_single _ 0]
  · simp only [ComplexShape.χ, ComplexShape.eulerCharSignsUpNat_χ, pow_zero, Units.val_one]
    exact (_root_.one_mul _).trans (congrArg (fun n : ℕ => (n : ℤ))
      (((ModuleCat.restrictScalars (Scheme.structureRingHom X)).mapIso
        (asIso ((SheafOfModules.evaluation X.left.ringCatSheaf (Opposite.op ⊤)
          ).toRightDerivedZero.app L))).toLinearEquiv.finrank_eq).symm)
  · intro n hn
    obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hn
    have : Subsingleton (Scheme.Modules.cohomology X (m + 1) L) :=
      ModuleCat.subsingleton_of_isZero ((ModuleCat.restrictScalars _).map_isZero
        (Functor.isZero_rightDerived_obj_injective_succ
          (SheafOfModules.evaluation X.left.ringCatSheaf (Opposite.op ⊤)) m L))
    simp only [Module.finrank_zero_of_subsingleton, Nat.cast_zero, mul_zero]

/-- A ring `R` with a bijective `φ : K →+* R` has `dim_K R = 1`. -/
theorem finrank_restrictScalars_of_bijective {K R : Type u} [Field K] [Ring R] (φ : K →+* R)
    (hφ : Function.Bijective φ) :
    Module.finrank K ((ModuleCat.restrictScalars φ).obj (ModuleCat.of R R)) = 1 := by
  let f : K →ₗ[K] (ModuleCat.restrictScalars φ).obj (ModuleCat.of R R) :=
    { toFun := fun c => (φ c : R)
      map_add' := fun a b => map_add φ a b
      map_smul' := fun a b => by
        change φ (a * b) = φ a * φ b
        exact map_mul φ a b }
  rw [← (LinearEquiv.ofBijective f hφ).finrank_eq, Module.finrank_self]

instance isIso_ptPt_hom : IsIso (ptQ ⊗ ptQ).hom := by
  have : IsIso (λ_ ptQ).hom.left := inferInstanceAs (IsIso ((Over.forget _).map (λ_ ptQ).hom))
  rw [← Over.w (λ_ ptQ).hom]
  change IsIso ((λ_ ptQ).hom.left ≫ 𝟙 _)
  infer_instance

/-- `χ(Spec ℚ × Spec ℚ, 𝒪) = 1`. -/
theorem eulerChar_ptPt :
    Scheme.Modules.eulerChar (ptQ ⊗ ptQ) (SheafOfModules.unit (ptQ ⊗ ptQ).left.ringCatSheaf) =
      1 := by
  refine (@eulerChar_of_injective ℚ _ (ptQ ⊗ ptQ) _ _ (injective_ptPt _)).trans ?_
  have : IsIso (ptQ ⊗ ptQ).hom.appTop := inferInstanceAs (IsIso ((ptQ ⊗ ptQ).hom.app ⊤))
  have hb : Function.Bijective (Scheme.structureRingHom (ptQ ⊗ ptQ)) :=
    ConcreteCategory.bijective_of_isIso ((Scheme.ΓSpecIso (.of ℚ)).inv ≫ (ptQ ⊗ ptQ).hom.appTop)
  exact_mod_cast finrank_restrictScalars_of_bijective _ hb

/-- `(Spec ℚ × Spec ℚ) × 𝔾_m ⟶ Spec ℚ × Spec ℚ` is an fppf covering. -/
theorem flatCover_fst_Gm_of (X : Over (Spec (.of ℚ))) :
    Scheme.flatCover (Spec (.of ℚ)) (fst X Gm) := by
  have := surjective_Gm_hom
  have := lfp_Gm
  change Sieve.generate (Presieve.singleton (pullback.fst _ _)) ∈ Scheme.fppfTopology _
  apply Precoverage.generate_mem_toGrothendieck
  rw [Scheme.fppfPrecoverage, Scheme.singleton_mem_precoverage_iff]
  exact ⟨(inferInstance : Surjective (pullback.fst _ _)).surj, inferInstance, inferInstance⟩

/-- The frame of `w g` is the frame of `w` followed by multiplication by `g⁻¹`, i.e.
`ψ_{w g} = ψ_w ∘ (· g)`. -/
theorem gmFrame_act (X : Over (Spec (.of ℚ))) {T : Over (Spec (.of ℚ))} (t : T ⟶ X)
    (w v : {e : T ⟶ X ⊗ Gm // e ≫ fst X Gm = t}) (g : T ⟶ Gm)
    (hv : v.1 ≫ snd X Gm = (w.1 ≫ snd X Gm) * g) :
    (gmFrame X t v).inv ≫ (gmFrame X t w).hom = mulBy (muZeroEquiv T g : Γ(T.left, ⊤)) := by
  rw [gmFrame_inv, gmFrame_hom, Category.assoc, Iso.inv_hom_id_assoc, mulBy_mul, inv_inv, hv,
    muZeroEquiv_mul, ← Units.val_mul, ← Units.val_mul, mul_comm (muZeroEquiv T _),
    mul_inv_cancel_right]

/-- Degenerate witness: the Poincaré biextension of the zero-dimensional abelian varieties
`B = A = Spec ℚ`, with Poincaré sheaf `P = 𝒪` on `B × A ≅ Spec ℚ` (`χ = 1`): the trivial
biextension `W = (B × A) × 𝔾_m`, fppf topology, a lift `(t, g)` framing `t^*𝒪 ≅ 𝒪_T` by
`pullbackUnitIso` and multiplication by the unit `g ∈ 𝔾_m(T) = Γ(T, 𝒪_T)ˣ`.
Catalogue: nt-con-poincar-biextension. -/
noncomputable def poincareBiextensionPoint :
    PoincareBiextension ptQ ptQ (SheafOfModules.unit (ptQ ⊗ ptQ).left.ringCatSheaf) where
  isPoincare := ⟨fun _ => ⟨⊤, trivial, ⟨Scheme.Modules.restrictUnitIso _⟩⟩,
    ⟨Scheme.Modules.pullbackUnitIso _⟩, ⟨Scheme.Modules.pullbackUnitIso _⟩,
    Or.inl eulerChar_ptPt⟩
  biext := trivBiextension ptQ ptQ Gm _ (flatCover_fst_Gm_of _)
  frame t := gmFrame (ptQ ⊗ ptQ) t
  frame_comp h t e := by
    show (Scheme.Modules.pullbackUnitIso (h ≫ t).left).hom ≫
        mulBy ↑(muZeroEquiv _ ((h ≫ e.1) ≫ snd _ Gm))⁻¹ =
      _ ≫ (Scheme.Modules.pullback h.left).map ((Scheme.Modules.pullbackUnitIso t.left).hom ≫
        mulBy ↑(muZeroEquiv _ (e.1 ≫ snd _ Gm))⁻¹) ≫ _
    have hu : (muZeroEquiv _ ((h ≫ e.1) ≫ snd (ptQ ⊗ ptQ) Gm))⁻¹ =
        Units.map h.left.appTop.hom.toMonoidHom (muZeroEquiv _ (e.1 ≫ snd (ptQ ⊗ ptQ) Gm))⁻¹ := by
      exact (congrArg (·⁻¹) ((congrArg (muZeroEquiv _) (Category.assoc h e.1 _)).trans
        (muZeroEquiv_comp h (e.1 ≫ snd _ _)))).trans (map_inv _ _).symm
    rw [hu]
    exact frame_comp_aux h.left t.left _
  frame_act t w v g hv := by
    have H : v.1 ≫ snd (ptQ ⊗ ptQ) Gm = (w.1 ≫ snd (ptQ ⊗ ptQ) Gm) * g :=
      (congrArg (· ≫ snd (ptQ ⊗ ptQ) Gm)
        (hv.trans (lift_act (B := ptQ) (A := ptQ) (G := Gm) w.1 g))).trans (lift_snd _ _)
    rw [mulBy_eq, muZeroEquiv_eq]
    exact gmFrame_act _ t w v g H

end Poincare

end NT.Witnesses.AlgebraicGeometry.AbelianVariety.Biextension
