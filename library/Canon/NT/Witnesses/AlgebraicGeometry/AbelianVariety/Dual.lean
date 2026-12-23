import Canon.AlgebraicGeometry.AbelianVariety.Dual
import Mathlib.AlgebraicGeometry.PullbackCarrier
import Mathlib.AlgebraicGeometry.Modules.Tilde
import Mathlib.Algebra.Category.ModuleCat.Sheaf.Localization
import Mathlib.RingTheory.Localization.BaseChange
import Mathlib.RingTheory.PicardGroup
import Mathlib.NumberTheory.Zsqrtd.Basic

open CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj
open AlgebraicGeometry

namespace NT.Witnesses.AlgebraicGeometry.AbelianVariety.Dual

/-- In a cartesian monoidal category, `G` is the kernel of the first projection `A ⊗ G ⟶ A`
over a point `e` of `A`, through `g ↦ (e, g)`. -/
theorem isPullback_lift_fst {C : Type*} [Category C] [CartesianMonoidalCategory C] (A G : C)
    (e : 𝟙_ C ⟶ A) : IsPullback (lift (toUnit G ≫ e) (𝟙 G)) (toUnit G) (fst A G) e :=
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

/-- The structure morphism of `𝔾_m` over `Spec ℚ` is surjective: it has the section `η`. -/
theorem surjective_gmRat_hom :
    Surjective (GroupScheme.mu (Spec (.of ℚ)) 0).X.hom := by
  have h : (η[(GroupScheme.mu (Spec (.of ℚ)) 0).X]).left ≫
      (GroupScheme.mu (Spec (.of ℚ)) 0).X.hom = 𝟙 _ := Over.w _
  have : Surjective ((η[(GroupScheme.mu (Spec (.of ℚ)) 0).X]).left ≫
      (GroupScheme.mu (Spec (.of ℚ)) 0).X.hom) := by rw [h]; infer_instance
  exact Surjective.of_comp (f := (η[(GroupScheme.mu (Spec (.of ℚ)) 0).X]).left) _

/-- The split extension `0 → 𝔾_m → 𝔾_m × 𝔾_m → 𝔾_m → 0` over `ℚ`, the zero class of
`Ext¹_ℚ(𝔾_m, 𝔾_m)`: inclusion `g ↦ (1, g)`, projection onto the first factor.
Catalogue: nt-def-ext-1-in-the-category-of-commutative-group-schemes. -/
noncomputable def splitExtensionGmRat :
    GroupScheme.Extension (K := ℚ) (GroupScheme.mu (Spec (.of ℚ)) 0).X
      (GroupScheme.mu (Spec (.of ℚ)) 0).X where
  obj := (GroupScheme.mu (Spec (.of ℚ)) 0).X ⊗ (GroupScheme.mu (Spec (.of ℚ)) 0).X
  incl := lift (toUnit _ ≫ η) (𝟙 _)
  proj := fst _ _
  isPullback := isPullback_lift_fst _ _ _
  surjective := by
    have := surjective_gmRat_hom
    change Surjective (pullback.fst _ _)
    infer_instance
  flat := by
    change Flat (pullback.fst _ _)
    infer_instance

noncomputable section TensorInverseIdeal

universe u

open TensorProduct

/-- The structure sheaf as a module over itself. -/
abbrev unitM (Y : Scheme.{u}) : Y.Modules := SheafOfModules.unit Y.ringCatSheaf

/-- A presheaf map bijective on a basis becomes an isomorphism after sheafification. -/
theorem isIso_sheafification_of_basis {X : Scheme.{u}}
    {P Q : PresheafOfModules.{u} (X.presheaf ⋙ forget₂ CommRingCat RingCat)} (φ : P ⟶ Q)
    (B : X.Opens → Prop) (hB : ∀ (U : X.Opens) (x : X), x ∈ U → ∃ V, B V ∧ x ∈ V ∧ V ≤ U)
    (hφ : ∀ V, B V → Function.Bijective (φ.app (Opposite.op V))) :
    IsIso ((PresheafOfModules.sheafification (𝟙 X.ringCatSheaf.obj)).map φ) := by
  let J := Opens.grothendieckTopology X
  have hW : J.W ((PresheafOfModules.toPresheaf _).map φ) := by
    have : Presheaf.IsLocallyInjective J ((PresheafOfModules.toPresheaf _).map φ) := by
      constructor
      intro U x y h
      rw [Opens.mem_grothendieckTopology]
      intro z hz
      obtain ⟨V, hV, hzV, hVU⟩ := hB _ z hz
      refine ⟨V, homOfLE hVU, ?_, hzV⟩
      apply (hφ V hV).1
      have h1 := PresheafOfModules.naturality_apply φ (homOfLE hVU).op x
      have h2 := PresheafOfModules.naturality_apply φ (homOfLE hVU).op y
      erw [h1, h2]
      exact congrArg _ h
    have : Presheaf.IsLocallySurjective J ((PresheafOfModules.toPresheaf _).map φ) := by
      constructor
      intro U s
      rw [Opens.mem_grothendieckTopology]
      intro z hz
      obtain ⟨V, hV, hzV, hVU⟩ := hB _ z hz
      refine ⟨V, homOfLE hVU, ?_, hzV⟩
      obtain ⟨t, ht⟩ := (hφ V hV).2 (Q.map (homOfLE hVU).op s)
      exact ⟨t, ht⟩
    exact GrothendieckTopology.W_of_isLocallyBijective _ _
  have h := PresheafOfModules.inverseImage_W_toPresheaf_eq_inverseImage_isomorphisms
    (𝟙 X.ringCatSheaf.obj)
  have h3 := congrArg (fun (W : MorphismProperty _) ↦ W φ) h
  have h4 : (MorphismProperty.isomorphisms _).inverseImage
      (PresheafOfModules.sheafification (𝟙 X.ringCatSheaf.obj)) φ := by
    exact h3.mp hW
  exact h4

variable {R : CommRingCat.{u}} (M : ModuleCat.{u} R)

/-- `M → M~(U) ⊗ M~(U)`. -/
def secTensor (U : (Spec R).Opens) :
    M ⊗[R] M →ₗ[R] Γ(tilde M, U) ⊗[Γ(Spec R, U)] Γ(tilde M, U) :=
  TensorProduct.lift
    ((((TensorProduct.mk Γ(Spec R, U) Γ(tilde M, U) Γ(tilde M, U)).restrictScalars₁₂ R R).compl₁₂
      (tilde.toOpen M U).hom (tilde.toOpen M U).hom))

variable (c : M ⊗[R] M)

theorem secTensor_res {U V : (Spec R).Opens} (h : V ≤ U) (x : M ⊗[R] M) :
    (MonoidalCategory.tensorObj (C := PresheafOfModules.{u}
      ((Spec R).presheaf ⋙ forget₂ CommRingCat RingCat)) (tilde M).val (tilde M).val).map
        (homOfLE h).op (secTensor M U x) = secTensor M V x := by
  induction x using TensorProduct.induction_on with
  | zero => rw [map_zero, map_zero]; exact LinearMap.map_zero _
  | tmul m n =>
    simp only [secTensor, TensorProduct.lift.tmul]
    erw [PresheafOfModules.Monoidal.tensorObj_map_tmul]
  | add x y hx hy =>
    rw [map_add, map_add, ← hx, ← hy]; exact LinearMap.map_add _ _ _

/-- `ν : O → M~ ⊗ M~`, `a ↦ a c`. -/
def nu : (unitM (Spec R)).val ⟶ MonoidalCategory.tensorObj (C := PresheafOfModules.{u}
      ((Spec R).presheaf ⋙ forget₂ CommRingCat RingCat)) (tilde M).val (tilde M).val :=
  (PresheafOfModules.unitHomEquiv _).symm
    (PresheafOfModules.sectionsMk (fun U ↦ secTensor M U.unop c)
      (fun _ _ f ↦ secTensor_res M (leOfHom f.unop) c))

theorem nu_app (U : (Spec R).Opens) (a : Γ(Spec R, U)) :
    (nu M c).app (.op U) a = a • secTensor M U c := rfl

/-- `D(f)` as an open of `Spec R`. -/
def bo (f : R) : (Spec R).Opens := PrimeSpectrum.basicOpen f

instance isLocalization_basicOpen (f : R) : IsLocalization.Away f Γ(Spec R, bo f) :=
  StructureSheaf.IsLocalization.to_basicOpen R f

instance isLocalizedModule_toOpen (f : R) :
    IsLocalizedModule (Submonoid.powers f) (tilde.toOpen M (bo f)).hom :=
  inferInstanceAs (IsLocalizedModule.Away f (tilde.toOpen M (PrimeSpectrum.basicOpen f)).hom)

theorem bijective_nu_basicOpen (hc : Function.Bijective fun r : R ↦ r • c) (f : R) :
    Function.Bijective fun a : Γ(Spec R, bo f) ↦ a • secTensor M (bo f) c := by
  let V : (Spec R).Opens := bo f
  let A := Γ(Spec R, V)
  let L := Γ(tilde M, V)
  let t : M →ₗ[R] L := (tilde.toOpen M V).hom
  haveI : IsLocalizedModule (Submonoid.powers f) t := isLocalizedModule_toOpen M f
  let e : L ⊗[A] L ≃ₗ[A] L ⊗[R] L := IsLocalization.moduleTensorEquiv (Submonoid.powers f) A L L
  let g : M ⊗[R] M →ₗ[R] L ⊗[R] L := TensorProduct.map t t
  let φ : R →ₗ[R] M ⊗[R] M := LinearMap.toSpanSingleton R _ c
  let Φ : A →ₗ[R] L ⊗[R] L :=
    IsLocalizedModule.map (Submonoid.powers f) (Algebra.linearMap R A) g φ
  have hΦ : Function.Bijective Φ :=
    ⟨IsLocalizedModule.map_injective (Submonoid.powers f) (Algebra.linearMap R A) g φ hc.1,
      IsLocalizedModule.map_surjective (Submonoid.powers f) (Algebra.linearMap R A) g φ hc.2⟩
  have he : ∀ x, e (secTensor M V x) = g x := by
    intro x
    induction x using TensorProduct.induction_on with
    | zero => simp
    | tmul m n => rfl
    | add x y hx hy => rw [map_add, map_add, hx, hy, map_add]
  let ψ : A →ₗ[R] L ⊗[R] L :=
    (e.toLinearMap.restrictScalars R) ∘ₗ
      (LinearMap.toSpanSingleton A _ (secTensor M V c)).restrictScalars R
  have hψ : ψ = Φ := by
    apply IsLocalizedModule.linearMap_ext (Submonoid.powers f) (Algebra.linearMap R A) g
    rw [IsLocalizedModule.map_comp]
    ext r
    simp [ψ, φ, he, algebraMap_smul]
  have : (fun a : A ↦ a • secTensor M V c) = e.symm ∘ ψ := by
    funext a
    simp [ψ]
  rw [this, hψ]
  exact e.symm.bijective.comp hΦ

theorem basis_spec (U : (Spec R).Opens) (x : Spec R) (hx : x ∈ U) :
    ∃ V, (∃ f, V = bo f) ∧ x ∈ V ∧ V ≤ U := by
  obtain ⟨_, ⟨f, rfl⟩, hxf, hfU⟩ :=
    PrimeSpectrum.isTopologicalBasis_basic_opens.exists_subset_of_mem_open hx U.2
  exact ⟨bo f, ⟨f, rfl⟩, hxf, hfU⟩

/-- `M~ ⊗ M~ ≅ O` when `r ↦ r c` is an isomorphism `R ≅ M ⊗ M`. -/
def tildeSqIso (hc : Function.Bijective fun r : R ↦ r • c) :
    Scheme.Modules.tensorObj (tilde M) (tilde M) ≅ unitM (Spec R) :=
  haveI := isIso_sheafification_of_basis (nu M c) (fun V ↦ ∃ f, V = bo f) basis_spec
    (by rintro V ⟨f, rfl⟩; exact bijective_nu_basicOpen M c hc f)
  (asIso ((PresheafOfModules.sheafification (𝟙 (Spec R).ringCatSheaf.obj)).map (nu M c))).symm ≪≫
    (asIso (PresheafOfModules.sheafificationAdjunction (𝟙 (Spec R).ringCatSheaf.obj)).counit).app
      (unitM (Spec R))

instance : Zsqrtd.Nonsquare 10 := ⟨fun n h ↦ by
  have : n ≤ 4 := by nlinarith
  interval_cases n <;> omega⟩

/-- `ℤ[√10]`. -/
abbrev Z10 : Type := ℤ√((10 : ℕ) : ℤ)

/-- Its fraction field `ℚ(√10)`. -/
abbrev K10 : Type := FractionRing Z10

/-- `√10`. -/
def sq10 : Z10 := ⟨0, 1⟩

theorem sq10_mul_self : sq10 * sq10 = 10 := by decide

/-- The ideal `(2, √10)`, as a submodule of `ℚ(√10)`. -/
def I10 : Submodule Z10 K10 := Submodule.span Z10 {algebraMap Z10 K10 2, algebraMap Z10 K10 sq10}

local notation "ι" => algebraMap Z10 K10

theorem inj10 : Function.Injective ι := IsFractionRing.injective Z10 K10

theorem two_ne : (ι 2 : K10) ≠ 0 := by
  rw [← map_zero ι]; exact inj10.ne (by decide)

theorem mem_I10 {x : K10} : x ∈ I10 ↔ ∃ r t : Z10, ι (r * 2 + t * sq10) = x := by
  rw [I10, Submodule.mem_span_pair]
  simp [Algebra.smul_def, map_add, map_mul]

/-- `(2, √10)⁻¹ = (1, √10 / 2)`. -/
def J10 : Submodule Z10 K10 := Submodule.span Z10 {ι 1, ι sq10 * (ι 2)⁻¹}

theorem mem_J10 {x : K10} : x ∈ J10 ↔ ∃ u v : Z10, ι u + ι v * ι sq10 * (ι 2)⁻¹ = x := by
  rw [J10, Submodule.mem_span_pair]
  refine exists₂_congr fun a b => ?_
  rw [Algebra.smul_def, Algebra.smul_def, map_one, _root_.mul_one, _root_.mul_assoc]

theorem I10_mul_self : I10 * I10 = Submodule.span Z10 {ι 2} := by
  apply le_antisymm
  · refine Submodule.mul_le.2 fun x hx y hy ↦ ?_
    obtain ⟨r, t, rfl⟩ := mem_I10.1 hx
    obtain ⟨r', t', rfl⟩ := mem_I10.1 hy
    refine Submodule.mem_span_singleton.2
      ⟨2 * r * r' + (r * t' + t * r') * sq10 + 5 * t * t', ?_⟩
    rw [Algebra.smul_def, ← map_mul, ← map_mul]
    congr 1
    linear_combination (-(t * t')) * sq10_mul_self
  · rw [Submodule.span_le, Set.singleton_subset_iff]
    show ι 2 ∈ I10 * I10
    have h1 : ι 2 ∈ I10 := Submodule.subset_span (by simp)
    have h2 : ι sq10 ∈ I10 := Submodule.subset_span (by simp)
    have := Submodule.sub_mem _ (Submodule.sub_mem _ (Submodule.mul_mem_mul h2 h2)
      (Submodule.mul_mem_mul h1 h1)) (Submodule.mul_mem_mul h1 h1)
    convert this using 1
    rw [← map_mul, ← map_mul, ← map_sub, ← map_sub, sq10_mul_self]
    norm_num

theorem I10_mul_J10 : I10 * J10 = 1 := by
  rw [Submodule.one_eq_range]
  apply le_antisymm
  · refine Submodule.mul_le.2 fun x hx y hy ↦ ?_
    obtain ⟨r, t, rfl⟩ := mem_I10.1 hx
    obtain ⟨u, v, rfl⟩ := mem_J10.1 hy
    refine ⟨2 * r * u + t * u * sq10 + r * v * sq10 + 5 * t * v, ?_⟩
    have h2 := two_ne
    simp only [Algebra.linearMap_apply]
    field_simp
    simp only [← map_mul, ← map_add, ← map_ofNat ι]
    congr 1
    linear_combination (-(t * v)) * sq10_mul_self
  · rintro _ ⟨a, rfl⟩
    have h1 : ι 2 ∈ I10 := Submodule.subset_span (by simp)
    have h2 : ι sq10 ∈ I10 := Submodule.subset_span (by simp)
    have k1 : ι 1 ∈ J10 := Submodule.subset_span (by simp)
    have k2 : ι sq10 * (ι 2)⁻¹ ∈ J10 := Submodule.subset_span (by simp)
    have := Submodule.smul_mem _ a (Submodule.sub_mem _ (Submodule.mul_mem_mul h2 k2)
      (Submodule.smul_mem _ (2 : Z10) (Submodule.mul_mem_mul h1 k1)))
    convert this using 1
    have h2 := two_ne
    simp only [Algebra.linearMap_apply, Algebra.smul_def]
    field_simp
    rw [← map_pow, ← map_pow, ← map_mul (ι) (2 ^ 3), ← map_sub, ← map_mul]
    congr 1

/-- `(2, √10)` as an invertible submodule of `ℚ(√10)`. -/
def IU : (Submodule Z10 K10)ˣ :=
  ⟨I10, J10, I10_mul_J10, by rw [mul_comm]; exact I10_mul_J10⟩

/-- `R = ℤ[√10]` as a ring object. -/
abbrev R10 : CommRingCat.{0} := CommRingCat.of Z10

/-- The module `(2, √10)`. -/
abbrev M10 : ModuleCat.{0} R10 := ModuleCat.of R10 I10

theorem two_mem : ι 2 ∈ ((IU * IU : (Submodule Z10 K10)ˣ) : Submodule Z10 K10) := by
  rw [Units.val_mul]
  show ι 2 ∈ I10 * I10
  rw [I10_mul_self]
  exact Submodule.mem_span_singleton_self _

/-- The element of `I ⊗ I` corresponding to `2 ∈ I² = (2)`. -/
def c10 : M10 ⊗[R10] M10 := (Submodule.tensorEquivMul IU IU).symm ⟨ι 2, two_mem⟩

theorem c10_bijective : Function.Bijective fun r : R10 ↦ r • c10 := by
  let e := (Submodule.tensorEquivMul IU IU).symm
  have : (fun r : R10 ↦ r • c10) =
      e ∘ fun r : Z10 ↦ r • (⟨ι 2, two_mem⟩ : ((IU * IU : (Submodule Z10 K10)ˣ) :
        Submodule Z10 K10)) := by
    funext r
    change r • e _ = e _
    rw [← map_smul]
  rw [this]
  refine e.bijective.comp ⟨fun r r' h ↦ ?_, fun y ↦ ?_⟩
  · have h' := congrArg Subtype.val h
    simp only [Submodule.coe_smul, Algebra.smul_def, ← map_mul] at h'
    exact mul_right_cancel₀ (two_ne_zero) (inj10 h')
  · obtain ⟨y, hy⟩ := y
    have hy' : y ∈ I10 * I10 := by rwa [Units.val_mul] at hy
    rw [I10_mul_self] at hy'
    obtain ⟨a, rfl⟩ := Submodule.mem_span_singleton.1 hy'
    exact ⟨a, rfl⟩

/-- `x² - 10y² ≠ ±2` (reduce mod `5`): no element of `ℤ[√10]` has norm `±2`. -/
theorem no_norm_two (x y : ℤ) : x * x - 10 * y * y ≠ 2 ∧ x * x - 10 * y * y ≠ -2 := by
  have key : ∀ a b : ZMod 5, a * a - 10 * b * b ≠ 2 ∧ a * a - 10 * b * b ≠ -2 := by decide
  obtain ⟨k1, k2⟩ := key x y
  refine ⟨fun h => k1 ?_, fun h => k2 ?_⟩
  · have := congrArg (Int.cast : ℤ → ZMod 5) h; push_cast at this; exact this
  · have := congrArg (Int.cast : ℤ → ZMod 5) h; push_cast at this; exact this

/-- `(2, √10)` is not principal: it is not isomorphic to `ℤ[√10]` as a module (a generator `z`
would have `N(z) ∣ gcd(4, 10)` and `N(z)` even, so `N(z) = ±2`). -/
theorem not_linearEquiv10 (φ : M10 ≃ₗ[R10] ModuleCat.of R10 R10) : False := by
  have h1 : ι 2 ∈ I10 := Submodule.subset_span (by simp)
  have h2 : ι sq10 ∈ I10 := Submodule.subset_span (by simp)
  let g : M10 := φ.symm 1
  obtain ⟨r, t, hz⟩ := mem_I10.1 g.2
  have hgen : ∀ m : M10, m = φ m • g := fun m => by
    change m = φ m • φ.symm 1
    rw [← map_smul, smul_eq_mul, _root_.mul_one, LinearEquiv.symm_apply_apply]
  have hdiv : ∀ (w : Z10) (hw : ι w ∈ I10), ∃ a : Z10, w = a * (r * 2 + t * sq10) := by
    intro w hw
    refine ⟨φ ⟨ι w, hw⟩, inj10 ?_⟩
    have := congrArg Subtype.val (hgen ⟨ι w, hw⟩)
    rw [Submodule.coe_smul, Algebra.smul_def, ← hz] at this
    rw [map_mul]
    exact this
  obtain ⟨a, ha⟩ := hdiv 2 h1
  obtain ⟨b, hb⟩ := hdiv sq10 h2
  set z := r * 2 + t * sq10 with hzdef
  have hna : (4 : ℤ) = a.norm * z.norm := by
    rw [← Zsqrtd.norm_mul, ← ha]; decide
  have hnb : (-10 : ℤ) = b.norm * z.norm := by
    rw [← Zsqrtd.norm_mul, ← hb]; decide
  have hd : z.norm ∣ 2 := by
    have e4 : z.norm ∣ 4 := ⟨a.norm, by rw [hna, mul_comm]⟩
    have e10 : z.norm ∣ -10 := ⟨b.norm, by rw [hnb, mul_comm]⟩
    have : (2 : ℤ) = -(-10) - 2 * 4 := by norm_num
    rw [this]
    exact dvd_sub (dvd_neg.2 e10) (dvd_mul_of_dvd_right e4 _)
  have hre : z.re = 2 * r.re + 10 * t.im := by
    simp [hzdef, sq10]
    ring
  have hne : z.norm ≠ 0 := by rintro h; rw [h] at hd; norm_num at hd
  have hle : z.norm ≤ 2 := Int.le_of_dvd (by norm_num) hd
  have hle' : -z.norm ≤ 2 := Int.le_of_dvd (by norm_num) (neg_dvd.2 hd)
  have hn : z.norm = z.re * z.re - 10 * z.im * z.im := by
    rw [Zsqrtd.norm_def]; norm_num
  obtain ⟨k1, k2⟩ := no_norm_two z.re z.im
  have hev : (2 : ℤ) ∣ z.norm :=
    ⟨2 * (r.re + 5 * t.im) * (r.re + 5 * t.im) - 5 * z.im * z.im, by rw [hn, hre]; ring⟩
  have h22 : z.norm = 2 ∨ z.norm = -2 := by omega
  rcases h22 with h | h
  · exact k1 (hn ▸ h)
  · exact k2 (hn ▸ h)

/-- `L = (2, √10)~` is a non-trivial line bundle: `L ≇ 𝒪` (`~` is fully faithful, `𝒪 = R~`). -/
theorem not_nonempty_tilde_M10_iso_unit : ¬ Nonempty (tilde M10 ≅ unitM (Spec R10)) := by
  rintro ⟨e⟩
  let e' : M10 ≅ ModuleCat.of R10 R10 :=
    (tilde.fullyFaithfulFunctor (R := R10)).preimageIso (e ≪≫ tildeSelf.symm)
  exact not_linearEquiv10 e'.toLinearEquiv

/-- `L⁻¹ = L` for the invertible sheaf `L = (2, √10)~` on `Spec ℤ[√10]`: `L ⊗ L ≅ 𝒪` because
`(2, √10)² = (2)`. A non-trivial line bundle (`not_nonempty_tilde_M10_iso_unit`) with its inverse.
Catalogue: nt-con-the-sheaf-m-l-p-l-1-on-a-a. -/
noncomputable def tensorInverseIdeal10 : Scheme.Modules.TensorInverse (tilde M10) :=
  ⟨tilde M10, tildeSqIso M10 c10 c10_bijective⟩

end TensorInverseIdeal

end NT.Witnesses.AlgebraicGeometry.AbelianVariety.Dual
