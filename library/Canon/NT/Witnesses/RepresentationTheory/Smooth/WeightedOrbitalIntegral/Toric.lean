import Canon.RepresentationTheory.Smooth.WeightedOrbitalIntegral.Toric.Sanity
import Mathlib.Algebra.Category.ModuleCat.Sheaf.LocallyFree
import Mathlib.Algebra.Category.ModuleCat.Sheaf.PullbackFree
import Mathlib.Algebra.Homology.ShortComplex.Exact
import Mathlib.CategoryTheory.Filtered.Final
import Mathlib.AlgebraicGeometry.Modules.Tilde
import Mathlib.RingTheory.SimpleModule.InjectiveProjective
import Mathlib.Algebra.Category.ModuleCat.Injective
import Mathlib.RingTheory.KrullDimension.Zero
import Mathlib.Algebra.Category.ModuleCat.Free
import Mathlib.Algebra.Category.ModuleCat.Sheaf.Limits

noncomputable section

open CategoryTheory Limits MonoidalCategory Opposite AlgebraicGeometry CartesianMonoidalCategory
open scoped TensorProduct

namespace NT.Witnesses.RepresentationTheory.Smooth.WeightedOrbitalIntegral.Toric

variable {X Y Z : Scheme.{0}}

/-- The structure sheaf `𝒪_X` as an `𝒪_X`-module. -/
abbrev structureModule (X : Scheme.{0}) : X.Modules :=
  SheafOfModules.unit X.ringCatSheaf

/-- The canonical morphism `𝒪_Y ⟶ h_*𝒪_X`, `h^#` on sections. -/
def unitToPushforward (h : X ⟶ Y) :
    structureModule Y ⟶ (Scheme.Modules.pushforward h).obj (structureModule X) :=
  SheafOfModules.unitToPushforwardObjUnit h.toRingCatSheafHom

/-- The canonical morphism `h^*𝒪_Y ⟶ 𝒪_X`, adjoint to `h^#`. -/
def pullbackUnit (h : X ⟶ Y) :
    (Scheme.Modules.pullback h).obj (structureModule Y) ⟶ structureModule X :=
  ((Scheme.Modules.pullbackPushforwardAdjunction h).homEquiv _ _).symm (unitToPushforward h)

/-- `pullbackUnit` is adjoint to `unitToPushforward`. -/
theorem homEquiv_pullbackUnit (h : X ⟶ Y) :
    (Scheme.Modules.pullbackPushforwardAdjunction h).homEquiv _ _ (pullbackUnit h) =
      unitToPushforward h :=
  Equiv.apply_symm_apply _ _

/-- `h^*𝒪_Y ⟶ 𝒪_X` is an isomorphism. -/
instance isIso_pullbackUnit (h : X ⟶ Y) : IsIso (pullbackUnit h) := by
  have : (TopologicalSpace.Opens.map h.base).Final :=
    Functor.final_of_exists_of_isFiltered _ (fun _ ↦ ⟨⊤, ⟨homOfLE le_top⟩⟩)
      (fun _ _ ↦ ⟨_, 𝟙 _, Subsingleton.elim _ _⟩)
  have : (SheafOfModules.pushforward h.toRingCatSheafHom).IsRightAdjoint :=
    (Scheme.Modules.pullbackPushforwardAdjunction h).isRightAdjoint
  exact SheafOfModules.instIsIsoPullbackObjUnitToUnitOfFinal h.toRingCatSheafHom

/-- `h^*𝒪_Y ⟶ 𝒪_X` is compatible with pullbacks along equal maps. -/
theorem pullbackCongr_pullbackUnit {h h' : X ⟶ Y} (e : h = h') :
    (Scheme.Modules.pullbackCongr e).hom.app (structureModule Y) ≫
      pullbackUnit h' = pullbackUnit h := by
  subst e
  simp [Scheme.Modules.pullbackCongr]

/-- `h^#` is compatible with composition. -/
theorem unitToPushforward_comp (a : X ⟶ Y) (b : Y ⟶ Z) :
    unitToPushforward b ≫ (Scheme.Modules.pushforward b).map (unitToPushforward a) ≫
        (Scheme.Modules.pushforwardComp a b).hom.app (structureModule X) =
      unitToPushforward (a ≫ b) := by
  apply Scheme.Modules.hom_ext
  intro U
  ext x
  rfl

/-- `h^*𝒪_Y ⟶ 𝒪_X` is compatible with the composition of pullbacks. -/
theorem pullbackComp_pullbackUnit (a : X ⟶ Y) (b : Y ⟶ Z) :
    (Scheme.Modules.pullbackComp a b).inv.app (structureModule Z) ≫
        (Scheme.Modules.pullback a).map (pullbackUnit b) ≫ pullbackUnit a =
      pullbackUnit (a ≫ b) := by
  apply ((Scheme.Modules.pullbackPushforwardAdjunction (a ≫ b)).homEquiv _ _).injective
  rw [homEquiv_pullbackUnit, Adjunction.homEquiv_unit, Functor.map_comp, ← Category.assoc,
    ← unit_conjugateEquiv ((Scheme.Modules.pullbackPushforwardAdjunction b).comp
      (Scheme.Modules.pullbackPushforwardAdjunction a)),
    Scheme.Modules.conjugateEquiv_pullbackComp_inv, Category.assoc,
    ← (Scheme.Modules.pushforwardComp a b).hom.naturality, ← Category.assoc,
    ← Adjunction.homEquiv_unit, Adjunction.comp_homEquiv]
  simp only [Equiv.trans_apply]
  rw [Adjunction.homEquiv_naturality_left, homEquiv_pullbackUnit,
    Adjunction.homEquiv_naturality_right, homEquiv_pullbackUnit, Category.assoc,
    unitToPushforward_comp]

/-- The isomorphism `h^*𝒪_Y ≅ 𝒪_X`. -/
abbrev unitIso (h : X ⟶ Y) : (Scheme.Modules.pullback h).obj (structureModule Y) ≅
    structureModule X :=
  asIso (pullbackUnit h)

/-- Pulling back the canonical `f^*𝒪 ≅ g^*𝒪` along `h` gives the canonical one. -/
theorem pullbackIsoComp_unitIso {f g : Y ⟶ X} (h : Z ⟶ Y) :
    Scheme.Modules.pullbackMapIsoComp (L := structureModule X) (unitIso f ≪≫ (unitIso g).symm) h =
      unitIso (h ≫ f) ≪≫ (unitIso (h ≫ g)).symm := by
  ext1
  simp only [Scheme.Modules.pullbackMapIsoComp, Iso.trans_hom, Iso.symm_hom, asIso_hom, asIso_inv,
    Iso.app_hom, Functor.mapIso_hom, Functor.map_comp, Category.assoc]
  rw [← pullbackComp_pullbackUnit h f, IsIso.eq_comp_inv, ← pullbackComp_pullbackUnit h g]
  simp

/-- `pullbackCongr` on `𝒪` is the canonical isomorphism. -/
theorem pullbackCongr_app_unit {f g : Y ⟶ X} (e : f = g) :
    (Scheme.Modules.pullbackCongr e).app (structureModule X) =
      unitIso f ≪≫ (unitIso g).symm := by
  ext1
  simp [← pullbackCongr_pullbackUnit e]

/-- The structure sheaf `𝒪_X` of a `G`-scheme `X` with its trivial linearisation
`a^*𝒪_X ≅ 𝒪_{G × X} ≅ pr₂^*𝒪_X` (helper: the unit of `Pic_G(X)`). -/
def trivialEquivariantLineBundle {S : Scheme.{0}} (G : Over S) [MonObj G] (X : Over S)
    [ModObj G X] : EquivariantLineBundle G X where
  L := structureModule X.left
  isInvertible _ := ⟨⊤, trivial, ⟨Scheme.Modules.restrictUnitIso _⟩⟩
  linearization := unitIso _ ≪≫ (unitIso _).symm
  cocycle := by
    simp only [pullbackIsoComp_unitIso, pullbackCongr_app_unit]
    ext1
    simp

/-- The empty free sheaf `𝒪^{⊕ ∅} = 0`. -/
abbrev zeroModule (X : Scheme.{0}) : X.Modules :=
  SheafOfModules.free (R := X.ringCatSheaf) PEmpty

/-- `𝒪^{⊕ ∅}` is a zero object. -/
theorem isZero_zeroModule (X : Scheme.{0}) : IsZero (zeroModule X) := by
  rw [IsZero.iff_id_eq_zero]
  exact (zeroModule X).freeHomEquiv.injective (funext fun b => b.elim)

/-- `𝒪^{⊕ ∅}` is quasi-coherent of finite type. -/
theorem coherent_zeroModule (X : Scheme.{0}) :
    SheafOfModules.IsQuasicoherent (zeroModule X) ∧ SheafOfModules.IsFiniteType (zeroModule X) := by
  exact ⟨inferInstance, ⟨⟨(SheafOfModules.free.generatingSections PEmpty).localGeneratorsData,
    ⟨fun _ => ⟨inferInstanceAs (Finite PEmpty)⟩⟩⟩⟩⟩

/-- Isomorphic coherent sheaves have the same class in `K(X)`. -/
theorem mk_eq_of_iso {F F' : X.Modules} (e : F ≅ F') (hF hF') :
    Scheme.CoherentKGroup.mk F hF = Scheme.CoherentKGroup.mk F' hF' := by
  have hZ := isZero_zeroModule X
  have hc := coherent_zeroModule X
  have h0 : Scheme.CoherentKGroup.mk (zeroModule X) hc = 0 := by
    have h := Scheme.CoherentKGroup.mk_shortExact (ShortComplex.mk (𝟙 (zeroModule X)) 0
      (Category.id_comp _))
      (ShortComplex.Splitting.ofIsIsoOfIsZero _ (by dsimp; infer_instance) hZ).shortExact hc hc hc
    dsimp only at h
    exact add_eq_left.mp h.symm
  have h := Scheme.CoherentKGroup.mk_shortExact (ShortComplex.mk e.hom (0 : F' ⟶ zeroModule X)
    (by simp)) (ShortComplex.Splitting.ofIsIsoOfIsZero _ (by dsimp; infer_instance) hZ).shortExact
    hF hF' hc
  dsimp only at h
  rw [h, h0, add_zero]

/-- `i^* = i_* = id` on `K(X)` for the identity closed immersion `i = 𝟙_X`. -/
def idKTheoryMaps (X : Scheme.{0}) : Scheme.KTheoryMaps (𝟙 X) where
  pullback := AddMonoidHom.id _
  pushforward := AddMonoidHom.id _
  pullback_mk F hF hF' _ := mk_eq_of_iso ((Scheme.Modules.pullbackId X).app F).symm hF hF'
  pushforward_mk F hF hF' := mk_eq_of_iso ((Scheme.Modules.pushforwardId X).app F).symm hF hF'

/-- `i^* = i_* = id` on `K(𝔾_m)` for the identity closed immersion of the torus
`𝔾_m = Spec ℂ[t, t⁻¹]` over `ℂ` (for `M = A` the map `i_A : Y_A → V` is `𝟙_V`, `Y_A = V`). -/
def torusIdKTheoryMaps : Scheme.KTheoryMaps (𝟙 (splitTorus ℂ ℤ).left) :=
  idKTheoryMaps _

/-- The root datum of `SL₂`: `X^*(A) = Hom(ℤ, ℤ)` with roots `±2`, `X_*(A) = ℤ` with
coroots `±1`. -/
def sl2 : RootPairing Bool ℤ (Module.Dual ℤ ℤ) ℤ where
  toLinearMap := LinearMap.id
  isPerfPair_toLinearMap := LinearMap.IsPerfPair.id
  root := ⟨fun b => if b then 2 • LinearMap.id else -(2 • LinearMap.id), by
    intro a b h
    cases a <;> cases b <;> first | rfl | (have := LinearMap.congr_fun h 1; simp at this)⟩
  coroot := ⟨fun b => if b then 1 else -1, by
    intro a b h
    cases a <;> cases b <;> simp_all⟩
  root_coroot_two i := by cases i <;> rfl
  reflectionPerm _ := Equiv.swap true false
  reflectionPerm_root i j := by
    cases i <;> cases j <;> ext <;> rfl
  reflectionPerm_coroot i j := by
    cases i <;> cases j <;> rfl

@[simp] theorem sl2_root (b : Bool) :
    sl2.root b = if b then 2 • LinearMap.id else -(2 • LinearMap.id) := rfl

@[simp] theorem sl2_coroot (b : Bool) : sl2.coroot b = if b then 1 else -1 := rfl

/-- No root of `SL₂` is a sum of two roots. -/
theorem sl2_root_ne_add (i j k : Bool) : sl2.root k ≠ sl2.root i + sl2.root j := by
  intro h
  have := LinearMap.congr_fun h 1
  cases i <;> cases j <;> cases k <;> simp at this

/-- The base `{α_i}` of `SL₂` (helper; `i = true`: the upper Borel, `false`: the lower one). -/
def sl2Base (i : Bool) : sl2.Base where
  support := {i}
  linearIndepOn_root := by
    simpa only [Finset.coe_singleton] using
      LinearIndepOn.singleton (R := ℤ) (v := sl2.root) (i := i) (sl2.ne_zero i)
  linearIndepOn_coroot := by
    simpa only [Finset.coe_singleton] using
      LinearIndepOn.singleton (R := ℤ) (v := sl2.coroot) (i := i) (sl2.ne_zero' i)
  root_mem_or_neg_mem j := by
    cases i <;> cases j <;>
      simp only [Finset.coe_singleton, Set.image_singleton, sl2_root, ↓reduceIte,
        Bool.false_eq_true] <;>
      first
      | exact Or.inl (AddSubmonoid.subset_closure (Set.mem_singleton _))
      | exact Or.inr (AddSubmonoid.subset_closure (by simp))
  coroot_mem_or_neg_mem j := by
    cases i <;> cases j <;>
      simp only [Finset.coe_singleton, Set.image_singleton, sl2_coroot, ↓reduceIte,
        Bool.false_eq_true] <;>
      first
      | exact Or.inl (AddSubmonoid.subset_closure (Set.mem_singleton _))
      | exact Or.inr (AddSubmonoid.subset_closure (by simp))

/-- The positive roots of `sl2Base i` are `{i}`. -/
theorem sl2Base_isPos_iff (i j : Bool) : (sl2Base i).IsPos j ↔ j = i := by
  let := sl2.indexNeg
  have hi : (sl2Base i).IsPos i := (sl2Base i).isPos_of_mem_support (Finset.mem_singleton_self i)
  have hn : (sl2Base i).IsPos (-i) ↔ ¬ (sl2Base i).IsPos i := RootPairing.Base.IsPos.neg_iff_not _ i
  have hneg : (-i : Bool) = !i := by cases i <;> rfl
  rw [hneg] at hn
  cases i <;> cases j <;> simp_all

/-- Every root set of `SL₂` is closed. -/
theorem sl2_isClosedRootSet (S : Set Bool) : sl2.IsClosedRootSet S :=
  fun i _ j _ k hk => absurd hk (sl2_root_ne_add i j k)

/-- The parabolic root sets of `SL₂` are the nonempty ones. -/
theorem sl2_parabolic_iff (Ψ : Set Bool) :
    (∃ b : sl2.Base, b.IsParabolicRootSet Ψ) ↔ Ψ.Nonempty := by
  constructor
  · rintro ⟨b, -, hb⟩
    let := sl2.indexNeg
    rcases RootPairing.Base.IsPos.or_neg b true with h | h
    · exact ⟨_, hb h⟩
    · exact ⟨_, hb h⟩
  · rintro ⟨i, hi⟩
    refine ⟨sl2Base i, sl2_isClosedRootSet Ψ, fun j hj => ?_⟩
    rw [Set.mem_ofPred_eq, sl2Base_isPos_iff] at hj
    exact hj ▸ hi

/-- `Λ_∅^0 = X^*(Â/Z(Ĝ))` for `SL₂`. -/
abbrev sl2Kernel : Submodule ℤ (ℤ ⧸ Submodule.span ℤ (sl2.coroot '' ∅)) :=
  sl2.leviCorootKernel ∅

/-- The coordinate `Λ_∅^0 ⊆ ℤ ⧸ 0 ≅ ℤ`. -/
def sl2Coord : Module.Dual ℤ sl2Kernel :=
  (Submodule.quotEquivOfEqBot _ (by simp)).toLinearMap ∘ₗ sl2Kernel.subtype

/-- The image `c` of the coroot `α^∨` in `Λ_∅^0`. -/
abbrev sl2c : sl2Kernel := sl2.leviCoroot ∅ true

theorem sl2Coord_c : sl2Coord sl2c = 1 := rfl

theorem sl2_eq_smul_c (k : sl2Kernel) : k = sl2Coord k • sl2c := by
  obtain ⟨n, hn⟩ := Submodule.Quotient.mk_surjective _ k.1
  have hk : sl2Coord k = n := by
    change Submodule.quotEquivOfEqBot _ (by simp) k.1 = n
    rw [← hn]; rfl
  rw [hk]
  ext1
  rw [← hn]
  change _ = n • Submodule.Quotient.mk (1 : ℤ)
  rw [← Submodule.Quotient.mk_smul, smul_eq_mul, mul_one]

/-- `Λ_∅^0 ≅ ℤ` for `SL₂`. -/
def sl2KernelEquiv : sl2Kernel ≃ₗ[ℤ] ℤ where
  toFun := sl2Coord
  map_add' := map_add _
  map_smul' := map_smul _
  invFun n := n • sl2c
  left_inv k := (sl2_eq_smul_c k).symm
  right_inv n := by simp [sl2Coord_c]

instance : Module.Finite ℤ sl2Kernel := Module.Finite.equiv sl2KernelEquiv.symm

instance : Module.Free ℤ sl2Kernel := Module.Free.of_equiv sl2KernelEquiv.symm

theorem sl2_dual_eq (f : Module.Dual ℤ sl2Kernel) : f = f sl2c • sl2Coord := by
  ext k
  conv_lhs => rw [sl2_eq_smul_c k]
  simp [mul_comm]

theorem sl2_leviCoroot_false : sl2.leviCoroot ∅ false = -sl2c := by
  ext1
  simp [sl2c, RootPairing.leviCoroot]

/-- `N_ℝ = X_*(Â/Z(Ĝ))_ℝ` for `SL₂`. -/
abbrev SL2Space : Type := ℝ ⊗[ℤ] Module.Dual ℤ sl2Kernel

/-- `⟨α^∨, -⟩ : N_ℝ → ℝ`. -/
abbrev sl2Pairing : SL2Space →ₗ[ℝ] ℝ :=
  PointedCone.dualPairing (Module.Dual.eval ℤ _ sl2c)

/-- The generator `1 ⊗ coord` of `N_ℝ`. -/
abbrev sl2w : SL2Space := (1 : ℝ) ⊗ₜ sl2Coord

theorem sl2Pairing_tmul (r : ℝ) (f : Module.Dual ℤ sl2Kernel) :
    sl2Pairing (r ⊗ₜ f) = f sl2c * r := by
  simp [PointedCone.dualPairing]

theorem sl2Pairing_w : sl2Pairing sl2w = 1 := by
  rw [sl2Pairing_tmul, sl2Coord_c]; simp

theorem sl2_eq_smul_w (v : SL2Space) : v = sl2Pairing v • sl2w := by
  induction v using TensorProduct.induction_on with
  | zero => simp
  | tmul r f =>
    rw [sl2Pairing_tmul, TensorProduct.smul_tmul', smul_eq_mul, mul_one]
    conv_lhs => rw [sl2_dual_eq f]
    rw [← TensorProduct.smul_tmul, zsmul_eq_mul]
  | add x y hx hy => rw [map_add, add_smul, ← hx, ← hy]

section Ray

variable {V : Type*} [AddCommGroup V] [Module ℝ V] {f : V →ₗ[ℝ] ℝ} {w : V}
  {σ : PointedCone ℝ V}

/-- On a line `V = ℝ w` with coordinate `f`, the half-line `f ≥ 0` is the hull of `w`. -/
theorem ray_eq_hull (hv : ∀ v, v = f v • w) (hw : f w = 1) (hσ : ∀ v, v ∈ σ ↔ 0 ≤ f v) :
    σ = PointedCone.hull ℝ {w} := by
  ext v
  rw [hσ, PointedCone.hull, Submodule.mem_span_singleton]
  constructor
  · intro h
    exact ⟨⟨f v, h⟩, (hv v).symm⟩
  · rintro ⟨a, rfl⟩
    rw [Nonneg.mk_smul, map_smul, hw, smul_eq_mul, mul_one]
    exact a.2

theorem ray_lineal (hv : ∀ v, v = f v • w) (hσ : ∀ v, v ∈ σ ↔ 0 ≤ f v) : σ.lineal = ⊥ := by
  refine (Submodule.eq_bot_iff _).2 fun v hv' => ?_
  rw [PointedCone.mem_lineal, hσ, hσ, map_neg] at hv'
  rw [hv v, le_antisymm (neg_nonneg.1 hv'.2) hv'.1, zero_smul]

theorem ray_le (hv : ∀ v, v = f v • w) (hσ : ∀ v, v ∈ σ ↔ 0 ≤ f v) {τ : PointedCone ℝ V}
    (hτ : τ ≤ σ) : τ = ⊥ ∨ τ = σ := by
  by_cases h : τ = ⊥
  · exact Or.inl h
  obtain ⟨x, hx, hx0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot h
  have hfx : 0 < f x := lt_of_le_of_ne ((hσ x).1 (hτ hx)) fun h0 => hx0 (by rw [hv x, ← h0,
    zero_smul])
  refine Or.inr (le_antisymm hτ fun y hy => ?_)
  have hxy : (f y / f x) • x = y :=
    calc (f y / f x) • x = (f y / f x) • (f x • w) := by rw [← hv x]
    _ = f y • w := by rw [smul_smul, div_mul_cancel₀ _ hfx.ne']
    _ = y := (hv y).symm
  exact hxy ▸ τ.smul_mem (div_nonneg ((hσ y).1 hy) hfx.le) hx

theorem bot_isFaceOf_ray (hv : ∀ v, v = f v • w) (hσ : ∀ v, v ∈ σ ↔ 0 ≤ f v) :
    (⊥ : PointedCone ℝ V).IsFaceOf σ := by
  refine ⟨bot_le, fun {x y a} hx hy ha h => ?_⟩
  rw [Submodule.mem_bot] at h ⊢
  have h1 := congrArg f h
  rw [map_add, map_smul, map_zero, smul_eq_mul] at h1
  have hx' := (hσ x).1 hx
  have hy' := (hσ y).1 hy
  have : f x = 0 := by nlinarith [mul_nonneg ha.le hx']
  rw [hv x, this, zero_smul]

end Ray

theorem sl2_mem_leviWeylCone (Ψ : Set Bool) (v : SL2Space) :
    v ∈ sl2.leviWeylCone ∅ Ψ ↔
      ∀ i ∈ Ψ, 0 ≤ PointedCone.dualPairing (Module.Dual.eval ℤ _ (sl2.leviCoroot ∅ i)) v := by
  simp only [RootPairing.leviWeylCone, PointedCone.mem_dual, Set.forall_mem_image,
    LinearMap.id_apply]

theorem sl2_pairing_false :
    PointedCone.dualPairing (Module.Dual.eval ℤ _ (sl2.leviCoroot ∅ false)) = -sl2Pairing := by
  rw [sl2_leviCoroot_false, map_neg]
  simp [PointedCone.dualPairing, LinearMap.baseChange_neg]

theorem sl2_eq_smul_neg_w (v : SL2Space) : v = (-sl2Pairing) v • (-sl2w) := by
  rw [LinearMap.neg_apply, neg_smul_neg, ← sl2_eq_smul_w]

theorem sl2_neg_pairing_neg_w : (-sl2Pairing) (-sl2w) = 1 := by
  rw [LinearMap.neg_apply, map_neg, neg_neg, sl2Pairing_w]

theorem sl2_mem_pos (v : SL2Space) : v ∈ sl2.leviWeylCone ∅ {true} ↔ 0 ≤ sl2Pairing v := by
  simp [sl2_mem_leviWeylCone]

theorem sl2_mem_neg (v : SL2Space) : v ∈ sl2.leviWeylCone ∅ {false} ↔ 0 ≤ (-sl2Pairing) v := by
  rw [sl2_mem_leviWeylCone, ← sl2_pairing_false]
  simp

theorem sl2_leviWeylCone_univ : sl2.leviWeylCone ∅ Set.univ = ⊥ := by
  refine (Submodule.eq_bot_iff _).2 fun v hv => ?_
  rw [sl2_mem_leviWeylCone] at hv
  have h1 := hv true trivial
  have h2 := hv false trivial
  rw [sl2_pairing_false, LinearMap.neg_apply] at h2
  rw [sl2_eq_smul_w v, le_antisymm (neg_nonneg.1 h2) h1, zero_smul]

theorem sl2_pos_inf_neg : sl2.leviWeylCone ∅ {true} ⊓ sl2.leviWeylCone ∅ {false} = ⊥ := by
  rw [← sl2_leviWeylCone_univ]
  ext v
  simp only [Submodule.mem_inf, sl2_mem_leviWeylCone, Set.mem_singleton_iff, forall_eq,
    Set.mem_univ, forall_const]
  constructor
  · rintro ⟨h1, h2⟩ i
    cases i <;> assumption
  · intro h
    exact ⟨h true, h false⟩

theorem sl2_neg_inf_pos : sl2.leviWeylCone ∅ {false} ⊓ sl2.leviWeylCone ∅ {true} = ⊥ := by
  rw [inf_comm, sl2_pos_inf_neg]

theorem sl2_bot_isFaceOf (σ : PointedCone ℝ SL2Space)
    (hσ : σ = sl2.leviWeylCone ∅ {true} ∨ σ = sl2.leviWeylCone ∅ {false} ∨ σ = ⊥) :
    (⊥ : PointedCone ℝ SL2Space).IsFaceOf σ := by
  rcases hσ with rfl | rfl | rfl
  · exact bot_isFaceOf_ray sl2_eq_smul_w sl2_mem_pos
  · exact bot_isFaceOf_ray sl2_eq_smul_neg_w sl2_mem_neg
  · exact .refl _

open Classical in
/-- The Weyl fan of `SL₂` (`M = A`, `L = ∅`): in `X_*(Â/Z(Ĝ))_ℝ ≅ ℝ` the cones `σ_B = ℝ_{≥0}`,
`σ_{B̄} = ℝ_{≤0}` of the two Borel subgroups and the vertex `σ_G = {0}`; its toric variety is
`V = ℙ¹`. -/
def sl2WeylFan : sl2.LeviWeylFan ∅ where
  cones := {sl2.leviWeylCone ∅ {true}, sl2.leviWeylCone ∅ {false}, ⊥}
  nonempty := ⟨⊥, by simp⟩
  isStronglyConvexPolyhedral σ hσ := by
    simp only [Finset.mem_insert, Finset.mem_singleton] at hσ
    rcases hσ with rfl | rfl | rfl
    · refine ⟨⟨{sl2Coord}, ?_⟩, ray_lineal sl2_eq_smul_w sl2_mem_pos⟩
      rw [Finset.coe_singleton, Set.image_singleton]
      exact ray_eq_hull sl2_eq_smul_w sl2Pairing_w sl2_mem_pos
    · refine ⟨⟨{-sl2Coord}, ?_⟩, ray_lineal sl2_eq_smul_neg_w sl2_mem_neg⟩
      rw [Finset.coe_singleton, Set.image_singleton, TensorProduct.tmul_neg]
      exact ray_eq_hull sl2_eq_smul_neg_w sl2_neg_pairing_neg_w sl2_mem_neg
    · refine ⟨⟨∅, ?_⟩, ?_⟩
      · refine (Submodule.span_eq_bot.2 fun x hx => ?_).symm
        simp at hx
      · exact (Submodule.eq_bot_iff _).2 fun v hv => (Submodule.mem_bot _).1
          (PointedCone.mem_lineal.1 hv).1
  isFaceOf_mem σ hσ τ hτ := by
    simp only [Finset.mem_insert, Finset.mem_singleton] at hσ ⊢
    rcases hσ with rfl | rfl | rfl
    · rcases ray_le sl2_eq_smul_w sl2_mem_pos hτ.le with rfl | rfl <;> simp
    · rcases ray_le sl2_eq_smul_neg_w sl2_mem_neg hτ.le with rfl | rfl <;> simp
    · exact Or.inr (Or.inr (le_bot_iff.1 hτ.le))
  inf_isFaceOf σ hσ τ hτ := by
    simp only [Finset.mem_insert, Finset.mem_singleton] at hσ hτ
    rcases hσ with rfl | rfl | rfl <;> rcases hτ with rfl | rfl | rfl <;>
      simp only [inf_idem, inf_bot_eq, bot_inf_eq, sl2_pos_inf_neg, sl2_neg_inf_pos] <;>
      first
      | exact ⟨.refl _, .refl _⟩
      | exact ⟨sl2_bot_isFaceOf _ (by simp), sl2_bot_isFaceOf _ (by simp)⟩
  cones_eq := by
    ext σ
    simp only [Finset.coe_insert, Finset.coe_singleton, Set.mem_insert_iff,
      Set.mem_singleton_iff, Set.mem_image, Set.mem_ofPred_eq, sl2_parabolic_iff,
      Set.empty_subset, and_true]
    constructor
    · rintro (rfl | rfl | rfl)
      · exact ⟨{true}, Set.singleton_nonempty _, rfl⟩
      · exact ⟨{false}, Set.singleton_nonempty _, rfl⟩
      · exact ⟨Set.univ, Set.univ_nonempty, sl2_leviWeylCone_univ⟩
    · rintro ⟨Ψ, ⟨i, hi⟩, rfl⟩
      by_cases ht : true ∈ Ψ <;> by_cases hf : false ∈ Ψ
      · right; right
        rw [← sl2_leviWeylCone_univ]
        congr 1
        exact Set.eq_univ_of_forall fun j => by cases j <;> assumption
      · left
        congr 1
        exact Set.ext fun j => by cases j <;> simp [ht, hf]
      · right; left
        congr 1
        exact Set.ext fun j => by cases j <;> simp [ht, hf]
      · cases i <;> contradiction

/-- The chart `U_{σ_B}` of `V = ℙ¹` for `SL₂`, `σ_B = ℝ_{≥0}` the cone of the upper Borel. -/
def sl2ChartB : {σ // σ ∈ sl2WeylFan.cones} :=
  ⟨sl2.leviWeylCone ∅ {true}, by simp [sl2WeylFan]⟩

/-- The structure sheaf of the affine chart `U_{σ_B} = Spec ℂ[σ_B^∨ ∩ M] ≅ 𝔸¹` of the Weyl-fan
variety `V = ℙ¹` of `SL₂`, with its trivial linearisation for the action of the torus
`Â/Z(Ĝ) = T_N` on the chart: a torus-equivariant line bundle on an open toric chart of `V`. -/
def sl2ChartTrivialLineBundle :
    @EquivariantLineBundle _ (splitTorus ℂ (Module.Dual ℤ sl2Kernel)) _
      ((sl2WeylFan.chartDiagramOver ℂ).obj sl2ChartB) (sl2WeylFan.chartSmul ℂ sl2ChartB) :=
  @trivialEquivariantLineBundle _ _ _ _ (sl2WeylFan.chartSmul ℂ sl2ChartB)

abbrev CC : CommRingCat.{0} := .of ℂ

/-- Restriction to an open equal to `⊤` is bijective. -/
theorem bijective_map_of_eq_top (M : TopCat.Sheaf (ModuleCat CC) (Spec CC))
    (U : (Spec CC).Opens) (h : U = ⊤) : Function.Bijective (M.obj.map U.leTop.op).hom := by
  subst h
  rw [show (⊤ : (Spec CC).Opens).leTop.op = 𝟙 _ from Subsingleton.elim _ _, M.obj.map_id]
  exact Function.bijective_id

/-- Every `𝒪`-module on `Spec ℂ` is localizing (`D(f)` is `⊤` or `∅`). -/
theorem isLocalizing_specC (M : (Spec CC).Modules) : IsLocalizing (modulesSpecToSheaf.obj M) := by
  intro f
  by_cases hf : f = 0
  · subst hf
    have hs : Subsingleton ((modulesSpecToSheaf.obj M).obj.obj (op (PrimeSpectrum.basicOpen 0))) :=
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
          have : IsUnit (s : ℂ) := isUnit_iff_ne_zero.2 (by rw [← hn]; exact pow_ne_zero _ hf)
          exact this.map _
        surj y := by
          obtain ⟨x, rfl⟩ := hb.2 y
          exact ⟨(x, 1), one_smul _ _⟩
        exists_of_eq h := ⟨1, by rw [hb.1 h]⟩ }

/-- `Γ(M)^~ ⟶ M` is an isomorphism on `Spec ℂ`. -/
instance isIso_fromTildeΓ_specC (M : (Spec CC).Modules) :
    IsIso (Scheme.Modules.fromTildeΓ (R := CC) M) :=
  (isIso_fromTildeΓ_iff_isLocalizing M).2 (isLocalizing_specC M)

/-- The counit of `tilde ⊣ Γ` is an isomorphism on `Spec ℂ`. -/
instance isIso_counit_specC : IsIso (tilde.adjunction (R := CC)).counit := by
  rw [NatTrans.isIso_iff_isIso_app]
  intro M
  exact inferInstanceAs (IsIso (Scheme.Modules.fromTildeΓ (R := CC) M))

/-- The unit of `tilde ⊣ Γ`. -/
instance isIso_unit_specC : IsIso (tilde.adjunction (R := CC)).unit := by
  dsimp [tilde.adjunction]; infer_instance

/-- `Γ : (Spec ℂ).Modules ≌ ModuleCat ℂ`. -/
def specEquiv : (Spec CC).Modules ≌ ModuleCat CC :=
  (tilde.adjunction (R := CC)).toEquivalence.symm

/-- Every `ℂ`-vector space is injective. -/
theorem injective_moduleCat (N : ModuleCat CC) : Injective N :=
  Module.injective_object_of_injective_module (R := CC) (M := N)
    (inj := Module.injective_of_isSemisimpleRing _ _)

/-- Every `𝒪`-module on `Spec ℂ` is injective. -/
instance injective_specC (M : (Spec CC).Modules) : Injective M := by
  have := injective_moduleCat (specEquiv.functor.obj M)
  exact (specEquiv.map_injective_iff M).1 this

/-- An open of `Spec ℂ` containing a point is `⊤`. -/
theorem eq_top_of_mem {U : (Spec CC).Opens} (p : Spec CC) (hp : p ∈ U) : U = ⊤ :=
  eq_top_iff.2 fun q _ => by
    rwa [show q = p from Subsingleton.elim (α := PrimeSpectrum ℂ) _ _]

/-- Restriction along `Spec ℂ ≅ ⊤` undoes `M ↦ M.over ⊤`. -/
def overTopIso : SheafOfModules.overFunctor (Spec CC).ringCatSheaf ⊤ ⋙
    (Scheme.Modules.overEquiv ⊤).functor ⋙ Scheme.Modules.restrictFunctor (Spec CC).topIso.inv ≅
      𝟭 _ :=
  (Functor.associator _ _ _).symm ≪≫
    Functor.isoWhiskerRight (Scheme.Modules.overFunctorEquiv _) _ ≪≫
    (Scheme.Modules.restrictFunctorComp _ _).symm ≪≫
    Scheme.Modules.restrictFunctorCongr (Scheme.toIso_inv_ι _) ≪≫
    Scheme.Modules.restrictFunctorId

/-- Generating sections of `M.over ⊤` give generating sections of `M`. -/
theorem exists_generatingSections_of_over (M : SheafOfModules.{0} (Spec CC).ringCatSheaf)
    (U : (Spec CC).Opens) (hU : U = ⊤) (g : (M.over U).GeneratingSections) [Finite g.I] :
    ∃ σ : SheafOfModules.GeneratingSections M, Finite σ.I := by
  subst hU
  let Fn : SheafOfModules.{0} ((Spec CC).ringCatSheaf.over ⊤) ⥤
      SheafOfModules.{0} (Spec CC).ringCatSheaf := (Scheme.Modules.overEquiv ⊤).functor ⋙
    Scheme.Modules.restrictFunctor (Spec CC).topIso.inv
  have : PreservesColimitsOfSize.{0, 0}
      (Scheme.Modules.restrictFunctor (Spec CC).topIso.inv) := inferInstance
  have : PreservesColimitsOfSize.{0, 0} (Scheme.Modules.overEquiv (⊤ : (Spec CC).Opens)).functor :=
    inferInstance
  have : PreservesColimitsOfSize.{0, 0} Fn := by
    exact Limits.comp_preservesColimits (Scheme.Modules.overEquiv ⊤).functor
      (Scheme.Modules.restrictFunctor (Spec CC).topIso.inv)
  let g' := g.map Fn (Scheme.Modules.restrictUnitIso _).symm
  let e : Fn.obj (M.over ⊤) ≅ M := overTopIso.app M
  let e' : @Iso (SheafOfModules.{0} (Spec CC).ringCatSheaf) _ (Fn.obj (M.over ⊤)) M :=
    ⟨e.hom, e.inv, e.hom_inv_id, e.inv_hom_id⟩
  exact ⟨g'.ofEpi e'.hom, inferInstanceAs (Finite g.I)⟩

/-- An `𝒪`-module of finite type on `Spec ℂ` has finitely many generating sections. -/
theorem exists_generatingSections (M : SheafOfModules.{0} (Spec CC).ringCatSheaf)
    [SheafOfModules.IsFiniteType M] :
    ∃ σ : SheafOfModules.GeneratingSections M, Finite σ.I := by
  obtain ⟨σ, hσ⟩ := SheafOfModules.IsFiniteType.exists_localGeneratorsData M
  have hcov := σ.coversTop
  rw [Opens.coversTop_iff] at hcov
  let p : Spec CC := default
  have : p ∈ iSup σ.X := hcov ▸ trivial
  obtain ⟨i, hi⟩ := TopologicalSpace.Opens.mem_iSup.1 this
  have hU := eq_top_of_mem p hi
  have hg : (σ.generators i).IsFiniteType := hσ.isFiniteType i
  exact exists_generatingSections_of_over M _ hU (σ.generators i)

/-- `Γ(Spec ℂ, F)` is finite-dimensional for `F` of finite type. -/
theorem finite_Γ (M : SheafOfModules.{0} (Spec CC).ringCatSheaf) [SheafOfModules.IsFiniteType M] :
    Module.Finite CC ((moduleSpecΓFunctor (R := CC)).obj M) := by
  obtain ⟨σ, hI⟩ := exists_generatingSections M
  let e : (moduleSpecΓFunctor (R := CC)).obj (SheafOfModules.free σ.I) ≅
      ModuleCat.of CC (σ.I →₀ CC) :=
    (moduleSpecΓFunctor (R := CC)).mapIso (tildeFinsupp σ.I).symm ≪≫ (tilde.isoTop _).symm
  have hπ : Epi (C := (Spec CC).Modules) σ.π := σ.epi
  have hepi : Epi ((moduleSpecΓFunctor (R := CC)).map σ.π) :=
    specEquiv.functor.map_epi σ.π
  have surj := (ModuleCat.epi_iff_surjective _).1 hepi
  exact Module.Finite.of_surjective (((moduleSpecΓFunctor (R := CC)).map σ.π).hom ∘ₗ e.inv.hom)
    (surj.comp (ConcreteCategory.bijective_of_isIso e.inv).2)

/-- `Spec ℂ` over itself (helper: the point `P`). -/
abbrev pointOverC : Over (Spec (.of ℂ)) := Over.mk (𝟙 (Spec (.of ℂ)))

/-- `𝒪`-modules on `Spec ℂ` have enough injectives (every object is injective). -/
instance enoughInjectives_pointOverC :
    EnoughInjectives (SheafOfModules.{0} pointOverC.left.ringCatSheaf) where
  presentation M := ⟨{ J := M, injective := injective_specC M, f := 𝟙 M }⟩

/-- The `ℂ`-module `Γ(Spec ℂ, F)` of `EulerCharHom` is `moduleSpecΓFunctor`. -/
theorem evaluation_restrictScalars_eq (F : pointOverC.left.Modules) :
    (ModuleCat.restrictScalars (((Scheme.ΓSpecIso (.of ℂ)).inv ≫ pointOverC.hom.appTop).hom :
        ℂ →+* pointOverC.left.ringCatSheaf.obj.obj (op ⊤))).obj
        ((SheafOfModules.evaluation pointOverC.left.ringCatSheaf (op ⊤)).obj F) =
      (moduleSpecΓFunctor (R := CC)).obj F := rfl

/-- `dim_ℂ Γ(Spec ℂ, F)`. -/
def dimΓ (F : pointOverC.left.Modules) : ℤ :=
  Module.finrank ℂ ((moduleSpecΓFunctor (R := CC)).obj F)

/-- `dim_ℂ Γ` is additive on short exact sequences of finite type. -/
theorem dimΓ_shortExact (T : ShortComplex pointOverC.left.Modules) (hT : T.ShortExact)
    (h₁ : SheafOfModules.IsFiniteType T.X₁) (h₃ : SheafOfModules.IsFiniteType T.X₃) :
    dimΓ T.X₂ = dimΓ T.X₁ + dimΓ T.X₃ := by
  have hT' := hT.map_of_exact specEquiv.functor
  have : Module.Finite CC (T.map specEquiv.functor).X₁ := finite_Γ T.X₁
  have : Module.Finite CC (T.map specEquiv.functor).X₃ := finite_Γ T.X₃
  have := ModuleCat.free_shortExact_finrank_add hT' rfl rfl
  simp only [dimΓ]
  exact_mod_cast this

/-- `[F] ↦ dim_ℂ Γ(F)` on `K(Spec ℂ)`. -/
def dimΓHom : pointOverC.left.CoherentKGroup →+ ℤ :=
  QuotientAddGroup.lift _ (FreeAbelianGroup.lift fun F => dimΓ F.1) <| by
    rw [AddSubgroup.closure_le]
    rintro x ⟨T, h₁, h₂, h₃, hT, rfl⟩
    simp [dimΓ_shortExact T hT h₁.2 h₃.2]

/-- The Euler characteristic `E_P : K(P) → ℤ` of the point `P = Spec ℂ` over `ℂ`:
`E_P[F] = Σ_n (-1)^n dim_ℂ Hⁿ(P, F) = dim_ℂ Γ(P, F)`, since every `𝒪_P`-module is injective
(`(Spec ℂ).Modules ≌ ModuleCat ℂ`), so `Hⁿ = 0` for `n > 0` and `H⁰ = Γ`; coherent `F` have
finite-dimensional `Γ`, and `dim_ℂ Γ` is additive on short exact sequences. -/
def pointEulerCharHom : Scheme.EulerCharHom (Over.mk (𝟙 (Spec (.of ℂ)))) where
  toHom := dimΓHom
  map_mk F hF := by
    let : (SheafOfModules.evaluation pointOverC.left.ringCatSheaf (op ⊤)).Additive :=
      inferInstanceAs (SheafOfModules.forget _ ⋙ PresheafOfModules.evaluation _ (op ⊤)).Additive
    have hI : Injective (C := SheafOfModules.{0} pointOverC.left.ringCatSheaf) F :=
      injective_specC F
    rw [GradedObject.eulerChar_eq_sum_finSet_of_finrankSupport_subset _ _ {0}]
    · simp only [Finset.sum_singleton]
      let F' : SheafOfModules.{0} pointOverC.left.ringCatSheaf := F
      have hiso : IsIso ((SheafOfModules.evaluation pointOverC.left.ringCatSheaf (op ⊤)
          ).toRightDerivedZero.app F') :=
        instIsIsoAppToRightDerivedZeroOfInjective _ _
      let e := (ModuleCat.restrictScalars (((Scheme.ΓSpecIso (.of ℂ)).inv ≫
        pointOverC.hom.appTop).hom : ℂ →+* pointOverC.left.ringCatSheaf.obj.obj (op ⊤))).mapIso
        (@asIso _ _ _ _ _ hiso)
      rw [← e.toLinearEquiv.finrank_eq]
      change dimΓ F = 1 * dimΓ F
      rw [one_mul]
    · intro i hi
      obtain _ | n := i
      · simp
      · refine absurd ?_ hi
        let φ := (((Scheme.ΓSpecIso (.of ℂ)).inv ≫ pointOverC.hom.appTop).hom :
          ℂ →+* pointOverC.left.ringCatSheaf.obj.obj (op ⊤))
        have hz := (SheafOfModules.evaluation pointOverC.left.ringCatSheaf (op ⊤)
          ).isZero_rightDerived_obj_injective_succ n F
        have : Subsingleton ((ModuleCat.restrictScalars φ).obj
            (((SheafOfModules.evaluation pointOverC.left.ringCatSheaf (op ⊤)).rightDerived
              (n + 1)).obj F)) := by
          have h0 := ModuleCat.subsingleton_of_isZero hz
          exact h0
        exact Module.finrank_zero_of_subsingleton

/-- The dual numbers `ℂ[ε] = ℂ[t]/(t²)`. -/
abbrev CE : CommRingCat.{0} := .of (DualNumber ℂ)

/-- Every element of `ℂ[ε]` is a unit or nilpotent. -/
theorem isUnit_or_isNilpotent_CE (f : CE) : IsUnit f ∨ IsNilpotent f := by
  by_cases h : TrivSqZeroExt.fst (f : DualNumber ℂ) = 0
  · refine Or.inr ⟨2, ?_⟩
    ext <;> simp [pow_two, h]
  · exact Or.inl (TrivSqZeroExt.isUnit_iff_isUnit_fst.2 (isUnit_iff_ne_zero.2 h))

/-- `Spec ℂ[ε]` has one point. -/
instance subsingleton_specCE : Subsingleton (PrimeSpectrum CE) := by
  have key : ∀ p q : PrimeSpectrum CE, p.asIdeal ≤ q.asIdeal := fun p q x hx => by
    rcases isUnit_or_isNilpotent_CE x with hu | ⟨n, hn⟩
    · exact absurd (Ideal.eq_top_of_isUnit_mem _ hx hu) p.2.ne_top
    · exact q.2.mem_of_pow_mem n (hn ▸ q.asIdeal.zero_mem)
  exact ⟨fun p q => PrimeSpectrum.ext (le_antisymm (key p q) (key q p))⟩

/-- Restriction to an open equal to `⊤` is bijective. -/
theorem bijective_map_of_eq_top_CE (M : TopCat.Sheaf (ModuleCat CE) (Spec CE))
    (U : (Spec CE).Opens) (h : U = ⊤) : Function.Bijective (M.obj.map U.leTop.op).hom := by
  subst h
  rw [show (⊤ : (Spec CE).Opens).leTop.op = 𝟙 _ from Subsingleton.elim _ _, M.obj.map_id]
  exact Function.bijective_id

/-- Every `𝒪`-module on `Spec ℂ[ε]` is localizing (`D(f)` is `⊤` or `∅`). -/
theorem isLocalizing_specCE (M : (Spec CE).Modules) :
    IsLocalizing (modulesSpecToSheaf.obj M) := by
  intro f
  rcases isUnit_or_isNilpotent_CE f with hf | hf
  · have hb := bijective_map_of_eq_top_CE (modulesSpecToSheaf.obj M) _
      (top_unique fun p _ => (PrimeSpectrum.mem_basicOpen _ _).2 fun h =>
        p.2.ne_top (Ideal.eq_top_of_isUnit_mem _ h hf))
    exact
      { map_units s := by
          obtain ⟨n, hn⟩ := s.2
          have : IsUnit (s : CE) := by rw [← hn]; exact hf.pow n
          exact this.map _
        surj y := by
          obtain ⟨x, rfl⟩ := hb.2 y
          exact ⟨(x, 1), one_smul _ _⟩
        exists_of_eq h := ⟨1, by rw [hb.1 h]⟩ }
  · obtain ⟨n, hn⟩ := hf
    have hs : Subsingleton
        ((modulesSpecToSheaf.obj M).obj.obj (op (PrimeSpectrum.basicOpen f))) :=
      ((modulesSpecToSheaf.obj M).isTerminalOfEqEmpty
        ((PrimeSpectrum.basicOpen_eq_bot_iff f).2 ⟨n, hn⟩)).isZero
        |> ModuleCat.subsingleton_of_isZero
    exact
      { map_units _ := isUnit_of_subsingleton _
        surj y := ⟨(0, 1), Subsingleton.elim _ _⟩
        exists_of_eq _ := ⟨⟨f ^ n, n, rfl⟩, by
          simp only [Submonoid.smul_def, hn, zero_smul]⟩ }

/-- The counit of `tilde ⊣ Γ` is an isomorphism on `Spec ℂ[ε]`. -/
instance isIso_counit_specCE : IsIso (tilde.adjunction (R := CE)).counit := by
  rw [NatTrans.isIso_iff_isIso_app]
  intro M
  exact (isIso_fromTildeΓ_iff_isLocalizing M).2 (isLocalizing_specCE M)

/-- The unit of `tilde ⊣ Γ` on `Spec ℂ[ε]`. -/
instance isIso_unit_specCE : IsIso (tilde.adjunction (R := CE)).unit := by
  dsimp [tilde.adjunction]; infer_instance

/-- `Γ : (Spec ℂ[ε]).Modules ≌ ModuleCat ℂ[ε]`. -/
def specCEEquiv : (Spec CE).Modules ≌ ModuleCat CE :=
  (tilde.adjunction (R := CE)).toEquivalence.symm

/-- An open of `Spec ℂ[ε]` containing a point is `⊤`. -/
theorem eq_top_of_mem_CE {U : (Spec CE).Opens} (p : Spec CE) (hp : p ∈ U) : U = ⊤ :=
  eq_top_iff.2 fun q _ => by
    rwa [show q = p from Subsingleton.elim (α := PrimeSpectrum CE) _ _]

/-- Restriction along `Spec ℂ[ε] ≅ ⊤` undoes `M ↦ M.over ⊤`. -/
def overTopIsoCE : SheafOfModules.overFunctor (Spec CE).ringCatSheaf ⊤ ⋙
    (Scheme.Modules.overEquiv ⊤).functor ⋙ Scheme.Modules.restrictFunctor (Spec CE).topIso.inv ≅
      𝟭 _ :=
  (Functor.associator _ _ _).symm ≪≫
    Functor.isoWhiskerRight (Scheme.Modules.overFunctorEquiv _) _ ≪≫
    (Scheme.Modules.restrictFunctorComp _ _).symm ≪≫
    Scheme.Modules.restrictFunctorCongr (Scheme.toIso_inv_ι _) ≪≫
    Scheme.Modules.restrictFunctorId

/-- Generating sections of `M.over ⊤` give generating sections of `M`. -/
theorem exists_generatingSections_of_over_CE (M : SheafOfModules.{0} (Spec CE).ringCatSheaf)
    (U : (Spec CE).Opens) (hU : U = ⊤) (g : (M.over U).GeneratingSections) [Finite g.I] :
    ∃ σ : SheafOfModules.GeneratingSections M, Finite σ.I := by
  subst hU
  let Fn : SheafOfModules.{0} ((Spec CE).ringCatSheaf.over ⊤) ⥤
      SheafOfModules.{0} (Spec CE).ringCatSheaf := (Scheme.Modules.overEquiv ⊤).functor ⋙
    Scheme.Modules.restrictFunctor (Spec CE).topIso.inv
  have : PreservesColimitsOfSize.{0, 0}
      (Scheme.Modules.restrictFunctor (Spec CE).topIso.inv) := inferInstance
  have : PreservesColimitsOfSize.{0, 0} (Scheme.Modules.overEquiv (⊤ : (Spec CE).Opens)).functor :=
    inferInstance
  have : PreservesColimitsOfSize.{0, 0} Fn := by
    exact Limits.comp_preservesColimits (Scheme.Modules.overEquiv ⊤).functor
      (Scheme.Modules.restrictFunctor (Spec CE).topIso.inv)
  let g' := g.map Fn (Scheme.Modules.restrictUnitIso _).symm
  let e : Fn.obj (M.over ⊤) ≅ M := overTopIsoCE.app M
  let e' : @Iso (SheafOfModules.{0} (Spec CE).ringCatSheaf) _ (Fn.obj (M.over ⊤)) M :=
    ⟨e.hom, e.inv, e.hom_inv_id, e.inv_hom_id⟩
  exact ⟨g'.ofEpi e'.hom, inferInstanceAs (Finite g.I)⟩

/-- An `𝒪`-module of finite type on `Spec ℂ[ε]` has finitely many generating sections. -/
theorem exists_generatingSections_CE (M : SheafOfModules.{0} (Spec CE).ringCatSheaf)
    [SheafOfModules.IsFiniteType M] :
    ∃ σ : SheafOfModules.GeneratingSections M, Finite σ.I := by
  obtain ⟨σ, hσ⟩ := SheafOfModules.IsFiniteType.exists_localGeneratorsData M
  have hcov := σ.coversTop
  rw [Opens.coversTop_iff] at hcov
  obtain ⟨p⟩ : Nonempty (Spec CE) := inferInstanceAs (Nonempty (PrimeSpectrum CE))
  have : p ∈ iSup σ.X := hcov ▸ trivial
  obtain ⟨i, hi⟩ := TopologicalSpace.Opens.mem_iSup.1 this
  have hU := eq_top_of_mem_CE p hi
  have hg : (σ.generators i).IsFiniteType := hσ.isFiniteType i
  exact exists_generatingSections_of_over_CE M _ hU (σ.generators i)

/-- `Γ(Spec ℂ[ε], F)` is a finite `ℂ[ε]`-module for `F` of finite type. -/
theorem finite_Γ_CE (M : SheafOfModules.{0} (Spec CE).ringCatSheaf)
    [SheafOfModules.IsFiniteType M] :
    Module.Finite CE ((moduleSpecΓFunctor (R := CE)).obj M) := by
  obtain ⟨σ, hI⟩ := exists_generatingSections_CE M
  let e : (moduleSpecΓFunctor (R := CE)).obj (SheafOfModules.free σ.I) ≅
      ModuleCat.of CE (σ.I →₀ CE) :=
    (moduleSpecΓFunctor (R := CE)).mapIso (tildeFinsupp σ.I).symm ≪≫ (tilde.isoTop _).symm
  have hπ : Epi (C := (Spec CE).Modules) σ.π := σ.epi
  have hepi : Epi ((moduleSpecΓFunctor (R := CE)).map σ.π) :=
    specCEEquiv.functor.map_epi σ.π
  have surj := (ModuleCat.epi_iff_surjective _).1 hepi
  exact Module.Finite.of_surjective (((moduleSpecΓFunctor (R := CE)).map σ.π).hom ∘ₗ e.inv.hom)
    (surj.comp (ConcreteCategory.bijective_of_isIso e.inv).2)

/-- The fat point `Spec ℂ[ε] → Spec ℂ`. -/
abbrev fatPointOverC : Over (Spec (.of ℂ)) :=
  Over.mk (Spec.map (CommRingCat.ofHom (algebraMap ℂ (DualNumber ℂ))))

/-- `𝒪`-modules on `Spec ℂ[ε]` have enough injectives (`≌ ModuleCat ℂ[ε]`). -/
instance enoughInjectives_specCE : EnoughInjectives (SheafOfModules.{0} (Spec CE).ringCatSheaf) :=
  EnoughInjectives.of_equivalence (C := (Spec CE).Modules) specCEEquiv.functor

/-- `𝒪`-modules on the fat point have enough injectives. -/
instance enoughInjectives_fatPointOverC :
    EnoughInjectives (SheafOfModules.{0} fatPointOverC.left.ringCatSheaf) :=
  enoughInjectives_specCE

/-- The structure map `ℂ → Γ(Spec ℂ[ε], 𝒪)` of `EulerCharHom`. -/
abbrev φCE : ℂ →+* fatPointOverC.left.ringCatSheaf.obj.obj (op ⊤) :=
  ((Scheme.ΓSpecIso (.of ℂ)).inv ≫ fatPointOverC.hom.appTop).hom

/-- `φCE` is `ℂ → ℂ[ε] → Γ(Spec ℂ[ε], 𝒪)`. -/
theorem φCE_eq (c : ℂ) :
    φCE c = (Scheme.ΓSpecIso CE).inv.hom (algebraMap ℂ (DualNumber ℂ) c) := by
  have h := Scheme.ΓSpecIso_inv_naturality (CommRingCat.ofHom (algebraMap ℂ (DualNumber ℂ)))
  exact (congrArg (fun g => g.hom c) h).symm

/-- `ℂ` acts on `Γ(Spec ℂ[ε], F)` through `ℂ[ε]`. -/
theorem φCE_smul (F : (Spec CE).Modules) (c : ℂ)
    (m : (SheafOfModules.evaluation.{0} (Spec CE).ringCatSheaf (op ⊤)).obj F) :
    φCE c • m = ((algebraMap ℂ (DualNumber ℂ) c : CE) •
      (show (moduleSpecΓFunctor (R := CE)).obj F from m) :
        (moduleSpecΓFunctor (R := CE)).obj F) := by
  rw [φCE_eq]
  rfl

/-- `Γ(Spec ℂ[ε], F)` as a `ℂ`-vector space, as in `EulerCharHom`. -/
abbrev ΓC (F : (Spec CE).Modules) : ModuleCat ℂ :=
  (ModuleCat.restrictScalars φCE).obj
    ((SheafOfModules.evaluation.{0} (Spec CE).ringCatSheaf (op ⊤)).obj F)

/-- `Γ(Spec ℂ[ε], F)` is finite-dimensional over `ℂ` for `F` of finite type. -/
theorem finite_ΓC (F : (Spec CE).Modules) [SheafOfModules.IsFiniteType F] :
    Module.Finite ℂ (ΓC F) := by
  let : Module CE (ΓC F) := inferInstanceAs (Module CE ((moduleSpecΓFunctor (R := CE)).obj F))
  have : Module.Finite CE (ΓC F) := finite_Γ_CE F
  have : Module.Finite ℂ CE := inferInstanceAs (Module.Finite ℂ (ℂ × ℂ))
  have : IsScalarTower ℂ CE (ΓC F) := ⟨fun c a m => by
    rw [Algebra.smul_def, mul_smul]
    exact (φCE_smul F c _).symm⟩
  exact Module.Finite.trans CE (ΓC F)

/-- `Γ(Spec ℂ[ε], -)` is additive. -/
instance additive_evaluation_CE :
    (SheafOfModules.evaluation.{0} (Spec CE).ringCatSheaf (op ⊤)).Additive :=
  inferInstanceAs (SheafOfModules.forget _ ⋙ PresheafOfModules.evaluation _ (op ⊤)).Additive

/-- `specCEEquiv` on `SheafOfModules`. -/
def specCEEquiv' : SheafOfModules.{0} (Spec CE).ringCatSheaf ≌ ModuleCat CE :=
  specCEEquiv

/-- `Γ(Spec ℂ[ε], -)` carries exact sequences to exact sequences (it is the
equivalence `(Spec ℂ[ε]).Modules ≌ ModuleCat ℂ[ε]` on sections). -/
theorem exact_evaluation_CE {S : ShortComplex (SheafOfModules.{0} (Spec CE).ringCatSheaf)}
    (hS : S.Exact) :
    (S.map (SheafOfModules.evaluation.{0} (Spec CE).ringCatSheaf (op ⊤))).Exact := by
  have h := hS.map specCEEquiv'.functor
  rw [ShortComplex.moduleCat_exact_iff] at h ⊢
  exact h

/-- `RⁿΓ(Spec ℂ[ε], F) = 0` for `n > 0`, since `Γ` is exact. -/
theorem isZero_rightDerived_succ_CE (F : SheafOfModules.{0} (Spec CE).ringCatSheaf) (n : ℕ) :
    IsZero (((SheafOfModules.evaluation.{0} (Spec CE).ringCatSheaf (op ⊤)).rightDerived
      (n + 1)).obj F) := by
  let I := injectiveResolution F
  refine IsZero.of_iso ?_ (I.isoRightDerivedObj _ (n + 1))
  refine (HomologicalComplex.exactAt_iff_isZero_homology _ _).1 ?_
  exact exact_evaluation_CE (I.cocomplex_exactAt_succ n)

/-- `dim_ℂ Γ(Spec ℂ[ε], F)`. -/
def dimΓCE (F : (Spec CE).Modules) : ℤ :=
  Module.finrank ℂ (ΓC F)

/-- `dim_ℂ Γ` is additive on short exact sequences of finite type. -/
theorem dimΓCE_shortExact (T : ShortComplex (Spec CE).Modules) (hT : T.ShortExact)
    (h₁ : SheafOfModules.IsFiniteType T.X₁) (h₃ : SheafOfModules.IsFiniteType T.X₃) :
    dimΓCE T.X₂ = dimΓCE T.X₁ + dimΓCE T.X₃ := by
  let T' : ShortComplex (SheafOfModules.{0} (Spec CE).ringCatSheaf) := T
  have hT'' : T'.ShortExact := hT
  have hT' := hT''.map_of_exact specCEEquiv'.functor
  let G : SheafOfModules.{0} (Spec CE).ringCatSheaf ⥤ ModuleCat ℂ :=
    SheafOfModules.evaluation.{0} (Spec CE).ringCatSheaf (op ⊤) ⋙ ModuleCat.restrictScalars φCE
  have hG : (T'.map G).ShortExact :=
    { exact := by
        have h := hT'.exact
        rw [ShortComplex.moduleCat_exact_iff] at h ⊢
        exact h
      mono_f := (ModuleCat.mono_iff_injective _).2
        ((ModuleCat.mono_iff_injective (T'.map specCEEquiv'.functor).f).1 hT'.mono_f)
      epi_g := (ModuleCat.epi_iff_surjective _).2
        ((ModuleCat.epi_iff_surjective (T'.map specCEEquiv'.functor).g).1 hT'.epi_g) }
  have : Module.Finite ℂ (T'.map G).X₁ := finite_ΓC T.X₁
  have : Module.Finite ℂ (T'.map G).X₃ := finite_ΓC T.X₃
  have := ModuleCat.free_shortExact_finrank_add hG rfl rfl
  simp only [dimΓCE]
  exact_mod_cast this

/-- `[F] ↦ dim_ℂ Γ(F)` on `K(Spec ℂ[ε])`. -/
def dimΓCEHom : fatPointOverC.left.CoherentKGroup →+ ℤ :=
  QuotientAddGroup.lift _ (FreeAbelianGroup.lift fun F => dimΓCE F.1) <| by
    rw [AddSubgroup.closure_le]
    rintro x ⟨T, h₁, h₂, h₃, hT, rfl⟩
    simp [dimΓCE_shortExact T hT h₁.2 h₃.2]

/-- Model: the Euler characteristic `E_P : K(X) → ℤ` of the fat point
`X = Spec ℂ[ε] = Spec ℂ[t]/(t²)` over `ℂ` (a proper, non-reduced `ℂ`-scheme):
`E_P[F] = Σ_n (-1)^n dim_ℂ Hⁿ(X, F) = dim_ℂ Γ(X, F)`. `Γ` is the equivalence
`X.Modules ≌ ModuleCat ℂ[ε]` on sections, hence exact, so `Hⁿ = RⁿΓ = 0` for `n > 0` and
`H⁰ = Γ`; coherent `F` have finite-dimensional `Γ`. E.g. `E_P[𝒪_X] = 2`. -/
def fatPointEulerCharHom : Scheme.EulerCharHom fatPointOverC where
  toHom := dimΓCEHom
  map_mk F hF := by
    let : (SheafOfModules.evaluation.{0} fatPointOverC.left.ringCatSheaf (op ⊤)).Additive :=
      inferInstanceAs (SheafOfModules.forget _ ⋙ PresheafOfModules.evaluation _ (op ⊤)).Additive
    rw [GradedObject.eulerChar_eq_sum_finSet_of_finrankSupport_subset _ _ {0}]
    · simp only [Finset.sum_singleton]
      let F' : SheafOfModules.{0} (Spec CE).ringCatSheaf := F
      let e := (ModuleCat.restrictScalars φCE).mapIso
        (asIso ((SheafOfModules.evaluation.{0} (Spec CE).ringCatSheaf (op ⊤)
          ).toRightDerivedZero.app F'))
      erw [← e.toLinearEquiv.finrank_eq]
      change dimΓCE F = 1 * dimΓCE F
      rw [one_mul]
    · intro i hi
      obtain _ | n := i
      · simp
      · refine absurd ?_ hi
        have hz := isZero_rightDerived_succ_CE (F : SheafOfModules.{0} (Spec CE).ringCatSheaf) n
        have : Subsingleton ((ModuleCat.restrictScalars φCE).obj
            (((SheafOfModules.evaluation.{0} fatPointOverC.left.ringCatSheaf (op ⊤)).rightDerived
              (n + 1)).obj F)) := by
          have h0 := ModuleCat.subsingleton_of_isZero hz
          exact h0
        exact Module.finrank_zero_of_subsingleton (R := ℂ) (M := (ModuleCat.restrictScalars φCE).obj
          (((SheafOfModules.evaluation.{0} fatPointOverC.left.ringCatSheaf (op ⊤)).rightDerived
            (n + 1)).obj F))

/-- The ring `ℂ × ℂ` (helper: `Spec (ℂ × ℂ)` is two reduced points). -/
abbrev CC2 : CommRingCat.{0} := .of (ℂ × ℂ)
/-- The first projection `ℂ × ℂ → ℂ`. -/
abbrev fstHom : CC2 ⟶ CC := CommRingCat.ofHom (RingHom.fst ℂ ℂ)
/-- The closed point `Spec ℂ ↪ Spec (ℂ × ℂ)` cut out by `ker (pr₁) = 0 × ℂ`. -/
abbrev pointι : Spec CC ⟶ Spec CC2 := Spec.map fstHom

/-- `Spec (pr₁)` is a closed immersion (`pr₁` is surjective). -/
instance : IsClosedImmersion pointι := IsClosedImmersion.spec_of_surjective _ Prod.fst_surjective

/-- `Spec (pr₁)` is also an open immersion (`ℂ = (ℂ × ℂ)[(1, 0)⁻¹]`). -/
instance : IsOpenImmersion pointι := by
  let := (RingHom.fst ℂ ℂ).toAlgebra
  exact IsOpenImmersion.of_isLocalization (1, 0)

/-- Finitely many global generating sections give finite type. -/
theorem isFiniteType_of_generatingSections {X : Scheme.{0}} {M : X.Modules}
    (σ : M.GeneratingSections) [Finite σ.I] : SheafOfModules.IsFiniteType M :=
  ⟨⟨σ.localGeneratorsData, ⟨fun _ => ⟨inferInstanceAs (Finite σ.I)⟩⟩⟩⟩

/-- On `Spec R`, `M` with `Γ(M)^~ ≅ M` and `Γ(M)` finite over `R` is coherent. -/
theorem coherent_of_finite {R : CommRingCat.{0}} (N : (Spec R).Modules) [hN0 : IsIso N.fromTildeΓ]
    (hN : Module.Finite R ((moduleSpecΓFunctor (R := R)).obj N)) :
    SheafOfModules.IsQuasicoherent N ∧ SheafOfModules.IsFiniteType N := by
  refine ⟨(isQuasicoherent_iff_isIso_fromTildeΓ N).2 inferInstance, ?_⟩
  obtain ⟨n, f, hf⟩ : ∃ (n : ℕ) (f : (Fin n → R) →ₗ[R] (moduleSpecΓFunctor (R := R)).obj N),
      Function.Surjective f :=
    Module.Finite.exists_fin' R _
  let g : ModuleCat.of R (Fin n →₀ R) ⟶ (moduleSpecΓFunctor (R := R)).obj N :=
    ConcreteCategory.ofHom (C := ModuleCat R)
      (f ∘ₗ (Finsupp.linearEquivFunOnFinite R R (Fin n)).toLinearMap)
  have hg : Epi g := by
    rw [ModuleCat.epi_iff_surjective, ConcreteCategory.hom_ofHom, LinearMap.coe_comp]
    exact hf.comp (Finsupp.linearEquivFunOnFinite R R (Fin n)).surjective
  have h1 : Epi ((tilde.functor R).map g) := (tilde.functor R).map_epi g
  let p : SheafOfModules.free (Fin n) ⟶ N :=
    (tildeFinsupp (Fin n)).inv ≫ (tilde.functor R).map g ≫ N.fromTildeΓ
  obtain ⟨k, hk⟩ := hN0.out
  have i1 : IsIso (C := SheafOfModules (Spec R).ringCatSheaf) N.fromTildeΓ := ⟨⟨k, hk⟩⟩
  have i2 : IsIso (C := SheafOfModules (Spec R).ringCatSheaf) (tildeFinsupp (R := R) (Fin n)).inv :=
    ⟨⟨(tildeFinsupp (Fin n)).hom, Iso.inv_hom_id _, Iso.hom_inv_id _⟩⟩
  have h1' : Epi (C := SheafOfModules (Spec R).ringCatSheaf) ((tilde.functor R).map g) :=
    ⟨fun u v w => h1.left_cancellation u v w⟩
  have : Epi p := epi_comp' (@IsIso.epi_of_iso _ _ _ _ _ i2)
    (epi_comp' h1' (@IsIso.epi_of_iso _ _ _ _ _ i1))
  exact isFiniteType_of_generatingSections (M := N) ⟨Fin n, N.freeHomEquiv p, by simpa using this⟩

/-- Every `𝒪`-module of finite type on `Spec ℂ` is coherent. -/
theorem coherent_specC (G : (Spec CC).Modules) [SheafOfModules.IsFiniteType G] :
    SheafOfModules.IsQuasicoherent G ∧ SheafOfModules.IsFiniteType G :=
  ⟨(isQuasicoherent_iff_isIso_fromTildeΓ G).2 inferInstance, inferInstance⟩

/-- A finite `ℂ`-module is finite over `ℂ × ℂ` via `pr₁`. -/
theorem finite_restrictScalars_fst (M : ModuleCat CC) [hM : Module.Finite CC M] :
    Module.Finite CC2 ((ModuleCat.restrictScalars fstHom.hom).obj M) := by
  obtain ⟨S, hS⟩ := hM.fg_top
  refine ⟨⟨S, eq_top_iff.2 fun x hx0 => ?_⟩⟩
  clear hx0
  have hx : (x : M) ∈ Submodule.span CC (S : Set M) := hS ▸ trivial
  induction hx using Submodule.span_induction with
  | mem y hy => exact Submodule.subset_span hy
  | zero => exact zero_mem _
  | add _ _ _ _ h₁ h₂ => exact add_mem h₁ h₂
  | smul c y _ ih => exact Submodule.smul_mem _ ((c, 0) : ℂ × ℂ) ih

/-- `i_*` of a coherent `𝒪_{Spec ℂ}`-module is coherent on `Spec (ℂ × ℂ)`. -/
theorem coherent_pushforward (G : (Spec CC).Modules) [SheafOfModules.IsFiniteType G] :
    SheafOfModules.IsQuasicoherent ((Scheme.Modules.pushforward pointι).obj G) ∧
      SheafOfModules.IsFiniteType ((Scheme.Modules.pushforward pointι).obj G) := by
  have := isIso_fromTildeΓ_pushforward fstHom G
  refine coherent_of_finite _ ?_
  let e := ((TopCat.Sheaf.forget _ _).mapIso
    ((pushforwardCompModulesSpecToSheafIso fstHom).app G)).app (op ⊤)
  have := finite_Γ G
  have : Module.Finite CC2 ((ModuleCat.restrictScalars fstHom.hom).obj
      ((moduleSpecΓFunctor (R := CC)).obj G)) := finite_restrictScalars_fst _
  exact Module.Finite.equiv (R := CC2) (M := (ModuleCat.restrictScalars fstHom.hom).obj
    ((moduleSpecΓFunctor (R := CC)).obj G)) e.toLinearEquiv.symm

/-- `i_*` preserves short exact sequences (they split on `Spec ℂ`). -/
theorem shortExact_pushforward (T : ShortComplex (Spec CC).Modules) (hT : T.ShortExact) :
    (T.map (Scheme.Modules.pushforward pointι)).ShortExact :=
  ((hT.splittingOfInjective).map (Scheme.Modules.pushforward pointι)).shortExact

/-- `i^*` (restriction to the open point) preserves finite type. -/
theorem isFiniteType_restrict (F : (Spec CC2).Modules) [SheafOfModules.IsFiniteType F] :
    SheafOfModules.IsFiniteType (F.restrict pointι) := by
  obtain ⟨σ, hσ⟩ := SheafOfModules.IsFiniteType.exists_localGeneratorsData F
  have hcov := σ.coversTop
  rw [Opens.coversTop_iff] at hcov
  let p0 : Spec CC := default
  have hp : pointι.base p0 ∈ iSup σ.X := hcov ▸ trivial
  obtain ⟨i, hi⟩ := TopologicalSpace.Opens.mem_iSup.1 hp
  let U : (Spec CC2).Opens := σ.X i
  have H : Set.range pointι.base ⊆ Set.range U.ι.base := by
    rintro _ ⟨z, rfl⟩
    have hz : z = p0 := Subsingleton.elim (α := PrimeSpectrum ℂ) _ _
    rw [Scheme.Opens.range_ι, hz]
    exact hi
  let h' := IsOpenImmersion.lift U.ι pointι H
  have hfac : h' ≫ U.ι = pointι := IsOpenImmersion.lift_fac _ _ _
  have : IsOpenImmersion (h' ≫ U.ι) := hfac ▸ inferInstance
  have : IsOpenImmersion h' := IsOpenImmersion.of_comp h' U.ι
  have hg : (σ.generators i).IsFiniteType := hσ.isFiniteType i
  let Fn : SheafOfModules.{0} ((Spec CC2).ringCatSheaf.over U) ⥤
      SheafOfModules.{0} (Spec CC).ringCatSheaf :=
    (Scheme.Modules.overEquiv U).functor ⋙ Scheme.Modules.restrictFunctor h'
  have : PreservesColimitsOfSize.{0, 0} (Scheme.Modules.restrictFunctor h') := inferInstance
  have : PreservesColimitsOfSize.{0, 0} (Scheme.Modules.overEquiv U).functor := inferInstance
  have : PreservesColimitsOfSize.{0, 0} Fn :=
    Limits.comp_preservesColimits (Scheme.Modules.overEquiv U).functor
      (Scheme.Modules.restrictFunctor h')
  let g' := (σ.generators i).map Fn (Scheme.Modules.restrictUnitIso _).symm
  let e : Fn.obj (F.over U) ≅ F.restrict pointι :=
    (Scheme.Modules.restrictFunctor h').mapIso ((Scheme.Modules.overFunctorEquiv U).app F) ≪≫
      ((Scheme.Modules.restrictFunctorComp h' U.ι).app F).symm ≪≫
      (Scheme.Modules.restrictFunctorCongr hfac).app F
  let e' : @Iso (SheafOfModules.{0} (Spec CC).ringCatSheaf) _ (Fn.obj (F.over U))
      (F.restrict pointι) := ⟨e.hom, e.inv, e.hom_inv_id, e.inv_hom_id⟩
  have : Epi e'.hom := @IsIso.epi_of_iso _ _ _ _ _ (Iso.isIso_hom e')
  exact @isFiniteType_of_generatingSections _ _ (g'.ofEpi e'.hom) hg.finite

/-- `i^*` (restriction to the open point) preserves coherence. -/
theorem coherent_restrict (F : (Spec CC2).Modules)
    (hF : SheafOfModules.IsQuasicoherent F ∧ SheafOfModules.IsFiniteType F) :
    SheafOfModules.IsQuasicoherent (F.restrict pointι) ∧
      SheafOfModules.IsFiniteType (F.restrict pointι) :=
  have := hF.2
  have := isFiniteType_restrict F
  coherent_specC _

/-- Restriction to the open point preserves short exact sequences (sections over
the open `{p}` are left exact, restriction is a left adjoint). -/
theorem shortExact_restrict (T : ShortComplex (Spec CC2).Modules) (hT : T.ShortExact) :
    (T.map (Scheme.Modules.restrictFunctor pointι)).ShortExact := by
  let V := pointι ''ᵁ ⊤
  let E : (Spec CC2).Modules ⥤ Ab :=
    Scheme.Modules.toPresheaf (Spec CC2) ⋙ (evaluation _ Ab).obj (op V)
  have hmono : Mono T.f := hT.mono_f
  have : PreservesFiniteLimits (Scheme.Modules.toPresheaf (Spec CC2)) := inferInstance
  have : PreservesFiniteLimits ((evaluation (Spec CC2).Opensᵒᵖ Ab).obj (op V)) := inferInstance
  have : PreservesFiniteLimits E := comp_preservesFiniteLimits _ _
  have : E.PreservesZeroMorphisms := inferInstance
  have hE : (T.map E).Exact := hT.exact.map_of_mono_of_preservesKernel E hmono inferInstance
  have hinj := (AddCommGrpCat.mono_iff_injective _).1 (E.map_mono T.f)
  rw [ShortComplex.ab_exact_iff] at hE
  have : Epi T.g := hT.epi_g
  have hepi : Epi ((Scheme.Modules.restrictFunctor pointι).map T.g) :=
    (Scheme.Modules.restrictFunctor pointι).map_epi T.g
  refine ShortComplex.ShortExact.mk' ?_ ?_ hepi
  · rw [← ShortComplex.exact_map_iff_of_faithful _ specEquiv.functor,
      ShortComplex.moduleCat_exact_iff]
    exact hE
  · refine specEquiv.functor.mono_of_mono_map ((ModuleCat.mono_iff_injective _).2 ?_)
    exact hinj

/-- `i^* : K(Spec (ℂ × ℂ)) → K(Spec ℂ)`, `[F] ↦ [F|_{p}]`. -/
def kPullback : (Spec CC2).CoherentKGroup →+ (Spec CC).CoherentKGroup :=
  QuotientAddGroup.lift _ (FreeAbelianGroup.lift fun F =>
      Scheme.CoherentKGroup.mk (F.1.restrict pointι) (coherent_restrict F.1 F.2)) <| by
    rw [AddSubgroup.closure_le]
    rintro x ⟨T, h₁, h₂, h₃, hT, rfl⟩
    have h := Scheme.CoherentKGroup.mk_shortExact _ (shortExact_restrict T hT)
      (coherent_restrict _ h₁) (coherent_restrict _ h₂) (coherent_restrict _ h₃)
    simp only [SetLike.mem_coe, AddMonoidHom.mem_ker, map_sub, FreeAbelianGroup.lift_apply_of]
    rw [sub_sub, sub_eq_zero]
    exact h

/-- `i_* : K(Spec ℂ) → K(Spec (ℂ × ℂ))`, `[G] ↦ [i_*G]`. -/
def kPushforward : (Spec CC).CoherentKGroup →+ (Spec CC2).CoherentKGroup :=
  QuotientAddGroup.lift _ (FreeAbelianGroup.lift fun G =>
      have := G.2.2
      Scheme.CoherentKGroup.mk ((Scheme.Modules.pushforward pointι).obj G.1)
        (coherent_pushforward G.1)) <| by
    rw [AddSubgroup.closure_le]
    rintro x ⟨T, h₁, h₂, h₃, hT, rfl⟩
    have := h₁.2
    have := h₂.2
    have := h₃.2
    have h := Scheme.CoherentKGroup.mk_shortExact _ (shortExact_pushforward T hT)
      (coherent_pushforward T.X₁) (coherent_pushforward T.X₂) (coherent_pushforward T.X₃)
    simp only [SetLike.mem_coe, AddMonoidHom.mem_ker, map_sub, FreeAbelianGroup.lift_apply_of]
    rw [sub_sub, sub_eq_zero]
    exact h

/-- Model: the maps `i^*`, `i_*` on `K` for the closed immersion of a point
`i : Spec ℂ ↪ Spec (ℂ × ℂ)` (`pr₁`, a regular target, `i ≠ 𝟙`): `i^*[E] = [i^*E]` (computed as
restriction to the clopen point, exact) and `i_*[F] = [i_*F]` (coherent, exact since every
sequence on `Spec ℂ` splits). -/
def pointKTheoryMaps : Scheme.KTheoryMaps pointι where
  pullback := kPullback
  pushforward := kPushforward
  pullback_mk F _ _ _ :=
    mk_eq_of_iso ((Scheme.Modules.restrictFunctorIsoPullback pointι).app F) _ _
  pushforward_mk _ _ _ := rfl

end NT.Witnesses.RepresentationTheory.Smooth.WeightedOrbitalIntegral.Toric
