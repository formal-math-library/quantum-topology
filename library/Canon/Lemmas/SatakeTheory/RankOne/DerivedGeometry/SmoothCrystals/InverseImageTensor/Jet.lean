import Canon.Lemmas.SatakeTheory.RankOne.DerivedGeometry.SmoothCrystals.InverseImageTensor.ConnectionAction

/-!
# Jets of sections along a vector field

For an `O`-module `N` and a vector field `v` on an open `V`, pairs of sections over `V ⊓ W` form a
module over the functions on `W` by `a • (m, m') = (a m, a m' + v(a) m)`.  A linear map into this
module is a map `φ` with an operator `D` along `v`, `D (a t) = a D t + v(a) φ t`.

## Main definitions

* `DerivedGeometry.jet`: the module of pairs, with `jetFst`, `jetSnd` and `jetPair`.
-/

universe u

noncomputable section

namespace SatakeTheory.RankOne.DerivedGeometry

open _root_.DerivedGeometry
open AlgebraicGeometry CategoryTheory Limits Opposite TopologicalSpace
open AlgebraicGeometry.Scheme.Modules

attribute [local instance] sectionsAlgebra

variable {k : Type u} [Field k] {Y : Over (Spec (CommRingCat.of k))}

/-- Two copies of the extension of a module from an open. -/
def doubleExtend (N : Y.left.Modules) (V : Y.left.Opens) : Y.left.Modules :=
  extendOpen V N ⊞ extendOpen V N

variable {N : Y.left.Modules} {V : Y.left.Opens}

/-- The projection to the first copy. -/
def doubleFstHom : doubleExtend N V ⟶ extendOpen V N :=
  biprod.fst

/-- The projection to the second copy. -/
def doubleSndHom : doubleExtend N V ⟶ extendOpen V N :=
  biprod.snd

/-- The inclusion of the first copy. -/
def doubleInlHom : extendOpen V N ⟶ doubleExtend N V :=
  biprod.inl

/-- The inclusion of the second copy. -/
def doubleInrHom : extendOpen V N ⟶ doubleExtend N V :=
  biprod.inr

/-- The first of two sections. -/
def doubleFst (W : Y.left.Opens) : Γ(doubleExtend N V, W) →+ Γ(N, V ⊓ W) :=
  (extendEquiv V N W).toAddMonoidHom.comp
    (doubleFstHom.app W).hom

/-- The second of two sections. -/
def doubleSnd (W : Y.left.Opens) : Γ(doubleExtend N V, W) →+ Γ(N, V ⊓ W) :=
  (extendEquiv V N W).toAddMonoidHom.comp
    (doubleSndHom.app W).hom

/-- Two sections as a section of the double. -/
def doublePair (W : Y.left.Opens) (m m' : Γ(N, V ⊓ W)) : Γ(doubleExtend N V, W) :=
  doubleInlHom.app W ((extendEquiv V N W).symm m) +
    doubleInrHom.app W ((extendEquiv V N W).symm m')

theorem doubleFst_pair (W : Y.left.Opens) (m m' : Γ(N, V ⊓ W)) :
    doubleFst W (doublePair W m m') = m := by
  change extendEquiv V N W ((doubleFstHom (N := N) (V := V)).app W (doublePair W m m')) = m
  rw [doublePair, map_add, ← ConcreteCategory.comp_apply, ← ConcreteCategory.comp_apply,
    ← Hom.comp_app, ← Hom.comp_app,
    show doubleInlHom (N := N) (V := V) ≫ doubleFstHom = 𝟙 _ from biprod.inl_fst,
    show doubleInrHom (N := N) (V := V) ≫ doubleFstHom = 0 from biprod.inr_fst,
    Hom.id_app, Hom.zero_app]
  simp

theorem doubleSnd_pair (W : Y.left.Opens) (m m' : Γ(N, V ⊓ W)) :
    doubleSnd W (doublePair W m m') = m' := by
  change extendEquiv V N W ((doubleSndHom (N := N) (V := V)).app W (doublePair W m m')) = m'
  rw [doublePair, map_add, ← ConcreteCategory.comp_apply, ← ConcreteCategory.comp_apply,
    ← Hom.comp_app, ← Hom.comp_app,
    show doubleInlHom (N := N) (V := V) ≫ doubleSndHom = 0 from biprod.inl_snd,
    show doubleInrHom (N := N) (V := V) ≫ doubleSndHom = 𝟙 _ from biprod.inr_snd,
    Hom.id_app, Hom.zero_app]
  simp

theorem double_ext {W : Y.left.Opens} {z z' : Γ(doubleExtend N V, W)}
    (h₁ : doubleFst W z = doubleFst W z') (h₂ : doubleSnd W z = doubleSnd W z') : z = z' := by
  have e : ∀ y : Γ(doubleExtend N V, W), y = doublePair W (doubleFst W y) (doubleSnd W y) := by
    intro y
    have h := DFunLike.congr_fun
      (congrArg (fun φ : doubleExtend N V ⟶ doubleExtend N V => (φ.app W).hom)
        (show doubleFstHom (N := N) (V := V) ≫ doubleInlHom + doubleSndHom ≫ doubleInrHom = 𝟙 _
          from biprod.total)) y
    simp only [Hom.add_app, Hom.comp_app, Hom.id_app] at h
    refine h.symm.trans ?_
    simp [doubleFst, doubleSnd, doublePair]
  rw [e z, e z', h₁, h₂]

theorem doubleFst_res {W W' : Y.left.Opens} (h : W' ≤ W) (z : Γ(doubleExtend N V, W)) :
    doubleFst W' ((doubleExtend N V).res h z) = N.res (inf_le_inf_left V h) (doubleFst W z) := by
  change extendEquiv V N W' ((doubleFstHom (N := N) (V := V)).app W' _) = _
  rw [← res_app, extendEquiv_res]
  rfl

theorem doubleSnd_res {W W' : Y.left.Opens} (h : W' ≤ W) (z : Γ(doubleExtend N V, W)) :
    doubleSnd W' ((doubleExtend N V).res h z) = N.res (inf_le_inf_left V h) (doubleSnd W z) := by
  change extendEquiv V N W' ((doubleSndHom (N := N) (V := V)).app W' _) = _
  rw [← res_app, extendEquiv_res]
  rfl

variable (v : differentialOperatorsOn Y V)

/-- The derivative of a function on `W` along `v`, on the common part. -/
def fieldValue (W : Y.left.Opens) (a : Γ(Y.left, W)) : Γ(Y.left, V ⊓ W) :=
  v.1 ⟨V ⊓ W, inf_le_left⟩ (restrictSections Y inf_le_right a)

/-- The twisted multiple. -/
def jetSMul (W : Y.left.Opens) (a : Γ(Y.left, W)) (z : Γ(doubleExtend N V, W)) :
    Γ(doubleExtend N V, W) :=
  doublePair W (restrictSections Y (inf_le_right : V ⊓ W ≤ W) a • doubleFst W z)
    (restrictSections Y (inf_le_right : V ⊓ W ≤ W) a • doubleSnd W z +
      fieldValue v W a • doubleFst W z)

variable {v} (hv : IsVectorField v)

omit hv in
/-- Twisted multiples restrict. -/
theorem res_jetSMul {W W' : Y.left.Opens} (h : W' ≤ W) (a : Γ(Y.left, W))
    (z : Γ(doubleExtend N V, W)) :
    (doubleExtend N V).res h (jetSMul v W a z) =
      jetSMul v W' (restrictSections Y h a) ((doubleExtend N V).res h z) := by
  simp only [jetSMul]
  refine double_ext ?_ ?_
  · rw [doubleFst_res, doubleFst_pair, doubleFst_pair, FlatConnection.res_smul', doubleFst_res,
      restrictSections_restrictSections, restrictSections_restrictSections]
  · rw [doubleSnd_res, doubleSnd_pair, doubleSnd_pair, doubleFst_res, doubleSnd_res]
    refine (map_add (N.presheaf.map (homOfLE (inf_le_inf_left V h)).op).hom _ _).trans ?_
    refine congrArg₂ (· + ·) ((FlatConnection.res_smul' _ _ _).trans ?_)
      ((FlatConnection.res_smul' _ _ _).trans ?_)
    · rw [restrictSections_restrictSections, restrictSections_restrictSections]
    · rw [fieldValue, fieldValue,
        v.2.1 ⟨V ⊓ W, inf_le_left⟩ ⟨V ⊓ W', inf_le_left⟩ (inf_le_inf_left V h),
        restrictSections_restrictSections, restrictSections_restrictSections]

variable (N) in
include hv in
/-- The module of pairs of sections over the functions on an open. -/
@[implicit_reducible]
def jetModule (W : Y.left.Opens) : Module Γ(Y.left, W) Γ(doubleExtend N V, W) where
  smul := jetSMul v W
  one_smul z := by
    have h : fieldValue v W 1 = 0 := by
      rw [fieldValue, map_one, ← map_one (algebraMap k Γ(Y.left, V ⊓ W))]
      exact hv.algebraMap_eq_zero _ 1
    exact double_ext ((doubleFst_pair ..).trans (by simp))
      ((doubleSnd_pair ..).trans (by simp [h]))
  mul_smul a b z := by
    have h : fieldValue v W (a * b) =
        restrictSections Y (inf_le_right : V ⊓ W ≤ W) a * fieldValue v W b +
        restrictSections Y (inf_le_right : V ⊓ W ≤ W) b * fieldValue v W a := by
      rw [fieldValue, map_mul]
      exact hv _ _ _
    change jetSMul v W _ z = jetSMul v W a (jetSMul v W b z)
    refine double_ext ?_ ?_
    · simp [jetSMul, doubleFst_pair, mul_smul]
    · simp only [jetSMul, doubleFst_pair, doubleSnd_pair, h, map_mul]
      module
  smul_zero a := double_ext ((doubleFst_pair ..).trans (by simp))
    ((doubleSnd_pair ..).trans (by simp))
  smul_add a z z' := by
    change jetSMul v W a (z + z') = jetSMul v W a z + jetSMul v W a z'
    refine double_ext ?_ ?_
    · simp [jetSMul, doubleFst_pair]
    · simp only [jetSMul, map_add, doubleSnd_pair]
      module
  add_smul a b z := by
    have h : fieldValue v W (a + b) = fieldValue v W a + fieldValue v W b := by
      simp [fieldValue]
    change jetSMul v W _ z = jetSMul v W a z + jetSMul v W b z
    refine double_ext ?_ ?_
    · simp [jetSMul, doubleFst_pair, add_smul]
    · simp only [jetSMul, map_add, doubleSnd_pair, h]
      module
  zero_smul z := double_ext ((doubleFst_pair ..).trans (by simp))
    ((doubleSnd_pair ..).trans (by simp [fieldValue]))

variable (N) in
include hv in
/-- The module of jets along a vector field. -/
def jet : Y.left.Modules where
  val :=
    letI : ∀ W : Y.left.Opensᵒᵖ, Module (Y.left.ringCatSheaf.obj.obj W)
        ((doubleExtend N V).presheaf.obj W) := fun W => jetModule N hv W.unop
    PresheafOfModules.ofPresheaf (doubleExtend N V).presheaf fun {W W'} i a z =>
      res_jetSMul i.unop.le a z
  isSheaf := by exact (doubleExtend N V).isSheaf

/-- The value of a jet. -/
def jetFst (W : Y.left.Opens) : Γ(jet N hv, W) →+ Γ(N, V ⊓ W) :=
  doubleFst W

/-- The derivative part of a jet. -/
def jetSnd (W : Y.left.Opens) : Γ(jet N hv, W) →+ Γ(N, V ⊓ W) :=
  doubleSnd W

/-- The jet with given parts. -/
def jetPair (W : Y.left.Opens) (m m' : Γ(N, V ⊓ W)) : Γ(jet N hv, W) :=
  doublePair W m m'

@[simp]
theorem jetFst_pair (W : Y.left.Opens) (m m' : Γ(N, V ⊓ W)) :
    jetFst hv W (jetPair hv W m m') = m :=
  doubleFst_pair W m m'

@[simp]
theorem jetSnd_pair (W : Y.left.Opens) (m m' : Γ(N, V ⊓ W)) :
    jetSnd hv W (jetPair hv W m m') = m' :=
  doubleSnd_pair W m m'

theorem jet_ext {W : Y.left.Opens} {z z' : Γ(jet N hv, W)}
    (h₁ : jetFst hv W z = jetFst hv W z') (h₂ : jetSnd hv W z = jetSnd hv W z') : z = z' :=
  double_ext h₁ h₂

theorem jetFst_res {W W' : Y.left.Opens} (h : W' ≤ W) (z : Γ(jet N hv, W)) :
    jetFst hv W' ((jet N hv).res h z) = N.res (inf_le_inf_left V h) (jetFst hv W z) :=
  doubleFst_res h z

theorem jetSnd_res {W W' : Y.left.Opens} (h : W' ≤ W) (z : Γ(jet N hv, W)) :
    jetSnd hv W' ((jet N hv).res h z) = N.res (inf_le_inf_left V h) (jetSnd hv W z) :=
  doubleSnd_res h z

theorem jetFst_smul (W : Y.left.Opens) (a : Γ(Y.left, W)) (z : Γ(jet N hv, W)) :
    jetFst hv W (a • z) = restrictSections Y (inf_le_right : V ⊓ W ≤ W) a • jetFst hv W z :=
  doubleFst_pair W _ _

theorem jetSnd_smul (W : Y.left.Opens) (a : Γ(Y.left, W)) (z : Γ(jet N hv, W)) :
    jetSnd hv W (a • z) = restrictSections Y (inf_le_right : V ⊓ W ≤ W) a • jetSnd hv W z +
      fieldValue v W a • jetFst hv W z :=
  doubleSnd_pair W _ _

variable (N) in
/-- The value, as a map of modules. -/
def jetProj : jet N hv ⟶ extendOpen V N :=
  homOfSections (fun W => (extendEquiv V N W).symm.toAddMonoidHom.comp (jetFst hv W))
    (fun {W W'} h z => (extendEquiv V N W').injective (by
      simp [extendEquiv_res, jetFst_res]))
    fun W a z => (extendEquiv V N W).injective (by
      simp only [AddMonoidHom.comp_apply, AddEquiv.toAddMonoidHom_eq_coe, AddMonoidHom.coe_coe,
        extendEquiv_smul, AddEquiv.apply_symm_apply, jetFst_smul]
      rfl)

theorem extendEquiv_jetProj (W : Y.left.Opens) (z : Γ(jet N hv, W)) :
    extendEquiv V N W ((jetProj N hv).app W z) = jetFst hv W z :=
  (extendEquiv V N W).apply_symm_apply _

end SatakeTheory.RankOne.DerivedGeometry
