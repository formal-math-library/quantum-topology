/-
The stalks of the inverse image of a D-module.
-/
import Canon.ClassicalLanglands.DModule.InvariantAlong
import Canon.Lemmas.ClassicalLanglands.SixOperations.StalkFrameModule
import Canon.Lemmas.SatakeCategory.CoordinateVectorFields
import Canon.Lemmas.SatakeCategory.FrameInverseImage
import Canon.Lemmas.SatakeCategory.StalkSkyscraper

/-!
# The stalks of a universal map of D-modules

A map of D-modules `φ : M → N` over `f : Z → X` gives at each point `z` a semilinear map
`M_(f z) → N_z`, hence a map `O_z ⊗ M_(f z) → N_z`. With coordinates near `f z` and near `z` the
source is a module over the stalk of `D_Z`, the inverse image along the Jacobian of `f`, and the
skyscraper module with this value receives a map over `f` from `M`. If `φ` is universal it follows
that `O_z ⊗ M_(f z) → N_z` is bijective.

## Main results

* `DerivedGeometry.DModuleMap.stalkBaseChange`: the map `O_z ⊗ M_(f z) → N_z`.
* `DerivedGeometry.DModuleMap.IsUniversal.bijective_stalkBaseChange`.
-/

universe u

noncomputable section

open AlgebraicGeometry CategoryTheory Opposite TopologicalSpace Limits
open scoped TensorProduct

namespace DerivedGeometry

attribute [local instance] sectionsAlgebra

variable {k : Type u} [CommRing k] {X Z : Over (Spec (CommRingCat.of k))}

/-- The stalk of a D-module as a module over that of the functions. -/
@[implicit_reducible]
def stalkFunctionModule (M : SheafOfModules.{u} (differentialOperatorSheaf X)) (x : X.left) :
    Module (X.left.presheaf.stalk x) ↑(TopCat.Presheaf.stalk M.val.presheaf x) :=
  Module.compHom _ (stalkCoeff X x)

namespace DModuleMap

variable {f : Z ⟶ X} {M : SheafOfModules.{u} (differentialOperatorSheaf X)}
  {N : SheafOfModules.{u} (differentialOperatorSheaf Z)} (φ : DModuleMap f M N) (z : Z.left)

/-- A map of D-modules over `f` as a map of presheaves to the direct image. -/
def toPushforward :
    M.val.presheaf ⟶ (TopCat.Presheaf.pushforward Ab.{u} f.left.base).obj N.val.presheaf where
  app U := AddCommGrpCat.ofHom (φ.app U.unop)
  naturality _ _ i := AddCommGrpCat.hom_ext (AddMonoidHom.ext fun m => φ.app_restrict i.unop.le m)

/-- The map on stalks given by a map of D-modules over `f`. -/
def stalkHom : ↑(TopCat.Presheaf.stalk M.val.presheaf (f.left z)) →+
    ↑(TopCat.Presheaf.stalk N.val.presheaf z) :=
  ((TopCat.Presheaf.stalkFunctor Ab.{u} (f.left z)).map φ.toPushforward ≫
    TopCat.Presheaf.stalkPushforward Ab.{u} f.left.base N.val.presheaf z).hom

theorem stalkHom_germ {U : X.left.Opens} (hU : f.left z ∈ U) (m : DSections M U) :
    φ.stalkHom z (TopCat.Presheaf.germ M.val.presheaf U (f.left z) hU m) =
      TopCat.Presheaf.germ N.val.presheaf (f.left ⁻¹ᵁ U) z hU (φ.app U m) :=
  (congrArg (TopCat.Presheaf.stalkPushforward Ab.{u} f.left.base N.val.presheaf z).hom
      (TopCat.Presheaf.stalkFunctor_map_germ_apply U (f.left z) hU φ.toPushforward m)).trans
    (ConcreteCategory.congr_hom
      (TopCat.Presheaf.stalkPushforward_germ Ab.{u} f.left.base N.val.presheaf U z hU)
      (φ.app U m))

/-- The map on stalks is semilinear over the functions. -/
theorem stalkHom_smul (r : X.left.presheaf.stalk (f.left z))
    (y : ↑(TopCat.Presheaf.stalk M.val.presheaf (f.left z))) :
    φ.stalkHom z (stalkCoeff X (f.left z) r • y) =
      stalkCoeff Z z (f.left.stalkMap z r) • φ.stalkHom z y := by
  obtain ⟨U₁, hU₁, a, rfl⟩ := TopCat.Presheaf.exists_germ_eq X.left.presheaf r
  obtain ⟨U₂, hU₂, m, rfl⟩ := TopCat.Presheaf.exists_germ_eq M.val.presheaf y
  let U := U₁ ⊓ U₂
  have hU : f.left z ∈ U := ⟨hU₁, hU₂⟩
  rw [← TopCat.Presheaf.germ_res_apply X.left.presheaf (homOfLE (inf_le_left : U ≤ U₁))
      (f.left z) hU a,
    ← TopCat.Presheaf.germ_res_apply M.val.presheaf (homOfLE (inf_le_right : U ≤ U₂))
      (f.left z) hU m,
    Scheme.Hom.germ_stalkMap_apply, stalkCoeff_germ]
  refine Eq.trans ?_ (congrArg₂
    (fun (P : OperatorStalk Z z) (y : ↑(TopCat.Presheaf.stalk N.val.presheaf z)) => P • y)
    (stalkCoeff_germ Z z (V := f.left ⁻¹ᵁ U) hU _).symm (φ.stalkHom_germ z hU _).symm)
  refine (congrArg (φ.stalkHom z)
    (PresheafOfModules.germ_ringCat_smul M.val (f.left z) U hU _ _).symm).trans ?_
  refine (φ.stalkHom_germ z hU _).trans ?_
  refine (congrArg _ (φ.app_smul U _ _)).trans ?_
  exact PresheafOfModules.germ_ringCat_smul N.val z (f.left ⁻¹ᵁ U) hU _ _

/-- The map `O_z ⊗ M_(f z) → N_z` given by a map of D-modules over `f`. -/
def stalkBaseChange :
    letI := (f.left.stalkMap z).hom.toAlgebra
    letI := stalkFunctionModule M (f.left z)
    Z.left.presheaf.stalk z ⊗[X.left.presheaf.stalk (f.left z)]
        ↑(TopCat.Presheaf.stalk M.val.presheaf (f.left z)) →+
      ↑(TopCat.Presheaf.stalk N.val.presheaf z) :=
  letI := (f.left.stalkMap z).hom.toAlgebra
  letI := stalkFunctionModule M (f.left z)
  TensorProduct.liftAddHom
    (AddMonoidHom.mk' (fun b => AddMonoidHom.mk'
        (fun y => stalkCoeff Z z b • φ.stalkHom z y) fun y y' => by rw [map_add, smul_add])
      fun b b' => AddMonoidHom.ext fun y => by
        simp only [AddMonoidHom.mk'_apply, AddMonoidHom.add_apply, map_add, add_smul])
    fun r b y => by
      simp only [AddMonoidHom.mk'_apply]
      rw [show r • y = stalkCoeff X (f.left z) r • y from rfl, φ.stalkHom_smul, ← mul_smul,
        ← map_mul, Algebra.smul_def, mul_comm]
      rfl

theorem stalkBaseChange_tmul (b : Z.left.presheaf.stalk z)
    (y : ↑(TopCat.Presheaf.stalk M.val.presheaf (f.left z))) :
    letI := (f.left.stalkMap z).hom.toAlgebra
    letI := stalkFunctionModule M (f.left z)
    φ.stalkBaseChange z (b ⊗ₜ[X.left.presheaf.stalk (f.left z)] y) =
      stalkCoeff Z z b • φ.stalkHom z y :=
  rfl

/-- A map of D-modules over `f` followed by a map of D-modules. -/
def postcomp {N' : SheafOfModules.{u} (differentialOperatorSheaf Z)} (g : N ⟶ N') :
    DModuleMap f M N' where
  app U := (g.val.app (op (f.left ⁻¹ᵁ U))).hom.toAddMonoidHom.comp (φ.app U)
  app_restrict h m := (congrArg _ (φ.app_restrict h m)).trans
    ((DModuleMap.ofHom g).app_restrict _ _)
  app_smul U a m := (congrArg _ (φ.app_smul U a m)).trans ((DModuleMap.ofHom g).app_smul _ _ _)
  app_derivative U m _ a n h :=
    (DModuleMap.ofHom g).app_derivative _ _ _ _ (φ.app_derivative U m a n h)

end DModuleMap

end DerivedGeometry

namespace DerivedGeometry

attribute [local instance] sectionsAlgebra

variable {k : Type u} [Field k] [CharZero k] {X Z : Over (Spec (CommRingCat.of k))} (f : Z ⟶ X)
  {U : X.left.Opens} (hU : IsAffineOpen U) {n : ℕ} (c : CoordinateSystem k Γ(X.left, U) (Fin n))
  {W : Z.left.Opens} (hW : IsAffineOpen W) {m : ℕ}
  (e : CoordinateSystem k Γ(Z.left, W) (Fin m)) {z : Z.left} (hzW : z ∈ W) (hzU : f.left z ∈ U)

/-- The Jacobian of `f` at a point, in coordinates. -/
def jacobian (i : Fin m) (l : Fin n) : Z.left.presheaf.stalk z :=
  stalkDer Z hW e hzW i (f.left.stalkMap z (X.left.presheaf.germ U (f.left z) hzU (c.coord l)))

omit [CharZero k] in
/-- The chain rule. -/
theorem stalkDer_stalkMap (i : Fin m) (r : X.left.presheaf.stalk (f.left z)) :
    stalkDer Z hW e hzW i (f.left.stalkMap z r) =
      ∑ l, jacobian f c hW e hzW hzU i l * f.left.stalkMap z (stalkDer X hU c hzU l r) := by
  classical
  let := stalkAlgebra Z hzW
  let : Algebra k (Z.left.presheaf.stalk z) :=
    ((Z.left.presheaf.germ W z hzW).hom.comp (algebraMap k Γ(Z.left, W))).toAlgebra
  have : IsScalarTower k Γ(Z.left, W) (Z.left.presheaf.stalk z) :=
    IsScalarTower.of_algebraMap_eq fun _ => rfl
  have := hW.isLocalization_stalk ⟨z, hzW⟩
  let G : Γ(X.left, U) →+* Z.left.presheaf.stalk z :=
    (f.left.stalkMap z).hom.comp (X.left.presheaf.germ U (f.left z) hzU).hom
  let : Algebra Γ(X.left, U) (Z.left.presheaf.stalk z) := G.toAlgebra
  have htower : IsScalarTower k Γ(X.left, U) (Z.left.presheaf.stalk z) := by
    refine IsScalarTower.of_algebraMap_eq fun q => ?_
    have hle : (f.left ⁻¹ᵁ U) ⊓ W ≤ f.left ⁻¹ᵁ U := inf_le_left
    have happ : f.left.appLE U (f.left ⁻¹ᵁ U ⊓ W) hle (algebraMap k Γ(X.left, U) q) =
        restrictSections Z (inf_le_right : f.left ⁻¹ᵁ U ⊓ W ≤ W) (algebraMap k Γ(Z.left, W) q) := by
      rw [AlgHom.commutes]
      change (((Scheme.ΓSpecIso (CommRingCat.of k)).inv ≫ X.hom.appLE ⊤ U _) ≫
        f.left.appLE U _ hle).hom q = ((Scheme.ΓSpecIso (CommRingCat.of k)).inv ≫
          Z.hom.appLE ⊤ _ _).hom q
      rw [Category.assoc, Scheme.Hom.appLE_comp_appLE]
      simp [Over.w f]
    have hz : z ∈ f.left ⁻¹ᵁ U ⊓ W := ⟨hzU, hzW⟩
    change Z.left.presheaf.germ W z hzW (algebraMap k Γ(Z.left, W) q) =
      f.left.stalkMap z (X.left.presheaf.germ U (f.left z) hzU (algebraMap k Γ(X.left, U) q))
    rw [Scheme.Hom.germ_stalkMap_apply,
      ← TopCat.Presheaf.germ_res_apply Z.left.presheaf (homOfLE hle) z hz,
      ← TopCat.Presheaf.germ_res_apply Z.left.presheaf
        (homOfLE (inf_le_right : f.left ⁻¹ᵁ U ⊓ W ≤ W)) z hz]
    exact congrArg _ happ.symm
  let δ := (e.localization (hW.primeIdealOf ⟨z, hzW⟩).asIdeal.primeCompl
    (Z.left.presheaf.stalk z)).deriv i
  let d : Derivation k Γ(X.left, U) (Z.left.presheaf.stalk z) := δ.compAlgebraMap Γ(X.left, U)
  let d' : Derivation k Γ(X.left, U) (Z.left.presheaf.stalk z) :=
    ∑ l, jacobian f c hW e hzW hzU i l •
      (Algebra.linearMap Γ(X.left, U) (Z.left.presheaf.stalk z)).compDer (c.deriv l)
  have hd'a : ∀ a, d' a = ∑ l, jacobian f c hW e hzW hzU i l * G (c.deriv l a) := fun a => by
    simp only [d', ← Derivation.coeFnAddMonoidHom_apply, map_sum, Finset.sum_apply]
    rfl
  have hdd : d = d' := c.derivation_ext fun j => by
    rw [hd'a]
    simp only [CoordinateSystem.deriv_coord, apply_ite G, map_one, map_zero, mul_ite, mul_one,
      mul_zero, Finset.sum_ite_eq', Finset.mem_univ, if_true]
    rfl
  have key : ∀ a, stalkDer Z hW e hzW i
      (f.left.stalkMap z (X.left.presheaf.germ U (f.left z) hzU a)) =
      ∑ l, jacobian f c hW e hzW hzU i l * f.left.stalkMap z
        (stalkDer X hU c hzU l (X.left.presheaf.germ U (f.left z) hzU a)) := fun a => by
    simp only [stalkDer_germ]
    exact (DFunLike.congr_fun hdd a).trans (hd'a a)
  let := stalkAlgebra X hzU
  have := hU.isLocalization_stalk ⟨f.left z, hzU⟩
  obtain ⟨⟨a, s⟩, hs⟩ :=
    IsLocalization.surj (hU.primeIdealOf ⟨f.left z, hzU⟩).asIdeal.primeCompl r
  have hs' : r * X.left.presheaf.germ U (f.left z) hzU s.1 =
    X.left.presheaf.germ U (f.left z) hzU a := hs
  have hu : IsUnit (f.left.stalkMap z (X.left.presheaf.germ U (f.left z) hzU s.1)) :=
    (IsLocalization.map_units (X.left.presheaf.stalk (f.left z)) s).map (f.left.stalkMap z).hom
  have h := key a
  simp only [← hs', map_mul, Derivation.leibniz, smul_eq_mul, map_add, mul_add,
    Finset.sum_add_distrib, key s.1, Finset.mul_sum, mul_left_comm _ (f.left.stalkMap z r),
    add_right_inj] at h
  refine hu.mul_left_cancel (h.trans ?_)
  rw [Finset.mul_sum]
  exact Finset.sum_congr rfl fun l _ => by ring

/-- The Jacobian has the symmetry of second derivatives. -/
theorem jacobian_symm (i j : Fin m) (l : Fin n) :
    stalkDer Z hW e hzW i (jacobian f c hW e hzW hzU j l) =
      stalkDer Z hW e hzW j (jacobian f c hW e hzW hzU i l) :=
  (stalkFrame Z hW e hzW).der_comm i j _

variable (M : SheafOfModules.{u} (differentialOperatorSheaf X))

/-- `O_z ⊗ M_(f z)` as the stalk of an inverse image: the derivations of `O_z` act along the
Jacobian of `f`. -/
@[implicit_reducible]
def inverseImageStalkModule :
    letI := (f.left.stalkMap z).hom.toAlgebra
    letI := stalkFunctionModule M (f.left z)
    Module (OperatorStalk Z z) (Z.left.presheaf.stalk z ⊗[X.left.presheaf.stalk (f.left z)]
      ↑(TopCat.Presheaf.stalk M.val.presheaf (f.left z))) :=
  letI := (f.left.stalkMap z).hom.toAlgebra
  letI := stalkFunctionModule M (f.left z)
  Module.compHom _ (DifferentialFrame.inverseImageAction (Φ := stalkFrame X hU c hzU)
    (Ψ := stalkFrame Z hW e hzW) (M := ↑(TopCat.Presheaf.stalk M.val.presheaf (f.left z)))
    (stalkDer_stalkMap f hU c hW e hzW hzU) (jacobian_symm f c hW e hzW hzU) fun _ _ => rfl)

theorem inverseImageStalkModule_coeff_smul (b : Z.left.presheaf.stalk z) :
    letI := (f.left.stalkMap z).hom.toAlgebra
    letI := stalkFunctionModule M (f.left z)
    letI := inverseImageStalkModule f hU c hW e hzW hzU M
    ∀ w : Z.left.presheaf.stalk z ⊗[X.left.presheaf.stalk (f.left z)]
      ↑(TopCat.Presheaf.stalk M.val.presheaf (f.left z)), stalkCoeff Z z b • w = b • w :=
  letI := (f.left.stalkMap z).hom.toAlgebra
  letI := stalkFunctionModule M (f.left z)
  fun w => DifferentialFrame.inverseImageAction_coeff (Φ := stalkFrame X hU c hzU)
    (Ψ := stalkFrame Z hW e hzW) (stalkDer_stalkMap f hU c hW e hzW hzU)
    (jacobian_symm f c hW e hzW hzU) (fun _ _ => rfl) b w

theorem inverseImageStalkModule_op_smul (i : Fin m) (b : Z.left.presheaf.stalk z)
    (y : ↑(TopCat.Presheaf.stalk M.val.presheaf (f.left z))) :
    letI := (f.left.stalkMap z).hom.toAlgebra
    letI := stalkFunctionModule M (f.left z)
    letI := inverseImageStalkModule f hU c hW e hzW hzU M
    stalkOp Z hW e hzW i • (b ⊗ₜ[X.left.presheaf.stalk (f.left z)] y) =
      stalkDer Z hW e hzW i b ⊗ₜ[X.left.presheaf.stalk (f.left z)] y +
        ∑ l, (b * jacobian f c hW e hzW hzU i l) ⊗ₜ[X.left.presheaf.stalk (f.left z)]
          (stalkOp X hU c hzU l • y) :=
  letI := (f.left.stalkMap z).hom.toAlgebra
  letI := stalkFunctionModule M (f.left z)
  DifferentialFrame.inverseImageAction_op (Φ := stalkFrame X hU c hzU)
    (Ψ := stalkFrame Z hW e hzW) (stalkDer_stalkMap f hU c hW e hzW hzU)
    (jacobian_symm f c hW e hzW hzU) (fun _ _ => rfl) i _

omit [CharZero k] in
theorem tmul_stalkCoeff_smul (r : X.left.presheaf.stalk (f.left z))
    (b : Z.left.presheaf.stalk z) (y : ↑(TopCat.Presheaf.stalk M.val.presheaf (f.left z))) :
    letI := (f.left.stalkMap z).hom.toAlgebra
    letI := stalkFunctionModule M (f.left z)
    b ⊗ₜ[X.left.presheaf.stalk (f.left z)] (stalkCoeff X (f.left z) r • y) =
      (b * f.left.stalkMap z r) ⊗ₜ[X.left.presheaf.stalk (f.left z)] y := by
  let := (f.left.stalkMap z).hom.toAlgebra
  let := stalkFunctionModule M (f.left z)
  rw [show stalkCoeff X (f.left z) r • y = r • y from rfl, ← TensorProduct.smul_tmul,
    Algebra.smul_def, mul_comm]
  rfl

include hU in
/-- The covariant derivatives of a germ along the coordinate derivations. -/
theorem stalkOp_smul_germ_of_representsDerivative {x : X.left} (hx : x ∈ U) {V : X.left.Opens}
    (hxV : x ∈ V) {s : DSections M V} {r : ℕ} {a : Fin r → Γ(X.left, V)}
    {p : Fin r → DSections M V} (hrep : RepresentsDerivative M V s a p) (l : Fin n) :
    stalkOp X hU c hx l • moduleGerm X M x hxV s =
      ∑ q, stalkCoeff X x (stalkDer X hU c hx l (X.left.presheaf.germ V x hxV (a q))) •
        moduleGerm X M x hxV (p q) := by
  have hx' : x ∈ V ⊓ U := ⟨hxV, hx⟩
  have h' := congrArg (moduleGerm X M x hx')
    (hrep (V ⊓ U) inf_le_left _ (isVectorField_restrictOperators_op hU c inf_le_right l))
  refine Eq.trans ?_ (h'.trans ((map_sum _ _ _).trans (Finset.sum_congr rfl fun q _ => ?_)))
  · refine Eq.trans ?_ (moduleGerm_smul X M x hx' _ _).symm
    exact congrArg₂ (fun (P : OperatorStalk X x) y => P • y)
      (operatorGerm_restrict X x hx inf_le_right hx' _).symm
      (moduleGerm_restrict X M x hxV inf_le_left hx' s).symm
  · refine (moduleGerm_smul X M x hx' _ _).trans ?_
    refine congrArg₂ (fun (P : OperatorStalk X x) y => P • y) ?_
      (moduleGerm_restrict X M x hxV inf_le_left hx' _)
    refine (stalkCoeff_germ X x hx' _).symm.trans (congrArg _ ?_)
    refine (germ_op_apply hU c hx inf_le_right hx' l _).trans (congrArg _ ?_)
    exact TopCat.Presheaf.germ_res_apply X.left.presheaf (homOfLE inf_le_left) x hx' _

/-- The map over `f` from `M` to the skyscraper module with value `O_z ⊗ M_(f z)`. -/
def toInverseImageSkyscraper :
    letI := (f.left.stalkMap z).hom.toAlgebra
    letI := stalkFunctionModule M (f.left z)
    letI := inverseImageStalkModule f hU c hW e hzW hzU M
    DModuleMap f M (SheafOfModules.skyscraperAt z (Z.left.presheaf.stalk z
      ⊗[X.left.presheaf.stalk (f.left z)] ↑(TopCat.Presheaf.stalk M.val.presheaf (f.left z)))) :=
  letI := (f.left.stalkMap z).hom.toAlgebra
  letI := stalkFunctionModule M (f.left z)
  letI := inverseImageStalkModule f hU c hW e hzW hzU M
  { app := fun V => AddMonoidHom.mk'
      (fun s h => (1 : Z.left.presheaf.stalk z) ⊗ₜ[X.left.presheaf.stalk (f.left z)]
        moduleGerm X M (f.left z) (V := V) h.down s)
      fun s t => funext fun h =>
        (congrArg (fun y => (1 : Z.left.presheaf.stalk z) ⊗ₜ[X.left.presheaf.stalk (f.left z)] y)
          (map_add (moduleGerm X M (f.left z) (V := V) h.down) s t)).trans
          (TensorProduct.tmul_add _ _ _)
    app_restrict := fun hle s => funext fun h =>
      congrArg (fun y => (1 : Z.left.presheaf.stalk z) ⊗ₜ[X.left.presheaf.stalk (f.left z)] y)
        (moduleGerm_restrict X M (f.left z) (hle h.down) hle h.down s)
    app_smul := fun V a s => funext fun h => by
      have hV : f.left z ∈ V := h.down
      have h1 : moduleGerm X M (f.left z) hV (functionSMul M a s) =
          stalkCoeff X (f.left z) (X.left.presheaf.germ V (f.left z) hV a) •
            moduleGerm X M (f.left z) hV s :=
        (moduleGerm_smul X M (f.left z) hV (mulOn X V a) s).trans
          (congrArg (fun P : OperatorStalk X (f.left z) => P • moduleGerm X M (f.left z) hV s)
            (stalkCoeff_germ X (f.left z) hV a).symm)
      have h2 : operatorGerm Z z (V := f.left ⁻¹ᵁ V) hV (mulOn Z _ ((f.left.app V).hom a)) =
          stalkCoeff Z z (f.left.stalkMap z (X.left.presheaf.germ V (f.left z) hV a)) :=
        (stalkCoeff_germ Z z (V := f.left ⁻¹ᵁ V) hV _).symm.trans
          (congrArg _ (Scheme.Hom.germ_stalkMap_apply f.left V z hV a).symm)
      change (1 : Z.left.presheaf.stalk z) ⊗ₜ[X.left.presheaf.stalk (f.left z)]
          moduleGerm X M (f.left z) hV (functionSMul M a s) =
        operatorGerm Z z (V := f.left ⁻¹ᵁ V) hV (mulOn Z _ ((f.left.app V).hom a)) •
          ((1 : Z.left.presheaf.stalk z) ⊗ₜ[X.left.presheaf.stalk (f.left z)]
            moduleGerm X M (f.left z) hV s)
      rw [h1, h2, inverseImageStalkModule_coeff_smul, tmul_stalkCoeff_smul,
        TensorProduct.smul_tmul', smul_eq_mul, mul_one, one_mul]
    app_derivative := fun V s r a p hrep W' hW' v hv => funext fun h => by
      have hz : z ∈ W' := h.down
      have hzV : f.left z ∈ V := hW' hz
      obtain ⟨b, hgerm, hval⟩ := exists_germ_vectorField hW e hzW hz hv
      refine Eq.trans ?_ (Finset.sum_apply (M := fun _ => Z.left.presheaf.stalk z
        ⊗[X.left.presheaf.stalk (f.left z)] ↑(TopCat.Presheaf.stalk M.val.presheaf (f.left z)))
        h _ _).symm
      have hterm : ∀ q, operatorGerm Z z hz (mulOn Z W' (v.1 ⟨W', le_rfl⟩
          (restrictSections Z hW' ((f.left.app V).hom (a q))))) •
            ((1 : Z.left.presheaf.stalk z) ⊗ₜ[X.left.presheaf.stalk (f.left z)]
              moduleGerm X M (f.left z) hzV (p q)) =
          ∑ i, ∑ l, (b i * jacobian f c hW e hzW hzU i l) ⊗ₜ[X.left.presheaf.stalk (f.left z)]
            (stalkCoeff X (f.left z)
                (stalkDer X hU c hzU l (X.left.presheaf.germ V (f.left z) hzV (a q))) •
              moduleGerm X M (f.left z) hzV (p q)) := fun q => by
        have hval' : Z.left.presheaf.germ W' z hz
            (v.1 ⟨W', le_rfl⟩ (restrictSections Z hW' ((f.left.app V).hom (a q)))) =
            ∑ i, b i * stalkDer Z hW e hzW i
              (f.left.stalkMap z (X.left.presheaf.germ V (f.left z) hzV (a q))) := by
          refine (hval _).trans (Finset.sum_congr rfl fun i _ =>
            congrArg (fun t => b i * stalkDer Z hW e hzW i t) ?_)
          exact (TopCat.Presheaf.germ_res_apply Z.left.presheaf (homOfLE hW') z hz _).trans
            (Scheme.Hom.germ_stalkMap_apply f.left V z hzV (a q)).symm
        rw [← stalkCoeff_germ, inverseImageStalkModule_coeff_smul, TensorProduct.smul_tmul',
          smul_eq_mul, mul_one, hval', TensorProduct.sum_tmul]
        refine Finset.sum_congr rfl fun i _ => ?_
        rw [stalkDer_stalkMap f hU c hW e hzW hzU, Finset.mul_sum, TensorProduct.sum_tmul]
        exact Finset.sum_congr rfl fun l _ => by rw [tmul_stalkCoeff_smul, mul_assoc]
      refine Eq.trans ?_ (Finset.sum_congr rfl fun q _ => (hterm q).symm)
      change operatorGerm Z z hz v • ((1 : Z.left.presheaf.stalk z)
        ⊗ₜ[X.left.presheaf.stalk (f.left z)] moduleGerm X M (f.left z) hzV s) = _
      rw [hgerm, Finset.sum_smul, Finset.sum_comm]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [mul_smul, inverseImageStalkModule_op_smul, inverseImageStalkModule_coeff_smul,
        Derivation.map_one_eq_zero, TensorProduct.zero_tmul, zero_add, Finset.smul_sum,
        Finset.sum_comm]
      refine Finset.sum_congr rfl fun l _ => ?_
      rw [TensorProduct.smul_tmul', smul_eq_mul, one_mul,
        stalkOp_smul_germ_of_representsDerivative hU c M hzU hzV hrep l, TensorProduct.tmul_sum] }

include hU c hW e in
/-- A coordinate derivation at `z` on the image of a germ, by the chain rule. -/
theorem DModuleMap.stalkOp_smul_stalkHom {M : SheafOfModules.{u} (differentialOperatorSheaf X)}
    {N : SheafOfModules.{u} (differentialOperatorSheaf Z)} (φ : DModuleMap f M N) (i : Fin m)
    (y : ↑(TopCat.Presheaf.stalk M.val.presheaf (f.left z))) :
    stalkOp Z hW e hzW i • φ.stalkHom z y =
      ∑ l, stalkCoeff Z z (jacobian f c hW e hzW hzU i l) •
        φ.stalkHom z (stalkOp X hU c hzU l • y) := by
  obtain ⟨V, hV, s, rfl⟩ := TopCat.Presheaf.exists_germ_eq M.val.presheaf y
  let V' := V ⊓ U
  have hz' : f.left z ∈ V' := ⟨hV, hzU⟩
  let s' := restrictDSection M (inf_le_left : V' ≤ V) s
  have hrep : RepresentsDerivative M V' s'
      (fun l => restrictSections X inf_le_right (c.coord l))
      (fun l => operatorSMul M
        (restrictOperators X inf_le_right ((differentialFrameOn X hU c).op l)) s') := by
    intro V'' hle v hv
    refine (congrArg (fun P => operatorSMul M P (restrictDSection M hle s'))
      (vectorField_eq_sum hU c (hle.trans inf_le_right) hv)).trans ?_
    refine (Finset.sum_smul (R := (differentialOperatorSheaf X).obj.obj (op V''))).trans
      (Finset.sum_congr rfl fun l _ => ?_)
    refine (mul_smul (α := (differentialOperatorSheaf X).obj.obj (op V'')) _ _ _).trans ?_
    refine congrArg₂ (functionSMul M) ?_ ?_
    · exact congrArg (v.1 ⟨V'', le_rfl⟩)
        (restrictSections_restrictSections X inf_le_right hle _).symm
    · exact (PresheafOfModules.map_smul M.val (homOfLE hle).op
        (restrictOperators X inf_le_right ((differentialFrameOn X hU c).op l)) s').symm
  let W' := f.left ⁻¹ᵁ V' ⊓ W
  have hzW' : z ∈ W' := ⟨hz', hzW⟩
  have hy : TopCat.Presheaf.germ M.val.presheaf V (f.left z) hV s =
      moduleGerm X M (f.left z) hz' s' :=
    (moduleGerm_restrict X M (f.left z) hV inf_le_left hz' s).symm
  have h' := congrArg (moduleGerm Z N z hzW')
    (φ.app_derivative V' s' _ _ hrep W' inf_le_left _
      (isVectorField_restrictOperators_op hW e inf_le_right i))
  rw [hy]
  refine Eq.trans ?_ (h'.trans ((map_sum _ _ _).trans (Finset.sum_congr rfl fun l _ => ?_)))
  · refine Eq.trans ?_ (moduleGerm_smul Z N z hzW' _ _).symm
    exact congrArg₂ (fun (P : OperatorStalk Z z) y => P • y)
      (operatorGerm_restrict Z z hzW inf_le_right hzW' _).symm
      ((φ.stalkHom_germ z hz' s').trans
        (moduleGerm_restrict Z N z (V := f.left ⁻¹ᵁ V') hz' inf_le_left hzW' _).symm)
  · refine (moduleGerm_smul Z N z hzW' _ _).trans ?_
    refine congrArg₂ (fun (P : OperatorStalk Z z) y => P • y) ?_ ?_
    · refine (stalkCoeff_germ Z z hzW' _).symm.trans (congrArg _ ?_)
      refine (germ_op_apply hW e hzW inf_le_right hzW' i _).trans (congrArg _ ?_)
      refine (TopCat.Presheaf.germ_res_apply Z.left.presheaf (homOfLE inf_le_left) z hzW'
        _).trans ?_
      refine (Scheme.Hom.germ_stalkMap_apply f.left V' z hz' _).symm.trans (congrArg _ ?_)
      exact TopCat.Presheaf.germ_res_apply X.left.presheaf (homOfLE inf_le_right) (f.left z) hz' _
    · refine (moduleGerm_restrict Z N z (V := f.left ⁻¹ᵁ V') hz' inf_le_left hzW' _).trans ?_
      refine (φ.stalkHom_germ z hz' _).symm.trans (congrArg (φ.stalkHom z) ?_)
      exact (moduleGerm_smul X M (f.left z) hz' _ _).trans
        (congrArg (fun P : OperatorStalk X (f.left z) => P • moduleGerm X M (f.left z) hz' s')
          (operatorGerm_restrict X (f.left z) hzU inf_le_right hz' _))

/-- The comparison is linear over the operators near `z`. -/
theorem DModuleMap.stalkBaseChange_operator_smul
    {M : SheafOfModules.{u} (differentialOperatorSheaf X)}
    {N : SheafOfModules.{u} (differentialOperatorSheaf Z)} (φ : DModuleMap f M N)
    (P : OperatorStalk Z z) :
    letI := (f.left.stalkMap z).hom.toAlgebra
    letI := stalkFunctionModule M (f.left z)
    letI := inverseImageStalkModule f hU c hW e hzW hzU M
    ∀ w, φ.stalkBaseChange z (P • w) = P • φ.stalkBaseChange z w := by
  let := (f.left.stalkMap z).hom.toAlgebra
  let := stalkFunctionModule M (f.left z)
  let := inverseImageStalkModule f hU c hW e hzW hzU M
  have hc : ∀ b w, φ.stalkBaseChange z (stalkCoeff Z z b • w) =
      stalkCoeff Z z b • φ.stalkBaseChange z w := fun b w => by
    induction w using TensorProduct.induction_on with
    | zero => simp only [smul_zero, map_zero]
    | add w w' hw hw' => simp only [smul_add, map_add, hw, hw']
    | tmul b' y =>
      rw [inverseImageStalkModule_coeff_smul, TensorProduct.smul_tmul', smul_eq_mul,
        DModuleMap.stalkBaseChange_tmul, DModuleMap.stalkBaseChange_tmul, map_mul, mul_smul]
  have ho : ∀ i w, φ.stalkBaseChange z (stalkOp Z hW e hzW i • w) =
      stalkOp Z hW e hzW i • φ.stalkBaseChange z w := fun i w => by
    induction w using TensorProduct.induction_on with
    | zero => simp only [smul_zero, map_zero]
    | add w w' hw hw' => simp only [smul_add, map_add, hw, hw']
    | tmul b y =>
      simp only [inverseImageStalkModule_op_smul, map_add, map_sum,
        DModuleMap.stalkBaseChange_tmul]
      rw [← mul_smul (stalkOp Z hW e hzW i), stalkOp_coeff, add_smul, mul_smul,
        φ.stalkOp_smul_stalkHom f hU c hW e hzW hzU, Finset.smul_sum, add_comm]
      refine congrArg₂ (· + ·) (Finset.sum_congr rfl fun l _ => ?_) rfl
      rw [map_mul, mul_smul]
  let Ψ := stalkFrame Z hW e hzW
  have hmon : ∀ (α : Fin m →₀ ℕ) w, φ.stalkBaseChange z (Ψ.opMonomial α • w) =
      Ψ.opMonomial α • φ.stalkBaseChange z w := fun α => by
    induction hd : α.degree generalizing α with
    | zero =>
      intro w
      rw [(Finsupp.degree_eq_zero_iff α).1 hd, Ψ.opMonomial_zero, one_smul, one_smul]
    | succ d ih =>
      intro w
      obtain ⟨α, i, rfl⟩ := DifferentialFrame.exists_eq_add_single (α := α)
        (by rintro rfl; simp at hd)
      rw [map_add, Finsupp.degree_single] at hd
      rw [add_comm α, Ψ.opMonomial_add, Ψ.opMonomial_single, mul_smul, mul_smul,
        ← ih α (by omega)]
      exact ho i _
  induction P using Ψ.operator_induction with
  | add P Q hP hQ => intro w; rw [add_smul, add_smul, map_add, hP, hQ]
  | mono b α => intro w; rw [mul_smul, mul_smul, ← hmon]; exact hc b _

include hU c hW e hzW hzU in
/-- The stalks of an inverse image are the base changes of the stalks. -/
theorem DModuleMap.IsUniversal.bijective_stalkBaseChange
    {M : SheafOfModules.{u} (differentialOperatorSheaf X)}
    {N : SheafOfModules.{u} (differentialOperatorSheaf Z)} {φ : DModuleMap f M N}
    (hφ : φ.IsUniversal) :
    letI := (f.left.stalkMap z).hom.toAlgebra
    letI := stalkFunctionModule M (f.left z)
    Function.Bijective (φ.stalkBaseChange z) := by
  let := (f.left.stalkMap z).hom.toAlgebra
  let := stalkFunctionModule M (f.left z)
  let := inverseImageStalkModule f hU c hW e hzW hzU M
  let L := Z.left.presheaf.stalk z ⊗[X.left.presheaf.stalk (f.left z)]
    ↑(TopCat.Presheaf.stalk M.val.presheaf (f.left z))
  obtain ⟨g, hg, -⟩ := hφ _ (toInverseImageSkyscraper f hU c hW e hzW hzU M)
  -- its germs form a linear map `N_z → L`
  let γ₀ : ↑(TopCat.Presheaf.stalk N.val.presheaf z) →+ L :=
    (colimit.desc ((OpenNhds.inclusion z).op ⋙ N.val.presheaf)
      { pt := AddCommGrpCat.of L
        ι :=
          { app := fun V => AddCommGrpCat.ofHom (AddMonoidHom.mk'
              (fun s => (g.val.app (op V.unop.1)).hom s ⟨V.unop.2⟩)
              fun s t => congrFun (map_add (g.val.app (op V.unop.1)).hom s t) ⟨V.unop.2⟩)
            naturality := fun V V' i => by
              ext s
              exact congrFun (PresheafOfModules.naturality_apply g.val
                ((OpenNhds.inclusion z).map i.unop).op s) ⟨V'.unop.2⟩ } }).hom
  have hγ₀ : ∀ (V : Z.left.Opens) (hV : z ∈ V) (s : N.val.obj (op V)),
      γ₀ (moduleGerm Z N z hV s) = (g.val.app (op V)).hom s ⟨hV⟩ :=
    fun V hV s => ConcreteCategory.congr_hom
      (colimit.ι_desc (F := (OpenNhds.inclusion z).op ⋙ N.val.presheaf) _
        (op (⟨V, hV⟩ : OpenNhds z))) s
  let γ : ↑(TopCat.Presheaf.stalk N.val.presheaf z) →ₗ[OperatorStalk Z z] L :=
    { γ₀ with
      map_smul' := fun P y => by
        obtain ⟨V₁, hV₁, Q, rfl⟩ := exists_operatorGerm_eq Z z P
        obtain ⟨V₂, hV₂, s, rfl⟩ := TopCat.Presheaf.exists_germ_eq N.val.presheaf y
        have hV : z ∈ V₁ ⊓ V₂ := ⟨hV₁, hV₂⟩
        rw [← TopCat.Presheaf.germ_res_apply N.val.presheaf
            (homOfLE (inf_le_right : V₁ ⊓ V₂ ≤ V₂)) z hV s,
          ← operatorGerm_restrict Z z hV₁ (inf_le_left : V₁ ⊓ V₂ ≤ V₁) hV]
        refine (congrArg γ₀ (moduleGerm_smul Z N z hV _ _).symm).trans ?_
        refine (hγ₀ _ hV _).trans ?_
        refine (congrFun (map_smul (g.val.app (op (V₁ ⊓ V₂))).hom _ _) ⟨hV⟩).trans ?_
        exact congrArg (fun w : L => operatorGerm Z z hV _ • w) (hγ₀ _ hV _).symm }
  have hγφ : ∀ (y : ↑(TopCat.Presheaf.stalk M.val.presheaf (f.left z))),
      γ (φ.stalkHom z y) = ((1 : Z.left.presheaf.stalk z) ⊗ₜ y : L) := fun y => by
    obtain ⟨V, hV, s, rfl⟩ := TopCat.Presheaf.exists_germ_eq M.val.presheaf y
    exact (congrArg γ (φ.stalkHom_germ z hV s)).trans
      ((hγ₀ _ hV _).trans (congrFun (hg V s) ⟨hV⟩))
  have hleft : ∀ w, γ (φ.stalkBaseChange z w) = w := fun w => by
    induction w using TensorProduct.induction_on with
    | zero => rw [map_zero, map_zero]
    | add w w' hw hw' => rw [map_add, map_add, hw, hw']
    | tmul b y =>
      rw [DModuleMap.stalkBaseChange_tmul, map_smul, hγφ, inverseImageStalkModule_coeff_smul,
        TensorProduct.smul_tmul', smul_eq_mul, mul_one]
  -- both composites agree on the image of `M`, so on all of `N`
  let β : L →ₗ[OperatorStalk Z z] ↑(TopCat.Presheaf.stalk N.val.presheaf z) :=
    { φ.stalkBaseChange z with
      map_smul' := φ.stalkBaseChange_operator_smul f hU c hW e hzW hzU }
  have hβφ : ∀ y, β ((1 : Z.left.presheaf.stalk z) ⊗ₜ y) = φ.stalkHom z y := fun y => by
    refine (φ.stalkBaseChange_tmul z 1 y).trans ?_
    rw [map_one, one_smul]
  have hsame : SheafOfModules.toSkyscraperAt (LinearMap.id (R := OperatorStalk Z z)) =
      SheafOfModules.toSkyscraperAt (β ∘ₗ γ) := by
    obtain ⟨_, -, huniq⟩ := hφ _ (φ.postcomp (SheafOfModules.toSkyscraperAt
      (LinearMap.id (R := OperatorStalk Z z)
        (M := ↑(TopCat.Presheaf.stalk N.val.presheaf z)))))
    refine (huniq _ fun _ _ => rfl).trans (huniq _ fun V s => funext fun h => ?_).symm
    have hs := φ.stalkHom_germ z (U := V) h.down s
    exact (congrArg (fun t => β (γ t)) hs).symm.trans
      (((congrArg β (hγφ _)).trans (hβφ _)).trans hs)
  refine ⟨Function.LeftInverse.injective (g := γ) hleft, fun y => ?_⟩
  obtain ⟨V, hV, s, rfl⟩ := TopCat.Presheaf.exists_germ_eq N.val.presheaf y
  exact ⟨γ (moduleGerm Z N z hV s),
    (congrFun (congrArg (fun t : N ⟶ _ => (t.val.app (op V)).hom s) hsame) ⟨hV⟩).symm⟩

end DerivedGeometry
