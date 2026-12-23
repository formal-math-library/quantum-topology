import Canon.Skein.Cluster.FockGoncharov.ModularGroup


noncomputable section

namespace ClusterPositivePoints

open ClusterEnsemble ClusterEnsemble.LatticeSeed

variable {I : Type} [Fintype I] [DecidableEq I] {Λ : Type} [AddCommGroup Λ]

def PosPt (Λ : Type) [AddCommGroup Λ] : Type :=
  {x : Λ →+ Additive ℚˣ // ∀ v, 0 < ((x v).toMul : ℚ)}

omit [DecidableEq I] in
theorem pos_of_basis (b : Module.Basis I ℤ Λ) (x : Λ →+ Additive ℚˣ)
    (h : ∀ i, 0 < ((x (b i)).toMul : ℚ)) (v : Λ) : 0 < ((x v).toMul : ℚ) := by
  rw [← b.sum_repr v, map_sum, toMul_sum, Units.coe_prod]
  refine Finset.prod_pos fun i _ => ?_
  rw [map_zsmul, toMul_zsmul, Units.val_zpow_eq_zpow_val]
  exact zpow_pos (h i) _

theorem xMutation_basis (s : LatticeSeed I Λ) {K : Type*} [CommRing K] (k : I)
    (hk : k ∉ s.frozen) (x : Λ →+ Additive Kˣ) (hx : IsUnit (1 + ((x (s.basis k)).toMul : K)))
    (i : I) : s.xMutation k hk x hx ((s.mutate k hk).basis i) = .ofMul (if i = k then
      (x (s.basis k)).toMul⁻¹ else (x (s.basis i)).toMul * (if 0 < ⌊s.toSeed.ε i k⌋ then
        (x (s.basis k)).toMul⁻¹ * hx.unit else hx.unit) ^ (-⌊s.toSeed.ε i k⌋)) := by
  simp only [xMutation, LinearMap.toAddMonoidHom_coe]
  exact Module.Basis.constr_basis _ _ _ _

def onePlus (s : LatticeSeed I Λ) (k : I) (x : PosPt Λ) : ℚˣ :=
  Units.mk0 (1 + ((x.1 (s.basis k)).toMul : ℚ)) (by linarith [x.2 (s.basis k)])

def shearExp (s : LatticeSeed I Λ) (k i : I) : ℤ := if i = k then 0 else ⌊s.toSeed.ε i k⌋

def shearHom (s : LatticeSeed I Λ) (k : I) (m : ℤ) (x : PosPt Λ) : Λ →+ Additive ℚˣ :=
  (s.basis.constr ℤ fun i => Additive.ofMul
    ((x.1 (s.basis i)).toMul * onePlus s k x ^ (m * shearExp s k i))).toAddMonoidHom

theorem shearHom_basis (s : LatticeSeed I Λ) (k : I) (m : ℤ) (x : PosPt Λ) (i : I) :
    shearHom s k m x (s.basis i) = Additive.ofMul
      ((x.1 (s.basis i)).toMul * onePlus s k x ^ (m * shearExp s k i)) := by
  simp only [shearHom, LinearMap.toAddMonoidHom_coe]
  exact Module.Basis.constr_basis _ _ _ _

def shear (s : LatticeSeed I Λ) (k : I) (m : ℤ) (x : PosPt Λ) : PosPt Λ :=
  ⟨shearHom s k m x, pos_of_basis s.basis _ fun i => by
    rw [shearHom_basis, toMul_ofMul, Units.val_mul, Units.val_zpow_eq_zpow_val]
    exact mul_pos (x.2 _) (zpow_pos (by simp [onePlus]; linarith [x.2 (s.basis k)]) _)⟩

theorem shear_basis_self (s : LatticeSeed I Λ) (k : I) (m : ℤ) (x : PosPt Λ) :
    (shear s k m x).1 (s.basis k) = x.1 (s.basis k) := by
  simp [shear, shearHom_basis, shearExp]

theorem onePlus_shear (s : LatticeSeed I Λ) (k : I) (m : ℤ) (x : PosPt Λ) :
    onePlus s k (shear s k m x) = onePlus s k x := by
  ext; simp only [onePlus, Units.val_mk0, shear_basis_self]

theorem shear_shear (s : LatticeSeed I Λ) (k : I) (m m' : ℤ) (x : PosPt Λ) :
    shear s k m' (shear s k m x) = shear s k (m + m') x := by
  apply Subtype.ext
  apply AddMonoidHom.toIntLinearMap_injective
  refine s.basis.ext fun i => ?_
  simp only [AddMonoidHom.coe_toIntLinearMap]
  show shearHom s k m' (shear s k m x) (s.basis i) = shearHom s k (m + m') x (s.basis i)
  rw [shearHom_basis, shearHom_basis, onePlus_shear]
  show Additive.ofMul ((shearHom s k m x (s.basis i)).toMul * _) = _
  rw [shearHom_basis, toMul_ofMul, mul_assoc, ← zpow_add, add_mul]

theorem shear_zero (s : LatticeSeed I Λ) (k : I) (x : PosPt Λ) : shear s k 0 x = x := by
  apply Subtype.ext
  apply AddMonoidHom.toIntLinearMap_injective
  refine s.basis.ext fun i => ?_
  simp only [AddMonoidHom.coe_toIntLinearMap]
  show shearHom s k 0 x (s.basis i) = x.1 (s.basis i)
  rw [shearHom_basis]; simp

theorem xMutation_eq_shear (s : LatticeSeed I Λ) (k : I) (hk : k ∉ s.frozen) (x : PosPt Λ)
    (hu : IsUnit (1 + ((x.1 (s.basis k)).toMul : ℚ))) :
    s.xMutation k hk x.1 hu = (shear s k (-1) x).1 := by
  have hU : hu.unit = onePlus s k x := Units.ext (by simp [onePlus])
  apply AddMonoidHom.toIntLinearMap_injective
  refine (s.mutate k hk).basis.ext fun i => ?_
  simp only [AddMonoidHom.coe_toIntLinearMap]
  rw [xMutation_basis, hU]
  show _ = shearHom s k (-1) x ((s.mutate k hk).basis i)
  simp only [mutate, Module.Basis.map_apply, mutationAut_basis]
  by_cases hi : i = k
  · subst hi
    simp [shearHom_basis, shearExp]
  · simp only [hi, if_false, map_add, map_zsmul, shearHom_basis, shearExp]
    apply Additive.toMul.injective
    simp only [toMul_ofMul, toMul_add, toMul_zsmul]
    set n := ⌊s.toSeed.ε i k⌋
    set X := (x.1 (s.basis k)).toMul
    set U := onePlus s k x
    by_cases hn : 0 < n
    · rw [if_pos hn, max_eq_left hn.le]
      simp only [mul_zpow, inv_zpow', neg_neg, neg_one_mul, if_true, mul_zero,
        zpow_zero, mul_one]
      rw [mul_comm (X ^ n), mul_assoc]
    · rw [if_neg hn, max_eq_right (by omega)]
      simp

def mutPerm (s : LatticeSeed I Λ) (k : I) : Equiv.Perm (PosPt Λ) where
  toFun := shear s k (-1)
  invFun := shear s k 1
  left_inv x := by rw [shear_shear]; simp [shear_zero]
  right_inv x := by rw [shear_shear]; simp [shear_zero]

def isoPerm {s t : LatticeSeed I Λ} (e : s.Iso t) : Equiv.Perm (PosPt Λ) where
  toFun x := ⟨x.1.comp (t.basis.equiv s.basis e.σ.symm).toLinearMap.toAddMonoidHom,
    fun v => x.2 _⟩
  invFun x := ⟨x.1.comp (t.basis.equiv s.basis e.σ.symm).symm.toLinearMap.toAddMonoidHom,
    fun v => x.2 _⟩
  left_inv x := Subtype.ext <| AddMonoidHom.ext fun v => by
    simp only [AddMonoidHom.comp_apply, LinearMap.toAddMonoidHom_coe, LinearEquiv.coe_coe,
      LinearEquiv.apply_symm_apply]
  right_inv x := Subtype.ext <| AddMonoidHom.ext fun v => by
    simp only [AddMonoidHom.comp_apply, LinearMap.toAddMonoidHom_coe, LinearEquiv.coe_coe,
      LinearEquiv.symm_apply_apply]

def stepPerm {s t : LatticeSeed I Λ} : s.ClusterStep t → Equiv.Perm (PosPt Λ)
  | .mutate k _ => mutPerm s k
  | .iso e => isoPerm e

theorem xMap_stepPerm {s t : LatticeSeed I Λ} (e : s.ClusterStep t) (x : PosPt Λ) :
    ClusterStep.xMap ℚ e x.1 = some (stepPerm e x).1 := by
  cases e with
  | mutate k hk =>
    have hu : IsUnit (1 + ((x.1 (s.basis k)).toMul : ℚ)) :=
      isUnit_iff_ne_zero.2 (by linarith [x.2 (s.basis k)])
    simp only [ClusterStep.xMap, dif_pos hu, stepPerm, Option.some.injEq]
    exact xMutation_eq_shear s k hk x hu
  | iso e => rfl

def permOf {M : Type} [Monoid M] (f : CategoryTheory.SingleObj.star M ⟶
    CategoryTheory.SingleObj.star M) : M := f

def posPrefunctor : LatticeSeed I Λ ⥤q CategoryTheory.SingleObj (Equiv.Perm (PosPt Λ)) where
  obj _ := CategoryTheory.SingleObj.star _
  map e := stepPerm e

theorem toriMap_posPrefunctor {s t : LatticeSeed I Λ} (c : s.ClusterTransformation t)
    (x : PosPt Λ) :
    (c.toriMap ℚ).1 x.1 = some ((permOf ((Quiver.FreeGroupoid.lift posPrefunctor).map
      (CategoryTheory.composePath ((Quiver.FreeGroupoid.of _).mapPath c)))) x).1 := by
  induction c with
  | nil =>
    rw [Prefunctor.mapPath_nil, CategoryTheory.composePath_nil,
      (Quiver.FreeGroupoid.lift posPrefunctor).map_id]
    rfl
  | cons c e ih =>
    rw [Prefunctor.mapPath_cons, CategoryTheory.composePath_cons,
      CategoryTheory.Functor.map_comp, CategoryTheory.SingleObj.comp_as_mul]
    have h := Prefunctor.congr_hom (Quiver.FreeGroupoid.lift_spec posPrefunctor) e
    rw [Quiver.homOfEq_rfl] at h
    rw [show (Quiver.FreeGroupoid.lift posPrefunctor).map ((Quiver.FreeGroupoid.of _).map e) =
      posPrefunctor.map e from h]
    simp only [ClusterTransformation.toriMap, ih, Option.bind_some]
    exact xMap_stepPerm e _

open CategoryTheory in
def posFunctor :
    ClusterModularGroupoid I Λ ⥤ CategoryTheory.SingleObj (Equiv.Perm (PosPt Λ)) :=
  CategoryTheory.Quotient.lift _ (Quiver.FreeGroupoid.lift posPrefunctor) (by
    rintro _ _ _ _ ⟨c, h⟩
    rw [(Quiver.FreeGroupoid.lift posPrefunctor).map_id]
    refine Equiv.ext fun x => Subtype.ext ?_
    have := (h ℚ).1 _ _ (toriMap_posPrefunctor c x)
    exact this)

end ClusterPositivePoints
