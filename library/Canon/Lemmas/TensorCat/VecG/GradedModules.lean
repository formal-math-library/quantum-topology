import Canon.TensorCat.VecG.Braided
import Canon.TensorCat.TwoModular
import Canon.Lemmas.TensorCat.FilteredPresentation
import Canon.Lemmas.TensorCat.VecG.InvolutionRep
import Canon.Lemmas.TensorCat.VecG.SmallSkeleton
import Canon.Lemmas.TensorCat.VecG.Tensor
import Canon.Lemmas.CategoryTheory.GroupGradedObj.Abelian
import Canon.Lemmas.CategoryTheory.GroupGradedObj.Monoidal
import Mathlib.Algebra.Category.ModuleCat.Abelian
import Mathlib.Algebra.Category.ModuleCat.Colimits
import Mathlib.Algebra.Category.ModuleCat.FilteredColimits
import Mathlib.Algebra.Category.ModuleCat.Monoidal.Closed
import Mathlib.Algebra.Category.ModuleCat.Monoidal.Symmetric
import Mathlib.CategoryTheory.Monoidal.Closed.Braided

/-!
# Graded modules as the cocompletion of graded vector spaces

Let `G` be a finite abelian group, `k` a field and `ζ` an abelian 3-cocycle of `G` with trivial
associator, so that its braiding scalars form a bicharacter.  The category of all `G`-graded
`k`-vector spaces, with no bound on the dimension, is braided by the same scalars, and the
graded vector spaces of finite dimension have it as their cocompletion.  No hypothesis on the
characteristic is needed.

* `TensorCat.VecG.GradedModules k G`: the category of all graded vector spaces.
* `TensorCat.VecG.gradedModules`: the functor into it, with its monoidal structure.
* `TensorCat.VecG.isCocompletion_gradedModules`: it is the cocompletion.
-/

open CategoryTheory MonoidalCategory Limits groupCohomology
open scoped TensorProduct

namespace TensorCat

namespace VecG

/-- All `G`-graded vector spaces over `k`, as vector spaces with a complete family of
orthogonal projections. -/
abbrev GradedModules (k : Type) [Field k] (G : Type) [Fintype G] [DecidableEq G] :=
  GroupGradedObj G (ModuleCat.{0} k)

variable {k : Type} [Field k] {G : Type} [CommGroup G] [Fintype G] [DecidableEq G]
  {ω : mulCocycles₃ G kˣ}

/-- The coordinates of degree `g`. -/
def degreeProj (X : VecG k ω) (g : G) : (X.ι → k) →ₗ[k] (X.ι → k) :=
  LinearMap.pi fun a => if X.deg a = g then LinearMap.proj a else 0

omit [Fintype G] in
theorem degreeProj_apply (X : VecG k ω) (g : G) (v : X.ι → k) (a : X.ι) :
    degreeProj X g v a = if X.deg a = g then v a else 0 := by
  simp only [degreeProj, LinearMap.pi_apply]
  split_ifs <;> rfl

/-- The functor from graded vector spaces of finite dimension to all graded vector spaces. -/
noncomputable def gradedModules : VecG k ω ⥤ GradedModules k G where
  obj X :=
    { obj := ModuleCat.of k (X.ι → k)
      proj := fun g => ModuleCat.ofHom (degreeProj X g)
      proj_comp := fun g h => ModuleCat.hom_ext (LinearMap.ext fun v => funext fun a => by
        change degreeProj X h (degreeProj X g v) a = _
        by_cases hgh : g = h
        · subst hgh
          rw [if_pos rfl]
          by_cases ha : X.deg a = g <;> simp [degreeProj_apply, ha]
        · rw [if_neg hgh]
          change _ = (0 : k)
          simp only [degreeProj_apply]
          split_ifs with h1 h2
          · exact absurd (h2.symm.trans h1) hgh
          all_goals rfl)
      sum_proj := ModuleCat.hom_ext (LinearMap.ext fun v => funext fun a => by
        rw [ModuleCat.hom_sum, LinearMap.sum_apply, Finset.sum_apply]
        change ∑ g, degreeProj X g v a = v a
        simp [degreeProj_apply]) }
  map {X Y} f := GroupGradedObj.homMk (ModuleCat.ofHom (Matrix.vecMulLinear (mat f))) fun g =>
    ModuleCat.hom_ext (LinearMap.ext fun v => funext fun j => by
      change Matrix.vecMul (degreeProj X g v) (mat f) j =
        degreeProj Y g (Matrix.vecMul v (mat f)) j
      simp only [degreeProj_apply, Matrix.vecMul, dotProduct]
      by_cases hj : Y.deg j = g
      · rw [if_pos hj]
        refine Finset.sum_congr rfl fun i _ => ?_
        by_cases h : X.deg i = Y.deg j
        · rw [if_pos (h.trans hj)]
        · simp [mat_eq_zero f h]
      · rw [if_neg hj]
        refine Finset.sum_eq_zero fun i _ => ?_
        by_cases h : X.deg i = Y.deg j
        · rw [if_neg (fun h' => hj (h.symm.trans h'))]
          exact zero_mul _
        · simp [mat_eq_zero f h])
  map_id X := GroupGradedObj.hom_ext (ModuleCat.hom_ext (LinearMap.ext fun v =>
    Matrix.vecMul_one v))
  map_comp f g := GroupGradedObj.hom_ext (ModuleCat.hom_ext (LinearMap.ext fun v =>
    (Matrix.vecMul_vecMul v (mat f) (mat g)).symm))

theorem gradedModules_map_apply {X Y : VecG k ω} (f : X ⟶ Y) (v : X.ι → k) :
    (gradedModules.map f).val.hom v = Matrix.vecMul v (mat f) :=
  rfl

instance : (gradedModules (k := k) (ω := ω)).Additive where
  map_add {_ _ f g} := GroupGradedObj.hom_ext (ModuleCat.hom_ext (LinearMap.ext fun v =>
    Matrix.vecMul_add (mat f) (mat g) v))

instance : (gradedModules (k := k) (ω := ω)).Full where
  map_surjective {X Y} T := by
    classical
    let L : (X.ι → k) →ₗ[k] (Y.ι → k) := T.val.hom
    have hL : ∀ g v, L (degreeProj X g v) = degreeProj Y g (L v) := fun g v =>
      congrArg (fun f : ModuleCat.of k (X.ι → k) ⟶ ModuleCat.of k (Y.ι → k) => f.hom v) (T.comm g)
    refine ⟨ofMat (Matrix.of fun i j => L (Pi.single i 1) j) fun i j h => ?_,
      GroupGradedObj.hom_ext (ModuleCat.hom_ext (LinearMap.ext fun v => funext fun j => ?_))⟩
    · have h1 := congrFun (hL (X.deg i) (Pi.single i 1)) j
      have h2 : degreeProj X (X.deg i) (Pi.single i 1) = Pi.single i 1 := funext fun a => by
        rw [degreeProj_apply]
        by_cases ha : a = i
        · subst ha; simp
        · simp [ha]
      rw [h2, degreeProj_apply, if_neg (Ne.symm h)] at h1
      exact h1
    · change Matrix.vecMul v (Matrix.of fun i j => L (Pi.single i 1) j) j = L v j
      conv_rhs => rw [pi_eq_sum_univ' v, map_sum]
      simp [Finset.sum_apply, Matrix.vecMul, dotProduct]

instance : (gradedModules (k := k) (ω := ω)).Faithful where
  map_injective {X Y f g} h := hom_ext fun i j => by
    classical
    have h1 := congrFun (congrArg (fun T : gradedModules.obj X ⟶ gradedModules.obj Y =>
      T.val.hom (Pi.single i 1)) h) j
    simpa [gradedModules_map_apply] using h1

/-- Two morphisms of graded modules agree if they do on the images of graded vector spaces of
finite dimension: the homogeneous vectors span. -/
theorem hom_ext_gradedModules {M N : GradedModules k G} (a b : M ⟶ N)
    (h : ∀ (X : VecG k ω) (p : gradedModules.obj X ⟶ M), p ≫ a = p ≫ b) : a = b := by
  refine GroupGradedObj.hom_ext (ModuleCat.hom_ext (LinearMap.ext fun v => ?_))
  have hsum : v = ∑ g, (M.proj g).hom v := by
    have h1 := congrArg (fun T : M.obj ⟶ M.obj => T.hom v) M.sum_proj
    simpa using h1.symm
  rw [hsum, map_sum, map_sum]
  refine Finset.sum_congr rfl fun g _ => ?_
  let p : gradedModules.obj (single k ω g) ⟶ M := GroupGradedObj.homMk
    (ModuleCat.ofHom ((LinearMap.proj (R := k) (φ := fun _ : PUnit => k) PUnit.unit).smulRight
      ((M.proj g).hom v))) fun g' => ModuleCat.hom_ext (LinearMap.ext fun f => by
        change (degreeProj (single k ω g) g' f PUnit.unit) • (M.proj g).hom v =
          (M.proj g').hom (f PUnit.unit • (M.proj g).hom v)
        refine Eq.trans (congrArg (· • (M.proj g).hom v)
          (degreeProj_apply (single k ω g) g' f PUnit.unit)) ?_
        rw [map_smul]
        change _ = _ • (M.proj g ≫ M.proj g').hom v
        rw [M.proj_comp]
        by_cases hg : g = g'
        · subst hg
          rw [if_pos rfl, if_pos rfl]
        · rw [if_neg hg, if_neg (fun e : (single k ω g).deg PUnit.unit = g' => hg e)]
          simp)
  have hp := congrArg (fun T : gradedModules.obj (single k ω g) ⟶ N =>
    T.val.hom fun _ => (1 : k)) (h _ p)
  change a.val.hom ((1 : k) • (M.proj g).hom v) = b.val.hom ((1 : k) • (M.proj g).hom v) at hp
  rwa [one_smul] at hp

omit [CommGroup G] in
/-- An object whose space has finite dimension is finitely presentable. -/
theorem isFinitelyPresentable_of_obj (X : GradedModules k G)
    [IsFinitelyPresentable.{0} X.obj] : IsFinitelyPresentable.{0} X := by
  rw [isFinitelyPresentable_iff_preservesFilteredColimits]
  refine ⟨fun J _ _ => ⟨fun {K} => ⟨fun {c} hc => ⟨?_⟩⟩⟩⟩
  have hc' := isColimitOfPreserves (GroupGradedObj.forget G (ModuleCat.{0} k)) hc
  refine Types.FilteredColimit.isColimitOf' _ _ (fun f => ?_) (fun j f₁ f₂ hf => ?_)
  · obtain ⟨j, h, hh⟩ := IsFinitelyPresentable.exists_hom_of_isColimit hc' f.val
    let T : X.obj ⟶ (K.obj j).obj := ∑ a, X.proj a ≫ h ≫ (K.obj j).proj a
    refine ⟨j, GroupGradedObj.homMk T fun g => ?_, GroupGradedObj.hom_ext ?_⟩
    · simp only [T, Preadditive.comp_sum, Preadditive.sum_comp, Category.assoc,
        GroupGradedObj.proj_comp, reassoc_of% (X.proj_comp g)]
      simp [apply_ite, ite_comp]
    · change f.val = T ≫ (c.ι.app j).val
      simp only [T, Preadditive.sum_comp, Category.assoc, (c.ι.app j).comm]
      change h ≫ (c.ι.app j).val = f.val at hh
      simp only [reassoc_of% hh]
      refine Eq.symm (Eq.trans (Finset.sum_congr rfl fun a _ => ?_)
        ((Preadditive.sum_comp _ _ _).symm.trans ((congrArg (· ≫ f.val) X.sum_proj).trans
          (Category.id_comp _))))
      exact (congrArg (X.proj a ≫ ·) (f.comm a).symm).trans
        ((Category.assoc _ _ _).symm.trans (congrArg (· ≫ f.val) (X.proj_comp_self a)))
  · obtain ⟨l, u, v, hl⟩ := IsFinitelyPresentable.exists_eq_of_isColimit hc' f₁.val f₂.val
      (congrArg GroupGradedObj.Hom.val hf)
    refine ⟨IsFiltered.coeq u v, u ≫ IsFiltered.coeqHom u v, GroupGradedObj.hom_ext ?_⟩
    change f₁.val ≫ (K ⋙ GroupGradedObj.forget G (ModuleCat.{0} k)).map _ =
      f₂.val ≫ (K ⋙ GroupGradedObj.forget G (ModuleCat.{0} k)).map _
    have h' := congrArg (fun T => T ≫ (K ⋙ GroupGradedObj.forget G (ModuleCat.{0} k)).map
      (IsFiltered.coeqHom u v)) hl
    simp only [Category.assoc, ← Functor.map_comp] at h'
    rw [h', IsFiltered.coeq_condition]

omit [CommGroup G] [Fintype G] [DecidableEq G] in
/-- A space of coordinates is finitely presentable. -/
theorem isFinitelyPresentable_pi (ι : Type) [Fintype ι] :
    IsFinitelyPresentable.{0} (ModuleCat.of k (ι → k)) := by
  classical
  have := Cardinal.fact_isRegular_aleph0
  rw [isFinitelyPresentable_iff_preservesFilteredColimits]
  have : IsFinitelyPresentable.{0} ι :=
    HasCardinalLT.isCardinalPresentable (hasCardinalLT_of_finite _ _ le_rfl)
  have e : CategoryTheory.forget (ModuleCat.{0} k) ⋙ coyoneda.obj (Opposite.op ι) ≅
      coyoneda.obj (Opposite.op (ModuleCat.of k (ι → k))) :=
    NatIso.ofComponents (fun M =>
      ((ConcreteCategory.homEquiv.trans (TypeCat.Fun.homEquiv _ _)).trans
        (((Pi.basisFun k ι).constr (M' := M) k).toEquiv.trans
          (ModuleCat.homEquiv (M := ModuleCat.of k (ι → k)) (N := M)).symm)).toIso)
      (fun {M N} f => by
        ext v
        refine ModuleCat.hom_ext ((Pi.basisFun k ι).ext fun i => ?_)
        exact ((Pi.basisFun k ι).constr_basis k (M' := N) _ i).trans
          (congrArg f.hom ((Pi.basisFun k ι).constr_basis k (M' := M) _ i)).symm)
  exact ⟨fun J _ _ => preservesColimitsOfShape_of_natIso e⟩

/-- The values of the functor are finitely presentable. -/
theorem isFinitelyPresentable_gradedModules (X : VecG k ω) :
    IsFinitelyPresentable.{0} (gradedModules.obj X) := by
  have : IsFinitelyPresentable.{0} (gradedModules.obj X).obj := isFinitelyPresentable_pi X.ι
  exact isFinitelyPresentable_of_obj _

/-- The tensor product of graded modules preserves colimits in its second variable. -/
theorem preservesColimits_tensorLeft_gradedModules (M : GradedModules k G) :
    PreservesColimitsOfSize.{0, 0} (tensorLeft M) := by
  have : PreservesColimitsOfSize.{0, 0}
      (tensorLeft M ⋙ GroupGradedObj.forget G (ModuleCat.{0} k)) :=
    preservesColimits_of_natIso
      (NatIso.ofComponents (fun _ => Iso.refl _) (fun _ => by simp) :
        GroupGradedObj.forget G (ModuleCat.{0} k) ⋙ tensorLeft M.obj ≅
          tensorLeft M ⋙ GroupGradedObj.forget G (ModuleCat.{0} k))
  exact preservesColimits_of_reflects_of_preserves _ (GroupGradedObj.forget G (ModuleCat.{0} k))

/-- The tensor product of graded modules preserves colimits in its first variable. -/
theorem preservesColimits_tensorRight_gradedModules (M : GradedModules k G) :
    PreservesColimitsOfSize.{0, 0} (tensorRight M) := by
  have : PreservesColimitsOfSize.{0, 0} (tensorRight M.obj) :=
    preservesColimits_of_natIso (BraidedCategory.tensorLeftIsoTensorRight M.obj)
  have : PreservesColimitsOfSize.{0, 0}
      (tensorRight M ⋙ GroupGradedObj.forget G (ModuleCat.{0} k)) :=
    preservesColimits_of_natIso
      (NatIso.ofComponents (fun _ => Iso.refl _) (fun _ => by simp) :
        GroupGradedObj.forget G (ModuleCat.{0} k) ⋙ tensorRight M.obj ≅
          tensorRight M ⋙ GroupGradedObj.forget G (ModuleCat.{0} k))
  exact preservesColimits_of_reflects_of_preserves _ (GroupGradedObj.forget G (ModuleCat.{0} k))

/-! ### The monoidal structure -/

omit [CommGroup G] in
/-- A homogeneous part of a vector is fixed by its projection. -/
theorem proj_proj_gradedModules (M : GradedModules k G) (g : G) (x : M.obj) :
    (M.proj g).hom ((M.proj g).hom x) = (M.proj g).hom x :=
  congrArg (fun T : M.obj ⟶ M.obj => T.hom x) (M.proj_comp_self g)

omit [CommGroup G] in
/-- A vector is the sum of its homogeneous parts. -/
theorem sum_proj_gradedModules (M : GradedModules k G) (x : M.obj) :
    ∑ g, (M.proj g).hom x = x := by
  simpa using congrArg (fun T : M.obj ⟶ M.obj => T.hom x) M.sum_proj

omit [CommGroup G] in
/-- Two linear maps out of a tensor product agree if they do on the tensors of homogeneous
vectors. -/
theorem ext_homogeneous {M N : GradedModules k G} {P : Type} [AddCommGroup P] [Module k P]
    (a b : M.obj ⊗[k] N.obj →ₗ[k] P)
    (h : ∀ g h x y, (M.proj g).hom x = x → (N.proj h).hom y = y →
      a (x ⊗ₜ[k] y) = b (x ⊗ₜ[k] y)) : a = b := by
  refine TensorProduct.ext' fun x y => ?_
  rw [← sum_proj_gradedModules M x, ← sum_proj_gradedModules N y]
  simp only [TensorProduct.sum_tmul, TensorProduct.tmul_sum, map_sum]
  exact Finset.sum_congr rfl fun l _ => Finset.sum_congr rfl fun g _ =>
    h _ _ _ _ (proj_proj_gradedModules _ _ _) (proj_proj_gradedModules _ _ _)

omit [CommGroup G] in
/-- The projection of a homogeneous vector to another degree is zero. -/
theorem proj_of_homogeneous {M : GradedModules k G} {g : G} {x : M.obj}
    (hx : (M.proj g).hom x = x) (h : G) : (M.proj h).hom x = if g = h then x else 0 := by
  by_cases hgh : g = h
  · subst hgh
    rw [if_pos rfl, hx]
  · rw [if_neg hgh, ← hx]
    exact congrArg (fun T : M.obj ⟶ M.obj => T.hom x) (M.proj_comp_of_ne hgh)

/-- The tensor product of homogeneous vectors of degrees `g` and `h` has degree `g h`. -/
theorem tensor_proj_tmul {M N : GradedModules k G} {g h : G} {x : M.obj} {y : N.obj}
    (hx : (M.proj g).hom x = x) (hy : (N.proj h).hom y = y) (n : G) :
    ((M ⊗ N).proj n).hom (x ⊗ₜ[k] y) = if g * h = n then x ⊗ₜ[k] y else 0 := by
  change (GroupGradedObj.tensorProj M N n).hom (x ⊗ₜ[k] y) = _
  simp only [GroupGradedObj.tensorProj, ModuleCat.hom_sum, LinearMap.sum_apply]
  rw [Finset.sum_eq_single g]
  · change (M.proj g).hom x ⊗ₜ[k] (N.proj (g⁻¹ * n)).hom y = _
    rw [hx, proj_of_homogeneous hy]
    by_cases hn : g * h = n
    · rw [if_pos hn, if_pos (by rw [← hn, inv_mul_cancel_left])]
    · rw [if_neg hn, if_neg (fun e => hn (by rw [e, mul_inv_cancel_left])), TensorProduct.tmul_zero]
  · intro i _ hi
    change (M.proj i).hom x ⊗ₜ[k] (N.proj (i⁻¹ * n)).hom y = _
    rw [proj_of_homogeneous hx, if_neg (Ne.symm hi), TensorProduct.zero_tmul]
  · intro hg
    exact absurd (Finset.mem_univ g) hg

/-- The linear map that multiplies the tensor of vectors of degrees `g` and `h` by `c g h`. -/
noncomputable def scalarMap (c : G → G → k) (M N : GradedModules k G) :
    M.obj ⊗[k] N.obj →ₗ[k] M.obj ⊗[k] N.obj :=
  ∑ g, ∑ h, c g h • TensorProduct.map (M.proj g).hom (N.proj h).hom

omit [CommGroup G] in
theorem scalarMap_tmul (c : G → G → k) {M N : GradedModules k G} {g h : G} {x : M.obj}
    {y : N.obj} (hx : (M.proj g).hom x = x) (hy : (N.proj h).hom y = y) :
    scalarMap c M N (x ⊗ₜ[k] y) = c g h • (x ⊗ₜ[k] y) := by
  simp only [scalarMap, LinearMap.sum_apply, LinearMap.smul_apply, TensorProduct.map_tmul,
    proj_of_homogeneous hx, proj_of_homogeneous hy]
  rw [Finset.sum_eq_single g, Finset.sum_eq_single h]
  · simp
  · intro b _ hb
    simp [Ne.symm hb]
  · simp
  · intro b _ hb
    simp [Ne.symm hb]
  · simp

/-- The exchange of homogeneous vectors, multiplied by the scalar of their degrees. -/
noncomputable def gradedBraiding (c : G → G → kˣ) (M N : GradedModules k G) : M ⊗ N ≅ N ⊗ M where
  hom := GroupGradedObj.homMk (ModuleCat.ofHom ((TensorProduct.comm k M.obj N.obj).toLinearMap ∘ₗ
      scalarMap (fun g h => (c g h : k)) M N))
    fun n => ModuleCat.hom_ext (ext_homogeneous _ _ fun g h x y hx hy => by
      change TensorProduct.comm k M.obj N.obj (scalarMap _ M N (((M ⊗ N).proj n).hom (x ⊗ₜ y))) =
        ((N ⊗ M).proj n).hom (TensorProduct.comm k M.obj N.obj (scalarMap _ M N (x ⊗ₜ y)))
      rw [scalarMap_tmul _ hx hy, tensor_proj_tmul hx hy, map_smul, TensorProduct.comm_tmul,
        map_smul, tensor_proj_tmul hy hx, mul_comm h g]
      split_ifs
      · rw [scalarMap_tmul _ hx hy, map_smul, TensorProduct.comm_tmul]
      · simp)
  inv := GroupGradedObj.homMk (ModuleCat.ofHom
      (scalarMap (fun g h => (((c g h)⁻¹ : kˣ) : k)) M N ∘ₗ
        (TensorProduct.comm k N.obj M.obj).toLinearMap))
    fun n => ModuleCat.hom_ext (ext_homogeneous _ _ fun h g y x hy hx => by
      change scalarMap _ M N (TensorProduct.comm k N.obj M.obj (((N ⊗ M).proj n).hom (y ⊗ₜ x))) =
        ((M ⊗ N).proj n).hom (scalarMap _ M N (TensorProduct.comm k N.obj M.obj (y ⊗ₜ x)))
      rw [tensor_proj_tmul hy hx, TensorProduct.comm_tmul, scalarMap_tmul _ hx hy,
        map_smul ((M ⊗ N).proj n).hom, tensor_proj_tmul hx hy, mul_comm g h]
      split_ifs
      · rw [TensorProduct.comm_tmul, scalarMap_tmul _ hx hy]
      · simp)
  hom_inv_id := GroupGradedObj.hom_ext (ModuleCat.hom_ext (ext_homogeneous _ _
    fun g h x y hx hy => by
      change scalarMap _ M N (TensorProduct.comm k N.obj M.obj
        (TensorProduct.comm k M.obj N.obj (scalarMap _ M N (x ⊗ₜ y)))) = x ⊗ₜ y
      rw [scalarMap_tmul _ hx hy, map_smul, map_smul, TensorProduct.comm_tmul,
        TensorProduct.comm_tmul, map_smul, scalarMap_tmul _ hx hy, smul_smul, Units.mul_inv,
        one_smul]))
  inv_hom_id := GroupGradedObj.hom_ext (ModuleCat.hom_ext (ext_homogeneous _ _
    fun h g y x hy hx => by
      change TensorProduct.comm k M.obj N.obj (scalarMap _ M N (scalarMap _ M N
        (TensorProduct.comm k N.obj M.obj (y ⊗ₜ x)))) = y ⊗ₜ x
      rw [TensorProduct.comm_tmul, scalarMap_tmul _ hx hy, map_smul, scalarMap_tmul _ hx hy,
        smul_smul, Units.inv_mul, one_smul, TensorProduct.comm_tmul]))

theorem gradedBraiding_hom_tmul (c : G → G → kˣ) {M N : GradedModules k G} {g h : G} {x : M.obj}
    {y : N.obj} (hx : (M.proj g).hom x = x) (hy : (N.proj h).hom y = y) :
    (gradedBraiding c M N).hom.val.hom (x ⊗ₜ[k] y) = (c g h : k) • (y ⊗ₜ[k] x) := by
  change TensorProduct.comm k M.obj N.obj (scalarMap _ M N (x ⊗ₜ y)) = _
  rw [scalarMap_tmul _ hx hy, map_smul, TensorProduct.comm_tmul]

/-- A tensor product of homogeneous vectors is homogeneous. -/
theorem homogeneous_tmul {M N : GradedModules k G} {g h : G} {x : M.obj} {y : N.obj}
    (hx : (M.proj g).hom x = x) (hy : (N.proj h).hom y = y) :
    ((M ⊗ N).proj (g * h)).hom (x ⊗ₜ[k] y) = x ⊗ₜ[k] y := by
  rw [tensor_proj_tmul hx hy, if_pos rfl]

/-- The graded modules braided by a bicharacter. -/
@[reducible]
noncomputable def gradedBraided (c : G → G → kˣ)
    (hr : ∀ g h l, c g (h * l) = c g h * c g l) (hl : ∀ g h l, c (g * h) l = c g l * c h l) :
    BraidedCategory (GradedModules k G) where
  braiding := gradedBraiding c
  braiding_naturality_right M {N P} f := GroupGradedObj.hom_ext (ModuleCat.hom_ext
    (ext_homogeneous _ _ fun g h x y hx hy => by
      have hfy : (P.proj h).hom (f.val.hom y) = f.val.hom y := by
        conv_rhs => rw [← hy]
        exact (congrArg (fun T : N.obj ⟶ P.obj => T.hom y) (f.comm h)).symm
      change (gradedBraiding c M P).hom.val.hom (x ⊗ₜ f.val.hom y) =
        (f.val ▷ M.obj).hom ((gradedBraiding c M N).hom.val.hom (x ⊗ₜ y))
      rw [gradedBraiding_hom_tmul c hx hfy, gradedBraiding_hom_tmul c hx hy, map_smul]
      rfl))
  braiding_naturality_left {M N} f P := GroupGradedObj.hom_ext (ModuleCat.hom_ext
    (ext_homogeneous _ _ fun g h x y hx hy => by
      have hfx : (N.proj g).hom (f.val.hom x) = f.val.hom x := by
        conv_rhs => rw [← hx]
        exact (congrArg (fun T : M.obj ⟶ N.obj => T.hom x) (f.comm g)).symm
      change (gradedBraiding c N P).hom.val.hom (f.val.hom x ⊗ₜ y) =
        (P.obj ◁ f.val).hom ((gradedBraiding c M P).hom.val.hom (x ⊗ₜ y))
      rw [gradedBraiding_hom_tmul c hfx hy, gradedBraiding_hom_tmul c hx hy, map_smul]
      rfl))
  hexagon_forward M N P := GroupGradedObj.hom_ext (ModuleCat.hom_ext
    (TensorProduct.ext_threefold fun u v w => by
      rw [← sum_proj_gradedModules M u, ← sum_proj_gradedModules N v,
        ← sum_proj_gradedModules P w]
      simp only [TensorProduct.sum_tmul, TensorProduct.tmul_sum, map_sum]
      refine Finset.sum_congr rfl fun l _ => Finset.sum_congr rfl fun h _ =>
        Finset.sum_congr rfl fun g _ => ?_
      have hu := proj_proj_gradedModules M g u
      have hv := proj_proj_gradedModules N h v
      have hw := proj_proj_gradedModules P l w
      generalize (M.proj g).hom u = a at hu ⊢
      generalize (N.proj h).hom v = b at hv ⊢
      generalize (P.proj l).hom w = d at hw ⊢
      change TensorProduct.assoc k N.obj P.obj M.obj
          ((gradedBraiding c M (N ⊗ P)).hom.val.hom (a ⊗ₜ (b ⊗ₜ d))) =
        ((gradedBraiding c M P).hom.val.hom).lTensor N.obj
          (TensorProduct.assoc k N.obj M.obj P.obj
            ((gradedBraiding c M N).hom.val.hom (a ⊗ₜ b) ⊗ₜ d))
      rw [gradedBraiding_hom_tmul c (N := N ⊗ P) hu (homogeneous_tmul hv hw),
        gradedBraiding_hom_tmul c hu hv, map_smul, TensorProduct.assoc_tmul,
        ← TensorProduct.smul_tmul', map_smul, TensorProduct.assoc_tmul, map_smul,
        LinearMap.lTensor_tmul, gradedBraiding_hom_tmul c hu hw, TensorProduct.tmul_smul,
        smul_smul, hr, Units.val_mul]))
  hexagon_reverse M N P := GroupGradedObj.hom_ext (ModuleCat.hom_ext
    (TensorProduct.ext (LinearMap.ext fun u => TensorProduct.ext' fun v w => by
      change (TensorProduct.assoc k P.obj M.obj N.obj).symm
          ((gradedBraiding c (M ⊗ N) P).hom.val.hom ((u ⊗ₜ v) ⊗ₜ w)) =
        ((gradedBraiding c M P).hom.val.hom).rTensor N.obj
          ((TensorProduct.assoc k M.obj P.obj N.obj).symm
            (u ⊗ₜ (gradedBraiding c N P).hom.val.hom (v ⊗ₜ w)))
      rw [← sum_proj_gradedModules M u, ← sum_proj_gradedModules N v,
        ← sum_proj_gradedModules P w]
      simp only [TensorProduct.sum_tmul, TensorProduct.tmul_sum, map_sum]
      refine Finset.sum_congr rfl fun l _ => Finset.sum_congr rfl fun h _ =>
        Finset.sum_congr rfl fun g _ => ?_
      have hu := proj_proj_gradedModules M g u
      have hv := proj_proj_gradedModules N h v
      have hw := proj_proj_gradedModules P l w
      generalize (M.proj g).hom u = a at hu ⊢
      generalize (N.proj h).hom v = b at hv ⊢
      generalize (P.proj l).hom w = d at hw ⊢
      rw [gradedBraiding_hom_tmul c (M := M ⊗ N) (homogeneous_tmul hu hv) hw,
        gradedBraiding_hom_tmul c hv hw, map_smul, TensorProduct.assoc_symm_tmul,
        TensorProduct.tmul_smul, map_smul, TensorProduct.assoc_symm_tmul, map_smul,
        LinearMap.rTensor_tmul, gradedBraiding_hom_tmul c hu hw, ← TensorProduct.smul_tmul',
        smul_smul, hl, Units.val_mul, mul_comm])))

/-- The unit of the functor: the ground field is the space of the unit object. -/
noncomputable def gradedModulesε :
    𝟙_ (GradedModules k G) ≅ (gradedModules (k := k) (ω := ω)).obj (𝟙_ (VecG k ω)) :=
  GroupGradedObj.isoMk (LinearEquiv.funUnique PUnit.{1} k k).symm.toModuleIso fun g =>
    ModuleCat.hom_ext (LinearMap.ext fun (r : k) => funext fun (a : PUnit.{1}) => by
      change (LinearEquiv.funUnique PUnit.{1} k k).symm
          ((GroupGradedObj.single 1 (ModuleCat.of k k)).proj g |>.hom r) a =
        degreeProj (𝟙_ (VecG k ω)) g ((LinearEquiv.funUnique PUnit.{1} k k).symm r) a
      rw [degreeProj_apply, GroupGradedObj.single_proj]
      by_cases hg : g = 1
      · subst hg
        have hd : (𝟙_ (VecG k ω)).deg a = 1 := rfl
        rw [if_pos rfl, if_pos hd]
        rfl
      · rw [if_neg hg, if_neg (fun e : (𝟙_ (VecG k ω)).deg a = g => hg e.symm)]
        rfl)

/-- The tensor product of the spaces of two objects is the space of their tensor product. -/
noncomputable def gradedModulesμ (X Y : VecG k ω) :
    gradedModules.obj X ⊗ gradedModules.obj Y ≅ gradedModules.obj (X ⊗ Y) :=
  GroupGradedObj.isoMk (pairEquiv X Y).toModuleIso fun n => ModuleCat.hom_ext
    (ext_homogeneous _ _ fun g h (v : X.ι → k) (w : Y.ι → k) hv hw =>
      funext fun (p : X.ι × Y.ι) => by
      change pairEquiv X Y (((gradedModules.obj X ⊗ gradedModules.obj Y).proj n).hom (v ⊗ₜ w)) p =
        degreeProj (X ⊗ Y) n (pairEquiv X Y (v ⊗ₜ w)) p
      rw [tensor_proj_tmul hv hw, degreeProj_apply]
      have hz : pairEquiv X Y 0 p = 0 := congrFun (map_zero (pairEquiv X Y)) p
      have hv' := congrFun hv p.1
      have hw' := congrFun hw p.2
      change degreeProj X g v p.1 = v p.1 at hv'
      change degreeProj Y h w p.2 = w p.2 at hw'
      replace hv' := (degreeProj_apply X g v p.1).symm.trans hv'
      replace hw' := (degreeProj_apply Y h w p.2).symm.trans hw'
      change _ = if X.deg p.1 * Y.deg p.2 = n then _ else (0 : k)
      by_cases h1 : X.deg p.1 = g
      · by_cases h2 : Y.deg p.2 = h
        · rw [h1, h2]
          split_ifs
          · rfl
          · exact hz
        · rw [if_neg h2] at hw'
          have h0 : pairEquiv X Y (v ⊗ₜ w) p = 0 := by rw [pairEquiv_tmul, ← hw', mul_zero]
          split_ifs <;> first | rfl | exact h0 | exact hz | exact hz.trans h0.symm
      · rw [if_neg h1] at hv'
        have h0 : pairEquiv X Y (v ⊗ₜ w) p = 0 := by rw [pairEquiv_tmul, ← hv', zero_mul]
        split_ifs <;> first | rfl | exact h0 | exact hz | exact hz.trans h0.symm)

variable (h1 : ∀ a b c, ω.1 a b c = 1)

/-- The monoidal structure of the functor, for a trivial cocycle. -/
noncomputable def gradedModulesCore : (gradedModules (k := k) (ω := ω)).CoreMonoidal where
  εIso := gradedModulesε
  μIso := gradedModulesμ
  μIso_hom_natural_left {X Y} f Z := GroupGradedObj.hom_ext (ModuleCat.hom_ext
    (TensorProduct.ext' fun (v : X.ι → k) (w : Z.ι → k) => funext fun (p : Y.ι × Z.ι) => by
      change pairEquiv Y Z (Matrix.vecMul v (mat f) ⊗ₜ[k] w) p =
        ∑ q : X.ι × Z.ι, pairEquiv X Z (v ⊗ₜ[k] w) q * mat (f ▷ Z) q p
      have hm : ∀ i j, mat (f ▷ Z) (i, j) p = if j = p.2 then mat f i p.1 else 0 :=
        fun i j => mat_whiskerRight f Z (i, j) p
      simp [pairEquiv_tmul, hm, Fintype.sum_prod_type, Matrix.vecMul, dotProduct, Finset.sum_mul,
        mul_right_comm]))
  μIso_hom_natural_right {X Y} Z f := GroupGradedObj.hom_ext (ModuleCat.hom_ext
    (TensorProduct.ext' fun (v : Z.ι → k) (w : X.ι → k) => funext fun (p : Z.ι × Y.ι) => by
      change pairEquiv Z Y (v ⊗ₜ[k] Matrix.vecMul w (mat f)) p =
        ∑ q : Z.ι × X.ι, pairEquiv Z X (v ⊗ₜ[k] w) q * mat (Z ◁ f) q p
      have hm : ∀ i j, mat (Z ◁ f) (i, j) p = if i = p.1 then mat f j p.2 else 0 :=
        fun i j => mat_whiskerLeft Z f (i, j) p
      simp [pairEquiv_tmul, hm, Fintype.sum_prod_type_right, Matrix.vecMul, dotProduct,
        Finset.mul_sum, mul_assoc]))
  associativity X Y Z := GroupGradedObj.hom_ext (ModuleCat.hom_ext
    (TensorProduct.ext_threefold fun (u : X.ι → k) (v : Y.ι → k) (w : Z.ι → k) =>
      funext fun (p : X.ι × Y.ι × Z.ι) => by
      change ∑ q : (X.ι × Y.ι) × Z.ι, pairEquiv (X ⊗ Y) Z (pairEquiv X Y (u ⊗ₜ[k] v) ⊗ₜ[k] w) q *
          mat (α_ X Y Z).hom q p =
        pairEquiv X (Y ⊗ Z) (u ⊗ₜ[k] pairEquiv Y Z (v ⊗ₜ[k] w)) p
      rw [Finset.sum_eq_single ((p.1, p.2.1), p.2.2)]
      · simp [pairEquiv_tmul, mat_associator_hom, h1, mul_assoc]
      · intro q _ hq
        rw [mat_associator_hom, if_neg, mul_zero]
        rintro rfl
        exact hq rfl
      · intro h
        exact absurd (Finset.mem_univ _) h))
  left_unitality X := GroupGradedObj.hom_ext (ModuleCat.hom_ext
    (TensorProduct.ext' fun (c : k) (v : X.ι → k) => funext fun (i : X.ι) => by
      change c * v i = ∑ q : PUnit × X.ι,
        pairEquiv (𝟙_ (VecG k ω)) X ((fun _ => c) ⊗ₜ[k] v) q * mat (λ_ X).hom q i
      simp [pairEquiv_tmul, mat_leftUnitor_hom, h1, Fintype.sum_prod_type]))
  right_unitality X := GroupGradedObj.hom_ext (ModuleCat.hom_ext
    (TensorProduct.ext' fun (v : X.ι → k) (c : k) => funext fun (i : X.ι) => by
      change c * v i = ∑ q : X.ι × PUnit,
        pairEquiv X (𝟙_ (VecG k ω)) (v ⊗ₜ[k] fun _ => c) q * mat (ρ_ X).hom q i
      simp [pairEquiv_tmul, mat_rightUnitor_hom, h1, Fintype.sum_prod_type, mul_comm c]))

/-- The monoidal functor, for a trivial cocycle. -/
@[reducible]
noncomputable def gradedModulesMonoidal : (gradedModules (k := k) (ω := ω)).Monoidal :=
  (gradedModulesCore h1).toMonoidal

theorem gradedModules_μ_eq (X Y : VecG k ω) :
    letI := gradedModulesMonoidal h1
    Functor.LaxMonoidal.μ gradedModules X Y = (gradedModulesμ X Y).hom :=
  rfl

/-- Every graded module is a filtered colimit of graded vector spaces of finite dimension. -/
theorem exists_isColimit_gradedModules (M : GradedModules k G) :
    ∃ (J : Type) (_ : SmallCategory J) (_ : IsFiltered J) (F : J ⥤ VecG k ω)
      (c : Cocone (F ⋙ gradedModules)), c.pt = M ∧ Nonempty (IsColimit c) := by
  obtain ⟨_, -⟩ := (isTensor (k := k) (ω := ω)).abelian
  have := small_skeleton.{0} ω
  have := preservesFiniteColimits_of_additive (gradedModules (k := k) (ω := ω))
  exact exists_isColimit_of_separating gradedModules isFinitelyPresentable_gradedModules
    (fun _ _ a b h => hom_ext_gradedModules a b h) M

/-- The functor turns the braiding of `ζ` into the exchange of homogeneous vectors with the scalars
of `ζ`. -/
theorem gradedModulesμ_comp_map_braiding (ζ : mulAbelianCocycles₃ G kˣ)
    (X Y : VecG k (mulAbelianCocycles₃.toCocycle ζ)) :
    (gradedModulesμ X Y).hom ≫ gradedModules.map (β_ X Y).hom =
      (gradedBraiding (fun g h => ζ.1.2 g h) (gradedModules.obj X) (gradedModules.obj Y)).hom ≫
        (gradedModulesμ Y X).hom := by
  refine GroupGradedObj.hom_ext (ModuleCat.hom_ext (ext_homogeneous
    (M := gradedModules.obj X) (N := gradedModules.obj Y) _ _
    fun g h (v : X.ι → k) (w : Y.ι → k) hv hw => funext fun (q : Y.ι × X.ι) => ?_))
  change ∑ p : X.ι × Y.ι, pairEquiv X Y (v ⊗ₜ[k] w) p * mat (β_ X Y).hom p q =
    (gradedModulesμ Y X).hom.val.hom
      ((gradedBraiding (fun g h => ζ.1.2 g h) (gradedModules.obj X)
        (gradedModules.obj Y)).hom.val.hom (v ⊗ₜ[k] w)) q
  refine Eq.trans ?_ (congrFun (congrArg (gradedModulesμ Y X).hom.val.hom
    (gradedBraiding_hom_tmul (fun g h => ζ.1.2 g h) hv hw)) q).symm
  change _ = pairEquiv Y X ((ζ.1.2 g h : k) • (w ⊗ₜ[k] v)) q
  rw [map_smul, Finset.sum_eq_single (q.2, q.1)]
  · have hb : mat (β_ X Y).hom (q.2, q.1) q = (ζ.1.2 (X.deg q.2) (Y.deg q.1) : k) := if_pos rfl
    have hv' : degreeProj X g v q.2 = v q.2 := congrFun hv q.2
    have hw' : degreeProj Y h w q.1 = w q.1 := congrFun hw q.1
    rw [degreeProj_apply] at hv' hw'
    rw [hb, pairEquiv_tmul, Pi.smul_apply, smul_eq_mul, pairEquiv_tmul]
    by_cases hg : X.deg q.2 = g
    · by_cases hh : Y.deg q.1 = h
      · rw [hg, hh]
        ring
      · rw [if_neg hh] at hw'
        rw [← hw']
        ring
    · rw [if_neg hg] at hv'
      rw [← hv']
      ring
  · intro p _ hp
    have hb : mat (β_ X Y).hom p q = 0 := if_neg fun h => hp (by rw [← h]; rfl)
    rw [hb, mul_zero]
  · intro h
    exact absurd (Finset.mem_univ _) h

/-- The functor is the cocompletion of graded vector spaces of finite dimension. -/
theorem isCocompletion_gradedModules (ζ : mulAbelianCocycles₃ G kˣ)
    (h1 : ∀ a b c, (mulAbelianCocycles₃.toCocycle ζ).1 a b c = 1) :
    letI := gradedModulesMonoidal h1
    IsCocompletion (gradedModules (k := k) (ω := mulAbelianCocycles₃.toCocycle ζ)) := by
  let := gradedModulesMonoidal h1
  have hr : ∀ g h l, ζ.1.2 g (h * l) = ζ.1.2 g h * ζ.1.2 g l := fun g h l => by
    have := ζ.2.2.1 g h l
    change (mulAbelianCocycles₃.toCocycle ζ).1 h l g * _ *
      (mulAbelianCocycles₃.toCocycle ζ).1 g h l =
      _ * (mulAbelianCocycles₃.toCocycle ζ).1 h g l * _ at this
    rw [h1, h1, h1, one_mul, mul_one, mul_one] at this
    rw [this, mul_comm]
  have hl : ∀ g h l, ζ.1.2 (g * h) l = ζ.1.2 g l * ζ.1.2 h l := fun g h l => by
    have := ζ.2.2.2 g h l
    change ((mulAbelianCocycles₃.toCocycle ζ).1 l g h)⁻¹ * _ *
      ((mulAbelianCocycles₃.toCocycle ζ).1 g h l)⁻¹ =
      _ * ((mulAbelianCocycles₃.toCocycle ζ).1 g l h)⁻¹ * _ at this
    rw [h1, h1, h1, inv_one, one_mul, mul_one, mul_one] at this
    exact this
  refine ⟨inferInstance, inferInstance, preservesFiniteColimits_of_additive _,
    inferInstance, isFinitelyPresentable_gradedModules, exists_isColimit_gradedModules,
    preservesColimits_tensorLeft_gradedModules, preservesColimits_tensorRight_gradedModules,
    ⟨gradedBraided (fun g h => ζ.1.2 g h) hr hl, gradedModulesμ_comp_map_braiding ζ⟩⟩

end VecG

end TensorCat
