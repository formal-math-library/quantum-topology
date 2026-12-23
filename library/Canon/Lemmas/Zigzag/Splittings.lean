import Canon.Lemmas.Homology.ConeTwist
import Canon.Lemmas.Zigzag.TensorElements
import Canon.GradedModule.Shift

/-!
# Splittings for the twists of the zigzag algebra

The functor `Q_i = P_i ⊗ₖ e_i -`, with degrees lowered by two, receives the natural map
`η : M → Q_i M`, and `P_i P_j P_i`, `P_i P_i`, `P_i Q_i`, `Q_i P_i` split as the braid relation and
the invertibility of the cone functors of `P_i` require.

## Main definitions

* `ZigzagAlgebra.coevalTensor`, `ZigzagAlgebra.coevaluation`: the functor `Q_i` and the map `η`.
* `ZigzagAlgebra.braidSplitting`: the splitting for neighbours.
* `ZigzagAlgebra.inverseSplitting`: the splitting for the inverse.
-/

universe u

open CategoryTheory Limits

noncomputable section

namespace ZigzagAlgebra

variable {k : Type u} [Field k] {m : ℕ}

attribute [local instance] scalarModule

local instance (M : GradedModuleCatB (grading k m)) :
    IsScalarTower k (ZigzagAlgebra k m) M :=
  IsScalarTower.of_algebraMap_smul fun _ _ => rfl

local instance (M : GradedModuleCatB (grading k m)) :
    SMulCommClass (ZigzagAlgebra k m) k M :=
  SMulCommClass.symm k (ZigzagAlgebra k m) M

variable (i j : Fin m)

theorem loopFun_eq_zero (a : ℤ) (ha : a ≠ 2) (p : ZigzagAlgebra k m) (hp : p ∈ grading k m a) :
    loopFun k i p = 0 := by
  rw [loopFun_apply, hp.2.2 ha, Pi.zero_apply]

/-- A morphism out of `P_i ⊗ₖ e_i M` is determined by pure tensors. -/
theorem projectiveTensor_hom_ext {M N : ModuleCat k m} {f g : (projectiveTensor i).obj M ⟶ N}
    (h : ∀ p hp v, f.hom.1 (tmulP p hp v) = g.hom.1 (tmulP p hp v)) : f = g :=
  ObjectProperty.hom_ext _ (GradedModuleCatB.hom_ext (LinearMap.ext fun x =>
    tensor_induction (motive := fun x => f.hom.1 x = g.hom.1 x) ((map_zero _).trans (map_zero
        _).symm) h
      (fun y z hy hz => (map_add f.hom.1 y z).trans
        ((congrArg₂ (· + ·) hy hz).trans (map_add g.hom.1 y z).symm)) x))

theorem finiteModules_shift (a : ℤ) {M : GradedModuleCatB (grading k m)}
    (h : finiteModules k m M) : finiteModules k m (M.shift a) := h

/-- `Q_i`: the functor `P_i ⊗ₖ e_i -` with the degrees lowered by two. -/
def coevalTensor : ModuleCat k m ⥤ ModuleCat k m where
  obj M := ⟨(projectiveTensorObj i M.obj).shift (-2),
    finiteModules_shift (-2) (finite_projectiveTensorObj i M.obj M.2)⟩
  map {M N} f := ObjectProperty.homMk
    ((GradedModuleCatB.shiftFunctor (grading k m) (-2)).map
      (GradedModuleCatB.ofLinearMap (M := projectiveTensorObj i M.obj)
        (N := projectiveTensorObj i N.obj) (projectiveTensorMap i f.hom)
        fun _ _ hx => projectiveTensorMap_mem i f.hom hx))
  map_id _ := ObjectProperty.hom_ext _ (GradedModuleCatB.hom_ext
    (TensorProduct.AlgebraTensorModule.ext fun _ _ => rfl))
  map_comp _ _ := ObjectProperty.hom_ext _ (GradedModuleCatB.hom_ext
    (TensorProduct.AlgebraTensorModule.ext fun _ _ => rfl))

instance : (coevalTensor (k := k) i).Additive where
  map_add {_ _ f g} := ObjectProperty.hom_ext _ (GradedModuleCatB.hom_ext
    (TensorProduct.AlgebraTensorModule.ext fun v w =>
      TensorProduct.tmul_add (R := k) (v : projectiveIdeal (k := k) i) (idemPartMap i f.hom w)
        (idemPartMap i g.hom w)))

/-- A morphism out of `Q_i M` is determined by pure tensors. -/
theorem coevalTensor_hom_ext {M N : ModuleCat k m} {f g : (coevalTensor i).obj M ⟶ N}
    (h : ∀ p hp v, f.hom.1 (tmulP (M := M.obj) (i := i) p hp v) =
      g.hom.1 (tmulP (M := M.obj) (i := i) p hp v)) : f = g :=
  ObjectProperty.hom_ext _ (GradedModuleCatB.hom_ext (LinearMap.ext fun x =>
    tensor_induction (i := i) (M := M.obj) (motive := fun x => f.hom.1 x = g.hom.1 x) ((map_zero
        _).trans (map_zero _).symm) h
      (fun y z hy hz => (map_add f.hom.1 y z).trans
        ((congrArg₂ (· + ·) hy hz).trans (map_add g.hom.1 y z).symm)) x))

variable {i j}

variable (i) in
/-- The underlying map of `η : M → Q_i M`. -/
def coevaluationFun (M : GradedModuleCatB (grading k m)) (x : M) : projectiveTensorObj i M :=
  tmulP (e i) (e_mul_e i) (smulIdem (X i) (e_mul_X i) x) +
    tmulP (X i) (X_mem i) (smulIdem (e i) (e_mul_e i) x) +
    ∑ l, tmulP (arrowVec l i) (arrowVec_mul_e l i) (smulIdem (arrowVec i l) (e_mul_arrowVec i l) x)

theorem coevaluationFun_add (M : GradedModuleCatB (grading k m)) (x y : M) :
    coevaluationFun i M (x + y) = coevaluationFun i M x + coevaluationFun i M y := by
  simp only [coevaluationFun, map_add, tmulP_add, Finset.sum_add_distrib]
  abel

variable (i) in
/-- The tensor `(p e_i) ⊗ e_i w`, additive in both arguments. -/
def tensorPair (M : GradedModuleCatB (grading k m)) (p : ZigzagAlgebra k m) (w : M) :
    projectiveTensorObj i M :=
  tmulP (p * e i) (by rw [mul_assoc, e_mul_e]) (smulIdem (e i) (e_mul_e i) w)

theorem tensorPair_add_left (M : GradedModuleCatB (grading k m)) (p q : ZigzagAlgebra k m) (w : M) :
    tensorPair i M (p + q) w = tensorPair i M p w + tensorPair i M q w :=
  (tmulP_congr (add_mul p q (e i)) _ _).trans
    (tmulP_add_left _ _ (by rw [mul_assoc, e_mul_e]) (by rw [mul_assoc, e_mul_e]) _)

theorem tensorPair_add_right (M : GradedModuleCatB (grading k m)) (p : ZigzagAlgebra k m)
    (v w : M) : tensorPair i M p (v + w) = tensorPair i M p v + tensorPair i M p w := by
  rw [tensorPair, map_add, tmulP_add]
  rfl

theorem tensorPair_smul_right (M : GradedModuleCatB (grading k m)) (c : k) (p : ZigzagAlgebra k m)
    (w : M) : tensorPair i M p (c • w) = tensorPair i M (c • p) w := by
  rw [tensorPair, map_smul, ← tmulP_smul_left]
  exact tmulP_congr (smul_mul_assoc c p (e i)).symm _ _

theorem tensorPair_eq (M : GradedModuleCatB (grading k m)) {p a : ZigzagAlgebra k m}
    (hp : p * e i = p) (ha : e i * a = a) (x : M) :
    tmulP p hp (smulIdem a ha x) = tensorPair i M p (a • x) := by
  rw [tensorPair, tmulP_congr hp.symm]
  exact congrArg _ (Subtype.ext (show a • x = (e i : ZigzagAlgebra k m) • a • x by
    rw [smul_smul, ha]))

theorem smul_tensorPair (M : GradedModuleCatB (grading k m)) (a p : ZigzagAlgebra k m) (w : M) :
    a • tensorPair i M p w = tensorPair i M (a * p) w :=
  (smul_tmulP a _ _ _).trans (tmulP_congr (mul_assoc a p (e i)).symm _ _)

theorem tensorPair_sum_left {ι : Type*} (M : GradedModuleCatB (grading k m)) (s : Finset ι)
    (f : ι → ZigzagAlgebra k m) (w : M) :
    tensorPair i M (∑ l ∈ s, f l) w = ∑ l ∈ s, tensorPair i M (f l) w :=
  map_sum (AddMonoidHom.mk' (fun p => tensorPair i M p w)
    fun p q => tensorPair_add_left M p q w) f s

theorem tensorPair_sum_right {ι : Type*} (M : GradedModuleCatB (grading k m)) (s : Finset ι)
    (p : ZigzagAlgebra k m) (f : ι → M) :
    tensorPair i M p (∑ l ∈ s, f l) = ∑ l ∈ s, tensorPair i M p (f l) :=
  map_sum (AddMonoidHom.mk' (tensorPair i M p) (tensorPair_add_right M p)) f s

theorem coevaluationFun_eq (M : GradedModuleCatB (grading k m)) (x : M) :
    coevaluationFun i M x = tensorPair i M (e i) ((X i : ZigzagAlgebra k m) • x) +
      tensorPair i M (X i) ((e i : ZigzagAlgebra k m) • x) +
      ∑ l, tensorPair i M (arrowVec l i) ((arrowVec i l : ZigzagAlgebra k m) • x) := by
  simp only [coevaluationFun, tensorPair_eq]

theorem coevaluationFun_smul (M : GradedModuleCatB (grading k m)) (a : ZigzagAlgebra k m) (x : M) :
    coevaluationFun i M (a • x) = a • coevaluationFun i M x := by
  have hl : ∀ l, (arrowVec i l : ZigzagAlgebra k m) * a =
      a.idem l • arrowVec i l + a.arrowAt l i • X i ∨ ((arrowVec i l : ZigzagAlgebra k m) = 0 ∧
        (arrowVec l i : ZigzagAlgebra k m) = 0) := fun l => by
    by_cases h : (i : ℕ) + 1 = l ∨ (l : ℕ) + 1 = i
    · exact Or.inl (arrowVec_mul a h)
    · exact Or.inr ⟨arrowVec_eq_zero h, arrowVec_eq_zero (fun h' => h h'.symm)⟩
  have hterm : ∀ l, tensorPair i M (arrowVec l i) (((arrowVec i l : ZigzagAlgebra k m) * a) • x) =
      tensorPair i M (a.idem l • arrowVec l i) ((arrowVec i l : ZigzagAlgebra k m) • x) +
        tensorPair i M (a.arrowAt l i • arrowVec l i) ((X i : ZigzagAlgebra k m) • x) := fun l => by
    rcases hl l with h | ⟨h, h'⟩
    · rw [h, add_smul, smul_assoc, smul_assoc, tensorPair_add_right, tensorPair_smul_right,
        tensorPair_smul_right]
    · simp [h, h', tensorPair, tmulP_zero_left, tmulP_zero]
  have hterm' : ∀ l, tensorPair i M (a * arrowVec l i) ((arrowVec i l : ZigzagAlgebra k m) • x) =
      tensorPair i M (a.idem l • arrowVec l i) ((arrowVec i l : ZigzagAlgebra k m) • x) +
        tensorPair i M (a.arrowAt i l • X i) ((arrowVec i l : ZigzagAlgebra k m) • x) := fun l => by
    by_cases h : (l : ℕ) + 1 = i ∨ (i : ℕ) + 1 = l
    · rw [mul_arrowVec a h, tensorPair_add_left]
    · simp [arrowVec_eq_zero h, arrowVec_eq_zero (fun h' => h h'.symm), tensorPair, tmulP_zero]
  simp only [coevaluationFun_eq, smul_add, Finset.smul_sum, smul_tensorPair, smul_smul, hterm,
    hterm', X_mul, e_mul, mul_X, mul_e, add_smul, smul_assoc, Finset.sum_smul,
    tensorPair_add_left, tensorPair_add_right, tensorPair_sum_left, tensorPair_sum_right,
    tensorPair_smul_right, Finset.sum_add_distrib]
  abel

theorem coevaluationFun_mem (M : GradedModuleCatB (grading k m)) {n : ℤ} {x : M}
    (hx : x ∈ M.deg n) : coevaluationFun i M x ∈ (projectiveTensorObj i M).deg (n + 2) := by
  refine add_mem (add_mem ?_ ?_) (AddSubgroup.sum_mem _ fun l _ => ?_)
  · exact tmulP_mem_deg _ (by ring) (e_mem_grading i) (M.smul_mem (X_mem_grading i) hx)
  · exact tmulP_mem_deg _ (by ring) (X_mem_grading i) (M.smul_mem (e_mem_grading i) hx)
  · exact tmulP_mem_deg _ (by ring) (arrowVec_mem_grading l i) (M.smul_mem (arrowVec_mem_grading i
      l) hx)

theorem coevaluationFun_natural {M N : GradedModuleCatB (grading k m)} (f : M ⟶ N) (x : M) :
    coevaluationFun i N (f.1 x) = projectiveTensorMap i f (coevaluationFun i M x) := by
  have h : ∀ (a : ZigzagAlgebra k m) (ha : e i * a = a), smulIdem a ha (f.1 x) =
      idemPartMap i f (smulIdem a ha x) := fun a _ => Subtype.ext (map_smul f.1 a x).symm
  simp only [coevaluationFun, h]
  erw [map_add, map_add, map_sum]
  rfl

variable (i) in
/-- The natural map `η : M → Q_i M`. -/
def coevaluation : 𝟭 (ModuleCat k m) ⟶ coevalTensor i where
  app M := ObjectProperty.homMk (GradedModuleCatB.ofLinearMap (N := ((coevalTensor i).obj M).obj)
    { toFun := coevaluationFun i M.obj
      map_add' := coevaluationFun_add M.obj
      map_smul' := coevaluationFun_smul M.obj }
    fun n x hx => by
      change coevaluationFun i M.obj x ∈ (projectiveTensorObj i M.obj).deg (n - -2)
      rw [sub_neg_eq_add]
      exact coevaluationFun_mem M.obj hx)
  naturality M N f := ObjectProperty.hom_ext _
    (GradedModuleCatB.hom_ext_apply fun x => coevaluationFun_natural f.hom x)

variable (i) in
/-- The coordinate of `X` on the `e_i`-part of `P_i ⊗ₖ e_i M`. -/
abbrev loopPart (M : GradedModuleCatB (grading k m)) :
    idemPart i (projectiveTensorObj i M) →ₗ[k] idemPart i M :=
  coordMap (loopFun k i) i M ∘ₗ (idemPart i (projectiveTensorObj i M)).subtype

/-- The map `w ↦ (i | j) ⊗ ((j | i) ⊗ w)`. -/
def doubleArr (M : GradedModuleCatB (grading k m)) :
    idemPart i M →ₗ[k] idemPart i (projectiveTensorObj j (projectiveTensorObj i M)) :=
  insertMap (arrowVec i j) (e_mul_arrowVec i j) (arrowVec_mul_e i j) ∘ₗ
    insertMap (arrowVec j i) (e_mul_arrowVec j i) (arrowVec_mul_e j i)

variable (i j)

/-- The projection `P_i P_i M → P_i P_j P_i M`. -/
def braidProj (M : ModuleCat k m) :
    (projectiveTensor i).obj ((projectiveTensor i).obj M) ⟶
      (projectiveTensor i).obj ((projectiveTensor j).obj ((projectiveTensor i).obj M)) :=
  ObjectProperty.homMk (GradedModuleCatB.ofLinearMap
    (mapTensor (doubleArr (j := j) M.obj ∘ₗ loopPart i M.obj)) fun n x hx =>
      mapTensor_mem _ 0 (fun n v hv => by
        have h := coordMap_mem (loopFun k i) 2 (fun a ha p hp => loopFun_eq_zero i a ha p hp) hv
        exact tmulP_mem_deg _ (by ring) (arrowVec_mem_grading i j)
          (tmulP_mem_deg _ rfl (arrowVec_mem_grading j i) h))
        (add_zero n) hx)

/-- The section `p ⊗ v ↦ p ⊗ (e ⊗ v)` of `P_i ε`. -/
def unitSection (M : ModuleCat k m) :
    (projectiveTensor i).obj M ⟶ (projectiveTensor i).obj ((projectiveTensor i).obj M) :=
  ObjectProperty.homMk (GradedModuleCatB.ofLinearMap
    (mapTensor (insertMap (e i) (e_mul_e i) (e_mul_e i))) fun n x hx =>
      mapTensor_mem _ 0 (fun n v hv => by
        rw [add_zero]
        exact tmulP_mem_deg _ (zero_add n) (e_mem_grading i) hv) (add_zero n) hx)

/-- The projection `Q_i P_i M → P_i M`, on graded modules. -/
def inverseProjLowerHom (M : GradedModuleCatB (grading k m)) :
    (projectiveTensorObj i (projectiveTensorObj i M)).shift (-2) ⟶ projectiveTensorObj i M :=
  GradedModuleCatB.ofLinearMap (M := (projectiveTensorObj i (projectiveTensorObj i M)).shift (-2))
    (mapTensor (loopPart i M)) fun n x hx =>
      mapTensor_mem (loopPart i M) (-2)
        (fun n v hv => by
          rw [← sub_eq_add_neg]
          exact coordMap_mem (loopFun k i) 2 (fun a ha p hp => loopFun_eq_zero i a ha p hp) hv)
        (by ring) (show x ∈ (projectiveTensorObj i _).deg (n - -2) from hx)

/-- The projection `Q_i P_i M → P_i M`. -/
def inverseProj (M : ModuleCat k m) :
    (coevalTensor i).obj ((projectiveTensor i).obj M) ⟶ (projectiveTensor i).obj M :=
  ObjectProperty.homMk (inverseProjLowerHom i M.obj)

/-- The section of `Q_i ε`. -/
def inverseSection (M : ModuleCat k m) :
    (coevalTensor i).obj M ⟶ (coevalTensor i).obj ((projectiveTensor i).obj M) :=
  ObjectProperty.homMk
    ((GradedModuleCatB.shiftFunctor (grading k m) (-2)).map (unitSection i M).hom)

/-- The `e_i`-part does not see a shift of the grading. -/
def idemShiftEquiv (a : ℤ) (N : GradedModuleCatB (grading k m)) :
    idemPart i (N.shift a) ≃ₗ[k] idemPart i N where
  toFun v := ⟨v.1, v.2⟩
  invFun v := ⟨v.1, v.2⟩
  map_add' _ _ := rfl
  map_smul' _ _ := rfl
  left_inv _ := rfl
  right_inv _ := rfl

theorem idemShiftEquiv_mem {a n : ℤ} {N : GradedModuleCatB (grading k m)}
    {v : idemPart i (N.shift a)} (hv : v ∈ idemDeg i (N.shift a) n) :
    idemShiftEquiv i a N v ∈ idemDeg i N (n - a) := hv

theorem idemShiftEquiv_symm_mem {a n n' : ℤ} (h : n' - a = n) {N : GradedModuleCatB (grading k m)}
    {v : idemPart i N} (hv : v ∈ idemDeg i N n) :
    (idemShiftEquiv i a N).symm v ∈ idemDeg i (N.shift a) n' := by
  subst h
  exact hv

/-- The loop coordinate of the `e_i`-part of `Q_i M`. -/
abbrev shiftLoopPart (M : GradedModuleCatB (grading k m)) :
    idemPart i ((projectiveTensorObj i M).shift (-2)) →ₗ[k] idemPart i M :=
  loopPart i M ∘ₗ (idemShiftEquiv i (-2) (projectiveTensorObj i M)).toLinearMap

/-- The map `v ↦ e ⊗ v` to the `e_i`-part of `Q_i M`. -/
abbrev shiftInsert (M : GradedModuleCatB (grading k m)) :
    idemPart i M →ₗ[k] idemPart i ((projectiveTensorObj i M).shift (-2)) :=
  (idemShiftEquiv i (-2) (projectiveTensorObj i M)).symm.toLinearMap ∘ₗ
    insertMap (e i) (e_mul_e i) (e_mul_e i)

theorem shiftLoopPart_mem (M : GradedModuleCatB (grading k m)) (n : ℤ)
    (v : idemPart i ((projectiveTensorObj i M).shift (-2)))
    (hv : v ∈ idemDeg i ((projectiveTensorObj i M).shift (-2)) n) :
    shiftLoopPart i M v ∈ idemDeg i M (n + 0) := by
  have h := coordMap_mem (loopFun k i) 2 (fun a ha p hp => loopFun_eq_zero i a ha p hp)
    (idemShiftEquiv_mem i hv)
  rwa [sub_neg_eq_add, add_sub_cancel_right, ← add_zero n] at h

theorem shiftInsert_mem (M : GradedModuleCatB (grading k m)) (n : ℤ) (v : idemPart i M)
    (hv : v ∈ idemDeg i M n) :
    shiftInsert i M v ∈ idemDeg i ((projectiveTensorObj i M).shift (-2)) (n + -2) :=
  idemShiftEquiv_symm_mem i (by ring)
    (show insertMap (e i) (e_mul_e i) (e_mul_e i) v ∈ idemDeg i (projectiveTensorObj i M) n from
      tmulP_mem_deg _ (zero_add n) (e_mem_grading i) hv)

/-- The projection `P_i Q_i M → P_i M`, on graded modules. -/
def inverseProjHom (M : GradedModuleCatB (grading k m)) :
    projectiveTensorObj i ((projectiveTensorObj i M).shift (-2)) ⟶ projectiveTensorObj i M :=
  GradedModuleCatB.ofLinearMap (mapTensor (shiftLoopPart i M)) fun n _ hx =>
    mapTensor_mem _ 0 (shiftLoopPart_mem i M) (add_zero n) hx

/-- The section of `ε` at `Q_i M`, on graded modules. -/
def inverseSectionHom (M : GradedModuleCatB (grading k m)) :
    (projectiveTensorObj i M).shift (-2) ⟶
      projectiveTensorObj i ((projectiveTensorObj i M).shift (-2)) :=
  GradedModuleCatB.ofLinearMap (M := (projectiveTensorObj i M).shift (-2))
    (mapTensor (shiftInsert i M)) fun n x hx =>
      mapTensor_mem _ (-2) (shiftInsert_mem i M) (by ring)
        (show x ∈ (projectiveTensorObj i M).deg (n - -2) from hx)

/-- The projection `P_i Q_i M → P_i M`. -/
def inverseProj' (M : ModuleCat k m) :
    (projectiveTensor i).obj ((coevalTensor i).obj M) ⟶ (projectiveTensor i).obj M :=
  ObjectProperty.homMk (inverseProjHom i M.obj)

/-- The section `p ⊗ v ↦ p ⊗ (e ⊗ v)` of `ε` at `Q_i M`. -/
def inverseSection' (M : ModuleCat k m) :
    (coevalTensor i).obj M ⟶ (projectiveTensor i).obj ((coevalTensor i).obj M) :=
  ObjectProperty.homMk (inverseSectionHom i M.obj)

variable {i j} {M N : GradedModuleCatB (grading k m)}

theorem loopPart_insert_e (v : idemPart i M) :
    loopPart i M (insertMap (e i) (e_mul_e i) (e_mul_e i) v) = 0 := by
  simp [loopPart, coordMap_tmulP]

theorem loopPart_coevaluation (v : idemPart i M)
    (h : (e i : ZigzagAlgebra k m) • coevaluationFun i M v = coevaluationFun i M v) :
    loopPart i M ⟨coevaluationFun i M v, h⟩ = v := by
  refine Subtype.ext ?_
  simp [loopPart, coevaluationFun, coordMap_tmulP, smulIdem_coe, idemPart.smul_coe]

theorem mapTensor_loopPart_coevaluation (p : ZigzagAlgebra k m) (hp : p * e i = p)
    (v : idemPart i M) :
    mapTensor (loopPart i M) (coevaluationFun i (projectiveTensorObj i M) (tmulP p hp v)) =
      tmulP p hp v := by
  have h : ∀ (a : ZigzagAlgebra k m) (ha : e i * a = a),
      loopPart i M (smulIdem a ha (tmulP p hp v)) = (a * p).loop i • v := fun a ha => by
    exact (congrArg (coordMap (loopFun k i) i M) (smul_tmulP a p hp v)).trans
      (coordMap_tmulP _ _ _ _)
  have hpair : ∀ (q : ZigzagAlgebra k m) (hq : q * e i = q),
      tmulP q hq v = tensorPair i M q v := fun q hq => by
    rw [tensorPair, tmulP_congr hq.symm]
    exact congrArg _ (Subtype.ext (idemPart.smul_coe v).symm)
  simp only [coevaluationFun, map_add, map_sum, mapTensor_tmulP, h, ← tmulP_smul_left]
  have hid : p = (X i * p).loop i • e i + ((e i * p).loop i • X i +
      ∑ l, (arrowVec i l * p).loop i • arrowVec l i) := by
    conv_lhs => rw [← hp, mul_e]
    rw [add_assoc]
    congr 1
    · simp
    · congr 1
      · simp
      · refine Finset.sum_congr rfl fun l _ => ?_
        by_cases h : (l : ℕ) + 1 = i ∨ (i : ℕ) + 1 = l
        · simp [arrowVec_mul p h.symm]
        · simp [arrowVec_eq_zero h]
  simp only [hpair]
  conv_rhs => rw [hid]
  simp only [tensorPair_add_left, tensorPair_sum_left]
  abel

theorem arrowVec_smul_tmulP (h : (i : ℕ) + 1 = j ∨ (j : ℕ) + 1 = i) (w : idemPart i M) :
    (arrowVec i j : ZigzagAlgebra k m) • tmulP (M := M) (arrowVec j i) (arrowVec_mul_e j i) w =
      tmulP (X i) (X_mem i) w :=
  (smul_tmulP _ _ _ _).trans (tmulP_congr (arrowVec_mul_arrowVec h) _ _)

/-- `doubleArr` inverts the coordinate of `ε`. -/
theorem doubleArr_loopPart (h : (i : ℕ) + 1 = j ∨ (j : ℕ) + 1 = i)
    (y : idemPart i (projectiveTensorObj j (projectiveTensorObj i M))) :
    doubleArr (j := j) M (coordMap (loopFun k i) i M
        (evaluationMap j (projectiveTensorObj i M) y.1)) = y := by
  have hij : i ≠ j := fun hh => by subst hh; omega
  obtain ⟨v, hv⟩ := exists_eq_tmulP_arrowVec hij y
  obtain ⟨w, hw⟩ := exists_eq_tmulP_arrowVec hij.symm v
  have hL : coordMap (loopFun k i) i M (evaluationMap j (projectiveTensorObj i M) y.1) = w := by
    rw [hv, evaluationMap_tmulP, hw, arrowVec_smul_tmulP h, coordMap_tmulP]
    simp
  rw [hL]
  refine Subtype.ext (Eq.trans ?_ hv.symm)
  exact congrArg (tmulP (arrowVec i j) (arrowVec_mul_e i j)) (Subtype.ext hw.symm)

theorem evaluationMap_e (q : ZigzagAlgebra k m) (hq : q * e i = q) (v : idemPart i M) :
    evaluationMap i (projectiveTensorObj i M)
      (tmulP q hq (insertMap (e i) (e_mul_e i) (e_mul_e i) v)) = tmulP q hq v :=
  (evaluationMap_tmulP _ _ _).trans ((smul_tmulP _ _ _ _).trans (tmulP_congr hq _ _))

/-- The two nested evaluations of `(i | j) ⊗ (j | i) ⊗ w`. -/
theorem doubleArr_evaluation (h : (i : ℕ) + 1 = j ∨ (j : ℕ) + 1 = i) (w : idemPart i M) :
    evaluationMap j (projectiveTensorObj i M) (doubleArr (j := j) M w).1 =
      tmulP (X i) (X_mem i) w :=
  (evaluationMap_tmulP _ _ _).trans (arrowVec_smul_tmulP h w)

theorem coordMap_projectiveTensorMap (φ : ZigzagAlgebra k m →ₗ[k] k) (f : M ⟶ N)
    (x : projectiveTensorObj i M) :
    coordMap φ i N (projectiveTensorMap i f x) = idemPartMap i f (coordMap φ i M x) := by
  induction x using tensor_induction with
  | zero => erw [map_zero, map_zero]
  | tmul p hp v => exact (map_smul (idemPartMap i f) (φ p) v).symm
  | add x y hx hy =>
    erw [map_add, map_add, map_add, map_add, hx, hy]

/-- The evaluation of `e ⊗ v + X ⊗ w`. -/
theorem evaluationMap_idemPart (x : idemPart i (projectiveTensorObj i M)) :
    evaluationMap i M x.1 = (coordMap (idemFun k i) i M x.1 : M) +
      (X i : ZigzagAlgebra k m) • (loopPart i M x : M) := by
  conv_lhs => rw [eq_tmulP_add_tmulP x]
  erw [map_add]
  exact congrArg (· + _) (idemPart.smul_coe _)

/-- The sum of the three terms of the splitting of `P_i P_i`, on the `e_i`-part. -/
theorem braid_total (x a : idemPart i (projectiveTensorObj i M)) (b c : idemPart i M)
    (ha : a.1 = tmulP (X i) (X_mem i) (loopPart i M x))
    (hb : (b : M) = evaluationMap i M a.1) (hc : (c : M) = evaluationMap i M x.1) :
    a - insertMap (e i) (e_mul_e i) (e_mul_e i) b + insertMap (e i) (e_mul_e i) (e_mul_e i) c = x
        := by
  have hbc : c = coordMap (idemFun k i) i M x.1 + b := Subtype.ext (by
    rw [Submodule.coe_add, hb, hc, ha, evaluationMap_tmulP, evaluationMap_idemPart])
  refine Subtype.ext ?_
  rw [eq_tmulP_add_tmulP x, hbc, map_add, Submodule.coe_add, Submodule.coe_sub,
    Submodule.coe_add, insertMap_coe, insertMap_coe, ha]
  simp only [loopPart, LinearMap.coe_comp, Function.comp_apply, Submodule.subtype_apply]
  abel

/-- The splitting of `P_i P_i` for neighbours `i`, `j`. -/
def braidSplitting (h : (i : ℕ) + 1 = j ∨ (j : ℕ) + 1 = i) :
    CochainComplex.BraidSplitting (evaluation (k := k) i) (evaluation j) where
  r := braidProj i j
  t := unitSection i
  r_natural M N f := projectiveTensor_hom_ext i fun p hp x => by
    refine congrArg (tmulP p hp) ?_
    change doubleArr (j := j) N.obj (coordMap (loopFun k i) i N.obj
      (projectiveTensorMap i f.hom x.1)) = idemPartMap i _ (doubleArr (j := j) M.obj
        (loopPart i M.obj x))
    exact (congrArg (doubleArr (j := j) N.obj)
      (coordMap_projectiveTensorMap (loopFun k i) f.hom x.1)).trans rfl
  t_natural M N f := projectiveTensor_hom_ext i fun p hp x => rfl
  a_r M := projectiveTensor_hom_ext i fun p hp y =>
    congrArg (tmulP p hp) (doubleArr_loopPart h y)
  t_map M := projectiveTensor_hom_ext i fun p hp v => by
    refine congrArg (tmulP p hp) (Subtype.ext ?_)
    exact (evaluationMap_tmulP _ _ _).trans (idemPart.smul_coe v)
  t_app M := projectiveTensor_hom_ext i fun p hp v => evaluationMap_e p hp v
  t_r M := projectiveTensor_hom_ext i fun p hp v => by
    change tmulP p hp (doubleArr (j := j) M.obj (loopPart i M.obj
      (insertMap (e i) (e_mul_e i) (e_mul_e i) v))) = 0
    rw [loopPart_insert_e, map_zero, tmulP_zero]
  total M := projectiveTensor_hom_ext i fun p hp x => by
    let D := doubleArr (j := j) M.obj (loopPart i M.obj x)
    let a : idemPart i (projectiveTensorObj i M.obj) :=
      idemPartMap i ((evaluation j).app ((projectiveTensor i).obj M)).hom D
    let b : idemPart i M.obj := idemPartMap i ((evaluation i).app M).hom a
    let c : idemPart i M.obj := idemPartMap i ((evaluation i).app M).hom x
    change tmulP p hp a - tmulP p hp (insertMap (e i) (e_mul_e i) (e_mul_e i) b) +
      tmulP p hp (insertMap (e i) (e_mul_e i) (e_mul_e i) c) = tmulP p hp x
    rw [← tmulP_sub, ← tmulP_add]
    exact congrArg (tmulP p hp) (braid_total x a b c (doubleArr_evaluation h _) rfl rfl)

theorem mapTensor_loopPart_coevaluationFun (y : projectiveTensorObj i M) :
    mapTensor (loopPart i M) (coevaluationFun i (projectiveTensorObj i M) y) = y := by
  induction y using tensor_induction with
  | zero =>
    have h := coevaluationFun_add (projectiveTensorObj i M) (i := i) 0 0
    rw [add_zero] at h
    rw [left_eq_add.mp h, map_zero]
  | tmul p hp v => exact mapTensor_loopPart_coevaluation p hp v
  | add x y hx hy => rw [coevaluationFun_add, map_add, hx, hy]

/-- The map `w ↦ X ⊗ w - e ⊗ X w`. -/
def kerInsert (M : GradedModuleCatB (grading k m)) :
    idemPart i M →ₗ[k] idemPart i (projectiveTensorObj i M) :=
  insertMap (X i) (e_mul_X i) (X_mem i) -
    insertMap (e i) (e_mul_e i) (e_mul_e i) ∘ₗ smulIdem (X i) (e_mul_X i) ∘ₗ (idemPart i M).subtype

theorem kerInsert_loopPart (x : idemPart i (projectiveTensorObj i M)) (c : idemPart i M)
    (hc : (c : M) = evaluationMap i M x.1) :
    x - insertMap (e i) (e_mul_e i) (e_mul_e i) c = kerInsert M (loopPart i M x) := by
  have h : c = coordMap (idemFun k i) i M x.1 +
      smulIdem (X i) (e_mul_X i) (loopPart i M x : M) := Subtype.ext (by
    rw [Submodule.coe_add, hc, evaluationMap_idemPart]
    rfl)
  refine Subtype.ext ?_
  have hx := eq_tmulP_add_tmulP x
  generalize coordMap (idemFun k i) i M x.1 = E at h hx
  rw [h, map_add, Submodule.coe_sub, Submodule.coe_add, insertMap_coe, insertMap_coe,
    kerInsert, LinearMap.sub_apply, Submodule.coe_sub, insertMap_coe]
  conv_lhs => rw [hx]
  simp only [loopPart, LinearMap.coe_comp, Function.comp_apply, Submodule.subtype_apply,
    insertMap_coe]
  abel

variable (i) in
theorem inverse_total (εi : idemPart i (projectiveTensorObj i M) →ₗ[k] idemPart i M)
    (hε : ∀ x, (εi x : M) = evaluationMap i M x.1)
    (z : projectiveTensorObj i (projectiveTensorObj i M)) :
    coevaluationFun i (projectiveTensorObj i M) (mapTensor (loopPart i M) z) -
        mapTensor (insertMap (e i) (e_mul_e i) (e_mul_e i)) (mapTensor εi
          (coevaluationFun i (projectiveTensorObj i M) (mapTensor (loopPart i M) z))) +
      mapTensor (insertMap (e i) (e_mul_e i) (e_mul_e i)) (mapTensor εi z) = z := by
  have key : ∀ z : projectiveTensorObj i (projectiveTensorObj i M),
      z - mapTensor (insertMap (e i) (e_mul_e i) (e_mul_e i)) (mapTensor εi z) =
        mapTensor (kerInsert M) (mapTensor (loopPart i M) z) := fun z => by
    induction z using tensor_induction with
    | zero => simp only [map_zero, sub_zero]
    | tmul p hp x =>
      simp only [mapTensor_tmulP]
      rw [← tmulP_sub, kerInsert_loopPart x (εi x) (hε x)]
    | add x y hx hy => simp only [map_add, ← hx, ← hy]; abel
  rw [key, mapTensor_loopPart_coevaluationFun, ← key, sub_add_cancel]

variable (i) in
theorem inverse_total' (p : ZigzagAlgebra k m) (hp : p * e i = p)
    (x x' : idemPart i (projectiveTensorObj i M)) (h : loopPart i M x = loopPart i M x') :
    tmulP p hp x' - mapTensor (insertMap (e i) (e_mul_e i) (e_mul_e i)) (p • x'.1) +
      mapTensor (insertMap (e i) (e_mul_e i) (e_mul_e i)) (p • x.1) = tmulP p hp x := by
  have hd : x - x' = insertMap (e i) (e_mul_e i) (e_mul_e i) (coordMap (idemFun k i) i M (x -
      x').1) :=
    Subtype.ext (by
      conv_lhs => rw [eq_tmulP_add_tmulP (x - x')]
      rw [show coordMap (loopFun k i) i M (x - x').1 = 0 from
        ((loopPart i M).map_sub x x').trans (sub_eq_zero.2 h), tmulP_zero, add_zero]
      rfl)
  have key : mapTensor (insertMap (e i) (e_mul_e i) (e_mul_e i)) (p • (x - x').1) =
      tmulP p hp (x - x') := by
    generalize coordMap (idemFun k i) i M (x - x').1 = E at hd
    rw [hd, insertMap_coe, smul_tmulP, tmulP_congr hp, mapTensor_tmulP]
  rw [Submodule.coe_sub, smul_sub, map_sub, tmulP_sub] at key
  linear_combination (norm := abel) key

/-- The splitting of `P_i Q_i` and of `Q_i P_i`. -/
def inverseSplitting (i : Fin m) :
    CochainComplex.InverseSplitting (evaluation (k := k) i) (coevaluation i) where
  r := inverseProj i
  t := inverseSection i
  r' := inverseProj' i
  t' := inverseSection' i
  t_natural M N f := coevalTensor_hom_ext i fun p hp x => rfl
  r_natural M N f := coevalTensor_hom_ext i fun p hp x =>
    congrArg (tmulP p hp) (coordMap_projectiveTensorMap (loopFun k i) f.hom x.1)
  r'_natural M N f := projectiveTensor_hom_ext i fun p hp x =>
    congrArg (tmulP p hp) (coordMap_projectiveTensorMap (loopFun k i) f.hom x.1)
  t'_natural M N f := coevalTensor_hom_ext i fun p hp x => rfl
  a_r M := projectiveTensor_hom_ext i fun p hp v => mapTensor_loopPart_coevaluation p hp v
  t_map M := coevalTensor_hom_ext i fun p hp v => by
    refine congrArg (tmulP p hp) (Subtype.ext ?_)
    exact (evaluationMap_tmulP _ _ _).trans (idemPart.smul_coe v)
  t_r M := coevalTensor_hom_ext i fun p hp v => by
    change tmulP p hp (loopPart i M.obj (insertMap (e i) (e_mul_e i) (e_mul_e i) v)) = 0
    rw [loopPart_insert_e, tmulP_zero]
  total M := coevalTensor_hom_ext i fun p hp x => by
    exact inverse_total i ((idemPartMap i ((evaluation i).app M).hom)) (fun _ => rfl)
      (tmulP p hp x)
  map_r' M := projectiveTensor_hom_ext i fun p hp v =>
    congrArg (tmulP p hp) (loopPart_coevaluation v (by
      rw [← coevaluationFun_smul, idemPart.smul_coe]))
  t'_app M := coevalTensor_hom_ext i fun p hp v => evaluationMap_e p hp v
  t'_r' M := coevalTensor_hom_ext i fun p hp v => by
    change tmulP p hp (loopPart i M.obj (insertMap (e i) (e_mul_e i) (e_mul_e i) v)) = 0
    rw [loopPart_insert_e, tmulP_zero]
  total' M := projectiveTensor_hom_ext i fun p hp x => by
    let w := shiftLoopPart i M.obj x
    let x' := idemPartMap i ((coevaluation i).app M).hom w
    refine Eq.trans ?_ (inverse_total' i p hp (idemShiftEquiv i (-2) _ x)
      (idemShiftEquiv i (-2) _ x') (loopPart_coevaluation w x'.2).symm)
    let T := mapTensor (insertMap (e i) (e_mul_e i) (e_mul_e i) (M := M.obj))
    let u : projectiveTensorObj i M.obj := p • x.1
    let u' : projectiveTensorObj i M.obj := p • x'.1
    let a : projectiveTensorObj i (projectiveTensorObj i M.obj) :=
      tmulP p hp (idemShiftEquiv i (-2) _ x')
    change a + T (u - u') = a - T u' + T u
    rw [map_sub]
    abel

end ZigzagAlgebra
