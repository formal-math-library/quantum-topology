import Canon.Lemmas.Supergeometry.InternalTwist.Algebras
import Canon.Lemmas.Supergeometry.TensorSheaf.BilinearMaps

/-!
# Tensor products of families of algebras and of bimodules

## Main results

* `Supermanifold.AlgebraSheaf.exists_isTensor`: any two families of topological algebras have a
  tensor product.
* `Supermanifold.BimoduleSheaf.exists_isTensor`: any two families of bimodules have a tensor
  product, over any tensor products of the algebras.
-/

open TopologicalSpace

noncomputable section

universe u

namespace Supermanifold

open ModuleSheaf

variable {S : Supermanifold.{u}}

namespace AlgebraSheaf

variable (A C : AlgebraSheaf S)

/-- The tensor product of two families of algebras. -/
def tensor : AlgebraSheaf S where
  obj := tensorOver A.obj.mulRight C.obj.mulLeft
  mul := A.mul.tensor C.mul
  one := (tensorMap A.obj C.obj).app ⊤ A.one C.one
  parity_one := ((tensorMap A.obj C.obj).app_parity ⊤ _ _).trans
    (congrArg₂ ((tensorMap A.obj C.obj).app ⊤ · ·) A.parity_one C.parity_one)
  mul_assoc := Bilinear.tensor_assoc A.mul_assoc C.mul_assoc
  one_mul U x := by
    rw [← (tensorMap A.obj C.obj).natural]
    exact Bilinear.tensor_left_unit (A.one_mul U) (C.one_mul U)
      (by rw [← C.obj.restrict_parity, C.parity_one]) x
  mul_one U x := by
    rw [← (tensorMap A.obj C.obj).natural]
    exact Bilinear.tensor_right_unit (A.mul_one U) (C.mul_one U)
      (by rw [← A.obj.restrict_parity, A.parity_one]) x

theorem restrict_one_tensor {U : Opens S.space} :
    (A.tensor C).obj.restrict le_top (A.tensor C).one =
      (tensorMap A.obj C.obj).app U (A.obj.restrict le_top A.one) (C.obj.restrict le_top C.one) :=
  ((tensorMap A.obj C.obj).natural le_top _ _).symm

/-- Any two families of topological algebras have a tensor product. -/
theorem exists_isTensor :
    ∃ (D : AlgebraSheaf S) (m : Bilinear A.obj C.obj D.obj), IsTensor m :=
  ⟨A.tensor C, tensorMap A.obj C.obj, isTensor_tensorMap, rfl, fun _ a _ _ c' _ _ ha hc =>
    Bilinear.tensor_tmul A.mul C.mul ha hc a c'⟩

variable {A C} {D : AlgebraSheaf S} {m : Bilinear A.obj C.obj D.obj}

/-- A tensor product of two algebras is isomorphic to the completed projective tensor product. -/
theorem IsTensor.exists_operator (h : IsTensor m) : ∃ K : Operator D.obj (A.tensor C).obj,
    (∀ U a c, K.app U (m.app U a c) = (tensorMap A.obj C.obj).app U a c) ∧
      (∀ U x y, K.app U (D.mul.app U x y) = (A.tensor C).mul.app U (K.app U x) (K.app U y)) ∧
        K.app ⊤ D.one = (A.tensor C).one := by
  let m' := tensorMap A.obj C.obj
  have h' : m'.IsTensor := isTensor_tensorMap
  obtain ⟨K, hK, -⟩ := h.isTensor _ m'
  obtain ⟨J, hJ, -⟩ := h' _ m
  have hJK : J.comp K = .id _ := (h.isTensor _ m).unique
    (fun U a c => (congrArg (J.app U) (hK U a c)).trans (hJ U a c)) fun _ _ _ => rfl
  have hKJ : K.comp J = .id _ := (h' _ m').unique
    (fun U a c => (congrArg (K.app U) (hJ U a c)).trans (hK U a c)) fun _ _ _ => rfl
  refine ⟨K, hK, fun U x y => ?_, ?_⟩
  · have hJ' (s t : (A.tensor C).obj.sections U) :
        J.app U ((A.tensor C).mul.app U s t) = D.mul.app U (J.app U s) (J.app U t) := by
      refine LinearMap.congr_fun (tensorMap_hom_ext
        (L := (J.app U).comp (((A.tensor C).mul.app U).flip t))
        (L' := ((D.mul.app U).flip (J.app U t)).comp (J.app U))
        ((J.continuous U).comp ((A.tensor C).mul.continuous_left t))
        ((D.mul.continuous_left _).comp (J.continuous U)) fun a c p q ha hc => ?_) s
      refine LinearMap.congr_fun (tensorMap_hom_ext
        (L := (J.app U).comp ((A.tensor C).mul.app U _)) (L' := (D.mul.app U _).comp (J.app U))
        ((J.continuous U).comp ((A.tensor C).mul.continuous_right _))
        ((D.mul.continuous_right _).comp (J.continuous U)) fun a' c' p' q' ha' hc' => ?_) t
      change J.app U ((A.mul.tensor C.mul).app U _ _) = D.mul.app U (J.app U _) (J.app U _)
      rw [Bilinear.tensor_tmul _ _ ha' hc, hJ, hJ, map_zsmul, hJ, h.mul U a c a' c' p' q ha' hc]
    have hx (z : D.obj.sections U) : J.app U (K.app U z) = z :=
      LinearMap.congr_fun (congrArg (Operator.app · U) hJK) z
    have := (hJ' (K.app U x) (K.app U y)).symm
    rw [hx, hx] at this
    exact (congrArg (K.app U) this).trans (LinearMap.congr_fun (congrArg (Operator.app · U) hKJ) _)
  · rw [← h.one]
    exact hK ⊤ _ _

end AlgebraSheaf

namespace BimoduleSheaf

variable {A₁ A₀ C₁ C₀ D₁ D₀ : AlgebraSheaf S} (B : BimoduleSheaf A₁ A₀) (C : BimoduleSheaf C₁ C₀)

/-- The tensor product of two families of bimodules. -/
def tensor : BimoduleSheaf (A₁.tensor C₁) (A₀.tensor C₀) where
  obj := tensorOver B.obj.mulRight C.obj.mulLeft
  left := B.left.tensor C.left
  right := B.right.tensor C.right
  one_left U x := by
    rw [AlgebraSheaf.restrict_one_tensor]
    exact Bilinear.tensor_left_unit (B.one_left U) (C.one_left U)
      (by rw [← C₁.obj.restrict_parity, C₁.parity_one]) x
  right_one U x := by
    rw [AlgebraSheaf.restrict_one_tensor]
    exact Bilinear.tensor_right_unit (B.right_one U) (C.right_one U)
      (by rw [← A₀.obj.restrict_parity, A₀.parity_one]) x
  mul_left := Bilinear.tensor_assoc B.mul_left C.mul_left
  right_mul U x a b := (Bilinear.tensor_assoc (fun U x a b => (B.right_mul U x a b).symm)
    (fun U x a b => (C.right_mul U x a b).symm) U x a b).symm
  left_right := Bilinear.tensor_assoc B.left_right C.left_right

/-- Any two families of bimodules have a tensor product, over any tensor products of the
algebras. -/
theorem exists_isTensor {m₁ : Bilinear A₁.obj C₁.obj D₁.obj} (h₁ : AlgebraSheaf.IsTensor m₁)
    {m₀ : Bilinear A₀.obj C₀.obj D₀.obj} (h₀ : AlgebraSheaf.IsTensor m₀) :
    ∃ (D : BimoduleSheaf D₁ D₀) (m : Bilinear B.obj C.obj D.obj), IsTensor m₁ m₀ m := by
  obtain ⟨K₁, h₁, hm₁, e₁⟩ := h₁.exists_operator
  obtain ⟨K₀, h₀, hm₀, e₀⟩ := h₀.exists_operator
  let T := B.tensor C
  refine ⟨⟨T.obj, T.left.precomp K₁ (.id _), T.right.precomp (.id _) K₀,
    fun U x => ?_, fun U x => ?_,
    fun U a b x => (congrArg (T.left.app U · x) (hm₁ U a b)).trans (T.mul_left U _ _ x),
    fun U x a b => (congrArg (T.right.app U x) (hm₀ U a b)).trans (T.right_mul U x _ _),
    fun U a x b => T.left_right U _ x _⟩, tensorMap B.obj C.obj, isTensor_tensorMap,
    fun U a c x y p q hx hc => (congrArg (T.left.app U · _) (h₁ U a c)).trans
      (Bilinear.tensor_tmul B.left C.left hx hc a y),
    fun U x y a c p q ha hy => (congrArg (T.right.app U _) (h₀ U a c)).trans
      (Bilinear.tensor_tmul B.right C.right ha hy x c)⟩
  · refine Eq.trans (congrArg (T.left.app U · x) ((K₁.natural le_top _).trans ?_)) (T.one_left U x)
    rw [e₁]
  · refine Eq.trans (congrArg (T.right.app U x) ((K₀.natural le_top _).trans ?_)) (T.right_one U x)
    rw [e₀]

end BimoduleSheaf

end Supermanifold

end
