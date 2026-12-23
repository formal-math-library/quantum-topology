import Canon.Lemmas.Analysis.ProjectiveTensor.Parameters
import Canon.Lemmas.Supergeometry.TensorSheaf.Universal

/-!
# Bilinear maps on tensor products of families

A bilinear map on a tensor product of families is continuous in both arguments, which the universal
property of the tensor product does not give.

## Main definitions

* `Supermanifold.ModuleSheaf.Bilinear.tensorRight`: `(z, x ⊗ y) ↦ (z · x) · y`.
* `Supermanifold.ModuleSheaf.Bilinear.tensorLeft`: `(x ⊗ y, z) ↦ x · (y · z)`.
-/

open TopologicalSpace CompletedProjectiveTensorProduct

noncomputable section

universe u

namespace Supermanifold.ModuleSheaf

variable {S : Supermanifold.{u}} {A V V' Y Z W : ModuleSheaf S} {r : Bilinear V A V}
  {l : Bilinear A V' V'} {U : Opens S.space}

/-- Functions may be moved from one argument of a bilinear map to the other. -/
theorem Bilinear.app_smul (m : Bilinear V V' W) (a : S.functions U) (x y) :
    m.app U x (a • y) = m.app U (V.smulRight a x) y := by
  rw [m.app_smul_right, smulRight, map_add, LinearMap.add_apply, m.app_smul_left, m.app_smul_left]

/-- Odd functions move through both arguments of a bilinear map by the sign rule. -/
theorem Bilinear.app_oddComponent_smul (m : Bilinear V V' W) (a : S.functions U) (x y) :
    m.app U x (oddComponent a • y) = oddComponent a • m.app U (V.parity U x) y := by
  have h : evenPart (oddComponent a) = 0 := by
    rw [evenPart, parity_oddComponent, add_neg_cancel, smul_zero]
  have h' : oddComponent (oddComponent a) = oddComponent a := by
    rw [oddComponent, parity_oddComponent, sub_neg_eq_add, ← two_smul ℝ, smul_smul,
      inv_mul_cancel₀ two_ne_zero, one_smul]
  rw [m.app_smul_right, h, h', zero_smul, zero_add]

/-- Bilinear maps are linear for the multiplication by functions from the right. -/
theorem Bilinear.app_smulRight (m : Bilinear V V' W) (a : S.functions U) (x y) :
    m.app U x (V'.smulRight a y) = W.smulRight a (m.app U x y) := by
  rw [smulRight, map_add, m.app_smul_right_even (parity_evenPart a), m.app_oddComponent_smul,
    ← m.app_parity, smulRight]

theorem Bilinear.continuous_right (m : Bilinear V V' W) (x : V.sections U) :
    Continuous (m.app U x) :=
  (m.continuous U).comp (.prodMk continuous_const continuous_id)

theorem Bilinear.continuous_left (m : Bilinear V V' W) (y : V'.sections U) :
    Continuous ((m.app U).flip y) :=
  (m.continuous U).comp (.prodMk continuous_id continuous_const)

/-- Continuous linear maps on a tensor product that agree on the pure tensors are equal. -/
theorem tensorOver_hom_ext {L L' : (tensorOver r l).sections U →ₗ[ℝ] W.sections U}
    (hL : Continuous L) (hL' : Continuous L')
    (h : ∀ x y, L ((tensorOverMap r l).app U x y) = L' ((tensorOverMap r l).app U x y)) : L = L' :=
  congrArg ContinuousLinearMap.toLinearMap
    (TensorSections.hom_ext (r := r) (l := l) (L := ⟨L, hL⟩) (L' := ⟨L', hL'⟩) h)

/-- Continuous linear maps that depend on a parameter are continuous together with the parameter if
this holds for pure tensors. -/
theorem TensorSections.continuous_uncurry {G P : Type*} [AddCommGroup G] [Module ℝ G]
    [TopologicalSpace G] [PolynormableSpace ℝ G] [TopologicalSpace P]
    {L : P → TensorSections r l U →L[ℝ] G}
    (h : Continuous fun z : P × V.sections U × V'.sections U => L z.1 (tmul z.2.1 z.2.2)) :
    Continuous fun z : P × TensorSections r l U => L z.1 z.2 :=
  Modulo.continuous_uncurry h

/-- The multiplication by a function, as a continuous linear map. -/
def smulMap (W : ModuleSheaf S) (a : S.functions U) : W.sections U →L[ℝ] W.sections U :=
  ⟨Algebra.lsmul ℝ ℝ (W.sections U) a, W.continuous_const_smul U a⟩

section Right

variable (m : Bilinear Z V Y) (m' : Bilinear Y V' W) (h : ∀ U z a x y,
  m'.app U (m.app U z (r.app U x a)) y = m'.app U (m.app U z x) (l.app U a y))

/-- The linear map `x ⊗ y ↦ (z · x) · y`. -/
def tensorRightMap (U : Opens S.space) (z : Z.sections U) :
    TensorSections r l U →L[ℝ] W.sections U :=
  TensorSections.lift ((m'.app U).comp (m.app U z)) ((m'.continuous U).comp
    (((m.continuous U).comp (.prodMk continuous_const continuous_fst)).prodMk continuous_snd))
    (fun a x y => (m'.app_smul a _ y).trans (congrArg (m'.app U · y) (m.app_smulRight a z x).symm))
    (h U z)

theorem tensorRightMap_tmul (z : Z.sections U) (x y) :
    tensorRightMap m m' h U z (.tmul x y) = m'.app U (m.app U z x) y :=
  TensorSections.lift_tmul _ _ _ _ x y

/-- The bilinear map `(z, x ⊗ y) ↦ (z · x) · y`. -/
def Bilinear.tensorRight : Bilinear Z (tensorOver r l) W where
  app U := LinearMap.mk₂ ℝ (fun z (t : TensorSections r l U) => tensorRightMap m m' h U z t)
    (fun z z' => DFunLike.congr_fun (TensorSections.hom_ext (L := tensorRightMap m m' h U (z + z'))
      (L' := tensorRightMap m m' h U z + tensorRightMap m m' h U z') fun x y => by
        simp only [tensorRightMap_tmul, map_add, LinearMap.add_apply, add_apply]))
    (fun c z => DFunLike.congr_fun (TensorSections.hom_ext (L := tensorRightMap m m' h U (c • z))
      (L' := c • tensorRightMap m m' h U z) fun x y => by
        simp only [tensorRightMap_tmul, map_smul, LinearMap.smul_apply, smul_apply]))
    (fun z => map_add _) (fun c z => map_smul _ c)
  continuous U := TensorSections.continuous_uncurry (L := tensorRightMap m m' h U) (by
    simp only [tensorRightMap_tmul]
    exact (m'.continuous U).comp (((m.continuous U).comp (continuous_fst.prodMk
      (continuous_fst.comp continuous_snd))).prodMk (continuous_snd.comp continuous_snd)))
  natural {U U'} i z := DFunLike.congr_fun (TensorSections.hom_ext
    (L := (tensorRightMap m m' h U (Z.restrict i z)).comp (TensorSections.restrict i))
    (L' := .comp ⟨W.restrict i, W.continuous_restrict i⟩ (tensorRightMap m m' h U' z)) fun x y => by
      simp only [ContinuousLinearMap.comp_apply, TensorSections.restrict_tmul, tensorRightMap_tmul,
        m.natural, m'.natural]
      rfl)
  app_smul_left U a z := DFunLike.congr_fun (TensorSections.hom_ext
    (L := tensorRightMap m m' h U (a • z)) (L' := (W.smulMap a).comp (tensorRightMap m m' h U z))
    fun x y => by
      simp only [ContinuousLinearMap.comp_apply, tensorRightMap_tmul, m.app_smul_left,
        m'.app_smul_left]
      rfl)
  app_smul_right U a z := DFunLike.congr_fun (TensorSections.hom_ext
    (L := (tensorRightMap m m' h U z).comp (TensorSections.act a))
    (L' := (W.smulMap (evenPart a)).comp (tensorRightMap m m' h U z) +
      (W.smulMap (oddComponent a)).comp (tensorRightMap m m' h U (Z.parity U z))) fun x y => by
      simp only [ContinuousLinearMap.comp_apply, tensorRightMap_tmul, TensorSections.act_tmul,
        m.app_smul_right, map_add, LinearMap.add_apply, m'.app_smul_left, add_apply]
      rfl)
  app_parity U z := DFunLike.congr_fun (TensorSections.hom_ext
    (L := .comp ⟨W.parity U, W.continuous_parity U⟩ (tensorRightMap m m' h U z))
    (L' := (tensorRightMap m m' h U (Z.parity U z)).comp TensorSections.parity) fun x y => by
      simp only [ContinuousLinearMap.comp_apply, tensorRightMap_tmul, TensorSections.parity_tmul,
        ← m.app_parity, ← m'.app_parity]
      rfl)

theorem Bilinear.tensorRight_tmul (z : Z.sections U) (x y) :
    (Bilinear.tensorRight m m' h).app U z ((tensorOverMap r l).app U x y) =
      m'.app U (m.app U z x) y :=
  tensorRightMap_tmul m m' h z x y

end Right

section Left

variable (m : Bilinear V Y W) (m' : Bilinear V' Z Y) (h : ∀ U z a x y,
  m.app U (r.app U x a) (m'.app U y z) = m.app U x (m'.app U (l.app U a y) z))

/-- The linear map `x ⊗ y ↦ x · (y · z)`. -/
def tensorLeftMap (U : Opens S.space) (z : Z.sections U) :
    TensorSections r l U →L[ℝ] W.sections U :=
  TensorSections.lift ((m.app U).compl₂ ((m'.app U).flip z)) ((m.continuous U).comp
    (continuous_fst.prodMk ((m'.continuous U).comp (continuous_snd.prodMk continuous_const))))
    (fun a x y => (congrArg (m.app U x) (m'.app_smul_left U a y z)).trans (m.app_smul a x _))
    (h U z)

theorem tensorLeftMap_tmul (z : Z.sections U) (x y) :
    tensorLeftMap m m' h U z (.tmul x y) = m.app U x (m'.app U y z) :=
  TensorSections.lift_tmul _ _ _ _ x y

/-- The bilinear map `(x ⊗ y, z) ↦ x · (y · z)`. -/
def Bilinear.tensorLeft : Bilinear (tensorOver r l) Z W where
  app U := LinearMap.mk₂ ℝ (fun (t : TensorSections r l U) z => tensorLeftMap m m' h U z t)
    (fun t t' z => map_add _ t t') (fun c t z => map_smul _ c t)
    (fun t z z' => DFunLike.congr_fun (TensorSections.hom_ext (L := tensorLeftMap m m' h U (z + z'))
      (L' := tensorLeftMap m m' h U z + tensorLeftMap m m' h U z') fun x y => by
        simp only [tensorLeftMap_tmul, map_add, add_apply]) t)
    (fun c t z => DFunLike.congr_fun (TensorSections.hom_ext (L := tensorLeftMap m m' h U (c • z))
      (L' := c • tensorLeftMap m m' h U z) fun x y => by
        simp only [tensorLeftMap_tmul, map_smul, smul_apply]) t)
  continuous U := by
    have := TensorSections.continuous_uncurry (L := tensorLeftMap m m' h U) (by
      simp only [tensorLeftMap_tmul]
      exact (m.continuous U).comp ((continuous_fst.comp continuous_snd).prodMk
        ((m'.continuous U).comp ((continuous_snd.comp continuous_snd).prodMk continuous_fst))))
    exact (this.comp continuous_swap :)
  natural {U U'} i t z := DFunLike.congr_fun (TensorSections.hom_ext
    (L := (tensorLeftMap m m' h U (Z.restrict i z)).comp (TensorSections.restrict i))
    (L' := .comp ⟨W.restrict i, W.continuous_restrict i⟩ (tensorLeftMap m m' h U' z)) fun x y => by
      simp only [ContinuousLinearMap.comp_apply, TensorSections.restrict_tmul, tensorLeftMap_tmul,
        m.natural, m'.natural]
      rfl) t
  app_smul_left U a t z := DFunLike.congr_fun (TensorSections.hom_ext
    (L := (tensorLeftMap m m' h U z).comp (TensorSections.act a))
    (L' := (W.smulMap a).comp (tensorLeftMap m m' h U z)) fun x y => by
      simp only [ContinuousLinearMap.comp_apply, tensorLeftMap_tmul, TensorSections.act_tmul,
        m.app_smul_left]
      rfl) t
  app_smul_right U a t z := DFunLike.congr_fun (TensorSections.hom_ext
    (L := tensorLeftMap m m' h U (a • z))
    (L' := (W.smulMap (evenPart a)).comp (tensorLeftMap m m' h U z) +
      (W.smulMap (oddComponent a)).comp ((tensorLeftMap m m' h U z).comp TensorSections.parity))
    fun x y => by
      simp only [ContinuousLinearMap.comp_apply, tensorLeftMap_tmul, TensorSections.parity_tmul,
        m'.app_smul_right, add_apply, map_add, m.app_smul_right_even (parity_evenPart a),
        m.app_oddComponent_smul]
      rfl) t
  app_parity U t z := DFunLike.congr_fun (TensorSections.hom_ext
    (L := .comp ⟨W.parity U, W.continuous_parity U⟩ (tensorLeftMap m m' h U z))
    (L' := (tensorLeftMap m m' h U (Z.parity U z)).comp TensorSections.parity) fun x y => by
      simp only [ContinuousLinearMap.comp_apply, tensorLeftMap_tmul, TensorSections.parity_tmul,
        ← m'.app_parity, ← m.app_parity]
      rfl) t

theorem Bilinear.tensorLeft_tmul (x y) (z : Z.sections U) :
    (Bilinear.tensorLeft m m' h).app U ((tensorOverMap r l).app U x y) z =
      m.app U x (m'.app U y z) :=
  tensorLeftMap_tmul m m' h z x y

end Left

end Supermanifold.ModuleSheaf

end
