/-
Tensor products of families of complex vector spaces.
-/
import Canon.Lemmas.Supergeometry.LocalBases
import Canon.Lemmas.Supergeometry.TensorFrames
import Canon.Lemmas.Supergeometry.TensorSheaf.Sections
import Canon.Supergeometry.EuclideanLine.FieldTheory.Scalars

/-!
# Tensor products of families of complex vector spaces

A tensor product of two families of complex vector spaces over the functions with complex values is
the same as a tensor product in which the multiplication by `i` may be moved from one factor to the
other.

## Main definitions and results

* `Supermanifold.ModuleSheaf.mulRight` and `Supermanifold.ModuleSheaf.mulLeft`: the multiplication
  by functions from the right and from the left.
* `FurtherNotions.Scalars.exists_isTensor_of_isTensorOver`: a tensor product over these multiplications,
  combined with the one by `i`, is a tensor product over the functions with values in `𝕜`.
-/

open TopologicalSpace Supermanifold ModuleSheaf

noncomputable section

universe u

namespace Supermanifold.ModuleSheaf

variable {S : Supermanifold.{u}} (V : ModuleSheaf S) {U : Opens S.space}

/-- The sign rule for the multiplication from the right by a product. -/
theorem smulRight_mul (a b : S.functions U) (x : V.sections U) : V.smulRight (a * b) x =
    evenPart a • V.smulRight b x + oddComponent a • V.smulRight b (V.parity U x) := by
  have h₀ : evenPart (a * b) = evenPart a * evenPart b + oddComponent a * oddComponent b := by
    conv_lhs => rw [← evenPart_add_oddComponent a, ← evenPart_add_oddComponent b]
    change (2⁻¹ : ℝ) • (_ + (S.functions U).parity _) = _
    simp only [map_mul, map_add, parity_evenPart, parity_oddComponent, add_mul, mul_add, neg_mul,
      mul_neg]
    module
  have h₁ : oddComponent (a * b) = evenPart a * oddComponent b + oddComponent a * evenPart b := by
    conv_lhs => rw [← evenPart_add_oddComponent a, ← evenPart_add_oddComponent b]
    change (2⁻¹ : ℝ) • (_ - (S.functions U).parity _) = _
    simp only [map_mul, map_add, parity_evenPart, parity_oddComponent, add_mul, mul_add, neg_mul,
      mul_neg]
    module
  simp only [smulRight, h₀, h₁, V.parity_parity, add_smul, smul_add, smul_smul]
  abel

/-- The multiplication of sections by functions from the right. -/
def mulRight : Bilinear V (functionsSheaf S) V where
  app U := LinearMap.mk₂ ℝ (fun x (a : S.functions U) => V.smulRight a x)
    (fun x y a => by simp only [smulRight, smul_add, map_add]; abel)
    (fun c x a => by simp only [smulRight, map_smul, smul_add, smul_comm c])
    (fun x (a b : S.functions U) => by
      have h₀ : evenPart (a + b) = evenPart a + evenPart b := by
        simp only [evenPart, map_add]
        module
      have h₁ : oddComponent (a + b) = oddComponent a + oddComponent b := by
        simp only [oddComponent, map_add]
        module
      exact (congrArg₂ (· • x + · • V.parity U x) h₀ h₁).trans (by
        simp only [smulRight, add_smul]
        abel))
    (fun c x (a : S.functions U) => by
      have h₀ : evenPart (c • a) = c • evenPart a := by
        simp only [evenPart, map_smul]
        module
      have h₁ : oddComponent (c • a) = c • oddComponent a := by
        simp only [oddComponent, map_smul]
        module
      exact (congrArg₂ (· • x + · • V.parity U x) h₀ h₁).trans (by
        simp only [smulRight, smul_add, smul_assoc]))
  continuous U := by
    let := functionsTopology S U
    exact ((V.continuous_smul U).comp (((continuous_evenPart U).comp continuous_snd).prodMk
      continuous_fst)).add ((V.continuous_smul U).comp (((continuous_oddComponent U).comp
        continuous_snd).prodMk ((V.continuous_parity U).comp continuous_fst)))
  natural h x a := (V.restrict_smulRight h a x).symm
  app_smul_left U b x a := V.smulRight_smul a b x
  app_smul_right U b x a := V.smulRight_mul b a x
  app_parity U x a := V.parity_smulRight a x

/-- The multiplication of sections by functions from the left. -/
def mulLeft : Bilinear (functionsSheaf S) V V where
  app U := (Algebra.lsmul ℝ ℝ (V.sections U) : S.functions U →ₐ[ℝ] _).toLinearMap
  continuous U := V.continuous_smul U
  natural h a x := (V.restrict_smul h a x).symm
  app_smul_left U b a x := mul_smul b (show S.functions U from a) x
  app_smul_right U b (a : S.functions U) x := by
    change a • b • x = evenPart b • a • x + oddComponent b • (S.functions U).parity a • x
    rw [smul_smul, smul_smul, smul_smul, ← add_smul, mul_eq_evenPart_mul_add]
  app_parity U a x := V.parity_smul U a x

theorem smulRight_one (x : V.sections U) : V.smulRight 1 x = x := by
  have h : (S.functions U).parity 1 = 1 := map_one (S.functions U).parity
  have h₀ : evenPart (1 : S.functions U) = 1 := by
    rw [evenPart, h]
    module
  have h₁ : oddComponent (1 : S.functions U) = 0 := by rw [oddComponent, h, sub_self, smul_zero]
  rw [smulRight, h₀, h₁, one_smul, zero_smul, add_zero]

/-- The sum of two operators. -/
def Operator.add {V W : ModuleSheaf S} (L L' : Operator V W) : Operator V W where
  app U := L.app U + L'.app U
  continuous U := (L.continuous U).add (L'.continuous U)
  natural h x := (congrArg₂ (· + ·) (L.natural h x) (L'.natural h x)).trans (map_add _ _ _).symm
  map_smul U a x :=
    (congrArg₂ (· + ·) (L.map_smul U a x) (L'.map_smul U a x)).trans (smul_add a _ _).symm
  map_parity U x :=
    (congrArg₂ (· + ·) (L.map_parity U x) (L'.map_parity U x)).trans (map_add _ _ _).symm

end Supermanifold.ModuleSheaf

namespace FurtherNotions.Scalars

variable {𝕜 : Type} [RCLike 𝕜] {S : Supermanifold.{u}} {V V' W W' : ModuleSheaf S}
  {U : Opens S.space}

/-- The multiplication by a number. -/
def operator (s : Scalars 𝕜 V) (c : 𝕜) : Operator V V where
  app U := s.app U c
  continuous U := s.continuous U c
  natural h x := s.natural h c x
  map_smul U a x := s.app_smul U c a x
  map_parity U x := s.app_parity U c x

/-- A number acts by its real and its imaginary part. -/
theorem app_eq (s : Scalars 𝕜 V) (c : 𝕜) (x : V.sections U) :
    s.app U c x = RCLike.re c • x + RCLike.im c • s.app U RCLike.I x := by
  have h : c = algebraMap ℝ 𝕜 (RCLike.re c) + RCLike.im c • RCLike.I := by
    rw [Algebra.smul_def]
    exact (RCLike.re_add_im c).symm
  conv_lhs => rw [h, map_add, AlgHom.commutes, map_smul]
  rfl

/-- Functions and the number `i` may be moved from one factor to the other exactly when all numbers
may. -/
theorem balanced_iff {s : Scalars 𝕜 V} {s' : Scalars 𝕜 V'} {b : Bilinear V V' W} :
    (∀ U x a y, b.app U ((V.mulRight.postcomp (s.operator RCLike.I)).app U x a) y =
      b.app U x ((V'.mulLeft.postcomp (s'.operator RCLike.I)).app U a y)) ↔
        ∀ U c x y, b.app U (s.app U c x) y = b.app U x (s'.app U c y) := by
  refine ⟨fun h U c x y => ?_, fun h U x (a : S.functions U) y => ?_⟩
  · have hI : b.app U (s.app U RCLike.I x) y = b.app U x (s'.app U RCLike.I y) :=
      ((congrArg (fun z => b.app U (s.app U RCLike.I z) y) (V.smulRight_one x)).symm.trans
        (h U x (1 : S.functions U) y)).trans
          (congrArg (fun z => b.app U x (s'.app U RCLike.I z)) (one_smul (S.functions U) y))
    rw [s.app_eq, s'.app_eq, map_add, map_add, LinearMap.add_apply, map_smul, map_smul, map_smul,
      map_smul, LinearMap.smul_apply, LinearMap.smul_apply, hI]
  · change b.app U (s.app U RCLike.I (V.smulRight a x)) y =
      b.app U x (s'.app U RCLike.I (a • y))
    rw [h, s'.app_smul, b.app_smul_right]
    simp only [smulRight, map_add, LinearMap.add_apply, b.app_smul_left]

/-- If the multiplications by functions and by `i` may be moved from one factor to the other, the
tensor product is one over the functions with values in `𝕜`. -/
theorem exists_isTensor_of_isTensorOver {s : Scalars 𝕜 V} {s' : Scalars 𝕜 V'} {m : Bilinear V V' W}
    (hm : m.IsTensorOver (V.mulRight.postcomp (s.operator RCLike.I))
      (V'.mulLeft.postcomp (s'.operator RCLike.I))) : ∃ t : Scalars 𝕜 W, s.IsTensor s' t m := by
  obtain ⟨h₁, h₂⟩ := hm
  simp only [balanced_iff] at h₁ h₂
  have ext {W' : ModuleSheaf S} {K K' : Operator W W'}
      (h : ∀ U x y, K.app U (m.app U x y) = K'.app U (m.app U x y)) : K = K' :=
    (h₂ W' (m.postcomp K') fun U c x y => congrArg (K'.app U) (h₁ U c x y)).unique h
      fun _ _ _ => rfl
  have h₃ (c : 𝕜) := h₂ W (m.precomp (s.operator c) (.id V')) fun U c' x y => by
    change m.app U (s.app U c (s.app U c' x)) y = m.app U (s.app U c x) (s'.app U c' y)
    rw [← h₁, ← Module.End.mul_apply, ← Module.End.mul_apply, ← map_mul, ← map_mul, mul_comm]
  choose T hT using fun c => (h₃ c).exists
  let t : Scalars 𝕜 W :=
    { app := fun U =>
        { toFun := fun c => (T c).app U
          map_one' := congrArg (Operator.app · U) (ext (K := T 1) (K' := .id W) fun U x y =>
            (hT 1 U x y).trans (congrArg (m.app U · y) (LinearMap.congr_fun (map_one (s.app U)) x)))
          map_mul' := fun c c' => congrArg (Operator.app · U) (ext (K := T (c * c'))
            (K' := (T c).comp (T c')) fun U x y => by
              change _ = (T c).app U ((T c').app U _)
              rw [hT, hT]
              change m.app U (s.app U (c * c') x) y = (T c).app U (m.app U (s.app U c' x) y)
              rw [hT, map_mul]
              rfl)
          map_zero' := congrArg (Operator.app · U) (ext (K := T 0)
            (K' := (Scalars.real W).operator 0) fun U x y => by
              rw [hT]
              change m.app U (s.app U 0 x) y = ((Scalars.real W).app U 0) _
              rw [map_zero, map_zero]
              exact congrArg (· y) (map_zero (m.app U))) |>.trans (map_zero _)
          map_add' := fun c c' => congrArg (Operator.app · U) (ext (K := T (c + c'))
            (K' := (T c).add (T c')) fun U x y => by
              change _ = (T c).app U _ + (T c').app U _
              rw [hT, hT, hT]
              change m.app U (s.app U (c + c') x) y =
                m.app U (s.app U c x) y + m.app U (s.app U c' x) y
              rw [map_add, LinearMap.add_apply, map_add, LinearMap.add_apply])
          commutes' := fun r => congrArg (Operator.app · U) (ext (K := T (algebraMap ℝ 𝕜 r))
            (K' := (Scalars.real W).operator r) fun U x y => by
              rw [hT]
              change m.app U (s.app U (algebraMap ℝ 𝕜 r) x) y = r • m.app U x y
              rw [AlgHom.commutes]
              change m.app U (r • x) y = _
              rw [map_smul, LinearMap.smul_apply]) }
      continuous := fun U c => (T c).continuous U
      natural := fun h c x => (T c).natural h x
      app_smul := fun U c a x => (T c).map_smul U a x
      app_parity := fun U c x => (T c).map_parity U x }
  have ht (U x y c) : m.app U (s.app U c x) y = t.app U c (m.app U x y) := (hT c U x y).symm
  refine ⟨t, fun U c x y => ⟨ht U x y c, (h₁ U c x y).symm.trans (ht U x y c)⟩,
    fun W' t' b hb => ?_⟩
  obtain ⟨L, hL, hu⟩ := h₂ W' b fun U c x y => (hb U c x y).1.trans (hb U c x y).2.symm
  refine ⟨L, ⟨fun U c x => ?_, hL⟩, fun K hK => hu K hK.2⟩
  refine LinearMap.congr_fun (congrArg (Operator.app · U) (ext (K := L.comp (T c))
    (K' := (t'.operator c).comp L) fun U x y => ?_)) x
  change L.app U ((T c).app U (m.app U x y)) = t'.app U c (L.app U (m.app U x y))
  rw [hT, hL, ← (hb U c x y).1]
  exact hL U _ y

end FurtherNotions.Scalars

end
