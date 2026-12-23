import Canon.Lemmas.Supergeometry.TensorSheaf.Parameters
import Canon.Lemmas.Supergeometry.TensorSheaf.Scalars

/-!
# Tensor products of bilinear maps

Two bilinear maps of families of topological vector spaces have a tensor product, a bilinear map of
the completed projective tensor products.

## Main definitions and results

* `Supermanifold.ModuleSheaf.Bilinear.swap`: a bilinear map with its arguments exchanged.
* `Supermanifold.ModuleSheaf.Bilinear.tensor`: the tensor product of two bilinear maps.
* `Supermanifold.ModuleSheaf.Bilinear.tensor_tmul`: its values on pure tensors.
* `Supermanifold.ModuleSheaf.Bilinear.tensor_assoc`: tensor products keep associative laws.
-/

open TopologicalSpace

noncomputable section

universe u

namespace Supermanifold.ModuleSheaf

variable {S : Supermanifold.{u}} {V V' W : ModuleSheaf S} {U : Opens S.space}

/-- The multiplication by a function is the sum of those by its even and its odd part. -/
theorem smul_eq_add (a : S.functions U) (x : V.sections U) :
    a • x = V.smulMap (evenPart a) x + V.smulMap (oddComponent a) x :=
  (congrArg (· • x) (evenPart_add_oddComponent a).symm).trans (add_smul _ _ x)

/-- With the grading involution the odd part changes its sign. -/
theorem parity_smul_eq_sub (a : S.functions U) (x : V.sections U) :
    (S.functions U).parity a • x = V.smulMap (evenPart a) x - V.smulMap (oddComponent a) x := by
  refine Eq.trans (congrArg (· • x) ?_) (sub_smul _ _ x)
  rw [evenPart, oddComponent, ← smul_sub, add_sub_sub_cancel, ← two_smul ℝ, smul_smul,
    inv_mul_cancel₀ two_ne_zero, one_smul]

/-- A bilinear map with its two arguments exchanged, by the sign rule. -/
def Bilinear.swap (b : Bilinear V' V W) : Bilinear V V' W where
  app U := (2⁻¹ : ℝ) • ((b.app U).flip + (b.app U).flip.comp (V.parity U) +
    (b.app U).flip.compl₂ (V'.parity U) - (b.app U).flip.compl₁₂ (V.parity U) (V'.parity U))
  continuous U := by
    have h {f : V.sections U × V'.sections U → V'.sections U × V.sections U} (hf : Continuous f) :
        Continuous fun p => b.app U (f p).1 (f p).2 := (b.continuous U).comp hf
    have hV := (V.continuous_parity U).comp (continuous_fst (Y := V'.sections U))
    have hV' := (V'.continuous_parity U).comp (continuous_snd (X := V.sections U))
    exact ((((h continuous_swap).add (h (continuous_snd.prodMk hV))).add
      (h (hV'.prodMk continuous_fst))).sub (h (hV'.prodMk hV))).const_smul _
  natural h x y := by
    simp only [LinearMap.smul_apply, LinearMap.sub_apply, LinearMap.add_apply, LinearMap.flip_apply,
      LinearMap.comp_apply, LinearMap.compl₂_apply, LinearMap.compl₁₂_apply, ← V.restrict_parity,
      ← V'.restrict_parity, b.natural, map_smul, map_add, map_sub]
  app_smul_left U a x y := by
    have h (x y) : b.app U y (a • x) = W.smulMap (evenPart a) (b.app U y x) +
      W.smulMap (oddComponent a) (b.app U (V'.parity U y) x) := b.app_smul_right U a y x
    have h' (x y) : b.app U y ((S.functions U).parity a • x) =
        W.smulMap (evenPart a) (b.app U y x) -
          W.smulMap (oddComponent a) (b.app U (V'.parity U y) x) := by
      rw [parity_smul_eq_sub, map_sub]
      exact congrArg₂ (· - ·) (b.app_smul_right_even (parity_evenPart a) y x)
        (b.app_oddComponent_smul a y x)
    simp only [LinearMap.smul_apply, LinearMap.sub_apply, LinearMap.add_apply, LinearMap.flip_apply,
      LinearMap.comp_apply, LinearMap.compl₂_apply, LinearMap.compl₁₂_apply, V.parity_smul, h, h',
      V'.parity_parity, W.smul_eq_add a, map_add, map_sub, map_smul]
    module
  app_smul_right U a x y := by
    change _ = W.smulMap (evenPart a) _ + W.smulMap (oddComponent a) _
    simp only [LinearMap.smul_apply, LinearMap.sub_apply, LinearMap.add_apply, LinearMap.flip_apply,
      LinearMap.comp_apply, LinearMap.compl₂_apply, LinearMap.compl₁₂_apply, V'.parity_smul,
      V.parity_parity, b.app_smul_left, W.smul_eq_add a, W.parity_smul_eq_sub, map_add, map_sub,
      map_smul]
    module
  app_parity U x y := by
    simp only [LinearMap.smul_apply, LinearMap.sub_apply, LinearMap.add_apply, LinearMap.flip_apply,
      LinearMap.comp_apply, LinearMap.compl₂_apply, LinearMap.compl₁₂_apply, map_smul, map_add,
      map_sub, b.app_parity]

/-- Homogeneous sections are exchanged with the sign of their degrees. -/
theorem Bilinear.swap_apply (b : Bilinear V' V W) {x : V.sections U} {y : V'.sections U} {p q : ℕ}
    (hx : V.HasDegree x p) (hy : V'.HasDegree y q) :
    b.swap.app U x y = (-1 : ℤ) ^ (p * q) • b.app U y x := by
  change (2⁻¹ : ℝ) • (b.app U y x + b.app U y (V.parity U x) + b.app U (V'.parity U y) x -
    b.app U (V'.parity U y) (V.parity U x)) = _
  rw [hx, hy, pow_mul]
  rcases p.even_or_odd with hp | hp
  · rw [hp.neg_one_pow, one_pow, one_smul, one_smul]
    module
  · rw [hp.neg_one_pow, neg_one_smul, map_neg, map_neg, map_zsmul, LinearMap.smul_apply]
    module

/-- The pure tensors of the tensor product over the functions. -/
abbrev tensorMap (V V' : ModuleSheaf S) := tensorOverMap V.mulRight V'.mulLeft

/-- The completed projective tensor products are the tensor product over the functions. -/
theorem isTensor_tensorMap : (tensorMap V V').IsTensor := fun W b =>
  (isTensorOver_tensorOverMap _ _).2 W b fun _ x a y => (b.app_smul a x y).symm

variable {X Y Z Z' X' Y' : ModuleSheaf S}

theorem Bilinear.app_mulRight (m : Bilinear X Y Z) (m' : Bilinear Z V W) (U x a y z) :
    m'.app U (m.app U x (Y.mulRight.app U y a)) z =
      m'.app U (m.app U x y) (V.mulLeft.app U a z) :=
  (congrArg (m'.app U · z) (m.app_smulRight a x y)).trans (m'.app_smul a _ z).symm

theorem Bilinear.mulRight_app (m : Bilinear X Z W) (m' : Bilinear Y V Z) (U z a x y) :
    m.app U (X.mulRight.app U x a) (m'.app U y z) =
      m.app U x (m'.app U (Y.mulLeft.app U a y) z) :=
  (m.app_smul a x _).symm.trans (congrArg (m.app U x) (m'.app_smul_left U a y z).symm)

/-- The tensor product of two bilinear maps. -/
def Bilinear.tensor (b : Bilinear X Y Z) (b' : Bilinear X' Y' Z') :
    Bilinear (tensorOver X.mulRight X'.mulLeft) (tensorOver Y.mulRight Y'.mulLeft)
      (tensorOver Z.mulRight Z'.mulLeft) :=
  let m := tensorRight b (tensorMap Z Z') (b.app_mulRight _)
  let m' := tensorLeft (tensorMap Y Z') b' ((tensorMap Y Z').mulRight_app b')
  .tensorLeft m (.tensorRight (tensorMap Y X').swap m' (Bilinear.app_mulRight _ m'))
    (m.mulRight_app _)

/-- Homogeneous sections that pass each other change the sign. -/
theorem Bilinear.tensor_tmul (b : Bilinear X Y Z) (b' : Bilinear X' Y' Z') {p q : ℕ}
    {y : Y.sections U} (hy : Y.HasDegree y p) {x' : X'.sections U} (hx : X'.HasDegree x' q) (x y') :
    (b.tensor b').app U ((tensorMap X X').app U x x') ((tensorMap Y Y').app U y y') =
      (-1 : ℤ) ^ (p * q) • (tensorMap Z Z').app U (b.app U x y) (b'.app U x' y') := by
  refine (tensorLeft_tmul _ _ _ x x' _).trans ?_
  rw [tensorRight_tmul, Bilinear.swap_apply _ hx hy, map_zsmul, LinearMap.smul_apply, map_zsmul,
    tensorLeft_tmul, tensorRight_tmul, mul_comm]

/-- The degrees of homogeneous arguments are added. -/
theorem Bilinear.hasDegree (b : Bilinear V V' W) {x : V.sections U} {y : V'.sections U} {p q : ℕ}
    (hx : V.HasDegree x p) (hy : V'.HasDegree y q) : W.HasDegree (b.app U x y) (p + q) := by
  rw [HasDegree, b.app_parity, hx, hy, map_zsmul, map_zsmul, LinearMap.smul_apply, smul_smul,
    mul_comm, pow_add]

/-- Every section is the sum of an even and an odd one. -/
theorem exists_hasDegree_add (x : V.sections U) :
    ∃ x₀ x₁, V.HasDegree x₀ 0 ∧ V.HasDegree x₁ 1 ∧ x₀ + x₁ = x := by
  refine ⟨(2⁻¹ : ℝ) • (x + V.parity U x), (2⁻¹ : ℝ) • (x - V.parity U x), ?_, ?_, ?_⟩
  · rw [HasDegree, map_smul, map_add, V.parity_parity, add_comm, pow_zero, one_smul]
  · rw [HasDegree, map_smul, map_sub, V.parity_parity, pow_one, neg_one_smul, ← smul_neg, neg_sub]
  · module

/-- Continuous linear maps on a tensor product that agree on the pure tensors of homogeneous
sections are equal. -/
theorem tensorMap_hom_ext {L L' : (tensorOver V.mulRight V'.mulLeft).sections U →ₗ[ℝ] W.sections U}
    (hL : Continuous L) (hL' : Continuous L') (h : ∀ x y p q, V.HasDegree x p → V'.HasDegree y q →
      L ((tensorMap V V').app U x y) = L' ((tensorMap V V').app U x y)) : L = L' := by
  refine tensorOver_hom_ext hL hL' fun x y => ?_
  obtain ⟨x₀, x₁, hx₀, hx₁, rfl⟩ := V.exists_hasDegree_add x
  obtain ⟨y₀, y₁, hy₀, hy₁, rfl⟩ := V'.exists_hasDegree_add y
  simp only [map_add, LinearMap.add_apply, h _ _ _ _ hx₀ hy₀, h _ _ _ _ hx₀ hy₁, h _ _ _ _ hx₁ hy₀,
    h _ _ _ _ hx₁ hy₁]

variable {T T' Q Q' R R' : ModuleSheaf S}

/-- The tensor product of associative bilinear maps is associative. -/
theorem Bilinear.tensor_assoc {b₁ : Bilinear X Y Z} {b₂ : Bilinear Z T R} {b₃ : Bilinear Y T Q}
    {b₄ : Bilinear X Q R} (h : ∀ U x y z, b₂.app U (b₁.app U x y) z = b₄.app U x (b₃.app U y z))
    {b₁' : Bilinear X' Y' Z'} {b₂' : Bilinear Z' T' R'} {b₃' : Bilinear Y' T' Q'}
    {b₄' : Bilinear X' Q' R'}
    (h' : ∀ U x y z, b₂'.app U (b₁'.app U x y) z = b₄'.app U x (b₃'.app U y z)) (U s t u) :
    (b₂.tensor b₂').app U ((b₁.tensor b₁').app U s t) u =
      (b₄.tensor b₄').app U s ((b₃.tensor b₃').app U t u) := by
  refine LinearMap.congr_fun (tensorMap_hom_ext
    (L := (((b₂.tensor b₂').app U).flip u).comp (((b₁.tensor b₁').app U).flip t))
    (L' := ((b₄.tensor b₄').app U).flip _)
    (((b₂.tensor b₂').continuous_left u).comp ((b₁.tensor b₁').continuous_left t))
    ((b₄.tensor b₄').continuous_left _) fun x x' p p' hx hx' => ?_) s
  refine LinearMap.congr_fun (tensorMap_hom_ext
    (L := (((b₂.tensor b₂').app U).flip u).comp ((b₁.tensor b₁').app U _))
    (L' := ((b₄.tensor b₄').app U _).comp (((b₃.tensor b₃').app U).flip u))
    (((b₂.tensor b₂').continuous_left u).comp ((b₁.tensor b₁').continuous_right _))
    (((b₄.tensor b₄').continuous_right _).comp ((b₃.tensor b₃').continuous_left u))
    fun y y' q q' hy hy' => ?_) t
  refine LinearMap.congr_fun (tensorMap_hom_ext
    (L := (b₂.tensor b₂').app U _) (L' := ((b₄.tensor b₄').app U _).comp ((b₃.tensor b₃').app U _))
    ((b₂.tensor b₂').continuous_right _)
    (((b₄.tensor b₄').continuous_right _).comp ((b₃.tensor b₃').continuous_right _))
    fun z z' r r' hz hz' => ?_) u
  change (b₂.tensor b₂').app U ((b₁.tensor b₁').app U _ _) _ =
    (b₄.tensor b₄').app U _ ((b₃.tensor b₃').app U _ _)
  rw [tensor_tmul _ _ hy hx', tensor_tmul _ _ hz hy', map_zsmul, map_zsmul, LinearMap.smul_apply,
    tensor_tmul _ _ hz (b₁'.hasDegree hx' hy'), tensor_tmul _ _ (b₃.hasDegree hy hz) hx', h, h',
    smul_smul, smul_smul, ← pow_add, ← pow_add]
  ring_nf

theorem Bilinear.tensor_left_unit {b : Bilinear X V V} {b' : Bilinear X' V' V'} {e : X.sections U}
    {e' : X'.sections U} (h : ∀ x, b.app U e x = x) (h' : ∀ x, b'.app U e' x = x)
    (he : X'.parity U e' = e') (t) :
    (b.tensor b').app U ((tensorMap X X').app U e e') t = t := by
  refine LinearMap.congr_fun (tensorMap_hom_ext (L := (b.tensor b').app U _) (L' := .id)
    ((b.tensor b').continuous_right _) continuous_id fun x y p q hx _ => ?_) t
  rw [tensor_tmul b b' hx (q := 0) (by rw [HasDegree, pow_zero, one_smul, he]), h, h', mul_zero,
    pow_zero, one_smul, LinearMap.id_apply]

theorem Bilinear.tensor_right_unit {b : Bilinear V X V} {b' : Bilinear V' X' V'} {e : X.sections U}
    {e' : X'.sections U} (h : ∀ x, b.app U x e = x) (h' : ∀ x, b'.app U x e' = x)
    (he : X.parity U e = e) (t) :
    (b.tensor b').app U t ((tensorMap X X').app U e e') = t := by
  refine LinearMap.congr_fun (tensorMap_hom_ext (L := ((b.tensor b').app U).flip _) (L' := .id)
    ((b.tensor b').continuous_left _) continuous_id fun x y p q _ hy => ?_) t
  rw [LinearMap.flip_apply, tensor_tmul b b' (p := 0) (by rw [HasDegree, pow_zero, one_smul, he])
    hy, h, h', zero_mul, pow_zero, one_smul, LinearMap.id_apply]

end Supermanifold.ModuleSheaf

end
