/-
The multiplication of the sheaves of sections of the twists of dimension 0|1.
-/
import Canon.Lemmas.Supergeometry.TwistProductLaws
import Canon.Lemmas.Supergeometry.TwistSheaf

/-!
# The multiplication of sections of the twist as a map of sheaves

## Main definitions

* `Supermanifold.OddFamily.twistMul`: the multiplication of sections on the parts of a disjoint
  union.
* `Supermanifold.OddFamily.twistOne`: the unit section on an empty family.
* `Supermanifold.OddFamily.frameSection`: the section with coefficient one in a frame.
-/

open TopologicalSpace

noncomputable section

universe u

namespace Supermanifold

variable {S : Supermanifold.{u}}

/-- A bilinear map of locally free families, given by its values. -/
def ModuleSheaf.HasBases.bilinear {V V' W : ModuleSheaf S} (hV : V.HasBases) (hV' : V'.HasBases)
    (b : ∀ U, V.sections U → V'.sections U → W.sections U)
    (add_left : ∀ U x x' y, b U (x + x') y = b U x y + b U x' y)
    (add_right : ∀ U x y y', b U x (y + y') = b U x y + b U x y')
    (smul_left : ∀ U (a : S.functions U) x y, b U (a • x) y = a • b U x y)
    (smul_right : ∀ U (a : S.functions U) x y,
      b U x (a • y) = evenPart a • b U x y + oddComponent a • b U (V.parity U x) y)
    (natural : ∀ {U U' : Opens S.space} (h : U ≤ U') x y,
      b U (V.restrict h x) (V'.restrict h y) = W.restrict h (b U' x y))
    (parity : ∀ U x y, W.parity U (b U x y) = b U (V.parity U x) (V'.parity U y)) :
    Bilinear V V' W :=
  let m (U) := LinearMap.mk₂ ℝ (b U) (add_left U) (fun r x y => by
    rw [← algebraMap_smul (S.functions U) r x, smul_left, algebraMap_smul]) (add_right U)
      fun r x y => by
        have h : (S.functions U).parity (algebraMap ℝ _ r) = algebraMap ℝ _ r :=
          (S.functions U).parity.commutes r
        have h₁ : evenPart (algebraMap ℝ (S.functions U) r) = algebraMap ℝ _ r := by
          rw [evenPart, h, ← two_smul ℝ, smul_smul]
          norm_num
        have h₂ : oddComponent (algebraMap ℝ (S.functions U) r) = 0 := by
          rw [oddComponent, h, sub_self, smul_zero]
        rw [← algebraMap_smul (S.functions U) r y, smul_right, h₁, h₂, zero_smul, add_zero,
          algebraMap_smul]
  { app := m
    continuous := hV.continuous_bilinear hV' m natural smul_left smul_right
    natural := natural
    app_smul_left := smul_left
    app_smul_right := smul_right
    app_parity := parity }

namespace OddFamily

open TwistSection

variable {Y₁ Y₂ Y : OddFamily S} {U : Opens S.space} {n : ℤ}

variable (hY : IsProperMap Y.proj.toContinuousMap) (hY₁ : IsProperMap Y₁.proj.toContinuousMap)
  (hY₂ : IsProperMap Y₂.proj.toContinuousMap) {i₁ : Isometry (.id S) Y₁ Y}
  {i₂ : Isometry (.id S) Y₂ Y}

/-- The multiplication of the sections on the parts of a disjoint union exists and is unique. -/
theorem existsUnique_twistMul (n : ℤ)
    (h : Function.Bijective (Sum.elim i₁.map.toContinuousMap i₂.map.toContinuousMap)) :
    ∃! m : ModuleSheaf.Bilinear (Y₁.twistSheaf n hY₁) (Y₂.twistSheaf n hY₂) (Y.twistSheaf n hY),
      ∀ U x y, IsProduct i₁ i₂ (Y₁.twistEquiv n hY₁ U x) (Y₂.twistEquiv n hY₂ U y)
        (Y.twistEquiv n hY U (m.app U x y)) := by
  choose m hm using fun (U) (x : (Y₁.twistSheaf n hY₁).sections U)
    (y : (Y₂.twistSheaf n hY₂).sections U) => (Y.twistEquiv n hY U).surjective.exists.1
      (existsUnique_isProduct hY₁ hY₂ h (Y₁.twistEquiv n hY₁ U x) (Y₂.twistEquiv n hY₂ U y)).exists
  have hu {U x y z} (hz : IsProduct i₁ i₂ (Y₁.twistEquiv n hY₁ U x) (Y₂.twistEquiv n hY₂ U y)
      (Y.twistEquiv n hY U z)) : m U x y = z :=
    (Y.twistEquiv n hY U).injective ((existsUnique_isProduct hY₁ hY₂ h _ _).unique (hm U x y) hz)
  refine ⟨(hasBases_twistSheaf hY₁ n).bilinear (hasBases_twistSheaf hY₂ n) m
    (fun U x x' y => hu ?_) (fun U x y y' => hu ?_) (fun U a x y => hu ?_) (fun U a x y => hu ?_)
    (fun hU x y => hu ?_) (fun U x y => (hu ?_).symm), hm, fun m' h' => ModuleSheaf.Bilinear.ext
        (funext fun U => LinearMap.ext fun x => LinearMap.ext fun y => (hu (h' U x y)).symm)⟩
  · rw [map_add, map_add]
    exact IsProduct.add_left (hm U _ _) (hm U _ _)
  · rw [map_add, map_add]
    exact IsProduct.add_right (hm U _ _) (hm U _ _)
  · rw [map_smul, map_smul]
    exact IsProduct.smul_left a (hm U x y)
  · rw [map_smul, map_add, map_smul, map_smul]
    exact IsProduct.smul_right a (hm U x y) (twistEquiv_parity hY₁ n x ▸ hm U _ y)
  · rw [twistEquiv_restrict, twistEquiv_restrict, twistEquiv_restrict]
    exact IsProduct.restrict hU (hm _ x y)
  · rw [twistEquiv_parity, twistEquiv_parity, twistEquiv_parity]
    exact IsProduct.parity (hm U x y)

/-- The multiplication of sections of the twist `T^n` on the parts of a disjoint union, in the sense
of `TwistSection.IsProduct`. -/
def twistMul (n : ℤ) (i₁ : Isometry (.id S) Y₁ Y) (i₂ : Isometry (.id S) Y₂ Y)
    (h : Function.Bijective (Sum.elim i₁.map.toContinuousMap i₂.map.toContinuousMap)) :
    ModuleSheaf.Bilinear (Y₁.twistSheaf n hY₁) (Y₂.twistSheaf n hY₂) (Y.twistSheaf n hY) :=
  (existsUnique_twistMul hY hY₁ hY₂ n h).choose

theorem isProduct_twistMul (n : ℤ)
    (h : Function.Bijective (Sum.elim i₁.map.toContinuousMap i₂.map.toContinuousMap)) (x y) :
    IsProduct i₁ i₂ (Y₁.twistEquiv n hY₁ U x) (Y₂.twistEquiv n hY₂ U y)
      (Y.twistEquiv n hY U ((twistMul hY hY₁ hY₂ n i₁ i₂ h).app U x y)) :=
  (existsUnique_twistMul hY hY₁ hY₂ n h).choose_spec.1 U x y

/-- The section with all coefficients one on a family without points. -/
def TwistSection.one (n : ℤ) (Y : OddFamily S) (h : IsEmpty Y.total.space) :
    Y.TwistSection n U where
  coeff _ _ := 1
  coeff_change {_ T' k} φ φ' f σ e _ _ _ _ := eq_of_onGlobal_incl fun t => by
    obtain rfl : k = 0 := Nat.eq_zero_of_not_pos fun hk =>
      h.false ((φ'.map ⟨0, hk⟩).map.toContinuousMap t)
    refine ⟨⊤, trivial, congrArg _ ((map_one f.onGlobal.toAlgHom).symm.trans ?_)⟩
    rw [multiplier, Subsingleton.elim σ 1]
    simp

/-- The unit section of the twist `T^n` on a family without points. -/
def twistOne (n : ℤ) (Y : OddFamily S) (hY : IsProperMap Y.proj.toContinuousMap)
    (h : IsEmpty Y.total.space) : (Y.twistSheaf n hY).sections ⊤ :=
  (Y.twistEquiv n hY ⊤).symm (.one n Y h)

theorem coeff_twistOne (n : ℤ) (h : IsEmpty Y.total.space) {T : Supermanifold.{u}} {k : ℕ}
    (φ : Y.Frame T k) : (Y.twistEquiv n hY ⊤ (Y.twistOne n hY h)).coeff φ = 1 :=
  congrArg (fun s => s.coeff φ) ((Y.twistEquiv n hY ⊤).apply_symm_apply _)

/-- The section of the twist `T^n` with the coefficient one in a frame over the parameters. -/
def frameSection (n : ℤ) {k : ℕ} (φ : Y.Frame S k) (hφ : φ.base = .id S) :
    (Y.twistSheaf n hY).sections ⊤ :=
  (Y.twistEquiv n hY ⊤).symm ((Equiv.ofBijective _ (bijective_coeff n φ hφ)).symm 1)

theorem coeff_frameSection (n : ℤ) {k : ℕ} (φ : Y.Frame S k) (hφ : φ.base = .id S) :
    (Y.twistEquiv n hY ⊤ (frameSection hY n φ hφ)).coeff φ = 1 :=
  (congrArg (fun s => s.coeff φ) ((Y.twistEquiv n hY ⊤).apply_symm_apply _)).trans
    ((Equiv.ofBijective _ (bijective_coeff n φ hφ)).apply_symm_apply 1)

end OddFamily

end Supermanifold

end
