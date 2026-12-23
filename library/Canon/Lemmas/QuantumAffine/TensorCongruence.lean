import Mathlib.Algebra.Algebra.Bilinear
import Mathlib.LinearAlgebra.Dual.Lemmas
import Mathlib.LinearAlgebra.TensorProduct.Map
import Mathlib.Tactic.Module

/-!
# Maps of a tensor product modulo maps that raise the first factor

For subspaces `S`, `T` of maps of `V`, `W`, the span `tensorMaps S T` of the `a ⊗ b` with `a ∈ S`,
`b ∈ T`. With a multiplicative filtration `F` of the maps of `V`, two steps of commutators with
coproducts of raising and of lowering generators keep the shape
`a ⊗ K + 1 ⊗ a'` and `b ⊗ 1 + K ⊗ b'` modulo the maps that raise the first factor.

## Main statements

* `QuantumAffine.raise_step`, `QuantumAffine.lower_step`.
-/

open Module TensorProduct

namespace QuantumAffine

variable {K V W : Type*} [Field K] [AddCommGroup V] [Module K V] [AddCommGroup W] [Module K W]

variable (K V W) in
/-- The tensor product of two maps, as a bilinear map. -/
noncomputable def endTensor : End K V →ₗ[K] End K W →ₗ[K] End K (V ⊗[K] W) :=
  TensorProduct.mapBilinear (RingHom.id K) V W V W

/-- The value of `endTensor`. -/
theorem endTensor_apply (a : End K V) (b : End K W) :
    endTensor K V W a b = TensorProduct.map a b := rfl

/-- Products of tensor products of maps. -/
theorem endTensor_mul (a c : End K V) (b d : End K W) :
    endTensor K V W a b * endTensor K V W c d = endTensor K V W (a * c) (b * d) :=
  (TensorProduct.map_mul a c b d).symm

/-- The tensor product of the identities. -/
theorem endTensor_one : endTensor K V W 1 1 = 1 := TensorProduct.map_one

/-- The span of the `a ⊗ b` with `a ∈ S` and `b ∈ T`. -/
noncomputable def tensorMaps (S : Submodule K (End K V)) (T : Submodule K (End K W)) :
    Submodule K (End K (V ⊗[K] W)) :=
  Submodule.map₂ (endTensor K V W) S T

/-- Generators of `tensorMaps`. -/
theorem endTensor_mem {S : Submodule K (End K V)} {T : Submodule K (End K W)} {a : End K V}
    {b : End K W} (ha : a ∈ S) (hb : b ∈ T) : endTensor K V W a b ∈ tensorMaps S T :=
  Submodule.apply_mem_map₂ _ ha hb

/-- A linear map sends `tensorMaps S T` into `X` when it sends the generators there. -/
theorem apply_mem_of_tensorMaps {M : Type*} [AddCommGroup M] [Module K M]
    {S : Submodule K (End K V)} {T : Submodule K (End K W)} {X : Submodule K M}
    (g : End K (V ⊗[K] W) →ₗ[K] M) (h : ∀ a ∈ S, ∀ b ∈ T, g (endTensor K V W a b) ∈ X)
    {R : End K (V ⊗[K] W)} (hR : R ∈ tensorMaps S T) : g R ∈ X :=
  (Submodule.map₂_le.2 h : tensorMaps S T ≤ X.comap g) hR

/-- Monotonicity. -/
theorem tensorMaps_mono {S S' : Submodule K (End K V)} {T T' : Submodule K (End K W)}
    (hS : S ≤ S') (hT : T ≤ T') : tensorMaps S T ≤ tensorMaps S' T' :=
  Submodule.map₂_le_map₂ hS hT

/-- A filtration of the maps of `V` compatible with composition. -/
structure IsFiltration (F : ℤ → Submodule K (End K V)) : Prop where
  /-- The steps decrease. -/
  anti : Antitone F
  /-- Composition adds the degrees. -/
  mul_mem : ∀ {m n a b}, a ∈ F m → b ∈ F n → a * b ∈ F (m + n)
  /-- The identity has degree `0`. -/
  one_mem : 1 ∈ F 0

/-- Compositions land where the degrees add. -/
theorem IsFiltration.tensorMaps_mul {F : ℤ → Submodule K (End K V)} (hF : IsFiltration F)
    {m n p : ℤ} (h : p ≤ m + n) {R R' : End K (V ⊗[K] W)} (hR : R ∈ tensorMaps (F m) ⊤)
    (hR' : R' ∈ tensorMaps (F n) ⊤) : R * R' ∈ tensorMaps (F p) ⊤ :=
  apply_mem_of_tensorMaps (LinearMap.mulRight K R') (fun a ha b _ =>
    apply_mem_of_tensorMaps (LinearMap.mulLeft K (endTensor K V W a b)) (fun c hc d _ => by
      rw [LinearMap.mulLeft_apply, endTensor_mul]
      exact endTensor_mem (hF.anti h (hF.mul_mem ha hc)) Submodule.mem_top) hR') hR

/-- A commutator of tensor products of maps. -/
theorem endTensor_bracket (a c : End K V) (b d : End K W) :
    endTensor K V W a b * endTensor K V W c d - endTensor K V W c d * endTensor K V W a b =
      endTensor K V W (a * c) (b * d) - endTensor K V W (c * a) (d * b) := by
  rw [endTensor_mul, endTensor_mul]

/-- Commutators land where the degrees add. -/
theorem IsFiltration.bracket_mem {F : ℤ → Submodule K (End K V)} (hF : IsFiltration F)
    {m n p : ℤ} (h : p ≤ m + n) {R R' : End K (V ⊗[K] W)} (hR : R ∈ tensorMaps (F m) ⊤)
    (hR' : R' ∈ tensorMaps (F n) ⊤) : R * R' - R' * R ∈ tensorMaps (F p) ⊤ :=
  sub_mem (hF.tensorMaps_mul h hR hR') (hF.tensorMaps_mul (h.trans_eq (add_comm m n)) hR' hR)

/-- A commutator with a map of the first factor that commutes with `P`. -/
theorem bracket_left_mem {F : ℤ → Submodule K (End K V)} (hF : IsFiltration F)
    {P : Submodule K (End K V)} {x : End K V} (hx : x ∈ F (-1))
    (hcomm : ∀ p ∈ P, p * x = x * p) {R : End K (V ⊗[K] W)}
    (hR : R ∈ tensorMaps P ⊤ ⊔ tensorMaps (F 2) ⊤) :
    R * endTensor K V W x 1 - endTensor K V W x 1 * R ∈ tensorMaps (F 1) ⊤ := by
  obtain ⟨R₁, h₁, R₂, h₂, rfl⟩ := Submodule.mem_sup.1 hR
  rw [add_mul, mul_add, add_sub_add_comm]
  refine add_mem ?_ (hF.bracket_mem (by norm_num) h₂ (endTensor_mem hx Submodule.mem_top))
  have h0 := apply_mem_of_tensorMaps (LinearMap.mulRight K (endTensor K V W x 1) -
    LinearMap.mulLeft K (endTensor K V W x 1)) (X := ⊥) (fun a ha b _ => by
      simp [endTensor_mul, hcomm a ha]) h₁
  rw [Submodule.mem_bot, LinearMap.sub_apply, LinearMap.mulRight_apply,
    LinearMap.mulLeft_apply] at h0
  rw [h0]
  exact zero_mem _

/-- A commutator with a map of the second factor that commutes with `P`. -/
theorem bracket_right_mem {F : ℤ → Submodule K (End K V)}
    {P : Submodule K (End K W)} {n : ℤ} {x : End K W} (hcomm : ∀ p ∈ P, p * x = x * p)
    {R : End K (V ⊗[K] W)} (hR : R ∈ tensorMaps (F 1) P ⊔ tensorMaps (F n) ⊤) :
    R * endTensor K V W 1 x - endTensor K V W 1 x * R ∈ tensorMaps (F n) ⊤ := by
  obtain ⟨R₁, h₁, R₂, h₂, rfl⟩ := Submodule.mem_sup.1 hR
  rw [add_mul, mul_add, add_sub_add_comm]
  refine add_mem ?_ ?_
  · have h0 := apply_mem_of_tensorMaps (LinearMap.mulRight K (endTensor K V W 1 x) -
      LinearMap.mulLeft K (endTensor K V W 1 x)) (X := ⊥) (fun a _ b hb => by
        simp [endTensor_mul, hcomm b hb]) h₁
    rw [Submodule.mem_bot, LinearMap.sub_apply, LinearMap.mulRight_apply,
      LinearMap.mulLeft_apply] at h0
    rw [h0]
    exact zero_mem _
  · exact apply_mem_of_tensorMaps (LinearMap.mulRight K (endTensor K V W 1 x) -
      LinearMap.mulLeft K (endTensor K V W 1 x)) (fun a ha b _ => by
        simpa [endTensor_mul] using! sub_mem (endTensor_mem (T := (⊤ : Submodule K (End K W)))
          ha Submodule.mem_top) (endTensor_mem ha Submodule.mem_top)) h₂

/-- Splitting off one generator of the first factors. -/
theorem exists_sub_endTensor_mem_left {ι : Type*} (g : ι → End K V) (i : ι)
    {T : Submodule K (End K (V ⊗[K] W))} {R : End K (V ⊗[K] W)}
    (hR : R ∈ tensorMaps (Submodule.span K (Set.range g)) ⊤ ⊔ T) :
    ∃ z, R - endTensor K V W (g i) z ∈ tensorMaps (Submodule.span K (g '' {i}ᶜ)) ⊤ ⊔ T := by
  have hle : tensorMaps (Submodule.span K (Set.range g)) (⊤ : Submodule K (End K W)) ⊔ T ≤
      LinearMap.range (endTensor K V W (g i)) ⊔
        (tensorMaps (Submodule.span K (g '' {i}ᶜ)) ⊤ ⊔ T) := by
    rw [← Set.image_univ, ← Set.union_compl_self {i}, Set.image_union, Submodule.span_union]
    refine sup_le ?_ (le_sup_right.trans le_sup_right)
    rw [tensorMaps, Submodule.map₂_sup_left]
    refine sup_le (Submodule.map₂_le.2 fun a ha b _ => ?_) (le_sup_left.trans le_sup_right)
    rw [Set.image_singleton] at ha
    obtain ⟨c, rfl⟩ := Submodule.mem_span_singleton.1 ha
    exact Submodule.mem_sup_left ⟨c • b, by simp⟩
  obtain ⟨_, ⟨z, rfl⟩, r, hr, h⟩ := Submodule.mem_sup.1 (hle hR)
  exact ⟨z, by rw [← h, add_sub_cancel_left]; exact hr⟩

/-- Splitting off one generator of the second factors. -/
theorem exists_sub_endTensor_mem_right {ι : Type*} (g : ι → End K W) (i : ι)
    {S : Submodule K (End K V)} {T : Submodule K (End K (V ⊗[K] W))} {R : End K (V ⊗[K] W)}
    (hR : R ∈ tensorMaps S (Submodule.span K (Set.range g)) ⊔ T) :
    ∃ a ∈ S, R - endTensor K V W a (g i) ∈ tensorMaps S (Submodule.span K (g '' {i}ᶜ)) ⊔ T := by
  have hle : tensorMaps S (Submodule.span K (Set.range g)) ⊔ T ≤
      S.map ((endTensor K V W).flip (g i)) ⊔
        (tensorMaps S (Submodule.span K (g '' {i}ᶜ)) ⊔ T) := by
    rw [← Set.image_univ, ← Set.union_compl_self {i}, Set.image_union, Submodule.span_union]
    refine sup_le ?_ (le_sup_right.trans le_sup_right)
    rw [tensorMaps, Submodule.map₂_sup_right]
    refine sup_le (Submodule.map₂_le.2 fun a ha b hb => ?_) (le_sup_left.trans le_sup_right)
    rw [Set.image_singleton] at hb
    obtain ⟨c, rfl⟩ := Submodule.mem_span_singleton.1 hb
    exact Submodule.mem_sup_left ⟨c • a, S.smul_mem c ha, by simp⟩
  obtain ⟨_, ⟨a, ha, rfl⟩, r, hr, h⟩ := Submodule.mem_sup.1 (hle hR)
  exact ⟨a, ha, by rw [← h, LinearMap.flip_apply, add_sub_cancel_left]; exact hr⟩

/-- Contraction of the second factor at a vector and a form. -/
noncomputable def contractSnd (w : W) (l : Dual K W) : End K (V ⊗[K] W) →ₗ[K] End K V where
  toFun t := (TensorProduct.rid K V).toLinearMap ∘ₗ l.lTensor V ∘ₗ t ∘ₗ
    (TensorProduct.mk K V W).flip w
  map_add' s t := by ext v; simp
  map_smul' c t := by ext v; simp

/-- The contraction of a tensor product of maps. -/
theorem contractSnd_endTensor (w : W) (l : Dual K W) (a : End K V) (b : End K W) :
    contractSnd w l (endTensor K V W a b) = l (b w) • a := by
  ext v
  simp [contractSnd, endTensor_apply]

/-- A first factor is in `S` when its product with a nonzero second factor is in
`tensorMaps S ⊤`. -/
theorem mem_or_eq_zero_of_endTensor_mem {S : Submodule K (End K V)} {a : End K V} {b : End K W}
    (h : endTensor K V W a b ∈ tensorMaps S ⊤) : a ∈ S ∨ b = 0 := by
  refine or_iff_not_imp_right.2 fun hb => ?_
  obtain ⟨w, hw⟩ : ∃ w, b w ≠ 0 := by
    by_contra hall
    push Not at hall
    exact hb (LinearMap.ext hall)
  obtain ⟨l, hl⟩ : ∃ l : Dual K W, l (b w) ≠ 0 := by
    by_contra hall
    push Not at hall
    exact hw ((Module.forall_dual_apply_eq_zero_iff K (b w)).1 hall)
  have := apply_mem_of_tensorMaps (contractSnd w l) (X := S) (fun a' ha' b' _ => by
    rw [contractSnd_endTensor]; exact S.smul_mem _ ha') h
  rwa [contractSnd_endTensor, Submodule.smul_mem_iff _ hl] at this

/-- **A step of raising.** With `Δe = e ⊗ k + 1 ⊗ e'`, the shape `a ⊗ K + 1 ⊗ a'` modulo raising
by `P` or by two passes to `e a - c a e` when `e' K = c K e'`. -/
theorem raise_step {F : ℤ → Submodule K (End K V)} (hF : IsFiltration F)
    {P : Submodule K (End K V)} (hP : P ≤ F 1) {e a : End K V} {k Kμ e' a' : End K W}
    {R : End K (V ⊗[K] W)} {c : K} (he : e ∈ P) (hk : Commute k Kμ)
    (heK : e' * Kμ = c • (Kμ * e')) (hR : R ∈ tensorMaps P ⊤ ⊔ tensorMaps (F 2) ⊤) :
    let Δe := endTensor K V W e k + endTensor K V W 1 e'
    let Δa := endTensor K V W a Kμ + endTensor K V W 1 a' + R
    Δe * Δa - c • (Δa * Δe) - (endTensor K V W (e * a - c • (a * e)) (k * Kμ) +
        endTensor K V W 1 (e' * a' - c • (a' * e'))) ∈
      tensorMaps P ⊤ ⊔ tensorMaps (F 2) ⊤ := by
  intro Δe Δa
  set X := tensorMaps P (⊤ : Submodule K (End K W)) ⊔ tensorMaps (F 2) ⊤
  have hl : Δe * R ∈ X := by
    obtain ⟨R₁, h₁, R₂, h₂, rfl⟩ := Submodule.mem_sup.1 hR
    rw [mul_add]
    refine add_mem (apply_mem_of_tensorMaps (LinearMap.mulLeft K Δe) (fun p hp y _ => ?_) h₁)
      (apply_mem_of_tensorMaps (LinearMap.mulLeft K Δe) (fun p hp y _ => ?_) h₂)
    all_goals rw [LinearMap.mulLeft_apply]; simp only [Δe, add_mul, endTensor_mul, one_mul]
    · exact add_mem (Submodule.mem_sup_right (endTensor_mem (hF.mul_mem (hP he) (hP hp))
        Submodule.mem_top)) (Submodule.mem_sup_left (endTensor_mem hp Submodule.mem_top))
    · exact add_mem (Submodule.mem_sup_right (endTensor_mem
        (hF.anti (by norm_num) (hF.mul_mem (hP he) hp)) Submodule.mem_top))
        (Submodule.mem_sup_right (endTensor_mem hp Submodule.mem_top))
  have hr : R * Δe ∈ X := by
    obtain ⟨R₁, h₁, R₂, h₂, rfl⟩ := Submodule.mem_sup.1 hR
    rw [add_mul]
    refine add_mem (apply_mem_of_tensorMaps (LinearMap.mulRight K Δe) (fun p hp y _ => ?_) h₁)
      (apply_mem_of_tensorMaps (LinearMap.mulRight K Δe) (fun p hp y _ => ?_) h₂)
    all_goals rw [LinearMap.mulRight_apply]; simp only [Δe, mul_add, endTensor_mul, mul_one]
    · exact add_mem (Submodule.mem_sup_right (endTensor_mem (hF.mul_mem (hP hp) (hP he))
        Submodule.mem_top)) (Submodule.mem_sup_left (endTensor_mem hp Submodule.mem_top))
    · exact add_mem (Submodule.mem_sup_right (endTensor_mem
        (hF.anti (by norm_num) (hF.mul_mem hp (hP he))) Submodule.mem_top))
        (Submodule.mem_sup_right (endTensor_mem hp Submodule.mem_top))
  have hid : Δe * Δa - c • (Δa * Δe) - (endTensor K V W (e * a - c • (a * e)) (k * Kμ) +
        endTensor K V W 1 (e' * a' - c • (a' * e'))) =
      endTensor K V W e (k * a' - c • (a' * k)) + (Δe * R - c • (R * Δe)) := by
    simp only [Δa, Δe, mul_add, add_mul, endTensor_mul, one_mul, mul_one, map_sub, map_smul,
      LinearMap.sub_apply, LinearMap.smul_apply, heK, hk.eq]
    module
  rw [hid]
  exact add_mem (Submodule.mem_sup_left (endTensor_mem he Submodule.mem_top))
    (sub_mem hl (X.smul_mem c hr))

/-- **A step of lowering.** With `Δf = f ⊗ 1 + k ⊗ f'`, the shape `b ⊗ 1 + K ⊗ b'` modulo maps
raising by `N + 1` with a lowering second factor or by `N + 2` passes to `c f b - b f` one degree
below when `c f K = K f`. -/
theorem lower_step {F : ℤ → Submodule K (End K V)} (hF : IsFiltration F)
    {P : Submodule K (End K W)} {N : ℤ} {f k Kμ b : End K V} {f' b' : End K W}
    {R : End K (V ⊗[K] W)} {c : K} (hf : f ∈ F (-1)) (hk : k ∈ F 0) (hb : b ∈ F N)
    (hf' : f' ∈ P) (hkK : Commute k Kμ) (hfK : c • (f * Kμ) = Kμ * f)
    (hR : R ∈ tensorMaps (F (N + 1)) P ⊔ tensorMaps (F (N + 2)) ⊤) :
    let Δf := endTensor K V W f 1 + endTensor K V W k f'
    let Δb := endTensor K V W b 1 + endTensor K V W Kμ b' + R
    c • (Δf * Δb) - Δb * Δf - (endTensor K V W (c • (f * b) - b * f) 1 +
        endTensor K V W (Kμ * k) (c • (f' * b') - b' * f')) ∈
      tensorMaps (F N) P ⊔ tensorMaps (F (N + 1)) ⊤ := by
  intro Δf Δb
  set X := tensorMaps (F N) P ⊔ tensorMaps (F (N + 1)) ⊤
  have hl : Δf * R ∈ X := by
    obtain ⟨R₁, h₁, R₂, h₂, rfl⟩ := Submodule.mem_sup.1 hR
    rw [mul_add]
    refine add_mem (apply_mem_of_tensorMaps (LinearMap.mulLeft K Δf) (fun p hp y hy => ?_) h₁)
      (apply_mem_of_tensorMaps (LinearMap.mulLeft K Δf) (fun p hp y _ => ?_) h₂)
    all_goals rw [LinearMap.mulLeft_apply]; simp only [Δf, add_mul, endTensor_mul, one_mul]
    · exact add_mem (Submodule.mem_sup_left (endTensor_mem
        (hF.anti (by omega) (hF.mul_mem hf hp)) hy))
        (Submodule.mem_sup_right (endTensor_mem (hF.anti (by omega) (hF.mul_mem hk hp))
          Submodule.mem_top))
    · exact add_mem (Submodule.mem_sup_right (endTensor_mem
        (hF.anti (by omega) (hF.mul_mem hf hp)) Submodule.mem_top))
        (Submodule.mem_sup_right (endTensor_mem (hF.anti (by omega) (hF.mul_mem hk hp))
          Submodule.mem_top))
  have hr : R * Δf ∈ X := by
    obtain ⟨R₁, h₁, R₂, h₂, rfl⟩ := Submodule.mem_sup.1 hR
    rw [add_mul]
    refine add_mem (apply_mem_of_tensorMaps (LinearMap.mulRight K Δf) (fun p hp y hy => ?_) h₁)
      (apply_mem_of_tensorMaps (LinearMap.mulRight K Δf) (fun p hp y _ => ?_) h₂)
    all_goals rw [LinearMap.mulRight_apply]; simp only [Δf, mul_add, endTensor_mul, mul_one]
    · exact add_mem (Submodule.mem_sup_left (endTensor_mem
        (hF.anti (by omega) (hF.mul_mem hp hf)) hy))
        (Submodule.mem_sup_right (endTensor_mem (hF.anti (by omega) (hF.mul_mem hp hk))
          Submodule.mem_top))
    · exact add_mem (Submodule.mem_sup_right (endTensor_mem
        (hF.anti (by omega) (hF.mul_mem hp hf)) Submodule.mem_top))
        (Submodule.mem_sup_right (endTensor_mem (hF.anti (by omega) (hF.mul_mem hp hk))
          Submodule.mem_top))
  have hid : c • (Δf * Δb) - Δb * Δf - (endTensor K V W (c • (f * b) - b * f) 1 +
        endTensor K V W (Kμ * k) (c • (f' * b') - b' * f')) =
      endTensor K V W (c • (k * b) - b * k) f' + (c • (Δf * R) - R * Δf) := by
    simp only [Δb, Δf, mul_add, add_mul, smul_add, endTensor_mul, one_mul, mul_one, map_sub,
      map_smul, LinearMap.sub_apply, LinearMap.smul_apply, ← hfK, hkK.eq]
    module
  rw [hid]
  refine add_mem (Submodule.mem_sup_left (endTensor_mem (sub_mem ((F N).smul_mem c ?_) ?_) hf'))
    (sub_mem (X.smul_mem c hl) hr)
  · simpa using hF.mul_mem hk hb
  · simpa using hF.mul_mem hb hk

end QuantumAffine
