/-
Conjugates of shears and reflections.
-/
import Canon.Lemmas.TopologicalFour.HCobordism.Lattice.Eichler
import Mathlib.Tactic.LinearCombination

/-!
# Conjugates of shears, reflections

With two hyperbolic pairs, every shear along an isotropic vector which pairs to `1` with a vector
of even square lies in the shear group, which is therefore normal among the isometries.  Modulo
it a reflection depends only on the square of its vector.
-/

noncomputable section

namespace TopologicalFour

variable {L ι : Type*} [AddCommGroup L] {B : LinearMap.BilinForm ℤ L} {e f : ι → L} {i j : ι}

/-- Isometries carry shears to shears. -/
theorem map_shearMap (φ : L ≃ₗ[ℤ] L) (hφ : ∀ x y, B (φ x) (φ y) = B x y) (u a x : L) (q : ℤ) :
    φ (shearMap B u a q x) = shearMap B (φ u) (φ a) q (φ x) := by
  simp [shearMap_apply, hφ]

/-- A shear along an isotropic vector with a dual of even square lies in the shear group. -/
theorem mem_shearGroup_of_forall_eq_shearMap (hB : B.IsSymm) (hp : HyperbolicPairs B e f)
    (hij : i ≠ j) {u w a : L} {q : ℤ} (hu : B u u = 0) (huw : B u w = 1) (hw : Even (B w w))
    (hua : B u a = 0) (ha : B a a = 2 * q) {g : L ≃ₗ[ℤ] L} (hg : ∀ x, g x = shearMap B u a q x) :
    g ∈ shearGroup B ⊤ e f := by
  obtain ⟨h, hh, hhu⟩ := exists_mem_shearGroup_apply_eq (N := ⊤) hB hp (fun _ => trivial) (fun _ => trivial)
    hij (v := u) (v' := e i) (w := w) (w' := f i) trivial trivial trivial trivial huw (hp.pair i)
    hw (by simp [hp.right]) (by rw [hu, hp.left])
  have hiso := apply_apply_of_mem_shearGroup hB hp hh
  have hea : B (e i) (h a) = 0 := by rw [← hhu, hiso, hua]
  obtain ⟨k, hk, hkx⟩ := exists_mem_shearGroup_left (N := ⊤) (q := q) hB hp (i := i)
    (a := h a - B (h a) (f i) • e i) trivial (by simp [hea, hp.left])
    (by simp [hp.pair' hB, hB.eq (f i) (h a)])
    (by simp [hp.left, hiso, ha, hea, hB.eq (h a) (e i)])
  have : g = h⁻¹ * k * h := LinearEquiv.ext fun x => h.injective <| by
    rw [LinearEquiv.mul_apply, LinearEquiv.mul_apply, show h (h⁻¹ (k (h x))) = k (h x) from
      h.apply_symm_apply _, hg, map_shearMap h hiso, hhu, hkx, shearMap_apply, shearMap_apply]
    simp only [map_sub, map_smul, smul_eq_mul]
    module
  rw [this]
  exact mul_mem (mul_mem (inv_mem hh) hk) hh

/-- With two pairs the shear group is normal among the isometries. -/
theorem conj_mem_shearGroup (hB : B.IsSymm) (hp : HyperbolicPairs B e f) (hij : i ≠ j)
    {φ : L ≃ₗ[ℤ] L} (hφ : ∀ x y, B (φ x) (φ y) = B x y) {g : L ≃ₗ[ℤ] L}
    (hg : g ∈ shearGroup B ⊤ e f) : φ * g * φ⁻¹ ∈ shearGroup B ⊤ e f := by
  induction hg using Subgroup.closure_induction with
  | mem g hg =>
    obtain ⟨l, a, -, q, he, hf, haa, hg | hg⟩ := hg
    · refine mem_shearGroup_of_forall_eq_shearMap hB hp hij (u := φ (e l)) (w := φ (f l))
        (a := φ a) (q := q) (by rw [hφ, hp.left]) (by rw [hφ, hp.pair]) (by simp [hφ, hp.right])
        (by rw [hφ, he]) (by rw [hφ, haa]) fun x => ?_
      rw [LinearEquiv.mul_apply, LinearEquiv.mul_apply, hg, map_shearMap φ hφ]
      rw [show φ (φ⁻¹ x) = x from φ.apply_symm_apply x]
    · refine mem_shearGroup_of_forall_eq_shearMap hB hp hij (u := φ (f l)) (w := φ (e l))
        (a := φ a) (q := q) (by rw [hφ, hp.right]) (by rw [hφ, hp.pair' hB])
        (by simp [hφ, hp.left]) (by rw [hφ, hf]) (by rw [hφ, haa]) fun x => ?_
      rw [LinearEquiv.mul_apply, LinearEquiv.mul_apply, hg, map_shearMap φ hφ]
      rw [show φ (φ⁻¹ x) = x from φ.apply_symm_apply x]
  | one => simp
  | mul g g' _ _ h h' => simpa [mul_assoc] using mul_mem h h'
  | inv g _ h => simpa [mul_assoc] using inv_mem h

/-- The linear map `x ↦ x - (2 / B v v) B x v • v`. -/
def reflectionMap (B : LinearMap.BilinForm ℤ L) (v : L) : L →ₗ[ℤ] L :=
  LinearMap.id - ((2 / B v v) • B.flip v).smulRight v

/-- The value of a reflection. -/
theorem reflectionMap_apply (v x : L) :
    reflectionMap B v x = x - ((2 / B v v) * B x v) • v := rfl

/-- The equivalence `g` is the reflection in `v`. -/
def IsReflection (B : LinearMap.BilinForm ℤ L) (v : L) (g : L ≃ₗ[ℤ] L) : Prop :=
  ∀ x, g x = reflectionMap B v x

/-- A reflection in a vector whose square divides `2` exists. -/
theorem exists_isReflection {v : L} (hv : B v v ∣ 2) : ∃ g, IsReflection B v g := by
  refine ⟨LinearEquiv.ofInvolutive (reflectionMap B v) fun x => ?_, fun x => rfl⟩
  have h := Int.ediv_mul_cancel hv
  simp only [reflectionMap_apply, map_sub, map_smul]
  linear_combination (norm := module) ((2 / B v v) * B x v * h) • v

/-- A reflection is an isometry. -/
theorem IsReflection.apply_apply (hB : B.IsSymm) {v : L} (hv : B v v ∣ 2) {g : L ≃ₗ[ℤ] L}
    (hg : IsReflection B v g) (x y : L) : B (g x) (g y) = B x y := by
  simp only [hg _, reflectionMap_apply, map_sub, map_smul, LinearMap.sub_apply,
    LinearMap.smul_apply, smul_eq_mul, hB.eq v y]
  linear_combination (2 / B v v * B x v * B y v) * Int.ediv_mul_cancel hv

/-- A reflection negates its vector. -/
theorem IsReflection.apply_self {v : L} (hv : B v v ∣ 2) {g : L ≃ₗ[ℤ] L}
    (hg : IsReflection B v g) : g v = -v := by
  rw [hg, reflectionMap_apply, Int.ediv_mul_cancel hv]
  module

/-- A reflection fixes the orthogonal of its vector. -/
theorem IsReflection.apply_of_orth {v x : L} {g : L ≃ₗ[ℤ] L} (hg : IsReflection B v g)
    (hx : B x v = 0) : g x = x := by
  simp [hg x, reflectionMap_apply, hx]

/-- A subgroup with the shears and one reflection contains every reflection in a vector of the
same square, the vectors having duals of even square. -/
theorem IsReflection.mem_of_square_eq (hB : B.IsSymm) (hp : HyperbolicPairs B e f) (hij : i ≠ j)
    {G : Subgroup (L ≃ₗ[ℤ] L)} (hG : shearGroup B ⊤ e f ≤ G) {v v₀ w w₀ : L}
    {g g₀ : L ≃ₗ[ℤ] L} (hg₀ : IsReflection B v₀ g₀) (hg₀G : g₀ ∈ G) (hg : IsReflection B v g)
    (hvw : B v w = 1) (hw : Even (B w w)) (hvw₀ : B v₀ w₀ = 1) (hw₀ : Even (B w₀ w₀))
    (hvv : B v v = B v₀ v₀) : g ∈ G := by
  obtain ⟨h, hh, hhv⟩ := exists_mem_shearGroup_apply_eq (N := ⊤) hB hp (fun _ => trivial) (fun _ => trivial)
    hij (v := v₀) (v' := v) (w := w₀) (w' := w) trivial trivial trivial trivial hvw₀ hvw hw₀ hw
    hvv.symm
  have hiso := apply_apply_of_mem_shearGroup hB hp hh
  have : g = h * g₀ * h⁻¹ := LinearEquiv.ext fun x => by
    rw [LinearEquiv.mul_apply, LinearEquiv.mul_apply, hg, hg₀, reflectionMap_apply,
      reflectionMap_apply, map_sub, map_smul, hhv, hvv,
      show h (h⁻¹ x) = x from h.apply_symm_apply x,
      show B (h⁻¹ x) v₀ = B x v by
        rw [← hiso, hhv, show h (h⁻¹ x) = x from h.apply_symm_apply x]]
  rw [this]
  exact mul_mem (mul_mem (hG hh) hg₀G) (inv_mem (hG hh))

end TopologicalFour
