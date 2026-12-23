import Canon.Other.Proofs.Lemmas.Manifold.PL.Cells
import Mathlib.LinearAlgebra.AffineSpace.AffineMap

/-!
# Piecewise-affine maps extended over cones

If the segments from an apex to the points of a compact base meet only in the apex, and near every
point of the base one of finitely many affine functionals is zero at the apex and one there, then
a piecewise-affine map of the base extends along the segments to a piecewise-affine map of the
cone.

## Main results

* `Canon.coneOver`: the union of the segments.
* `Canon.exists_isPiecewiseAffineOn_coneOver`: the extension.
-/

open Set Topology

namespace Canon

variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup F]
  [NormedSpace ℝ F]

/-- The union of the segments from `v` to the points of `B`. -/
def coneOver (v : E) (B : Set E) : Set E :=
  (fun p : E × ℝ ↦ v + p.2 • (p.1 - v)) '' (B ×ˢ Icc (0 : ℝ) 1)

/-- A point of a segment lies in the cone. -/
theorem add_smul_mem_coneOver {v y : E} {B : Set E} (hy : y ∈ B) {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) :
    v + t • (y - v) ∈ coneOver v B :=
  ⟨(y, t), ⟨hy, ht⟩, rfl⟩

/-- The cone over a compact set is compact. -/
theorem isCompact_coneOver (v : E) {B : Set E} (hB : IsCompact B) : IsCompact (coneOver v B) :=
  (hB.prod isCompact_Icc).image (by fun_prop)

/-- A piecewise-affine map of the base of a cone extends along the segments. -/
theorem exists_isPiecewiseAffineOn_coneOver {B : Set E} {φ : E → F} (hB : IsCompact B)
    (hφ : IsPiecewiseAffineOn φ B) (v : E) (a : F) {Λ : Set (E →ᴬ[ℝ] ℝ)} (hΛ : Λ.Finite)
    (hℓ : ∀ y ∈ B, ∃ ℓ ∈ Λ, ℓ v = 0 ∧ ℓ y = 1)
    (huniq : ∀ y ∈ B, ∀ z ∈ B, ∀ s ∈ Ioc (0 : ℝ) 1, ∀ t ∈ Ioc (0 : ℝ) 1,
      v + s • (y - v) = v + t • (z - v) → y = z ∧ s = t) :
    ∃ h : E → F, IsPiecewiseAffineOn h (coneOver v B) ∧
      ∀ y ∈ B, ∀ t ∈ Icc (0 : ℝ) 1, h (v + t • (y - v)) = a + t • (φ y - a) := by
  classical
  have hne : ∀ y ∈ B, y - v ≠ 0 := fun y hy h ↦ by
    obtain ⟨ℓ, -, h0, h1⟩ := hℓ y hy
    rw [sub_eq_zero.1 h, h0] at h1
    exact zero_ne_one h1
  let h : E → F := fun x ↦ if hx : x ∈ coneOver v B then
    a + hx.choose.2 • (φ hx.choose.1 - a) else a
  have hval : ∀ y ∈ B, ∀ t ∈ Icc (0 : ℝ) 1, h (v + t • (y - v)) = a + t • (φ y - a) := by
    intro y hy t ht
    have hx := add_smul_mem_coneOver (v := v) hy ht
    simp only [h, dif_pos hx]
    obtain ⟨⟨hy', ht'⟩, he⟩ := hx.choose_spec
    generalize hx.choose = p at hy' ht' he ⊢
    obtain ⟨y', s⟩ := p
    simp only at he hy' ht' ⊢
    obtain rfl | h0 := ht'.1.eq_or_lt <;> obtain rfl | h1 := ht.1.eq_or_lt
    · simp
    · simp [h1.ne', hne y hy] at he
    · simp [h0.ne', hne y' hy'] at he
    · obtain ⟨rfl, rfl⟩ := huniq y' hy' y hy s ⟨h0, ht'.2⟩ t ⟨h1, ht.2⟩ he
      rfl
  refine ⟨h, ⟨?_, ?_⟩, hval⟩
  · refine continuousOn_iff_isClosed.2 fun C hC ↦ ⟨(fun p : E × ℝ ↦ v + p.2 • (p.1 - v)) ''
      {p ∈ B ×ˢ Icc (0 : ℝ) 1 | a + p.2 • (φ p.1 - a) ∈ C}, ?_, ?_⟩
    · refine (IsCompact.image ?_ (by fun_prop)).isClosed
      refine (hB.prod isCompact_Icc).of_isClosed_subset ?_ fun p hp ↦ hp.1
      exact (continuousOn_const.add (continuousOn_snd.smul ((hφ.1.comp continuousOn_fst
        fun p hp ↦ hp.1).sub continuousOn_const))).preimage_isClosed_of_isClosed
          (hB.prod isCompact_Icc).isClosed hC
    · ext x
      simp only [mem_inter_iff, mem_preimage]
      constructor
      · rintro ⟨hx, ⟨y, t⟩, ⟨hy, ht⟩, rfl⟩
        exact ⟨⟨(y, t), ⟨⟨hy, ht⟩, by rwa [hval y hy t ht] at hx⟩, rfl⟩,
          add_smul_mem_coneOver hy ht⟩
      · rintro ⟨⟨⟨y, t⟩, ⟨⟨hy, ht⟩, hC'⟩, rfl⟩, hx⟩
        exact ⟨by rwa [hval y hy t ht], hx⟩
  · obtain ⟨A, hA, hsel⟩ := hφ.exists_finite_selection hB
    let G : (E →ᴬ[ℝ] F) → (E →ᴬ[ℝ] ℝ) → E →ᴬ[ℝ] F := fun g ℓ ↦
      g + ContinuousAffineMap.const ℝ E (a - g v) +
        (ContinuousLinearMap.toSpanSingleton ℝ (g v - a)).toContinuousAffineMap.comp ℓ
    refine fun x hx ↦ ⟨coneOver v B, self_mem_nhdsWithin, image2 G A Λ, hA.image2 _ hΛ, ?_⟩
    rintro _ ⟨⟨y, t⟩, ⟨hy, ht⟩, rfl⟩
    obtain ⟨g, hg, hgy⟩ := hsel y hy
    obtain ⟨ℓ, hℓ', h0, h1⟩ := hℓ y hy
    refine ⟨G g ℓ, mem_image2_of_mem hg hℓ', ?_⟩
    rw [hval y hy t ht, hgy]
    have hline : v + t • (y - v) = AffineMap.lineMap v y t := by
      rw [AffineMap.lineMap_apply_module', add_comm]
    have hg' : g (v + t • (y - v)) = g v + t • (g y - g v) := by
      rw [hline]
      exact ((g : E →ᵃ[ℝ] F).apply_lineMap v y t).trans
        (by rw [AffineMap.lineMap_apply_module', add_comm]; rfl)
    have hℓt : ℓ (v + t • (y - v)) = t := by
      rw [hline]
      exact ((ℓ : E →ᵃ[ℝ] ℝ).apply_lineMap v y t).trans
        (by simp [AffineMap.lineMap_apply_module', h0, h1])
    simp only [G, ContinuousAffineMap.coe_add, Pi.add_apply, ContinuousAffineMap.coe_comp,
      Function.comp_apply, ContinuousAffineMap.coe_const, Function.const_apply,
      ContinuousLinearMap.coe_toContinuousAffineMap, ContinuousLinearMap.toSpanSingleton_apply]
    rw [hg', hℓt]
    simp only [smul_sub]
    abel

end Canon
