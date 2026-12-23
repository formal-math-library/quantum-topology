/-
Drawings of closed pictures with some strands led around.
-/
import Canon.Lemmas.PlanarAlgebra.Sphere.FirstString
import Canon.Lemmas.PlanarAlgebra.Sphere.Image
import Canon.Lemmas.PlanarAlgebra.Sphere.Places
import Canon.Lemmas.PlanarAlgebra.Sphere.Point

/-!
# Drawings of closed pictures with some strands led around

An isotopy of the sphere may carry any region of a closed picture to the region that contains the
point at infinity. The picture then becomes the one in which the strands on the left of a point of
this region are led around everything else.

## Main results

* `FurtherNotions.PlanarIsotopy.isShaded_turnBy`: the shadings when strands are led around.
* `FurtherNotions.PlanarIsotopy.exists_isIsotopyEnd_turnBy`: an isotopy of the sphere that leads the
  first strands of a row around.
-/

open Set Metric Filter Topology ShadedPlanar
open PlanarAlgebra hiding Colour
open scoped OnePoint

noncomputable section

namespace FurtherNotions.PlanarIsotopy

variable {ι : Type} {X : ι → Colour} {w u₁ u₂ : List (Slice ι)} {a j : ℕ} {s : Bool}

/-- When `n` strands are led around a list of slices, the shading on the far left changes `n` times,
and the regions around the discs keep their shadings. -/
theorem isShaded_turnBy (n : ℕ) : IsShaded X (shade s n) (turnBy n w) ↔ IsShaded X s w := by
  have h : ∀ g : Slice ι, shade (shade s n) (n + g.pos) = shade s g.pos := fun g => by
    simp only [shade, Nat.bodd_add]
    cases s <;> cases n.bodd <;> cases g.pos.bodd <;> rfl
  rw [turnBy, isShaded_append, isShaded_append, iff_true_intro (isShaded_mins _ _ _ _),
    iff_true_intro (isShaded_maxes _ _ _ _), true_and, and_true, IsShaded, sh, List.forall_mem_map]
  simp only [pos_shift, name?_shift, h]
  rfl

/-- **The first strands of any row of a closed picture can be led around by an isotopy of the
sphere.** It carries a drawing `S` of the picture `T` onto a drawing `S'` of the new picture `T'`,
and a point `p` on the right of the first `j` strands of the row to infinity. On each disc about a
vertex it is a similarity. -/
theorem exists_isIsotopyEnd_turnBy {T : Picture X (s, 0)} (hT : T.word = u₁ ++ u₂)
    (hu : Runs X 0 u₁ a) (hj : j ≤ a) :
    ∃ (v : ι → ℂ) (ρ : ι → ℝ) (S : Set ℂ) (p : ℂ) (T' : Picture X (shade s j, 0)) (v' : ι → ℂ)
      (ρ' : ι → ℝ) (S' : Set ℂ) (g : TwoSphere → TwoSphere),
      IsRoundDrawing T v ρ S ∧ IsRoundDrawing T' v' ρ' S' ∧
      IsoIn X 0 0 (turnBy j u₁ ++ turnBy j u₂) T'.word ∧
      IsIsotopyEnd g ∧ g (toSphere p) = infinity ∧ g '' (toSphere '' S) = toSphere '' S' ∧
      (∀ i, ∀ z : ℂ, ‖z‖ ≤ 1 → g (toSphere (v i + ρ i * z)) = toSphere (v' i + ρ' i * z)) ∧
      (IsShadedAt s S p ↔ shade s j = true) := by
  have : Finite ι :=
    finite_univ_iff.1 ((List.finite_toSet (discs T.word)).subset fun i _ => T.mem i)
  obtain ⟨v, ρ₀, S, h₀⟩ := exists_isRoundDrawing T
  obtain ⟨z, hz⟩ := h₀.isDrawing.exists_hasEvents
  obtain ⟨p, ρ, h, h4, h5, h1, h2, h3⟩ := h₀.exists_point hz hT hu hj
  obtain ⟨g, w', v', ρ', S', hg, hgp, hgS, hgd, h6, h7, h8, h9⟩ :=
    exists_isIsotopyEnd_isDrawing h h4 h5
  have hr : ∀ i, 0 < ρ i := fun i => pos_of_mul_pos_right (h.pos i) zero_le_two
  have hR : IsRoundDrawing T v ρ S :=
    ⟨h.toHasRoundDiscs.mono hr fun i => by linarith [hr i], h.isDrawing⟩
  obtain ⟨φ, hφ⟩ := hg.exists_diffeomorph
  obtain ⟨Φ, hΦ⟩ : ∃ Φ : OnePoint ℂ ≃ₜ OnePoint ℂ, ∀ q, sphereEquiv (Φ q) = g (sphereEquiv q) :=
    ⟨sphereEquiv.trans (φ.toHomeomorph.trans sphereEquiv.symm), fun q => by
      simp only [Homeomorph.trans_apply, Homeomorph.apply_symm_apply, ← hφ]
      rfl⟩
  have hΦc : ∀ {z z' : ℂ}, g (toSphere z) = toSphere z' → Φ z = z' := fun {z z'} h =>
    sphereEquiv.injective ((hΦ z).trans h)
  have hΦp : Φ p = ∞ := sphereEquiv.injective ((hΦ p).trans hgp)
  have hΦS : Φ '' (OnePoint.some '' S) = OnePoint.some '' S' := by
    refine sphereEquiv.injective.image_injective ?_
    simp only [image_image, hΦ] at hgS ⊢
    exact hgS
  have hmap : IsSphereMap v S v' S' Φ := by
    refine (IsSphereMap.symm (Φ := Φ.symm) ⟨fun q => ?_, fun i => ?_, fun i c hc => ?_⟩ :)
    · rw [← hΦS, ← Φ.injective.mem_set_image, Φ.apply_symm_apply]
    · rw [Φ.symm_apply_eq]
      exact (hΦc (by simpa using hgd i 0 (by simp))).symm
    · filter_upwards [Ioc_mem_nhdsGT (h6.pos i), Ioc_mem_nhdsGT (hr i)] with u hu hu'
      have h0 : (ρ' i : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 (h6.pos i).ne'
      have h0' : (ρ i : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 (hr i).ne'
      have hc1 : ‖c‖ = 1 := mem_sphere_zero_iff_norm.1 hc
      have ht : u / ρ' i ∈ Ioc (0 : ℝ) 1 :=
        ⟨div_pos hu.1 (h6.pos i), (div_le_one (h6.pos i)).2 hu.2⟩
      have ht' : u / ρ i ∈ Ioc (0 : ℝ) 1 := ⟨div_pos hu'.1 (hr i), (div_le_one (hr i)).2 hu'.2⟩
      have h10 : Φ.symm ↑(v' i + u * c) = ↑(v i + (u / ρ' i : ℝ) * (ρ i * c)) := by
        rw [Φ.symm_apply_eq, mul_left_comm]
        refine (hΦc ((hgd i ((u / ρ' i : ℝ) * c) ?_).trans ?_)).symm
        · rw [norm_mul, hc1, mul_one, Complex.norm_real, Real.norm_of_nonneg ht.1.le]
          exact ht.2
        · rw [Complex.ofReal_div, ← mul_assoc, mul_div_cancel₀ _ h0]
      have h11 : v i + u * c = v i + (u / ρ i : ℝ) * (ρ i * c) := by
        rw [Complex.ofReal_div, ← mul_assoc, div_mul_cancel₀ _ h0']
      have h12 := hR.areLinked i (D := {v i + ρ i * c}) (singleton_subset_iff.2
        ((IsSameDisc.mem_sphere_iff (hr i)).2 hc)) isPreconnected_singleton (by
          simp only [singleton_subset_iff]
          exact em _) rfl rfl ht ht'
      rw [add_sub_cancel_left] at h12
      rw [h10, h11]
      exact h12.areSphereLinked
  -- near `p` there is a point that goes to a point above the second drawing
  have hreg : ∀ b ∈ row S p.im, IsRegularAt S ⟨b, p.im⟩ := fun b hb =>
    hz.regular _ hb fun k hk h10 => h1 k hk (by rw [← h10])
  set U : Set ℂ := {q | (∀ k < T.word.length, (z k).im ≠ q.im) ∧
    storey z T.word.length q.im = u₁.length ∧ leftCount S q = j}
  have hU : U ∈ 𝓝 p := by
    have h10 := (Complex.continuous_im.tendsto p).eventually (eventually_storey_of_ne hz.im_lt h1)
    have h11 := eventually_leftCount_of_regular h.isDrawing.isClosed h.isDrawing.abs_re_lt
      (h.isDrawing.finite_level _) hreg p.re
    rw [← nhds_prod_eq] at h11
    have h12 := (Complex.equivRealProdCLM.continuous.tendsto p).eventually h11
    filter_upwards [h10, h12, h.isDrawing.isClosed.isOpen_compl.mem_nhds h4] with q h13 h14 h15
    exact ⟨h13.1, h13.2.trans h2, (h14 (iff_of_false h15 h4)).trans h3⟩
  obtain ⟨q, ⟨h10, h11, h12⟩, y, hy, hqy⟩ : ∃ q ∈ U, ∃ y ≥ 1 / 2, Φ q = ↑(⟨0, y⟩ : ℂ) := by
    have h13 : Φ '' (OnePoint.some '' U) ∈ 𝓝 ∞ := by
      rw [← hΦp, ← Φ.map_nhds_eq, OnePoint.nhds_coe_eq]
      exact image_mem_map (image_mem_map hU)
    have h14 : Tendsto (fun y : ℝ => (⟨0, y⟩ : ℂ)) atTop (cocompact ℂ) := by
      rw [← cobounded_eq_cocompact, ← tendsto_norm_atTop_iff_cobounded]
      exact tendsto_atTop_mono (fun y => (le_abs_self y).trans (Complex.abs_im_le_norm ⟨0, y⟩))
        tendsto_id
    rw [← coclosedCompact_eq_cocompact] at h14
    obtain ⟨y, ⟨_, ⟨q, hq, rfl⟩, hqy⟩, hy⟩ := (((OnePoint.tendsto_coe_infty.comp h14).eventually
      h13).and (eventually_ge_atTop (1 / 2))).exists
    exact ⟨q, hq, y, hy, hqy⟩
  have hends : ends (2 * 0) = ∅ := eq_empty_of_forall_notMem fun x ⟨k, hk, _⟩ =>
    Nat.not_lt_zero k hk
  have hD := h.isDrawing
  simp only [hends] at hD
  obtain ⟨x₁, x₂, b, hx, hx1, h13, h14, -, hiso⟩ := hmap.exists_isoIn hD hz h7 T.nodup h8
    (fun i => iff_of_true (T.mem i) (h9 i)) hqy h10 hy
  obtain ⟨rfl, rfl⟩ := List.append_inj (hx.symm.trans hT) (hx1.trans h11)
  rw [h12] at hiso
  have h15 : IsShaded X (shade s j) (turnBy j x₁ ++ turnBy j x₂) := by
    rw [isShaded_append, isShaded_turnBy, isShaded_turnBy, ← isShaded_append, ← hx]
    exact (valid_iff.1 T.valid).2
  have h16 := (Checks.LabelledTangle.valid_iff_of_isoIn hiso).1
    (valid_iff.2 ⟨(h13.led j).append (h14.led_closed j), h15⟩)
  exact ⟨v, ρ, S, p, ⟨w', h16, h8, h9⟩, v', ρ', S', g, hR, ⟨h6, by simpa only [hends] using h7⟩,
    hiso, hg, hgp, hgS, hgd, h3 ▸ h.isDrawing.isShadedAt_iff_of_regular h4 hreg⟩

end FurtherNotions.PlanarIsotopy
