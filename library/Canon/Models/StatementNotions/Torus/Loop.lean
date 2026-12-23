/-
Closed surfaces swept along the components of a link by loops of the shell coordinates.
-/
import Canon.Lemmas.Lasagna.Twist.Saddle.Patches
import Canon.Models.StatementNotions.Shapes.Constructor
import Canon.Models.StatementNotions.Shapes.Layers
import Canon.Models.StatementNotions.Shapes.Moves

/-!
# Surfaces swept by loops

An embedded loop of pairs of a radius and a place in the disc sweeps a closed surface along a
component of a link, a torus.  Near each of its points the surface is an annulus swept by an arc.

## Main definitions and results

* `StatementNotions.IsLoop`: embedded loops, parametrised with period `1`.
* `StatementNotions.IsLoop.exists_surface`: the surface.
-/

open scoped Manifold ContDiff Topology
open Lasagna Lasagna.Shape Metric Set Function Filter

noncomputable section

namespace StatementNotions

/-- The space `ℝ⁴` of the diagrams. -/
private abbrev E4 : Type := EuclideanSpace ℝ (Fin 4)

/-- An embedded loop of pairs of a radius and a place in the disc, parametrised with period `1`,
to which the vector `I` of the disc is nowhere tangent. -/
structure IsLoop (c : ℝ → ℝ × ℂ) : Prop where
  /-- The loop is smooth. -/
  contDiff : ContDiff ℝ ∞ c
  /-- It has period `1`. -/
  periodic : Periodic c 1
  /-- The radii are positive. -/
  pos : ∀ u, 0 < (c u).1
  /-- The loop is immersed, and the vector `I` is not tangent. -/
  re_ne_zero : ∀ u, (deriv c u).1 = 0 → (deriv c u).2.re ≠ 0
  /-- It is embedded. -/
  injective : ∀ u v, c u = c v → ∃ n : ℤ, u = v + n

variable {m : ℕ} {L : Knot.Link (𝓡 3) (sphere (0 : E4) 1) m} (T : Knot.Tube L) (i : Fin m)

/-- The field of the vector `I` is smooth. -/
theorem contDiffAt_shellField {q : ℝ × ℝ × ℂ} (hq : 0 < q.1) :
    ContDiffAt ℝ ∞ (shellField T) (shellMap T i q) := by
  obtain ⟨g, hg, hgq, hev⟩ := exists_shellMap_inverse T i hq
  have hd : ContDiff ℝ ∞ (fderiv ℝ (shellMap T i)) :=
    (contDiff_shellMap T i).fderiv_right (by simp)
  refine ((hd.contDiffAt.comp _ hg).clm_apply
    (contDiffAt_const (c := ((0 : ℝ), (0 : ℝ), Complex.I)))).congr_of_eventuallyEq ?_
  filter_upwards [hev, hg.continuousAt.fst.eventually (lt_mem_nhds (hgq.symm ▸ hq))] with y hy hpos
  conv_lhs => rw [← hy]
  exact shellField_shellMap T i hpos

/-- The points with shell coordinates are open. -/
theorem isOpen_range_shellMap : IsOpen {x | ∃ q : ℝ × ℝ × ℂ, 0 < q.1 ∧ x = shellMap T i q} := by
  rw [isOpen_iff_mem_nhds]
  rintro _ ⟨q, hq, rfl⟩
  obtain ⟨g, hg, hgq, hev⟩ := exists_shellMap_inverse T i hq
  filter_upwards [hev, hg.continuousAt.fst.eventually (lt_mem_nhds (hgq.symm ▸ hq))] with y hy hpos
  exact ⟨g y, hpos, hy.symm⟩

variable {T}

/-- Over an open set where two shapes agree they sweep the same points, bases and vectors. -/
theorem shape_congr_of_local {s s' : Shape m} {U : Set E4} (hsub : s' ⊆ s)
    (h : ∀ j p v, (j, p, v) ∈ s → ∀ t : ℝ, shellMap T j (p.1, t, p.2) ∈ U → (j, p, v) ∈ s') :
    (∀ y ∈ U, y ∈ carrier T s ↔ y ∈ carrier T s') ∧
      (∀ q : TangentBundle (𝓡 4) E4 × TangentBundle (𝓡 4) E4, q.1.proj ∈ U →
        (q ∈ frames T s ↔ q ∈ frames T s')) ∧
      ∀ v : TangentBundle (𝓡 4) E4, v.proj ∈ U → (v ∈ normal T s ↔ v ∈ normal T s') := by
  refine ⟨fun y hy => ⟨?_, ?_⟩, fun q hq => ⟨?_, ?_⟩, fun v hv => ⟨?_, ?_⟩⟩
  · rintro ⟨j, p, v, hs, t, rfl⟩
    exact ⟨j, p, v, h j p v hs t hy, t, rfl⟩
  · rintro ⟨j, p, v, hs, ht⟩
    exact ⟨j, p, v, hsub hs, ht⟩
  · rintro ⟨j, p, v, hs, t, a, b, c, e, hd, rfl⟩
    exact ⟨j, p, v, h j p v hs t hq, t, a, b, c, e, hd, rfl⟩
  · rintro ⟨j, p, v, hs, ht⟩
    exact ⟨j, p, v, hsub hs, ht⟩
  · rintro ⟨j, p, w, hs, t, rfl⟩
    exact ⟨j, p, w, h j p w hs t hv, t, rfl⟩
  · rintro ⟨j, p, w, hs, ht⟩
    exact ⟨j, p, w, hsub hs, ht⟩

/-- The points of a curve of pairs over a compact set of parameters are compact. -/
theorem isCompact_swept {c : ℝ → ℝ × ℂ} (hc : Continuous c) {J : Set ℝ} (hJ : IsCompact J) :
    IsCompact {x | ∃ u ∈ J, ∃ t : ℝ, x = shellMap T i ((c u).1, t, (c u).2)} := by
  have hf : Continuous fun q : ℝ × ℝ => shellMap T i ((c q.1).1, q.2, (c q.1).2) :=
    (contDiff_shellMap T i).continuous.comp ((hc.comp continuous_fst).fst.prodMk
      (continuous_snd.prodMk (hc.comp continuous_fst).snd))
  convert (hJ.prod (isCompact_Icc (a := (0 : ℝ)) (b := 2 * Real.pi))).image hf using 1
  ext x
  constructor
  · rintro ⟨u, hu, t, rfl⟩
    obtain ⟨s, hs, n, e⟩ : ∃ s ∈ Ico (0 : ℝ) (0 + 2 * Real.pi), ∃ n : ℤ,
        t = s + n * (2 * Real.pi) := by
      refine ⟨toIcoMod Real.two_pi_pos 0 t, toIcoMod_mem_Ico _ _ _,
        toIcoDiv Real.two_pi_pos 0 t, ?_⟩
      have := toIcoMod_add_toIcoDiv_zsmul Real.two_pi_pos 0 t
      rw [zsmul_eq_mul] at this
      exact this.symm
    refine ⟨(u, s), ⟨hu, hs.1, by linarith [hs.2]⟩, ?_⟩
    rw [e]
    exact (shellMap_periodic T i _ _ _ n).symm
  · rintro ⟨q, hq, rfl⟩
    exact ⟨q.1, hq.1, q.2, rfl⟩

/-- **A loop sweeps a closed surface.** -/
theorem IsLoop.exists_surface {c : ℝ → ℝ × ℂ} (h : IsLoop c) (T : Knot.Tube L) (i : Fin m) :
    ∃ S : Surface (𝓡 4) E4, S.HasShape T (arc i c univ) ∧ S.boundary = ∅ := by
  have hcd : Differentiable ℝ c := h.contDiff.differentiable (by simp)
  have hshift : ∀ (u : ℝ) (n : ℤ), c (u + n) = c u ∧ deriv c (u + n) = deriv c u := fun u n => by
    have hp : Periodic c (n : ℝ) := by simpa using h.periodic.int_mul n
    refine ⟨hp u, ?_⟩
    have e : (fun v => c (v + n)) = c := funext hp
    conv_rhs => rw [← e, deriv_comp_add_const]
  have hC : IsCompact (carrier T (arc i c univ)) := by
    convert isCompact_swept (T := T) i h.contDiff.continuous (isCompact_Icc (a := (0 : ℝ)) (b := 1))
      using 1
    ext x
    constructor
    · rintro ⟨_, _, _, ⟨u, -, a, -, e⟩, t, rfl⟩
      cases e
      refine ⟨Int.fract u, ⟨Int.fract_nonneg u, (Int.fract_lt_one u).le⟩, t, ?_⟩
      rw [← (hshift (Int.fract u) ⌊u⌋).1, Int.fract_add_floor]
    · rintro ⟨u, -, t, rfl⟩
      exact ⟨i, c u, deriv c u, ⟨u, mem_univ u, 1, one_pos, by rw [one_smul]⟩, t, rfl⟩
  suffices hpatch : ∀ x ∈ carrier T (arc i c univ), ∃ U Φ n, x ∈ U ∧
      IsPatch (carrier T (arc i c univ)) ∅ (frames T (arc i c univ)) (normal T (arc i c univ))
        U Φ n by
    obtain ⟨S, hS, hSb, hSf, hSn⟩ := Surface.exists_of_patches hC (empty_subset _)
      (by rintro _ ⟨j, p, v, hs, t, -, -, -, -, -, rfl⟩; exact ⟨j, p, v, hs, t, rfl⟩)
      (by rintro _ ⟨j, p, v, hs, t, rfl⟩; exact ⟨j, p, v, hs, t, rfl⟩) hpatch
    exact ⟨S, ⟨hS, hSf, hSn⟩, hSb⟩
  rintro _ ⟨_, _, _, ⟨u₀, -, a, -, e⟩, t₀, rfl⟩
  cases e
  -- the annulus over an arc about the point
  let γ : Unit → ℝ → ℝ × ℂ := fun _ v => c (u₀ + (v - 1 / 2) / 2)
  have hγ : ∀ α v, HasDerivAt (γ α) ((1 / 2 : ℝ) • deriv c (u₀ + (v - 1 / 2) / 2)) v := by
    intro _ v
    have h1 : HasDerivAt (fun v : ℝ => u₀ + (v - 1 / 2) / 2) (1 / 2) v :=
      (((hasDerivAt_id v).sub_const (1 / 2)).div_const 2).const_add u₀
    exact (hcd _).hasDerivAt.scomp v h1
  obtain ⟨S, hS, hSb⟩ := Shape.exists_surface (κ := Unit) T (comp := fun _ => i) (curve := γ)
    (fun _ => h.contDiff.comp (contDiff_const.add
      ((contDiff_id.sub contDiff_const).div_const 2)))
    (fun _ v _ => h.pos _)
    (fun _ v _ h0 => by
      rw [(hγ () v).deriv] at h0 ⊢
      simp only [Prod.smul_fst, smul_eq_mul, mul_eq_zero] at h0
      simpa using h.re_ne_zero _ (h0.resolve_left (by norm_num)))
    (fun _ _ u hu v hv _ e => by
      obtain ⟨n, hn⟩ := h.injective _ _ e
      have hn1 : (n : ℝ) < 1 := by linarith [hu.2, hv.1]
      have hn2 : (-1 : ℝ) < n := by linarith [hu.1, hv.2]
      have : n = 0 := by
        have h1 : n < 1 := by exact_mod_cast hn1
        have h2 : -1 < n := by exact_mod_cast hn2
        omega
      rw [this, Int.cast_zero] at hn
      exact ⟨rfl, by linarith⟩)
  -- away from the rest of the surface
  let Q : Set E4 := {x | ∃ u ∈ Icc (u₀ + 1 / 4) (u₀ + 3 / 4), ∃ t : ℝ,
    x = shellMap T i ((c u).1, t, (c u).2)}
  have hQ : IsClosed Q := (isCompact_swept i h.contDiff.continuous isCompact_Icc).isClosed
  let V : Set E4 := {x | ∃ q : ℝ × ℝ × ℂ, 0 < q.1 ∧ x = shellMap T i q} ∩ Qᶜ
  have hV : IsOpen V := (isOpen_range_shellMap T i).inter hQ.isOpen_compl
  have hx : shellMap T i ((c u₀).1, t₀, (c u₀).2) ∈ V := by
    refine ⟨⟨_, h.pos u₀, rfl⟩, ?_⟩
    rintro ⟨u, hu, t, e⟩
    obtain ⟨-, h1, h2, -⟩ := eq_of_shellMap_eq T (h.pos u₀) (h.pos u) e
    obtain ⟨n, hn⟩ := h.injective u u₀ (Prod.ext h1.symm h2.symm)
    have hn1 : (0 : ℝ) < n := by linarith [hu.1]
    have hn2 : (n : ℝ) < 1 := by linarith [hu.2]
    have h1 : 0 < n := by exact_mod_cast hn1
    have h2 : n < 1 := by exact_mod_cast hn2
    omega
  have hsub : ofCurves (fun _ : Unit => i) γ ⊆ arc i c univ := by
    rintro _ ⟨α, v, -, a, ha, rfl⟩
    refine ⟨u₀ + (v - 1 / 2) / 2, mem_univ _, a * (1 / 2), by positivity, ?_⟩
    rw [(hγ α v).deriv, smul_smul]
  have hloc : ∀ j p v, (j, p, v) ∈ arc i c univ → ∀ t : ℝ, shellMap T j (p.1, t, p.2) ∈ V →
      (j, p, v) ∈ ofCurves (fun _ : Unit => i) γ := by
    rintro _ _ _ ⟨u, -, a, ha, e⟩ t hV
    cases e
    obtain ⟨w, hw, n, rfl⟩ : ∃ w ∈ Ico (u₀ - 1 / 4) (u₀ - 1 / 4 + 1), ∃ n : ℤ, u = w + n := by
      refine ⟨toIcoMod one_pos (u₀ - 1 / 4) u, toIcoMod_mem_Ico _ _ _,
        toIcoDiv one_pos (u₀ - 1 / 4) u, ?_⟩
      have := toIcoMod_add_toIcoDiv_zsmul (one_pos (α := ℝ)) (u₀ - 1 / 4) u
      rw [zsmul_one] at this
      exact this.symm
    rw [(hshift w n).1] at hV ⊢
    rw [(hshift w n).2]
    have hw' : w < u₀ + 1 / 4 := not_le.1 fun hle =>
      hV.2 ⟨w, ⟨hle, by linarith [hw.2]⟩, t, rfl⟩
    refine ⟨(), 2 * (w - u₀) + 1 / 2, ⟨by linarith [hw.1], by linarith⟩, 2 * a, by positivity, ?_⟩
    have e : u₀ + (2 * (w - u₀) + 1 / 2 - 1 / 2) / 2 = w := by ring
    rw [(hγ () _).deriv, smul_smul, show 2 * a * (1 / 2) = a by ring]
    simp only [γ, e]
  obtain ⟨h1, h2, h3⟩ := shape_congr_of_local hsub hloc
  obtain ⟨U, Φ, hxU, hUV, hP⟩ := S.exists_isPatch hV (hS.carrier_eq ▸ (h1 _ hx).1
    ⟨i, c u₀, deriv c u₀, ⟨u₀, mem_univ u₀, 1, one_pos, by rw [one_smul]⟩, t₀, rfl⟩) hx
    (n := shellField T) (fun y hy => by
      obtain ⟨⟨q, hq, rfl⟩, -⟩ := hy
      exact (contDiffAt_shellField T i hq).contDiffWithinAt)
    fun y hy => by
      rw [hS.normal_eq, normal_eq_image (S := ofCurves (fun _ : Unit => i) γ) (by
        rintro _ _ _ ⟨α, v, -, a, -, e⟩
        cases e
        exact h.pos _)]
      exact ⟨y, hS.carrier_eq ▸ hy.1, rfl⟩
  refine ⟨U, Φ, _, hxU, hP.congr hP.isOpen subset_rfl (fun y hy => ?_) (fun y hy => ?_)
    (fun q hq => ?_) fun v hv => ?_⟩
  · rw [h1 y (hUV hy), hS.carrier_eq]
  · refine ⟨fun h => h.elim, fun hb => ?_⟩
    rw [hSb] at hb
    obtain ⟨α, u, t, hu, rfl⟩ := hb
    refine ((hUV hy).2 ?_).elim
    rcases hu with rfl | rfl
    · refine ⟨u₀ + 3 / 4, ⟨by linarith, le_rfl⟩, t, ?_⟩
      have e : c (u₀ + 3 / 4) = γ α 0 := (congrArg c (by push_cast; ring)).trans
        (hshift (u₀ + (0 - 1 / 2) / 2) 1).1
      rw [e]
    · refine ⟨u₀ + 1 / 4, ⟨le_rfl, by linarith⟩, t, ?_⟩
      have e : c (u₀ + 1 / 4) = γ α 1 := congrArg c (by ring)
      rw [e]
  · rw [h2 q (hUV hq.2), hS.frames_eq]
  · rw [h3 v (hUV hv.2), hS.normal_eq]

end StatementNotions

end
