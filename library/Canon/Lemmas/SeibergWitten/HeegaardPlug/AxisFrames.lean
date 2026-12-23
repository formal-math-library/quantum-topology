/-
The frames of normal planes on the axes of the handles of fine fields.
-/
import Canon.Lemmas.SeibergWitten.HeegaardPlug.ExistsStillStrip
import Canon.Lemmas.SeibergWitten.HeegaardPlug.PlaceOrder
import Canon.Lemmas.SeibergWitten.HeegaardPlug.StillDirection
import Canon.Lemmas.SeibergWitten.HeegaardPlug.StillField

/-!
# Frames on the axes of the handles of fine fields

On the axes of the handles the surfaces of all discs have the same frames of their normal planes.
The lines of a generator have charts with these frames. So the frames are not degenerate.

## Main result

* `SeibergWitten.HeegaardPlug.IsAligning.holdsWithScale_injective_frame`
-/

open Complex Filter HeegaardFloer Manifold Set SymmetricProductSpace Topology
open SeibergWitten.VortexSurface
open scoped ContDiff Manifold Quaternion

noncomputable section

namespace SeibergWitten.HeegaardPlug

variable {M S : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  [IsManifold (𝓡 3) ∞ M] [T2Space M] [CompactSpace M] [TopologicalSpace S] [ChartedSpace ℂ S]
  [RiemannSurface S] [CompactSpace S] [Nonempty S] {g : ℕ} {o : Manifold.Orientation (𝓡 3) M}
  {ι : S → M} {a b : Fin g → Circle → S} {c : OpenPartialHomeomorph S ℂ} {thin : ℕ → Set (S × ℝ)}
  {T L w δ₀ : ℝ} {F : ∀ n, PlugField o ι a b c (thin n) T L} {A : ℕ → Set M}
  {P : Fin g ⊕ Fin g → ℂ → S} {ν : Fin g ⊕ Fin g → ℂ × ℝ → ℂ} {ε δ : ℕ → ℝ}

/-- **The frames on the axes** of fine fields are not degenerate. -/
theorem IsAligning.holdsWithScale_injective_frame (hA : IsAligning F w A P ν ε δ δ₀)
    (hF : IsThinning F) (hD : IsPlugDiagram a b c T) (hw : 0 < w) {z : SymmetricProductSpace S g}
    (hz : z ∈ torus (range ∘ a) ∩ torus (range ∘ b)) {z' : Fin g ⊕ Fin g → ℝ}
    (hz' : ∀ j, P j (z' j) ∈ points z) :
    HoldsWithScale F w A P ν ε δ fun {n _ H μ _} s _ N => ∀ j,
      ∀ y ∈ Ioc (N.rayPlace s s.strip j - 4 * μ) (N.axisPlace 0 j), Function.Injective
        ((s.axis o ι a b c T L j).frame H ((N.delay j + (1 - 2 * ε n) * y) / μ)) := by
  obtain ⟨d₀, hstill⟩ := exists_isStill (o := o) (ι := ι) (L := L) hD hz hw hA.pos
    (fun j => ⟨hA.isCollar j, hA.isSqueeze j⟩) hz' one_pos one_pos
  refine .of_isFlat ⟨156, max d₀ 3, 1, one_pos, fun l d H a₀ a₁ b₁ hl hd hH _ _ => ?_⟩
  obtain ⟨hd0, hd3⟩ := max_le_iff.1 hd
  obtain ⟨K, hstill⟩ := hstill d hd0 H
  filter_upwards [hA.eventually_le, hA.eventually_isProductAt,
    hA.tendsto.eventually_le_const (by norm_num : (0 : ℝ) < 1 / 4)] with n hn hFA hεn
  rw [← hF.page_eq n, ← hF.height_eq n] at hFA
  have hδ := hA.pos_right n
  have hε := hA.pos_left n
  refine .of_forall fun k => ?_
  set s : FineScale w d := ⟨H, l, a₀, a₁, b₁, hH, k⟩
  have hray := s.hasLongRay_strip hl
  have hO : IsOpen {z : ℂ | |z.im| < δ n} := isOpen_lt (by fun_prop) continuous_const
  have hcol (j) := (hA.isCollar j).mono hn
  have hΓ := (s.isCommon_axis hl hw (by linarith) o ι a b c T L).2
  -- the charts behind the edges
  have hchart (j : Fin g ⊕ Fin g) := (hΓ j).exists_chart (K := max K 1) (κ := 1) (ℓ := min (δ n) 1)
    (u := 1) (p₁ := 1) (p₂ := 1) (q := fun _ => z) (X := fun _ => (z' j : ℂ)) (le_max_right _ _)
    one_pos (lt_min hδ one_pos) (min_le_right _ _) (min_le_left _ _)
    (fun z hz => ⟨(hcol j).contMDiffOn.contMDiffAt (hO.mem_nhds hz),
      (hcol j).injective_mfderiv z hz⟩) ((hA.isSqueeze j).mono hn) contDiffOn_const
    (fun _ _ => ⟨by simpa using (half_pos hδ).le, by simp; positivity⟩) (fun _ _ => hz' j)
    one_ne_zero norm_one norm_one
    ((zeroSign_eq j).symm.imp (fun h => ⟨h, by simp⟩) fun h => ⟨h, by simp⟩)
  choose K' α₀ hK' μ₀ hμ₀ hchart using hchart
  refine .of_forall fun α H' hH' _ => ?_
  filter_upwards [eventually_ge_atTop (s.handle.radius (d + 1) + 1)] with B hB
  obtain ⟨η₁, hη₁, hstill⟩ := hstill H' hH'.stretch_eq hH'.radius_eq (thin n) (F n) (A n) (ε n)
    (δ n) B ⟨hδ, hn⟩ hB
  filter_upwards [Ioc_mem_nhdsGT hη₁] with η hη
  have hμη : ∀ᶠ μ : ℝ in 𝓝[>] 0, 2 * max K 1 * μ < η :=
    (by fun_prop : Continuous fun μ : ℝ => 2 * max K 1 * μ).continuousWithinAt.eventually_lt_const
      (by simpa using hη.1)
  filter_upwards [hstill η hη, eventually_all.2 fun j => Ioc_mem_nhdsGT (hμ₀ j),
    Ioc_mem_nhdsGT hε, hμη] with μ hstill hμ₁ hμ hμη N _ j y hy
  have hμ0 := hμ.1
  have hB' : H'.radius (d + 1) + 1 ≤ B := by rwa [hH'.radius_eq]
  obtain ⟨⟨G, hG⟩, hstill⟩ := hstill N
  obtain ⟨ξ, V, hguided, -, hξ⟩ := hstill G hG
  have hguide (j) (p : ℝ × ℝ) : (N.guide j fun _ => (z' j : ℂ)).curve p =
      (N.guide j fun _ => (z' j : ℂ)).curve (0, p.2) := by
    simp [AlignedField.guide, edgeGuide, edgeCurve]
  obtain rfl : ξ = fun j => (N.guide j fun _ => z' j).curve := funext₂ fun j p =>
    (hξ j p.1 p.2).2.trans (hguide j p).symm
  -- the direction of the static field
  obtain ⟨v, hv, hGv⟩ := hguided.exists_stillDirection hD (hA.isClosed n) hFA hz one_pos hμ0
    ⟨hε, by linarith⟩ (by linarith) hB' (fun r hr => hH'.speed_eq ▸ hray.speed_eq r hr)
  obtain ⟨F₁, E, _, _, _, _, _, _, _, y₁, hS, -, -, -, -, -, -, -, -, -, -, -, -, hy₁, hax⟩ :=
    hchart j (v := fun _ => v) hμ0 (hμ₁ j).2 hμ.2 hεn (s.isRaised_strip hH').1 hB
      (hguided.mono hμ0 (le_max_left _ _) (min_le_right _ _) hμη)
      (fun s t ht => N.curve_guide hμ0 _ _ _ (ht.2.trans (by positivity))) (fun _ => hv)
      fun p hp hpa => (continuous_snd.tendsto p).eventually
        (hGv _ (N.mem_stillLines_of_mem_surface hguide hp) hpa)
  have hc : 0 < 1 - 2 * ε n := by linarith
  have hσ : (zeroSign j : ℝ) ^ 2 = 1 := by rcases zeroSign_eq j with h | h <;> simp [h]
  -- the barrier
  obtain rfl : y₁ = N.rayPlace s s.strip j := by
    have h1 := hy₁.trans (N.point_rayPlace (s := s) hl hw (by linarith) (by linarith) hμ0.ne'
      (by linarith [hray.lt, hray.add_le_tubeLength]) j).symm
    have h2 := (hΓ j).strictMono.injective h1
    rw [div_left_inj' hμ0.ne', add_right_inj] at h2
    exact mul_left_cancel₀ hc.ne' h2
  set ζ := edgeCoord (zeroSign j) y
  have hy' : (edgeCoord (zeroSign j) ζ).re = y := by rw [edgeCoord_edgeCoord hσ, ofReal_re]
  have hy0 : y < 0 := hy.2.trans_lt (by
    simpa [AlignedField.axisPlace] using div_neg_of_neg_of_pos
      (neg_neg_of_pos (N.delay_pos hμ0 (by linarith) j)) hc)
  refine (injective_iff_map_eq_zero _).2 fun b hb => ?_
  obtain ⟨-, -, -, h1⟩ := hax ζ (by
    rw [hy']
    exact ⟨by linarith [hy.1], by simpa [AlignedField.axisPlace] using hy.2⟩)
  have h2 := (h1 (μ * b)).2.2.2
  have h3 := (h1 0).2.2.2
  have h4 : ((μ⁻¹ : ℝ) : ℂ) * (1 * (μ * b)) = b := by
    rw [one_mul, ofReal_inv, inv_mul_cancel_left₀ (ofReal_ne_zero.2 hμ0.ne')]
  rw [hy'] at h2 h3
  simp only [h4, hb, mul_zero, map_zero] at h2 h3
  have h5 := injective_tangentVector N.isFrame (h2.trans h3.symm)
  have h6 : tangentVector N.frame (F₁ ζ) 0 = 0 := by
    simp only [tangentVector, Quaternion.re_zero, Quaternion.imI_zero, Quaternion.imJ_zero,
      Quaternion.imK_zero, zero_smul, add_zero]
    rfl
  have h7 := (hS.norm_le ζ (by
    rw [mem_ofPred_eq, hy']
    exact ⟨by linarith [hy.1], hy0.trans (by positivity)⟩) 0 (μ * b) 0
    ((mfderiv 𝓘(ℝ, ℂ) (𝓘(ℝ, ℝ).prod (𝓡 3)) F₁ ζ).map_zero.trans h6.symm)).1
  rw [zero_add, h5, norm_zero, mul_zero, norm_le_zero_iff, Prod.mk_eq_zero] at h7
  simpa [hμ0.ne'] using h7.2

end SeibergWitten.HeegaardPlug
