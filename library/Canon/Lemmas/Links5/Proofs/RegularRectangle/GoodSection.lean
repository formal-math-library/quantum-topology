/-
The section of a rectangle in a chart family is a good unknown.
-/
import Canon.Lemmas.FloerTheory.RectangleSigns.Rotation.RotatedSections
import Canon.Lemmas.Links5.Proofs.PuncturedStrip.MovedCoordinate
import Canon.Published5.RegularRectangle

/-!
# The sections of rectangles are good

A smooth rectangle that converges exponentially with all derivatives at its four vertices has in a
chart family along it a section that is smooth up to the edges and decays in this way at the four
ends.  At the two vertices on the edge the convergence may be given in any of the charts there.

## Main results

* `Links5.convergesExponentially_puncturePoint`: a rectangle in the coordinate of the strip at a
  vertex on the edge.
* `Links5.endLimit_comp_puncturePoint`: the section of a rectangle decays at such a vertex.
* `Links5.rep_mem_rectangleSections`: the section of a rectangle is a good unknown.
-/

open Set Metric HeegaardFloer FloerAnalysis FarFloer.Signs
open FloerTheory.RectangleSigns (convergesExponentially_comp_near)
open FloerAnalysis.Orientation (EndLimit)
open FloerAnalysis.Transverse (endMap endMap_apply)
open FarFloer.ContactIndependence (cornerPoint exists_forall_norm_cornerPoint_lt)
open scoped Manifold ContDiff ENNReal Real

noncomputable section

namespace Links5

/-- The coordinates at a vertex on the edge are the coordinate of the strip at this puncture. -/
theorem vertexPoint_eq_puncturePoint (c : ℝ) : Published5.vertexPoint c = puncturePoint c := by
  funext q
  rw [puncturePoint, moveTime_eq_add, neg_neg, Published5.vertexPoint]

/-- **A rectangle at a vertex on the edge.**  If it converges exponentially in a chart of the
vertex, it does so in the coordinate of the strip there. -/
theorem convergesExponentially_puncturePoint {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {X : Type*} [TopologicalSpace X] [ChartedSpace E X] [IsManifold 𝓘(ℝ, E) ∞ X]
    {u : C(closedBall (0 : ℂ) 1, X)} {c δ : ℝ} {z : X}
    (h : ConvergesExponentially 𝓘(ℝ, E)
      (fun q => vertexForm c δ (diskExtension u) (endMap (-1) q)) z) :
    ConvergesExponentially 𝓘(ℝ, E) (fun q => stripForm u (puncturePoint c (endMap (-1) q))) z := by
  obtain ⟨T, hT0, hT⟩ := exists_norm_mul_inv_halfPlanePoint_le δ
  have hle : ∀ q : ℝ × ℝ, T ≤ (((-1 : ℤˣ) : ℤ) : ℝ) * q.2 → q.2 ≤ -T := fun q hq => by
    simp at hq
    linarith
  refine convergesExponentially_comp_near (η := 1) (v := 0) (T := T) (Φ := movedCoordinate δ)
    (g := fun q => stripForm u (puncturePoint c q)) (by simpa using h)
    (endLimit_movedCoordinate_sub δ) (fun s hs => by simpa using hs)
    (fun q hq hqT => ⟨by simp, movedCoordinate_mem_strip hq (hT q (hle q hqT))⟩) fun q hq hqT => ?_
  have e := vertexChart_movedCoordinate c hq (by linarith [hle q hqT]) (hT q (hle q hqT))
  simp only [Complex.equivRealProdCLM_symm_apply] at e
  exact congrArg (diskExtension u) e.symm

variable {d : ℕ} {X : Type*} [TopologicalSpace X] [ChartedSpace (Fin d → ℂ) X]
  [IsManifold 𝓘(ℝ, Fin d → ℂ) ∞ X] {Tα Tβ Tγ Tδ : Set X} {x y v w : X}
  {h : ℝ} {u : C(closedBall (0 : ℂ) 1, X)} {Φ : (ℝ × ℝ) × (Fin d → ℂ) → X}
  {Ψ : (ℝ × ℝ) × X → Fin d → ℂ} {V : Set ((ℝ × ℝ) × (Fin d → ℂ))} {W : Set ((ℝ × ℝ) × X)}
  {ρ R δ : ℝ}

/-- **The section of a rectangle decays at a vertex on the edge** with all derivatives, in the
coordinate of the strip there. -/
theorem endLimit_comp_puncturePoint (hc : IsRectangleChart Tα Tβ Tγ Tδ h x y v w Φ Ψ V W ρ R)
    {c : ℝ} (hch : c ∈ ({0, h} : Finset ℝ)) {z : X}
    (hz : ∀ p ∈ rectangleStrip h, (holoMap (cornerMap c) p).2 < -R → Φ (p, 0) = z)
    (hconv : ConvergesExponentially 𝓘(ℝ, Fin d → ℂ)
      (fun q => vertexForm c δ (diskExtension u) (endMap (-1) q)) z)
    {f : ℝ × ℝ → Fin d → ℂ} (hf : IsRectangleSection h Φ ρ f u) :
    EndLimit (f ∘ puncturePoint c) (fun _ => 0) (-1) := by
  obtain ⟨e, T, he, hcoord⟩ := exists_cornerCoord_corner
  obtain ⟨T₁, hT₁⟩ := exists_forall_norm_le_of_endLimit he one_pos
  obtain ⟨T₂, hT₂⟩ := exists_forall_norm_cornerPoint_lt hc.height_pos
  obtain ⟨R₀, hR₀, hsmall⟩ := exists_corner_small hc.height_pos
  -- points close to the vertex
  have hin : ∀ {p : ℝ × ℝ}, p ∈ FloerAnalysis.triangleStrip → ‖p‖ < h →
      p + (0, c) ∈ rectangleStrip h ∧ holoMap (cornerMap c) (p + (0, c)) = cornerCoord p := by
    intro p hp hph
    refine ⟨⟨by simpa [strip] using hp.1, fun hmem => ?_⟩, ?_⟩
    · have hp2 := abs_lt.1 ((norm_snd_le p).trans_lt hph)
      have hp1 : p.1 = 0 := by
        rcases hmem with h' | h' <;> simpa using congrArg Prod.fst h'
      refine hp.2 (Prod.ext hp1 ?_)
      have hc' : c = 0 ∨ c = h := by simpa using hch
      rcases hmem with h' | h' <;> have h'' := congrArg Prod.snd h' <;>
        rcases hc' with rfl | rfl <;> simp only [Prod.snd_add, Prod.snd_zero] at h'' ⊢ <;> linarith
    · rw [holoMap_cornerMap_eq, show p + (0, c) + (0, -c) = p by ext <;> simp]
  -- a smooth path close to the vertex
  set b := max R R₀ + 1
  have hbR : R < b ∧ R₀ < b := ⟨by linarith [le_max_left R R₀], by linarith [le_max_right R R₀]⟩
  have hb0 : -b < 0 := by linarith
  set γ : ℝ → ℝ × ℝ := fun s => holoMap (cornerInv 0) (s, -b) + (0, c)
  have hγ : ContDiff ℝ ∞ γ := (contDiff_iff_contDiffAt.2 fun s =>
    (Punctured.contDiffAt_cornerInv hb0).comp s (contDiffAt_id.prodMk contDiffAt_const)).add
      contDiff_const
  have hγp : ∀ s ∈ Icc (0 : ℝ) 1, γ s ∈ rectangleStrip h ∧
      holoMap (cornerMap c) (γ s) = (s, -b) := fun s hs => by
    obtain ⟨h₁, h₂, -⟩ := cornerInv_point (w := (s, -b)) hs hb0
    obtain ⟨h₃, h₄⟩ := hin h₁ (hsmall _ h₁ (by rw [h₂]; exact neg_lt_neg hbR.2))
    exact ⟨h₃, h₄.trans h₂⟩
  have hι : ContMDiff (𝓘(ℝ, ℝ).prod 𝓘(ℝ, Fin d → ℂ)) (𝓘(ℝ, ℝ × ℝ).prod 𝓘(ℝ, Fin d → ℂ)) ∞
      fun a : ℝ × X => ((γ a.1 : ℝ × ℝ), a.2) :=
    (hγ.contMDiff.comp contMDiff_fst).prodMk contMDiff_snd
  have ha : EndLimit (fun q : ℝ × ℝ => q.1 + (e q).1) id (-1) :=
    ((EndLimit.of_fst contDiffOn_id (-1)).add (he.comp_contDiff contDiff_fst)).congr_limit
      fun s _ => by simp
  refine (endLimit_inverse_chart (f := fun q => stripForm u (puncturePoint c q))
    (convergesExponentially_puncturePoint hconv) ha (hc.isOpen_target.preimage hι.continuous)
    (hc.contMDiffOn_inverse.comp hι.contMDiffOn fun a ha => ha) fun s hs => ?_).congr
    (T₀ := max (max T T₁) (max T₂ (R + 3))) fun q hq hqT => ?_
  · have key := hc.left_inv _ (hc.zero_mem (hγp s hs).1)
    rwa [hz _ (hγp s hs).1 (by rw [(hγp s hs).2]; exact neg_lt_neg hbR.1)] at key
  simp only [Units.val_neg, Units.val_one, Int.cast_neg, Int.cast_one, neg_mul, one_mul,
    max_le_iff] at hqT
  obtain ⟨hp, hcc⟩ := hcoord q hq hqT.1.1
  have hpq : puncturePoint c q = cornerPoint q + (0, c) := by
    rw [← vertexPoint_eq_puncturePoint, Published5.vertexPoint]
  obtain ⟨hpr, hpc⟩ := hin hp (hT₂ q (by linarith [hqT.2.1]))
  rw [← hpq] at hpr hpc
  rw [hcc] at hpc
  have hl : Real.log 2 / π ≤ 1 := by
    rw [div_le_one Real.pi_pos]
    linarith [Real.log_le_sub_one_of_pos two_pos, Real.pi_gt_three]
  have hel := (norm_snd_le (e q)).trans (hT₁ q hq (by simpa using hqT.1.2))
  rw [Real.norm_eq_abs, abs_le] at hel
  have hs : q.1 + (e q).1 ∈ Icc (0 : ℝ) 1 := by
    have := (mapsTo_cornerCoord hp).1.1
    rwa [hcc, Prod.fst_add, Prod.fst_add, add_zero] at this
  have hread := hc.inverse_stripForm hf hpr
  exact hread.2.symm.trans (hc.inverse_static_puncture hch hread.1 hpr (hγp _ hs).1
    (by rw [hpc]; simp only [Prod.snd_add]; linarith [hqT.2.2])
    (by rw [(hγp _ hs).2]; exact neg_lt_neg hbR.1) (by rw [(hγp _ hs).2, hpc]; simp)).2.symm

/-- **A smooth rectangle with exponential ends** has as its section in a chart family a good
unknown. -/
theorem rep_mem_rectangleSections {p : ℝ≥0∞} [Fact (1 ≤ p)] {hC : IsSpaced ({0, h} : Finset ℝ)}
    (hc : IsRectangleChart Tα Tβ Tγ Tδ h x y v w Φ Ψ V W ρ R)
    (hsm : ContMDiffOn 𝓘(ℝ, ℂ) 𝓘(ℝ, Fin d → ℂ) ∞ (diskExtension u)
      (closedBall 0 1 \ rectangleCorners h))
    (hx : ConvergesExponentially 𝓘(ℝ, Fin d → ℂ)
      (fun q => cornerForm 1 (diskExtension u) (q.1, -q.2)) x)
    (hy : ConvergesExponentially 𝓘(ℝ, Fin d → ℂ)
      (fun q => vertexForm 0 0 (diskExtension u) (q.1, -q.2)) y)
    (hv : ConvergesExponentially 𝓘(ℝ, Fin d → ℂ)
      (fun q => vertexForm h δ (diskExtension u) (q.1, -q.2)) v)
    (hw : ConvergesExponentially 𝓘(ℝ, Fin d → ℂ) (cornerForm 1 (diskExtension u)) w)
    {ξ : Punctured.PuncturedSections d hC p} (hξ : IsRectangleSection h Φ ρ (Punctured.rep ξ) u) :
    Punctured.rep ξ ∈ Published5.rectangleSections d h := by
  set f := Punctured.rep ξ
  have hread : ∀ q ∈ rectangleStrip h, (q, stripForm u q) ∈ W ∧ Ψ (q, stripForm u q) = f q :=
    fun q hq => hc.inverse_stripForm hξ hq
  have hform : ContMDiffOn 𝓘(ℝ, ℝ × ℝ) 𝓘(ℝ, Fin d → ℂ) ∞ (stripForm u) (rectangleStrip h) := by
    rw [stripForm_eq_cornerForm]
    refine hsm.comp
      (fun q hq => (contDiffAt_discChart_coord hq.1.1).contMDiffAt.contMDiffWithinAt) fun q hq => ?_
    simpa [discChart] using stripMap_mem_of_mem_rectangleStrip hq
  have hf : ContDiffOn ℝ ∞ f (rectangleStrip h) :=
    ((hc.contMDiffOn_inverse.comp (contMDiffOn_id.prodMk hform)
      fun q hq => (hread q hq).1).contDiffOn).congr fun q hq => (hread q hq).2.symm
  have hR := hc.time_nonneg
  -- the ends of the strip
  have hstrip : ∀ (σ : ℤˣ) (z : X) (T : ℝ),
      ConvergesExponentially 𝓘(ℝ, Fin d → ℂ) (fun q => stripForm u (endMap σ q)) z →
      (∀ q ∈ strip, T ≤ ((σ : ℤ) : ℝ) * q.2 → q ∈ rectangleStrip h ∧ (q, z) ∈ W ∧ Ψ (q, z) = 0 ∧
        ∀ p : X, (q, p) ∈ W → Ψ ((q.1, ((σ : ℤ) : ℝ) * T), p) = Ψ (q, p)) →
      EndLimit f (fun _ => 0) σ := fun σ z T hconv hstat => by
    have hσ : ((σ : ℤ) : ℝ) * (((σ : ℤ) : ℝ) * T) = T := by
      rcases Int.units_eq_one_or σ with rfl | rfl <;> simp
    have hι : ContMDiff (𝓘(ℝ, ℝ).prod 𝓘(ℝ, Fin d → ℂ)) (𝓘(ℝ, ℝ × ℝ).prod 𝓘(ℝ, Fin d → ℂ)) ∞
        fun b : ℝ × X => (((b.1, ((σ : ℤ) : ℝ) * T) : ℝ × ℝ), b.2) :=
      ((contDiff_id.prodMk contDiff_const).contMDiff.comp contMDiff_fst).prodMk contMDiff_snd
    refine (endLimit_inverse_chart hconv (EndLimit.of_fst contDiffOn_id σ)
      (hc.isOpen_target.preimage hι.continuous)
      (hc.contMDiffOn_inverse.comp hι.contMDiffOn fun b hb => hb) fun s hs => ?_).congr
      (T₀ := T) fun q hq hqT => ?_
    · obtain ⟨-, h₁, h₂, -⟩ := hstat (s, ((σ : ℤ) : ℝ) * T) ⟨hs, mem_univ _⟩ hσ.ge
      exact ⟨h₁, h₂⟩
    · obtain ⟨hq', -, -, h₃⟩ := hstat q hq hqT
      exact (hread q hq').2.symm.trans (h₃ _ (hread q hq').1).symm
  have hT : R < max R h + 1 ∧ h < max R h + 1 :=
    ⟨by linarith [le_max_left R h], by linarith [le_max_right R h]⟩
  have hhp := hc.height_pos
  have hin : ∀ q ∈ strip, q.2 ≠ 0 → q.2 ≠ h → q ∈ rectangleStrip h := fun q hq h₀ h₁ =>
    ⟨hq, fun h' => h'.elim (fun e => h₀ (congrArg Prod.snd e)) fun e => h₁ (congrArg Prod.snd e)⟩
  rw [← stripForm_eq_cornerForm] at hx hw
  have hpos : EndLimit f (fun _ => 0) 1 :=
    hstrip 1 w (max R h + 1) (by simpa [endMap_apply] using hw) fun q hq hqT => by
      simp only [Units.val_one, Int.cast_one, one_mul] at hqT ⊢
      have hqs := hin q hq (by linarith) (by linarith)
      have key := hc.left_inv _ (hc.zero_mem hqs)
      rw [hc.zero_pos q (hc.zero_mem hqs) (by linarith)] at key
      exact ⟨hqs, key.1, key.2, fun p hp =>
        (hc.inverse_static_pos hp (by linarith) hT.1).2⟩
  have hneg : EndLimit f (fun _ => 0) (-1) :=
    hstrip (-1) x (max R h + 1) (by simpa [endMap_apply] using hx) fun q hq hqT => by
      simp only [Units.val_neg, Units.val_one, Int.cast_neg, Int.cast_one, neg_mul, one_mul]
        at hqT ⊢
      have hqs := hin q hq (by linarith) (by linarith)
      have key := hc.left_inv _ (hc.zero_mem hqs)
      rw [hc.zero_neg q (hc.zero_mem hqs) (by linarith)] at key
      exact ⟨hqs, key.1, key.2, fun p hp =>
        (hc.inverse_static_neg hp (by linarith) (by linarith)).2⟩
  refine ⟨⟨fun q hq => Punctured.rep_of_notMem ξ fun h' => hq ((rectangleStrip_eq h).superset h'),
    hf, hneg.convergesAtEnd, hpos.convergesAtEnd, ?_, ?_⟩,
    fun t => ⟨Punctured.rep_mem_edge ξ (Or.inl rfl), Punctured.rep_mem_edge ξ (Or.inr rfl)⟩⟩
  · rw [vertexPoint_eq_puncturePoint]
    exact (endLimit_comp_puncturePoint hc (by simp) hc.zero_origin
      (by simpa [endMap_apply] using hy) hξ).convergesAtEnd
  · rw [vertexPoint_eq_puncturePoint]
    exact (endLimit_comp_puncturePoint hc (by simp) hc.zero_height
      (by simpa [endMap_apply] using hv) hξ).convergesAtEnd

end Links5

end
