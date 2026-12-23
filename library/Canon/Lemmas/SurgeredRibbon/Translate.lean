/-
Sliding a round surgery ribbon across the cube is an isotopy of ribbon diagrams with surgery
ribbons.
-/
import Canon.Lemmas.SurgeredRibbon.Round
import Canon.Lemmas.RibbonGraph.DiagramMap
import Canon.Lemmas.RibbonGraph.HeightMaps
import Canon.Lemmas.RibbonGraph.SmoothStep
import Canon.Lemmas.RibbonGraph.TubeCalculus

/-!
# Sliding a round surgery ribbon

The round ribbon of radius `1 / 16` around `(1 / 8, 1 / 2, 1 / 2)` is moved to the round ribbon
of the same radius and framing number around `(7 / 8, 1 / 2, 1 / 2)` by a translation in the
first coordinate direction, cut off outside a tube around the path of the ribbon. If the graph
does not meet the tube, this is an isotopy of ribbon diagrams with surgery ribbons: the graph
does not move, and the surgery ribbon does.

## Main results

* `RibbonGraphB.Diagram.figure_twistLoop_map_add`: the translate of a round annulus.
* `RibbonGraphB.Diagram.exists_isIsotopy_round_left_right`: the slide is an isotopy of ribbon
  diagrams, for every colour and direction of the annulus.
* `RibbonGraphB.ESRG.Rep.isotopic_round_left_right`: the slide is an isotopy of ribbon diagrams
  with surgery ribbons.
-/

noncomputable section

open CategoryTheory MonoidalCategory Set
open scoped ContDiff Topology

universe v u

namespace RibbonGraphB

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [RightRigidCategory C]

/-- The round circle around a centre moved in the first coordinate direction is the translate
of the round circle. -/
theorem roundCircle_add_fst (q : ℝ × ℝ × ℝ) (w ρ s : ℝ) :
    roundCircle (q.1 + w, q.2) ρ s = roundCircle q ρ s + (w, 0, 0) := by
  simp [roundCircle]

/-- The derivative of a translation of space is the identity. -/
theorem fderiv_add_const_space (v p : ℝ × ℝ × ℝ) :
    fderiv ℝ (fun x : ℝ × ℝ × ℝ => x + v) p = ContinuousLinearMap.id ℝ (ℝ × ℝ × ℝ) := by
  rw [fderiv_add_const]
  exact fderiv_fun_id

namespace Diagram

variable {A B : Boundary C}

/-- The tangent vector and the framing vector of every point of the figure of a diagram are
independent. -/
theorem linearIndependent_of_mem_figure (D : Diagram A B)
    {z : (ℝ × ℝ × ℝ) × (ℝ × ℝ × ℝ) × (ℝ × ℝ × ℝ) × C} (hz : z ∈ D.figure.1) :
    LinearIndependent ℝ ![z.2.1, z.2.2.1] := by
  obtain ⟨r, s, hs, a, ha, b, hb, c, rfl⟩ := hz
  have h := LinearIndependent.pair_iff.1 (D.framing_independent r s hs)
  have ho : outward (D.graph.dir r) ≠ 0 := by cases D.graph.dir r <;> norm_num [outward]
  refine LinearIndependent.pair_iff.2 fun x y hxy => ?_
  have h' := h (x * (a * outward (D.graph.dir r)) + y * c) (y * b) (by
    rw [← hxy]
    simp only [smul_add, smul_smul, add_smul]
    abel)
  have hy : y = 0 := by
    rcases mul_eq_zero.1 h'.2 with h0 | h0
    · exact h0
    · exact absurd h0 hb.ne'
  refine ⟨?_, hy⟩
  have hx := h'.1
  rw [hy, zero_mul, add_zero] at hx
  rcases mul_eq_zero.1 hx with h0 | h0
  · exact h0
  · exact absurd h0 (mul_ne_zero ha.ne' ho)

/-- The translate of a round annulus in the first coordinate direction is the round annulus
around the translated centre. -/
theorem figure_twistLoop_map_add (hA : A.pts = ∅) (hB : B.pts = ∅) (q q' : ℝ × ℝ × ℝ) {ρ : ℝ}
    (hρ : 0 < ρ) (hq : Metric.closedBall q ρ ⊆ openCube)
    (hq' : Metric.closedBall q' ρ ⊆ openCube) (k : ℤ) (X : C) (ε : Bool) (w : ℝ)
    (hw : q' = (q.1 + w, q.2)) :
    (twistLoop hA hB q hρ hq k X ε : Diagram A B).figure.map
        (fun p => p + ((w, 0, 0) : ℝ × ℝ × ℝ)) =
      (twistLoop hA hB q' hρ hq' k X ε : Diagram A B).figure := by
  subst hw
  have hd : ∀ s, deriv (roundCircle (q.1 + w, q.2) ρ) s = deriv (roundCircle q ρ) s := fun s => by
    rw [(hasDerivAt_roundCircle _ ρ s).deriv, (hasDerivAt_roundCircle q ρ s).deriv]
  refine Prod.ext ?_ ?_
  · ext z
    constructor
    · rintro ⟨z₀, ⟨r, s, hs, a, ha, b, hb, c, rfl⟩, rfl⟩
      refine ⟨r, s, hs, a, ha, b, hb, c, ?_⟩
      show (roundCircle q ρ s + (w, 0, 0),
        fderiv ℝ (fun p : ℝ × ℝ × ℝ => p + ((w, 0, 0) : ℝ × ℝ × ℝ)) (roundCircle q ρ s)
          ((a * outward ε) • deriv (roundCircle q ρ) s),
        fderiv ℝ (fun p : ℝ × ℝ × ℝ => p + ((w, 0, 0) : ℝ × ℝ × ℝ)) (roundCircle q ρ s)
          (b • roundFraming k s + c • deriv (roundCircle q ρ) s), X) =
        (roundCircle (q.1 + w, q.2) ρ s,
          (a * outward ε) • deriv (roundCircle (q.1 + w, q.2) ρ) s,
          b • roundFraming k s + c • deriv (roundCircle (q.1 + w, q.2) ρ) s, X)
      rw [fderiv_add_const_space, roundCircle_add_fst, hd]
      rfl
    · rintro ⟨r, s, hs, a, ha, b, hb, c, rfl⟩
      refine ⟨(roundCircle q ρ s, (a * outward ε) • deriv (roundCircle q ρ) s,
        b • roundFraming k s + c • deriv (roundCircle q ρ) s, X),
        ⟨r, s, hs, a, ha, b, hb, c, rfl⟩, ?_⟩
      show (roundCircle q ρ s + (w, 0, 0),
        fderiv ℝ (fun p : ℝ × ℝ × ℝ => p + ((w, 0, 0) : ℝ × ℝ × ℝ)) (roundCircle q ρ s)
          ((a * outward ε) • deriv (roundCircle q ρ) s),
        fderiv ℝ (fun p : ℝ × ℝ × ℝ => p + ((w, 0, 0) : ℝ × ℝ × ℝ)) (roundCircle q ρ s)
          (b • roundFraming k s + c • deriv (roundCircle q ρ) s), X) =
        (roundCircle (q.1 + w, q.2) ρ s,
          (a * outward ε) • deriv (roundCircle (q.1 + w, q.2) ρ) s,
          b • roundFraming k s + c • deriv (roundCircle (q.1 + w, q.2) ρ) s, X)
      rw [fderiv_add_const_space, roundCircle_add_fst, hd]
      rfl
  · show (fun w' : (unitSquare → ℝ × ℝ × ℝ) × Arrow C =>
        ((fun p : ℝ × ℝ × ℝ => p + ((w, 0, 0) : ℝ × ℝ × ℝ)) ∘ w'.1, w'.2)) ''
        (twistLoop hA hB q hρ hq k X ε : Diagram A B).figure.2 =
      (twistLoop hA hB (q.1 + w, q.2) hρ hq' k X ε : Diagram A B).figure.2
    rw [figure_snd_eq_empty rfl, figure_snd_eq_empty rfl, image_empty]

end Diagram

namespace ESRG.Rep

/-- The closed cube of centre `(1 / 8, 1 / 2, 1 / 2)` and half side `1 / 16`, moved by at most
`3 / 4` in the first coordinate direction, stays in the tube of the points whose first
coordinate lies in `[1 / 16, 15 / 16]` and whose other two coordinates lie in
`[7 / 16, 9 / 16]`. -/
theorem closedBall_left_add_mem_tube {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) {p : ℝ × ℝ × ℝ}
    (hp : p ∈ Metric.closedBall (((1 / 8 : ℝ), (1 / 2 : ℝ), (1 / 2 : ℝ)) : ℝ × ℝ × ℝ) (1 / 16)) :
    p + ((3 / 4 * t, 0, 0) : ℝ × ℝ × ℝ) ∈ Icc (1 / 16 : ℝ) (15 / 16) ×ˢ
      (Icc (7 / 16 : ℝ) (9 / 16) ×ˢ Icc (7 / 16 : ℝ) (9 / 16)) := by
  obtain ⟨ht0, ht1⟩ := ht
  obtain ⟨x, y, z⟩ := p
  rw [mem_closedBall_space] at hp
  obtain ⟨h1, h2, h3⟩ := hp
  rw [abs_le] at h1 h2 h3
  simp only at h1 h2 h3
  refine ⟨⟨?_, ?_⟩, ⟨?_, ?_⟩, ?_, ?_⟩ <;> simp only [Prod.fst_add, Prod.snd_add, add_zero] <;>
    linarith

/-- The closed cube of centre `(1 / 8, 1 / 2, 1 / 2)` and half side `1 / 16` lies in the
tube. -/
theorem closedBall_left_subset_tube :
    Metric.closedBall (((1 / 8 : ℝ), (1 / 2 : ℝ), (1 / 2 : ℝ)) : ℝ × ℝ × ℝ) (1 / 16) ⊆
      Icc (1 / 16 : ℝ) (15 / 16) ×ˢ (Icc (7 / 16 : ℝ) (9 / 16) ×ˢ Icc (7 / 16 : ℝ) (9 / 16)) :=
  fun p hp => by
    have h := closedBall_left_add_mem_tube (t := 0) ⟨le_rfl, zero_le_one⟩ hp
    have e : p + ((3 / 4 * 0, 0, 0) : ℝ × ℝ × ℝ) = p := by
      rw [mul_zero]
      exact add_zero p
    rwa [e] at h

/-- The closed cube of centre `(7 / 8, 1 / 2, 1 / 2)` and half side `1 / 16` lies in the
tube. -/
theorem closedBall_right_subset_tube :
    Metric.closedBall (((7 / 8 : ℝ), (1 / 2 : ℝ), (1 / 2 : ℝ)) : ℝ × ℝ × ℝ) (1 / 16) ⊆
      Icc (1 / 16 : ℝ) (15 / 16) ×ˢ (Icc (7 / 16 : ℝ) (9 / 16) ×ˢ Icc (7 / 16 : ℝ) (9 / 16)) := by
  rintro ⟨x, y, z⟩ hp
  rw [mem_closedBall_space] at hp
  obtain ⟨h1, h2, h3⟩ := hp
  rw [abs_le] at h1 h2 h3
  simp only at h1 h2 h3
  exact ⟨⟨by linarith, by linarith⟩, ⟨by linarith, by linarith⟩, by linarith, by linarith⟩

end ESRG.Rep

namespace Diagram

variable {A B : Boundary C}

/-- The points of the round annulus of radius `ρ` around `q` lie in the closed cube of centre
`q` and half side `ρ`. -/
theorem support_twistLoop_subset_closedBall (hA : A.pts = ∅) (hB : B.pts = ∅) (q : ℝ × ℝ × ℝ)
    {ρ : ℝ} (hρ : 0 < ρ) (hq : Metric.closedBall q ρ ⊆ openCube) (k : ℤ) (X : C) (ε : Bool) :
    (twistLoop hA hB q hρ hq k X ε : Diagram A B).support ⊆ Metric.closedBall q ρ := fun p hp => by
  obtain ⟨s, rfl⟩ := support_twistLoop_subset hA hB q hρ hq k X ε hp
  exact roundCircle_mem_closedBall q hρ.le s

/-- Sliding a round annulus is an isotopy of ribbon diagrams. Let the diagram `Γ` have no point
in the tube of the points whose first coordinate lies in `[1 / 16, 15 / 16]` and whose other two
coordinates lie in `[7 / 16, 9 / 16]`. Some deformation of space, the translation in the first
coordinate direction cut off outside the tube, fixes `Γ` and is, for every framing number,
colour and direction, an isotopy from `Γ` with the round annulus of radius `1 / 16` around
`(1 / 8, 1 / 2, 1 / 2)` to `Γ` with the round annulus of the same radius, framing number,
colour and direction around `(7 / 8, 1 / 2, 1 / 2)`; on the first annulus its last stage is the
translation by `(3 / 4, 0, 0)`. -/
theorem exists_isIsotopy_round_left_right (Γ : Diagram A B)
    (hT : ∀ p ∈ Γ.support, p ∉ Icc (1 / 16 : ℝ) (15 / 16) ×ˢ
      (Icc (7 / 16 : ℝ) (9 / 16) ×ˢ Icc (7 / 16 : ℝ) (9 / 16))) :
    ∃ H : ℝ → ℝ × ℝ × ℝ → ℝ × ℝ × ℝ, Γ.figure.map (H 1) = Γ.figure ∧
      ∀ (k : ℤ) (X : C) (ε : Bool) (E E' : Diagram A B),
        E.figure = Γ.figure ⊔ (twistLoop Boundary.empty_pts Boundary.empty_pts
          (((1 / 8 : ℝ), (1 / 2 : ℝ), (1 / 2 : ℝ)) : ℝ × ℝ × ℝ) (ρ := 1 / 16) (by norm_num)
          ESRG.Rep.closedBall_left_subset k X ε :
            Diagram (Boundary.empty : Boundary C) Boundary.empty).figure →
        E'.figure = Γ.figure ⊔ (twistLoop Boundary.empty_pts Boundary.empty_pts
          (((7 / 8 : ℝ), (1 / 2 : ℝ), (1 / 2 : ℝ)) : ℝ × ℝ × ℝ) (ρ := 1 / 16) (by norm_num)
          ESRG.Rep.closedBall_right_subset k X ε :
            Diagram (Boundary.empty : Boundary C) Boundary.empty).figure →
        E.IsIsotopy H E' := by
  set T : Set (ℝ × ℝ × ℝ) := Icc (1 / 16 : ℝ) (15 / 16) ×ˢ
    (Icc (7 / 16 : ℝ) (9 / 16) ×ˢ Icc (7 / 16 : ℝ) (9 / 16)) with hTdef
  set U : Set (ℝ × ℝ × ℝ) := Ioo (1 / 32 : ℝ) (31 / 32) ×ˢ
    (Ioo (1 / 32 : ℝ) (31 / 32) ×ˢ Ioo (1 / 32 : ℝ) (31 / 32)) with hUdef
  have hTc : IsCompact T := isCompact_Icc.prod (isCompact_Icc.prod isCompact_Icc)
  have hUo : IsOpen U := isOpen_Ioo.prod (isOpen_Ioo.prod isOpen_Ioo)
  have hTU : T ⊆ U := by
    rintro ⟨x, y, z⟩ ⟨⟨h1, h2⟩, ⟨h3, h4⟩, h5, h6⟩
    simp only at h1 h2 h3 h4 h5 h6
    exact ⟨⟨by linarith, by linarith⟩, ⟨by linarith, by linarith⟩, by linarith, by linarith⟩
  have hUc : U ⊆ openCube := by
    rintro ⟨x, y, z⟩ ⟨⟨h1, h2⟩, ⟨h3, h4⟩, h5, h6⟩
    simp only at h1 h2 h3 h4 h5 h6
    exact ⟨⟨⟨by linarith, by linarith⟩, by linarith, by linarith⟩, by linarith, by linarith⟩
  have hF : IsClosed (Uᶜ ∪ Γ.support) :=
    hUo.isClosed_compl.union Γ.isCompact_support.isClosed
  have hd : Disjoint T (Uᶜ ∪ Γ.support) := by
    refine disjoint_left.2 fun p hp hp' => ?_
    rcases hp' with hp' | hp'
    · exact hp' (hTU hp)
    · exact hT p hp' hp
  obtain ⟨χ, hχ, h1, h0⟩ := exists_contDiff_cutoff hTc hF hd
  -- the cube of the first round annulus is moved inside the tube
  have hL : ∀ t ∈ Icc (0 : ℝ) 1, ∀ p ∈ Metric.closedBall
      (((1 / 8 : ℝ), (1 / 2 : ℝ), (1 / 2 : ℝ)) : ℝ × ℝ × ℝ) (1 / 16),
      p + ((3 / 4 * t, 0, 0) : ℝ × ℝ × ℝ) ∈ T := fun t ht p hp =>
    ESRG.Rep.closedBall_left_add_mem_tube ht hp
  have hL0 : Metric.closedBall (((1 / 8 : ℝ), (1 / 2 : ℝ), (1 / 2 : ℝ)) : ℝ × ℝ × ℝ) (1 / 16) ⊆
      T := ESRG.Rep.closedBall_left_subset_tube
  -- the deformation
  let H : ℝ → ℝ × ℝ × ℝ → ℝ × ℝ × ℝ := fun t p =>
    p + (t * χ p) • (((3 / 4 : ℝ), (0 : ℝ), (0 : ℝ)) : ℝ × ℝ × ℝ)
  have hHs : ContDiff ℝ ∞ fun z : ℝ × ℝ × ℝ × ℝ => H z.1 z.2 :=
    contDiff_snd.add ((contDiff_fst.mul (hχ.comp contDiff_snd)).smul contDiff_const)
  have hH1 : ∀ t, ∀ p ∈ T, H t =ᶠ[𝓝 p] fun x => x + ((3 / 4 * t, 0, 0) : ℝ × ℝ × ℝ) := by
    intro t p hp
    filter_upwards [h1 p hp] with x hx
    show x + (t * χ x) • (((3 / 4 : ℝ), (0 : ℝ), (0 : ℝ)) : ℝ × ℝ × ℝ) = _
    rw [hx, mul_one, Prod.smul_mk, Prod.smul_mk, smul_eq_mul, smul_zero, mul_comm]
  have hH0 : ∀ t, ∀ p ∈ Uᶜ ∪ Γ.support, H t =ᶠ[𝓝 p] id := by
    intro t p hp
    filter_upwards [h0 p hp] with x hx
    show x + (t * χ x) • (((3 / 4 : ℝ), (0 : ℝ), (0 : ℝ)) : ℝ × ℝ × ℝ) = x
    rw [hx, mul_zero, zero_smul, add_zero]
  have hΓfig : Γ.figure.map (H 1) = Γ.figure := by
    have e : Γ.figure.map (H 1) = Γ.figure.map id :=
      Figure.map_congr
        (fun z hz => hH0 1 z.1 (Or.inr (Γ.fst_mem_support_of_mem_figure hz)))
        (fun w hw q =>
          (hH0 1 _ (Or.inr (Γ.apply_mem_support_of_mem_figure hw q))).eq_of_nhds)
    rw [e, Figure.map_id]
  refine ⟨H, hΓfig, fun k X ε E E' hE hE' => ?_⟩
  -- the diagrams
  have hρ : (0 : ℝ) < 1 / 16 := by norm_num
  set Λ : Diagram (Boundary.empty : Boundary C) Boundary.empty :=
    twistLoop Boundary.empty_pts Boundary.empty_pts _ hρ ESRG.Rep.closedBall_left_subset k X ε
    with hΛdef
  have hΛs : Λ.support ⊆ Metric.closedBall
      (((1 / 8 : ℝ), (1 / 2 : ℝ), (1 / 2 : ℝ)) : ℝ × ℝ × ℝ) (1 / 16) :=
    support_twistLoop_subset_closedBall _ _ _ hρ _ k X ε
  have hEs : E.support = Γ.support ∪ Λ.support :=
    support_eq_union_of_figure_eq_sup E Γ Λ hE
  have hpt : ∀ t, ∀ p ∈ E.support, (p ∈ Γ.support ∧ H t =ᶠ[𝓝 p] id) ∨
      (p ∈ Metric.closedBall (((1 / 8 : ℝ), (1 / 2 : ℝ), (1 / 2 : ℝ)) : ℝ × ℝ × ℝ) (1 / 16) ∧
        H t =ᶠ[𝓝 p] fun x => x + ((3 / 4 * t, 0, 0) : ℝ × ℝ × ℝ)) := by
    intro t p hp
    rw [hEs] at hp
    rcases hp with hp | hp
    · exact Or.inl ⟨hp, hH0 t p (Or.inr hp)⟩
    · exact Or.inr ⟨hΛs hp, hH1 t p (hL0 (hΛs hp))⟩
  have hfd : ∀ t, ∀ p ∈ E.support,
      fderiv ℝ (H t) p = ContinuousLinearMap.id ℝ (ℝ × ℝ × ℝ) := by
    intro t p hp
    rcases hpt t p hp with ⟨-, h⟩ | ⟨-, h⟩
    · rw [h.fderiv_eq]
      exact fderiv_id
    · rw [h.fderiv_eq]
      exact fderiv_add_const_space _ _
  refine isIsotopy_of_maps hHs (fun p => ?_) (fun t p hp => ?_)
    (fun t ht => ⟨?_, ?_, ?_, ?_, ?_, ?_⟩) ?_
  · show p + (0 * χ p) • (((3 / 4 : ℝ), (0 : ℝ), (0 : ℝ)) : ℝ × ℝ × ℝ) = p
    rw [zero_mul, zero_smul, add_zero]
  · exact (hH0 t p (Or.inl fun hpU => hp (hUc hpU))).eq_of_nhds
  · intro p hp p' hp' e
    rcases hpt t p hp with ⟨hpΓ, h⟩ | ⟨hpL, h⟩ <;>
      rcases hpt t p' hp' with ⟨hpΓ', h'⟩ | ⟨hpL', h'⟩
    · rw [h.eq_of_nhds, h'.eq_of_nhds] at e
      exact e
    · rw [h.eq_of_nhds, h'.eq_of_nhds] at e
      have e' : p = p' + ((3 / 4 * t, 0, 0) : ℝ × ℝ × ℝ) := e
      exact absurd (e' ▸ hL t ht p' hpL') (hT p hpΓ)
    · rw [h.eq_of_nhds, h'.eq_of_nhds] at e
      have e' : p + ((3 / 4 * t, 0, 0) : ℝ × ℝ × ℝ) = p' := e
      exact absurd (e' ▸ hL t ht p hpL) (hT p' hpΓ')
    · rw [h.eq_of_nhds, h'.eq_of_nhds] at e
      exact add_right_cancel e
  · refine ⟨1 / 32, by norm_num, fun p hp => (hH0 t p (Or.inl ?_)).eq_of_nhds⟩
    rintro ⟨-, -, h5, h6⟩
    rcases hp with hp | hp <;> linarith
  · intro p hp hpc
    rcases hpt t p hp with ⟨-, h⟩ | ⟨hpL, h⟩
    · rw [h.eq_of_nhds]
      exact hpc
    · rw [h.eq_of_nhds]
      exact hUc (hTU (hL t ht p hpL))
  · intro z hz
    rw [hfd t z.1 (E.fst_mem_support_of_mem_figure hz)]
    exact E.linearIndependent_of_mem_figure hz
  · intro c q hq
    rw [hfd t _ (E.plaque_mem_support c hq)]
    norm_num [det3]
  · intro c q hq
    rw [hfd t _ (E.plaque_mem_support c hq)]
    exact E.plaque_upward c q hq
  · rw [hE', hE, Figure.map_sup, hΓfig]
    congr 1
    have e : Λ.figure.map (H 1) =
        Λ.figure.map fun p => p + (((3 / 4 : ℝ), 0, 0) : ℝ × ℝ × ℝ) := by
      have h1' : ∀ p ∈ T, H 1 =ᶠ[𝓝 p] fun x => x + (((3 / 4 : ℝ), 0, 0) : ℝ × ℝ × ℝ) := by
        intro p hp
        have h := hH1 1 p hp
        rwa [mul_one] at h
      exact Figure.map_congr
        (fun z hz => h1' z.1 (hL0 (hΛs (Λ.fst_mem_support_of_mem_figure hz))))
        (fun w hw q =>
          (h1' _ (hL0 (hΛs (Λ.apply_mem_support_of_mem_figure hw q)))).eq_of_nhds)
    rw [e]
    exact (figure_twistLoop_map_add Boundary.empty_pts Boundary.empty_pts _ _ hρ
      ESRG.Rep.closedBall_left_subset ESRG.Rep.closedBall_right_subset k X ε (3 / 4)
      (by norm_num)).symm

end Diagram

namespace ESRG.Rep

variable {A B : Boundary C} {P : Set C}

/-- Sliding a round surgery ribbon is an isotopy. Let the graph of `R` have no point in the tube
of the points whose first coordinate lies in `[1 / 16, 15 / 16]` and whose other two coordinates
lie in `[7 / 16, 9 / 16]`. If the surgery ribbons of `R` are the round ribbon of radius `1 / 16`
around `(1 / 8, 1 / 2, 1 / 2)` with framing number `k`, and `R'` has the same graph and the
round ribbon of the same radius and framing number around `(7 / 8, 1 / 2, 1 / 2)` as its surgery
ribbons, then `R` and `R'` are isotopic: the translation in the first coordinate direction, cut
off outside the tube, moves the surgery ribbon and fixes the graph. -/
theorem isotopic_round_left_right {R R' : ESRG.Rep P A B} (k : ℤ) (hg : R'.graph = R.graph)
    (hT : ∀ p ∈ R.graph.support, p ∉ Icc (1 / 16 : ℝ) (15 / 16) ×ˢ
      (Icc (7 / 16 : ℝ) (9 / 16) ×ˢ Icc (7 / 16 : ℝ) (9 / 16)))
    (hr : R.ribbons =
      roundBand (((1 / 8 : ℝ), (1 / 2 : ℝ), (1 / 2 : ℝ)) : ℝ × ℝ × ℝ) (1 / 16) k)
    (hr' : R'.ribbons =
      roundBand (((7 / 8 : ℝ), (1 / 2 : ℝ), (1 / 2 : ℝ)) : ℝ × ℝ × ℝ) (1 / 16) k) :
    R.Isotopic R' := by
  obtain ⟨H, hΓ, hH⟩ := R.graph.exists_isIsotopy_round_left_right hT
  have hρ : (0 : ℝ) < 1 / 16 := by norm_num
  have hΛ : R.graph.IsSurgeryLink R.ribbons
      (Diagram.twistLoop Boundary.empty_pts Boundary.empty_pts _ hρ closedBall_left_subset k
        (𝟙_ C) true) :=
    ⟨rfl, disjoint_left.2 fun p hp hp' => hT p hp (closedBall_left_subset_tube
      (Diagram.support_twistLoop_subset_closedBall _ _ _ hρ _ k _ _ hp')), by
      rw [Diagram.bands_figure_twistLoop, hr]⟩
  have hΛ' : R'.graph.IsSurgeryLink R'.ribbons
      (Diagram.twistLoop Boundary.empty_pts Boundary.empty_pts _ hρ closedBall_right_subset k
        (𝟙_ C) true) :=
    ⟨rfl, disjoint_left.2 fun p hp hp' => hT p (hg ▸ hp) (closedBall_right_subset_tube
      (Diagram.support_twistLoop_subset_closedBall _ _ _ hρ _ k _ _ hp')), by
      rw [Diagram.bands_figure_twistLoop, hr']⟩
  obtain ⟨E, hE⟩ := R.graph.exists_figure_eq_sup _ hΛ.2.1
  obtain ⟨E', hE'⟩ := R'.graph.exists_figure_eq_sup _ hΛ'.2.1
  exact Relation.EqvGen.rel _ _ (.inl ⟨H, _, _, E, E', hΛ, hΛ', hE, hE',
    hH k (𝟙_ C) true E E' hE (hg ▸ hE'), by rw [hg, hΓ]⟩)

end ESRG.Rep

end RibbonGraphB
