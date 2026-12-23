/-
Replacing the picture at one vertex inside a cube.
-/
import Canon.Lemmas.Skein.SLnCounit.AngleShiftCubeChart
import Canon.Lemmas.RibbonGraph.Surface.DiscValue.SpaceCube
import Canon.Lemmas.RibbonGraph.HeightMaps

/-!
# Pictures with equal values in the cube

Two choices that differ only in the angles at one vertex, and pictures there that agree after the
time `17/10` and whose parts up to this time are drawn by diagrams of equal values in the cube,
give resolved drawings of equal values.

## Main definitions

* `Skein.SLnCounit.legRibbon`: the ribbon of a leg of a picture near the vertex.

## Main results

* `Skein.SLnCounit.BentFits.cube_parts`: the parts inside and outside the cube.
* `Skein.SLnCounit.bentVal_eq_of_pictureFigure`: the statement.
-/

open CategoryTheory MonoidalCategory Set Filter RibbonGraphB Metric
open scoped ContDiff Topology

noncomputable section

universe u

namespace Skein.SLnCounit

open SLnSkein

variable {R : Type u} [CommRing R] {n : ℕ} [NeZero n] (v : Rˣ) {N : Net n} {D : Drawing N}
  {C C' : Choice N} {η : ℝ} {c : Fin N.vertices} {P P' : LegPicture n}

/-- The points of a diagram with the data of a resolved drawing with a picture. -/
theorem mem_figure_bentShape {T : Diagram (∅ : Boundary (VectorCat R n v)) (topBoundary v N)}
    (hT : T.shape = bentShape v D C η c P 1)
    {z : (ℝ × ℝ × ℝ) × (ℝ × ℝ × ℝ) × (ℝ × ℝ × ℝ) × VectorCat R n v} :
    z ∈ T.figure.1 ↔
      (∃ i, ∃ s ∈ Icc (0 : ℝ) 1, ∃ a > (0 : ℝ), ∃ b > (0 : ℝ), ∃ e : ℝ,
          z = (D.loop i s, (a * 1) • deriv (D.loop i) s,
            b • D.loopFraming i s + e • deriv (D.loop i) s, colour v)) ∨
        ∃ j, ∃ s ∈ Icc (0 : ℝ) 1, ∃ a > (0 : ℝ), ∃ b > (0 : ℝ), ∃ e : ℝ,
          z = (bentEdge D C η c P 1 j (edgeTime D j s),
            (a * 1) • deriv (fun σ => bentEdge D C η c P 1 j (edgeTime D j σ)) s,
            b • resolvedFraming D η j (edgeTime D j s) +
              e • deriv (fun σ => bentEdge D C η c P 1 j (edgeTime D j σ)) s, colour v) := by
  obtain e : T.ofShape _ hT = T := T.ofShape_eq _ hT
  have hl : ∀ i, (bentShape v D C η c P 1).strand (Fin.castAdd N.edges i) = D.loop i :=
    fun i => (Fin.addCases_left (m := N.loops) (n := N.edges)
      (motive := fun _ => ℝ → ℝ × ℝ × ℝ) (left := fun i => D.loop i)
      (right := fun j σ => bentEdge D C η c P 1 j (edgeTime D j σ)) i :)
  have hlf : ∀ i, (bentShape v D C η c P 1).framing (Fin.castAdd N.edges i) = D.loopFraming i :=
    fun i => (Fin.addCases_left (m := N.loops) (n := N.edges)
      (motive := fun _ => ℝ → ℝ × ℝ × ℝ) (left := fun i => D.loopFraming i)
      (right := fun j σ => resolvedFraming D η j (edgeTime D j σ)) i :)
  have hr : ∀ j, (bentShape v D C η c P 1).strand (Fin.natAdd N.loops j) =
      fun σ => bentEdge D C η c P 1 j (edgeTime D j σ) :=
    fun j => (Fin.addCases_right (m := N.loops) (n := N.edges)
      (motive := fun _ => ℝ → ℝ × ℝ × ℝ) (left := fun i => D.loop i)
      (right := fun j σ => bentEdge D C η c P 1 j (edgeTime D j σ)) j :)
  have hrf : ∀ j, (bentShape v D C η c P 1).framing (Fin.natAdd N.loops j) =
      fun σ => resolvedFraming D η j (edgeTime D j σ) :=
    fun j => (Fin.addCases_right (m := N.loops) (n := N.edges)
      (motive := fun _ => ℝ → ℝ × ℝ × ℝ) (left := fun i => D.loopFraming i)
      (right := fun j σ => resolvedFraming D η j (edgeTime D j σ)) j :)
  rw [← e]
  constructor
  · rintro ⟨(q : Fin (N.loops + N.edges)), s, hs, a, ha, b, hb, t, rfl⟩
    induction q using Fin.addCases with
    | left i =>
      refine Or.inl ⟨i, s, hs, a, ha, b, hb, t, ?_⟩
      simp only [Diagram.ofShape, hl, hlf]
      rfl
    | right j =>
      refine Or.inr ⟨j, s, hs, a, ha, b, hb, t, ?_⟩
      simp only [Diagram.ofShape, hr, hrf]
      rfl
  · rintro (⟨i, s, hs, a, ha, b, hb, t, rfl⟩ | ⟨j, s, hs, a, ha, b, hb, t, rfl⟩)
    · refine ⟨Fin.castAdd N.edges i, s, hs, a, ha, b, hb, t, ?_⟩
      simp only [Diagram.ofShape, hl, hlf]
      rfl
    · refine ⟨Fin.natAdd N.loops j, s, hs, a, ha, b, hb, t, ?_⟩
      simp only [Diagram.ofShape, hr, hrf]
      rfl

/-- The coupons of a diagram with the data of a resolved drawing with a picture. -/
theorem couponFigure_bentShape
    {T : Diagram (∅ : Boundary (VectorCat R n v)) (topBoundary v N)}
    (hT : T.shape = bentShape v D C η c P 1) :
    T.figure.2 = range fun c' =>
      (unitSquare.domRestrict (bentPlaque D C η c P c'), vertexArrow v (N.kind c')) := by
  obtain e : T.ofShape _ hT = T := T.ofShape_eq _ hT
  rw [← e]
  refine congrArg range (funext fun c' => Prod.ext rfl ?_)
  exact arrow_mk_eqToHom_comp (baseColour_resolvedGraph v C c') _

/-- The square of the coupon of a picture that a diagram draws lies in the cube. -/
theorem box_mem_cube {X Y : Boundary (VectorCat R n v)} {E : Diagram X Y} {k : Bool}
    (hE : E.figure = pictureFigure v P k) {q : ℝ × ℝ} (hq : q ∈ unitSquare) :
    cubePoint (P.box q) ∈ Icc (0 : ℝ × ℝ × ℝ) 1 := by
  have hmem : (unitSquare.domRestrict fun q => cubePoint (P.box q), vertexArrow v k) ∈
      E.figure.2 := by
    rw [hE]
    exact Or.inr rfl
  obtain ⟨c₀, hc₀⟩ := hmem
  have hm := E.plaque_mem_openCube c₀ q hq
  rw [show E.plaque c₀ q = cubePoint (P.box q) from
    congrFun (congrArg Prod.fst hc₀) ⟨q, hq⟩] at hm
  obtain ⟨⟨h1, h2⟩, h3⟩ := hm
  exact ⟨⟨h1.1.le, h2.1.le, h3.1.le⟩, h1.2.le, h2.2.le, h3.2.le⟩

/-- A picture drawn by a diagram in the cube starts by the time `17/10`. -/
theorem start_le_of_pictureFigure {X Y : Boundary (VectorCat R n v)} {E : Diagram X Y} {k : Bool}
    (hE : E.figure = pictureFigure v P k) {θ : Fin n → ℝ} (hP : P.IsGood θ)
    (hfar : ∀ k s, 17 / 10 < s → P.curve k s + (5 / 8, 7 / 10) ∉ Icc (0 : ℝ × ℝ) 1) (j : Fin n) :
    P.start j ≤ 17 / 10 := by
  by_contra hlt
  refine hfar j _ (not_le.1 hlt) ?_
  rw [hP.curve_start]
  have hm := box_mem_cube v hE (q := (P.place j, 0))
    ⟨Ioo_subset_Icc_self (hP.place_mem j), le_rfl, zero_le_one⟩
  exact ⟨hm.1.2, hm.2.2⟩

variable (D η) in
/-- The ribbon of a leg of a picture up to the end of its part in the resolved drawing. -/
def legRibbon (C : Choice N) (c : Fin N.vertices) (P : LegPicture n) (x : N.legs c) :
    Figure (VectorCat R n v) :=
  curveFigureOn (Ico (P.start ((C.legOrder c).symm x)) (2 * legSpeed D C c x.1 / η))
    (legCurve D C η c P x) (fun _ => vertexFrame D c) (-outward x.1.2) (colour v)

namespace BentFits

variable {δ δ' : ℝ} {r r' : Fin N.vertices → ℝ} (h : BentFits D C η c δ r)
include h

/-- The part of a leg ends after the distance `6`. -/
theorem twelve_le_end (x : N.legs c) : 12 ≤ 2 * legSpeed D C c x.1 / η := by
  rw [le_div_iff₀ h.fits.pos]
  linarith [(h.scale _ x.2).reach]

/-- The ribbon of a leg near the vertex runs along the curve of the picture. -/
theorem exists_deriv_bentEdge (hP : P.IsGood (C.legDirection c)) (x : N.legs c) {σ : ℝ}
    (hlt : intoTime x.1.2 (edgeTime D x.1.1 σ) < 2 * η) :
    ∃ m > (0 : ℝ), bentEdge D C η c P 1 x.1.1 (edgeTime D x.1.1 σ) =
        legCurve D C η c P x (legTime η (legSpeed D C c x.1) (P.start ((C.legOrder c).symm x))
          (intoTime x.1.2 (edgeTime D x.1.1 σ))) ∧
      deriv (fun σ => bentEdge D C η c P 1 x.1.1 (edgeTime D x.1.1 σ)) σ =
        (m * -outward x.1.2) • deriv (legCurve D C η c P x)
          (legTime η (legSpeed D C c x.1) (P.start ((C.legOrder c).symm x))
            (intoTime x.1.2 (edgeTime D x.1.1 σ))) ∧
      resolvedFraming D η x.1.1 (edgeTime D x.1.1 σ) = vertexFrame D c := by
  refine ⟨_, mul_pos (Fits.edgeSpeed_pos h.fits.good.toIsShaped x.1.1)
    (deriv_legTime_pos (h.scale _ x.2) (hP.start_le ((C.legOrder c).symm x))
      (intoTime x.1.2 (edgeTime D x.1.1 σ))), ?_, ?_, ?_⟩
  · have e := h.bentEdge_intoTime (P := P) (μ := 1) (x := x.1) x.2 hlt
    rw [intoTime_intoTime] at e
    rw [e, bentPiece_eq_legCurve x]
  · rw [(h.hasDerivAt_bentEdge hP x.2 hlt).deriv, deriv_bentPiece hP x, smul_smul]
    congr 1
    ring
  · have e := (h.fits.resolvedEdge_intoTime x.1 hlt).2
    rw [intoTime_intoTime] at e
    rw [e, endPieceFraming_of_inr D x.2, (pos_eq_vertexPos h.fits.good.placed x.2).2]

/-- The ribbon of a leg of the picture belongs to the diagram. -/
theorem legRibbon_subset (hP : P.IsGood (C.legDirection c))
    {T : Diagram (∅ : Boundary (VectorCat R n v)) (topBoundary v N)}
    (hT : T.shape = bentShape v D C η c P 1) (x : N.legs c) :
    (legRibbon v D η C c P x).1 ⊆ T.figure.1 := by
  rintro z ⟨τ, ⟨hτ, hτ'⟩, a, ha, b, hb, e, rfl⟩
  set k := (C.legOrder c).symm x
  set ρ := legSpeed D C c x.1
  have hη := h.fits.pos
  have hend : legTime η ρ (P.start k) (2 * η) = 2 * ρ / η := by
    rw [legTime_of_le hη (by linarith)]
    field_simp
  obtain ⟨u, hu, he⟩ := intermediate_value_Icc (show (0 : ℝ) ≤ 2 * η by linarith)
    (continuous_iff_continuousAt.2 fun t =>
      (hasDerivAt_legTime η ρ (P.start k) t).continuousAt).continuousOn
    (show τ ∈ Icc _ _ from ⟨by rw [legTime_zero hη]; exact hτ, by rw [hend]; exact hτ'.le⟩)
  have hu2 : u < 2 * η := lt_of_le_of_ne hu.2 fun e' => by
    rw [e', hend] at he
    exact hτ'.ne he.symm
  obtain ⟨σ, hσ, rfl⟩ := exists_edgeTime_eq h.fits.good.toIsShaped x.1.1 x.1.2 (u := u)
    ⟨hu.1, by linarith [h.fits.margin, h.fits.margin_le]⟩
  obtain ⟨m, hm, e1, e2, e3⟩ := h.exists_deriv_bentEdge hP x hu2
  have hm' := hm.ne'
  have hob : outward x.1.2 ≠ 0 := by cases x.1.2 <;> simp [outward]
  refine (mem_figure_bentShape v hT).2 (Or.inr ⟨x.1.1, σ, hσ, a / m, div_pos ha hm, b, hb,
    e / (m * -outward x.1.2), ?_⟩)
  rw [e1, e2, e3, he, smul_smul, smul_smul]
  refine Prod.ext rfl (Prod.ext ?_ (Prod.ext ?_ rfl))
  · show (a * -outward x.1.2) • _ = (a / m * 1 * (m * -outward x.1.2)) • _
    congr 1
    field_simp
  · show _ + e • _ = _ + (e / (m * -outward x.1.2) * (m * -outward x.1.2)) • _
    rw [div_mul_cancel₀ _ (mul_ne_zero hm' (neg_ne_zero.2 hob))]

/-- **The points of a diagram with a picture**: the points of the ribbons of the legs, and points
outside the cube that the other diagram has as well. -/
theorem points_cases (h' : BentFits D C' η c δ' r') (hup : C'.up = C.up)
    (hangle : ∀ x, N.attach x ≠ .inr c → C'.angle x = C.angle x)
    (hP : P.IsGood (C.legDirection c)) (hP' : P'.IsGood (C'.legDirection c))
    (hfar : ∀ k s, 17 / 10 < s → P.curve k s + (5 / 8, 7 / 10) ∉ Icc (0 : ℝ × ℝ) 1)
    {T T' : Diagram (∅ : Boundary (VectorCat R n v)) (topBoundary v N)}
    (hT : T.shape = bentShape v D C η c P 1) (hT' : T'.shape = bentShape v D C' η c P' 1)
    {z : (ℝ × ℝ × ℝ) × (ℝ × ℝ × ℝ) × (ℝ × ℝ × ℝ) × VectorCat R n v} (hz : z ∈ T.figure.1) :
    (∃ x : N.legs c, z ∈ (legRibbon v D η C c P x).1) ∨
      z.1 ∉ vertexCube D C η c '' Icc 0 1 ∧ z ∈ T'.figure.1 := by
  have hη := h.fits.pos
  have hD := h.fits.good.toIsShaped
  rcases (mem_figure_bentShape v hT).1 hz with
    ⟨i, s, hs, a, ha, b, hb, e, rfl⟩ | ⟨j, σ, hσ, a, ha, b, hb, e, rfl⟩
  · refine Or.inr ⟨?_, (mem_figure_bentShape v hT').2
      (Or.inl ⟨i, s, hs, a, ha, b, hb, e, rfl⟩)⟩
    rintro ⟨w, hw, hwe⟩
    refine h.fits.ball_loop c i s hs ?_
    rw [← show vertexCube D C η c w = D.loop i s from hwe]
    exact h.vertexCube_mem hw
  have hs := Fits.edgeTime_mem hD j hσ
  by_cases h1 : ∃ d, N.attach (j, d) = .inr c ∧ intoTime d (edgeTime D j σ) < 2 * η
  · obtain ⟨d, hx, hlt⟩ := h1
    set x : N.legs c := ⟨(j, d), hx⟩
    set k := (C.legOrder c).symm x
    have hsc := h.scale (j, d) hx
    have hu0 : 0 ≤ intoTime d (edgeTime D j σ) := by
      have hst : startTime D (j, d) = 0 := by unfold startTime; rw [hx]
      cases d
      · rw [intoTime_false]; linarith [hs.1]
      · rw [intoTime_true]; linarith [hs.2]
    obtain ⟨m, hm, e1, e2, e3⟩ := h.exists_deriv_bentEdge hP x hlt
    refine Or.inl ⟨x, _, ⟨le_legTime hsc (hP.start_le k) hu0,
      (strictMono_legTime hsc (hP.start_le k) hlt).trans_le (le_of_eq ?_)⟩,
      a * m, mul_pos ha hm, b, hb, e * (m * -outward d), ?_⟩
    · show _ = 2 * legSpeed D C c (j, d) / η
      rw [legTime_of_le hη (by linarith)]
      field_simp
    · rw [e1, e2, e3, smul_smul, smul_smul]
      refine Prod.ext rfl (Prod.ext ?_ (Prod.ext rfl rfl))
      show (a * 1 * (m * -outward d)) • _ = (a * m * -outward d) • _
      congr 1
      ring
  · have h1 : ∀ d, N.attach (j, d) = .inr c → 2 * η ≤ intoTime d (edgeTime D j σ) :=
      fun d hd => not_lt.1 fun hlt => h1 ⟨d, hd, hlt⟩
    refine Or.inr ⟨?_, (mem_figure_bentShape v hT').2 (Or.inr ⟨j, σ, hσ, a, ha, b, hb, e, ?_⟩)⟩
    · rintro ⟨w, hw, hwe⟩
      have hball : bentEdge D C η c P 1 j (edgeTime D j σ) ∈ closedBall (vertexPos D c) (r c) :=
        (show vertexCube D C η c w = bentEdge D C η c P 1 j (edgeTime D j σ) from hwe) ▸
          h.vertexCube_mem hw
      rcases h.bentEdge_cases hP (μ := 1) j hs with ⟨d, hd, hu, -⟩ | ⟨e', hin⟩
      · linarith [hu.2, h1 d hd]
      · obtain ⟨d, hd, hu, e''⟩ := hin (e' ▸ hball)
        set x : N.legs c := ⟨(j, d), hd⟩
        have h6 := six_le_legTime (a := P.start ((C.legOrder c).symm x)) (h.scale (j, d) hd) hu
        refine hfar ((C.legOrder c).symm x) (legTime η (legSpeed D C c (j, d))
          (P.start ((C.legOrder c).symm x)) (intoTime d (edgeTime D j σ))) (by linarith)
          (h.curve_mem_of_legCurve_mem (x := x) ⟨w, hw, ?_⟩)
        rw [hwe]
        exact e''.trans (bentPiece_eq_legCurve x _)
    · have heq : ∀ t, (∀ d, N.attach (j, d) = .inr c → η ≤ intoTime d t) →
          bentEdge D C' η c P' 1 j t = bentEdge D C η c P 1 j t := by
        intro t ht
        have hp : ∀ x u, (N.attach x = .inr c → η ≤ u) →
            endPiece D C' η x u = endPiece D C η x u := by
          intro x u hu
          by_cases hc : N.attach x = .inr c
          · rw [endPiece_eq_line hD h'.fits.adapted h'.fits.scale x (hu hc),
              endPiece_eq_line hD h.fits.adapted h.fits.scale x (hu hc)]
          · cases hx : N.attach x with
            | inl i => rw [endPiece_of_inl D C' η hx, endPiece_of_inl D C η hx]
            | inr w =>
              have hw : w ≠ c := fun e => hc (e ▸ hx)
              have ho : C'.legOrder w = C.legOrder w := by
                have e : (fun k => C'.angle (N.legEquiv w k).1) =
                    fun k => C.angle (N.legEquiv w k).1 := funext fun k => hangle _ (by
                  rw [show N.attach (N.legEquiv w k).1 = .inr w from (N.legEquiv w k).2]
                  simpa using hw)
                rw [Choice.legOrder, Choice.legOrder, e]
              rw [endPiece_of_inr D C' η hx, endPiece_of_inr D C η hx]
              simp only [Choice.slope, legSpeed, legLift, ho, hup, hangle x hc]
        rw [h'.bentEdge_of_le hP' ht, h.bentEdge_of_le hP ht]
        unfold resolvedEdge
        split_ifs with h2 h3
        · exact hp _ _ fun hd => by simpa [intoTime_false] using ht false hd
        · exact hp _ _ fun hd => by simpa [intoTime_true] using ht true hd
        · rfl
      have hev : (fun σ => bentEdge D C' η c P' 1 j (edgeTime D j σ)) =ᶠ[𝓝 σ]
          fun σ => bentEdge D C η c P 1 j (edgeTime D j σ) := by
        have hev : ∀ᶠ t in 𝓝 σ, ∀ d, N.attach (j, d) = .inr c →
            η < intoTime d (edgeTime D j t) := by
          simp only [eventually_all]
          intro d hd
          have hc : Continuous fun t => intoTime d (edgeTime D j t) := by
            unfold intoTime edgeTime
            fun_prop
          exact hc.continuousAt.eventually
            (eventually_gt_nhds (lt_of_lt_of_le (by linarith) (h1 d hd)))
        exact hev.mono fun t ht => heq _ fun d hd => (ht d hd).le
      rw [hev.deriv_eq, heq _ fun d hd => le_trans (by linarith) (h1 d hd)]

/-- **A diagram with a picture at the vertex and the cube**: inside it is the image of the picture,
outside it is shared with the other diagram. -/
theorem cube_parts (h' : BentFits D C' η c δ' r') (hup : C'.up = C.up)
    (hangle : ∀ x, N.attach x ≠ .inr c → C'.angle x = C.angle x)
    (hP : P.IsGood (C.legDirection c)) (hP' : P'.IsGood (C'.legDirection c))
    (hfar : ∀ k s, 17 / 10 < s → P.curve k s + (5 / 8, 7 / 10) ∉ Icc (0 : ℝ × ℝ) 1)
    (hstart : ∀ k, P'.start k ≤ 17 / 10)
    (hlate : ∀ x : N.legs c, ∀ s, 17 / 10 < s →
      P'.curve ((C'.legOrder c).symm x) s = P.curve ((C.legOrder c).symm x) s)
    {X Y : Boundary (VectorCat R n v)} (E : Diagram X Y)
    (hE : E.figure = pictureFigure v P (N.kind c))
    {T T' : Diagram (∅ : Boundary (VectorCat R n v)) (topBoundary v N)}
    (hT : T.shape = bentShape v D C η c P 1) (hT' : T'.shape = bentShape v D C' η c P' 1) :
    ({z | z ∈ T.figure.1 ∧ z.1 ∈ vertexCube D C η c '' Icc 0 1} =
        (E.figure.map (vertexCube D C η c)).1 ∧
      {w | w ∈ T.figure.2 ∧ (range w.1 ∩ vertexCube D C η c '' Icc 0 1).Nonempty} =
        (E.figure.map (vertexCube D C η c)).2) ∧
    (∀ z ∈ T.figure.1, z.1 ∉ vertexCube D C η c '' Icc 0 1 → z ∈ T'.figure.1) ∧
    ∀ w ∈ T.figure.2, Disjoint (range w.1) (vertexCube D C η c '' Icc 0 1) →
      w ∈ T'.figure.2 := by
  have hη := h.fits.pos
  have hbox : ∀ z ∈ (E.figure.map (vertexCube D C η c)).1,
      z.1 ∈ vertexCube D C η c '' Icc 0 1 := by
    rintro _ ⟨z, hz, rfl⟩
    obtain ⟨⟨h1, h2⟩, h3⟩ :=
      E.mem_openSquare_and_mem_Icc_of_mem_support (E.fst_mem_support_of_mem_figure hz)
    exact ⟨z.1, ⟨⟨h1.1.le, h2.1.le, h3.1⟩, h1.2.le, h2.2.le, h3.2⟩, rfl⟩
  have hfig : (E.figure.map (vertexCube D C η c)).1 = ⋃ x : N.legs c,
      (curveFigureOn (Icc (P.start ((C.legOrder c).symm x)) (17 / 10))
        (legCurve D C η c P x) (fun _ => vertexFrame D c) (-outward x.1.2) (colour v) :
          Figure (VectorCat R n v)).1 := by
    have hk : ∀ x : N.legs c, x.1.2 = N.kind c := fun x => N.side_eq _ _ x.2
    simp only [← map_planeRibbon v hη hP, hk]
    simp only [hE, pictureFigure, Figure.map, Prod.fst_sup, Prod.fst_iSup, Set.sup_eq_union,
      union_empty, Set.iSup_eq_iUnion, image_iUnion]
    exact ((C.legOrder c).symm.surjective.iUnion_comp _).symm
  have hcoupon : (E.figure.map (vertexCube D C η c)).2 =
      {(unitSquare.domRestrict (bentPlaque D C η c P c), vertexArrow v (N.kind c))} := by
    have e : (vertexCube D C η c ∘ unitSquare.domRestrict fun q => cubePoint (P.box q)) =
        unitSquare.domRestrict (bentPlaque D C η c P c) := funext fun q => by
      simp [bentPlaque, vertexCube_cubePoint]
    simp [hE, pictureFigure, Figure.map, planeRibbon, Prod.snd_iSup, e]
  let q₀ : unitSquare :=
    ⟨(1 / 2, 1 / 2), ⟨by norm_num, by norm_num⟩, ⟨by norm_num, by norm_num⟩⟩
  have hq₀ : bentPlaque D C η c P c q₀ ∈ vertexCube D C η c '' Icc 0 1 :=
    ⟨_, box_mem_cube v hE q₀.2, by rw [vertexCube_cubePoint]; simp [bentPlaque]⟩
  refine ⟨⟨?_, ?_⟩, ?_, ?_⟩
  · refine Subset.antisymm ?_ fun z hz => ⟨?_, hbox z hz⟩
    · rintro z ⟨hz, hzK⟩
      rcases h.points_cases v h' hup hangle hP hP' hfar hT hT' hz with
        ⟨x, τ, ⟨hτ, -⟩, a, ha, b, hb, e, rfl⟩ | ⟨hout, -⟩
      · rw [hfig]
        exact mem_iUnion.2 ⟨x, τ, ⟨hτ, not_lt.1 fun hlt => hfar ((C.legOrder c).symm x) τ hlt
          (h.curve_mem_of_legCurve_mem hzK)⟩, a, ha, b, hb, e, rfl⟩
      · exact absurd hzK hout
    · rw [hfig] at hz
      obtain ⟨x, τ, hτ, hrest⟩ := mem_iUnion.1 hz
      exact h.legRibbon_subset v hP hT x
        ⟨τ, ⟨hτ.1, by linarith [hτ.2, h.twelve_le_end x]⟩, hrest⟩
  · rw [hcoupon, couponFigure_bentShape v hT]
    ext w
    simp only [mem_singleton_iff]
    constructor
    · rintro ⟨⟨c', rfl⟩, _, ⟨q, rfl⟩, w', hw', he⟩
      by_cases hc : c' = c
      · subst hc
        rfl
      · have hb : bentPlaque D C η c P c' q ∈ closedBall (vertexPos D c) (r c) := by
          rw [← show vertexCube D C η c w' = bentPlaque D C η c P c' q from he]
          exact h.vertexCube_mem hw'
        exact absurd hb (disjoint_left.1 (h.fits.ball_disjoint c' c hc)
          (h.bentPlaque_mem hP c' q.2))
    · rintro rfl
      exact ⟨⟨c, rfl⟩, _, ⟨q₀, rfl⟩, hq₀⟩
  · intro z hz hzK
    rcases h.points_cases v h' hup hangle hP hP' hfar hT hT' hz with
      ⟨x, τ, ⟨hτ, hτ'⟩, a, ha, b, hb, e, rfl⟩ | ⟨-, h⟩
    · have hlt : 17 / 10 < τ := not_le.1 fun hle => hzK (hbox _ (hfig ▸
        mem_iUnion.2 ⟨x, τ, ⟨hτ, hle⟩, a, ha, b, hb, e, rfl⟩))
      have hev : legCurve D C' η c P' x =ᶠ[𝓝 τ] legCurve D C η c P x := by
        filter_upwards [eventually_gt_nhds hlt] with t ht
        simp only [legCurve, legSpeed, legLift, hup, hlate x t ht]
      refine h'.legRibbon_subset v hP' hT' x ⟨τ, ⟨(hstart _).trans hlt.le, ?_⟩, a, ha, b, hb, e,
        by rw [hev.self_of_nhds, hev.deriv_eq]⟩
      simpa [legSpeed, hup] using hτ'
    · exact h
  · intro w hw hdis
    rw [couponFigure_bentShape v hT']
    rw [couponFigure_bentShape v hT] at hw
    obtain ⟨c', rfl⟩ := hw
    refine ⟨c', Prod.ext (funext fun q => ?_) rfl⟩
    have hc : c' ≠ c := by
      rintro rfl
      exact disjoint_left.1 hdis (mem_range_self q₀) hq₀
    simp [bentPlaque, if_neg hc, resolvedPlaque, hup]

end BentFits

/-- **Pictures whose parts in the cube have the same value give the same value.** -/
theorem bentVal_eq_of_pictureFigure {δ δ' : ℝ} {r r' : Fin N.vertices → ℝ}
    (hB : BentFits D C η c δ r) (hB' : BentFits D C' η c δ' r') (hup : C'.up = C.up)
    (hangle : ∀ x, N.attach x ≠ .inr c → C'.angle x = C.angle x)
    (hP : P.IsGood (C.legDirection c)) (hP' : P'.IsGood (C'.legDirection c))
    (hfar : ∀ k s, 17 / 10 < s → P.curve k s + (5 / 8, 7 / 10) ∉ Icc (0 : ℝ × ℝ) 1)
    (hfar' : ∀ k s, 17 / 10 < s → P'.curve k s + (5 / 8, 7 / 10) ∉ Icc (0 : ℝ × ℝ) 1)
    (hlate : ∀ x : N.legs c, ∀ s, 17 / 10 < s →
      P'.curve ((C'.legOrder c).symm x) s = P.curve ((C.legOrder c).symm x) s)
    {X Y : Boundary (VectorCat R n v)} (hX : X.IsCentred) (hY : Y.IsCentred) (E E' : Diagram X Y)
    (hE : E.figure = pictureFigure v P (N.kind c))
    (hE' : E'.figure = pictureFigure v P' (N.kind c))
    (hval : E.presentedVal (VectorCat.isRibbon_twist v) hX hY =
      E'.presentedVal (VectorCat.isRibbon_twist v) hX hY) :
    bentVal v D C η c P 1 = bentVal v D C' η c P' 1 := by
  obtain ⟨T, hT⟩ := hB.exists_diagram v hP (μ := 1) ⟨zero_le_one, le_rfl⟩
  obtain ⟨T', hT'⟩ := hB'.exists_diagram v hP' (μ := 1) ⟨zero_le_one, le_rfl⟩
  rw [bentVal_eq v hT, bentVal_eq v hT']
  have hΦ : vertexCube D C' η c = vertexCube D C η c := by
    funext w
    simp [vertexCube, hup]
  obtain ⟨hin, hout, hout'⟩ := hB.cube_parts v hB' hup hangle hP hP' hfar
    (start_le_of_pictureFigure v hE' hP' hfar') hlate E hE hT hT'
  obtain ⟨hin', houtR, houtR'⟩ := hB'.cube_parts v hB hup.symm (fun x hx => (hangle x hx).symm)
    hP' hP hfar' (start_le_of_pictureFigure v hE hP hfar)
    (fun x s hs => (hlate x s hs).symm) E' hE' hT' hT
  rw [hΦ] at hin' houtR houtR'
  refine Diagram.presentedVal_eq_of_spaceCube (VectorCat.isRibbon_twist v)
    (contDiff_vertexCube (D := D) (C := C) (η := η) (c := c)) hB.vertexCube_injective.injOn
    (fun w hw => ?_) (fun w _ => hB.det_vertexCube w) Boundary.isCentred_empty
    (isCentred_topBoundary v N) hX hY ![T, T'] ![E, E'] ?_ ?_ ?_ hval
  · obtain ⟨h1, h2⟩ := (hB.fits.ball_subset c _ (hB.vertexCube_mem hw)).1
    exact ⟨h1, Ioo_subset_Icc_self h2⟩
  · exact Fin.forall_fin_two.2 ⟨hin, hin'⟩
  · exact Fin.forall_fin_two.2 ⟨Fin.forall_fin_two.2 ⟨fun z hz _ => hz, hout⟩,
      Fin.forall_fin_two.2 ⟨houtR, fun z hz _ => hz⟩⟩
  · exact Fin.forall_fin_two.2 ⟨Fin.forall_fin_two.2 ⟨fun z hz _ => hz, hout'⟩,
      Fin.forall_fin_two.2 ⟨houtR', fun z hz _ => hz⟩⟩

end Skein.SLnCounit

end
