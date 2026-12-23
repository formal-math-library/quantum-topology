/-
Isotopic ribbon diagrams without coupons have fixed-end isotopic framed tangles.
-/
import Canon.Lemmas.RibbonGraph.TangleBridge.FigureIsotopy

/-!
# Isotopies of diagrams and isotopies of their tangles

A map of space that carries a ribbon diagram without coupons onto a diagram, injectively and
fixing the complement of the open cube, carries every tangle of the first diagram to a tangle of
the second (`RibbonGraphB.Diagram.IsTangle.isCarriedBy`, `RibbonGraphB.Diagram.IsTangle.image`).
Hence an isotopy of diagrams is a fixed-end isotopy of their tangles
(`RibbonGraphB.Diagram.IsTangle.fixedEndIsotopic_of_isIsotopy`).

* `RibbonGraphB.boxConj`, `RibbonGraphB.boxConjFrame`: the conjugate of a map of the cube by the
  rotation into the box of tangles, and the rule that moves framing vectors by its derivative.
-/

open CategoryTheory MonoidalCategory Set
open scoped ContDiff Topology

universe v u

noncomputable section

namespace RibbonGraphB

/-- The conjugate of a map of the cube of ribbon diagrams by the rotation into the box of
tangles. -/
def boxConj (h : ℝ × ℝ × ℝ → ℝ × ℝ × ℝ) (p : ℝ × ℝ × ℝ) : ℝ × ℝ × ℝ :=
  toBox (h (ofBox p))

/-- The rule that moves a vector at a point of the box of tangles by the derivative of the
conjugate of a map of the cube of ribbon diagrams. -/
def boxConjFrame (h : ℝ × ℝ × ℝ → ℝ × ℝ × ℝ) (q : (ℝ × ℝ × ℝ) × (ℝ × ℝ × ℝ)) : ℝ × ℝ × ℝ :=
  toBoxL (fderiv ℝ h (ofBox q.1) (ofBoxL q.2))

/-- The conjugate of a map moves a rotated point as the map moves the point. -/
theorem boxConj_toBox (h : ℝ × ℝ × ℝ → ℝ × ℝ × ℝ) (p : ℝ × ℝ × ℝ) :
    boxConj h (toBox p) = toBox (h p) := by
  rw [boxConj, ofBox_toBox]

/-- The rule of a map moves a rotated vector as the derivative of the map moves the vector. -/
theorem boxConjFrame_toBox (h : ℝ × ℝ × ℝ → ℝ × ℝ × ℝ) (p v : ℝ × ℝ × ℝ) :
    boxConjFrame h (toBox p, toBoxL v) = toBoxL (fderiv ℝ h p v) := by
  rw [boxConjFrame, ofBox_toBox, ofBoxL_toBoxL]

/-- The conjugate of a smooth map is smooth. -/
theorem contDiff_boxConj {h : ℝ × ℝ × ℝ → ℝ × ℝ × ℝ} (hh : ContDiff ℝ ∞ h) :
    ContDiff ℝ ∞ (boxConj h) :=
  contDiff_toBox.comp (hh.comp contDiff_ofBox)

/-- The derivative of the conjugate of a map. -/
theorem fderiv_boxConj {h : ℝ × ℝ × ℝ → ℝ × ℝ × ℝ} (hh : Differentiable ℝ h)
    (p v : ℝ × ℝ × ℝ) : fderiv ℝ (boxConj h) p v = boxConjFrame h (p, v) := by
  have h1 : HasFDerivAt (boxConj h) (toBoxL.comp ((fderiv ℝ h (ofBox p)).comp ofBoxL)) p :=
    (hasFDerivAt_toBox _).comp p ((hh _).hasFDerivAt.comp p (hasFDerivAt_ofBox p))
  rw [h1.fderiv]
  rfl

/-- The rule of a smooth map is smooth in the point and the vector together. -/
theorem contDiff_boxConjFrame {h : ℝ × ℝ × ℝ → ℝ × ℝ × ℝ} (hh : ContDiff ℝ ∞ h) :
    ContDiff ℝ ∞ (boxConjFrame h) :=
  toBoxL.contDiff.comp
    ((((hh.fderiv_right (m := ∞) (by simp)).comp (contDiff_ofBox.comp contDiff_fst))).clm_apply
      (ofBoxL.contDiff.comp contDiff_snd))

/-- The conjugates of a jointly smooth family of maps are jointly smooth. -/
theorem contDiff_boxConj_family {H : ℝ → ℝ × ℝ × ℝ → ℝ × ℝ × ℝ}
    (hH : ContDiff ℝ ∞ fun z : ℝ × ℝ × ℝ × ℝ => H z.1 z.2) :
    ContDiff ℝ ∞ fun p : ℝ × (ℝ × ℝ × ℝ) => boxConj (H p.1) p.2 :=
  contDiff_toBox.comp (hH.comp (contDiff_fst.prodMk (contDiff_ofBox.comp contDiff_snd)))

/-- The rules of a jointly smooth family of maps are jointly smooth. -/
theorem contDiff_boxConjFrame_family {H : ℝ → ℝ × ℝ × ℝ → ℝ × ℝ × ℝ}
    (hH : ContDiff ℝ ∞ fun z : ℝ × ℝ × ℝ × ℝ => H z.1 z.2) :
    ContDiff ℝ ∞ fun p : ℝ × ((ℝ × ℝ × ℝ) × (ℝ × ℝ × ℝ)) => boxConjFrame (H p.1) p.2 :=
  toBoxL.contDiff.comp
    (FramedTangleB.contDiff_fderiv_stage hH contDiff_fst
      (contDiff_ofBox.comp (contDiff_fst.comp contDiff_snd))
      (ofBoxL.contDiff.comp (contDiff_snd.comp contDiff_snd)))

/-- The derivative of a smooth map that fixes the complement of the open cube is the identity at
the points of the bottom and top planes. -/
theorem fderiv_eq_id_of_face {h : ℝ × ℝ × ℝ → ℝ × ℝ × ℝ} (hh : ContDiff ℝ ∞ h)
    (hfix : ∀ p ∉ openCube, h p = p) {p : ℝ × ℝ × ℝ} (hp : p.2.2 ≤ 0 ∨ 1 ≤ p.2.2) :
    fderiv ℝ h p = ContinuousLinearMap.id ℝ (ℝ × ℝ × ℝ) := by
  have hc : Continuous (fderiv ℝ h) := hh.continuous_fderiv (by simp)
  have hclosed : IsClosed {p : ℝ × ℝ × ℝ | fderiv ℝ h p = ContinuousLinearMap.id ℝ (ℝ × ℝ × ℝ)} :=
    isClosed_eq hc continuous_const
  have hopen : IsOpenMap fun p : ℝ × ℝ × ℝ => p.2.2 := isOpenMap_snd.comp isOpenMap_snd
  have hcont : Continuous fun p : ℝ × ℝ × ℝ => p.2.2 := continuous_snd.snd
  have key : ∀ U : Set ℝ, IsOpen U → (∀ x ∈ U, x ∉ Ioo (0 : ℝ) 1) →
      (fun p : ℝ × ℝ × ℝ => p.2.2) ⁻¹' U ⊆
        {p : ℝ × ℝ × ℝ | fderiv ℝ h p = ContinuousLinearMap.id ℝ (ℝ × ℝ × ℝ)} := by
    intro U hU hU' q hq
    have hev : h =ᶠ[𝓝 q] id := by
      filter_upwards [(hU.preimage hcont).mem_nhds hq] with q' hq'
      exact hfix q' fun hq'' => hU' _ hq' hq''.2
    show fderiv ℝ h q = _
    rw [hev.fderiv_eq, fderiv_id]
  rcases hp with hp | hp
  · have e := hopen.preimage_closure_eq_closure_preimage hcont (Iio (0 : ℝ))
    rw [closure_Iio] at e
    have h1 : p ∈ (fun p : ℝ × ℝ × ℝ => p.2.2) ⁻¹' Iic (0 : ℝ) := hp
    rw [e] at h1
    exact closure_minimal (key _ isOpen_Iio fun x hx hx' => lt_irrefl _ (hx'.1.trans hx))
      hclosed h1
  · have e := hopen.preimage_closure_eq_closure_preimage hcont (Ioi (1 : ℝ))
    rw [closure_Ioi] at e
    have h1 : p ∈ (fun p : ℝ × ℝ × ℝ => p.2.2) ⁻¹' Ici (1 : ℝ) := hp
    rw [e] at h1
    exact closure_minimal (key _ isOpen_Ioi fun x hx hx' => lt_irrefl _ (hx'.2.trans hx))
      hclosed h1

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [RightRigidCategory C]

namespace Diagram

variable {A B : Boundary C}

/-- The tangent vector of a point of the figure does not vanish, and the framing vector is not
a multiple of it. -/
theorem ne_of_mem_figure (D : Diagram A B)
    {z : (ℝ × ℝ × ℝ) × (ℝ × ℝ × ℝ) × (ℝ × ℝ × ℝ) × C} (hz : z ∈ D.figure.1) :
    z.2.1 ≠ 0 ∧ ∀ r : ℝ, z.2.2.1 ≠ r • z.2.1 := by
  obtain ⟨r, s, hs, a, ha, b, hb, c, rfl⟩ := hz
  have hσ0 := outward_ne_zero (D.graph.dir r)
  refine ⟨smul_ne_zero (mul_ne_zero ha.ne' hσ0) (D.deriv_strand_ne_zero r hs), fun q hq => ?_⟩
  simp only [smul_smul] at hq
  refine D.framing_ne_smul_deriv r hs ((q * (a * outward (D.graph.dir r)) - c) / b) ?_
  have e : b • D.framing r s = (q * (a * outward (D.graph.dir r)) - c) • deriv (D.strand r) s := by
    rw [sub_smul]
    exact eq_sub_of_add_eq hq
  rw [div_eq_inv_mul, mul_smul, ← e, smul_smul, inv_mul_cancel₀ hb.ne', one_smul]

/-- A point of the figure of a diagram lies in the open cube or is a point of the bottom or of
the top of the diagram, on the bottom or top face. -/
theorem mem_openCube_or_of_mem_figure (D : Diagram A B)
    {z : (ℝ × ℝ × ℝ) × (ℝ × ℝ × ℝ) × (ℝ × ℝ × ℝ) × C} (hz : z ∈ D.figure.1) :
    z.1 ∈ openCube ∨ ∃ top, ∃ a ∈ (if top then B else A).pts, z.1 = (a.1.1, a.1.2, level top) := by
  obtain ⟨r, s, hs, a, ha, b, hb, c, rfl⟩ := hz
  by_cases h : ∀ e, D.graph.IsFree (r, e) → s ≠ level e
  · exact Or.inl (D.strand_mem_openCube r s hs h)
  · push Not at h
    obtain ⟨e, he, rfl⟩ := h
    obtain ⟨top, a, ha, -, -, h1, -⟩ := D.free_end (r, e) he
    exact Or.inr ⟨top, a, ha, h1⟩

/-- The points of a tangle of a diagram are the rotated points of the figure. -/
theorem IsTangle.exists_of_mem_carrier {D : Diagram A B} {a c : ℕ} {T : FramedTangleB a c}
    (hT : D.IsTangle T) {p : ℝ × ℝ × ℝ} (hp : p ∈ T.carrier) :
    ∃ z ∈ D.figure.1, toBox z.1 = p := by
  rw [← TangleB.image_fst_orientedCarrier, hT.2.2.1] at hp
  obtain ⟨_, ⟨z, hz, rfl⟩, rfl⟩ := hp
  exact ⟨z, hz, rfl⟩

/-- **A map that carries a diagram onto a diagram carries its tangles.** Let `h` be a smooth
map of space that fixes the complement of the open cube and is injective on the points of the
diagram `D`, and let the image of the figure of `D` under `h` be the figure of a diagram. Then
the conjugate of `h`, with the rule that moves framing vectors by its derivative, carries every
tangle of `D`. -/
theorem IsTangle.isCarriedBy {D E : Diagram A B} {a c : ℕ} {T : FramedTangleB a c}
    (hT : D.IsTangle T) {h : ℝ × ℝ × ℝ → ℝ × ℝ × ℝ} (hh : ContDiff ℝ ∞ h)
    (hfix : ∀ p ∉ openCube, h p = p) (hinj : InjOn h D.support)
    (hE : E.figure = D.figure.map h) : T.IsCarriedBy (boxConj h) (boxConjFrame h) := by
  have hd : Differentiable ℝ h := hh.differentiable (by simp)
  -- the image of a point of the figure of `D` is a point of the figure of `E`
  have himg : ∀ z ∈ D.figure.1,
      (h z.1, fderiv ℝ h z.1 z.2.1, fderiv ℝ h z.1 z.2.2.1, z.2.2.2) ∈ E.figure.1 := by
    intro z hz
    rw [hE]
    exact ⟨z, hz, rfl⟩
  -- the ends of the arcs are fixed, with the identity as derivative
  have hend : ∀ q ∈ TangleB.endLines T.width T.height,
      ¬ ofBox q ∈ openCube ∧ ((ofBox q).2.2 ≤ 0 ∨ 1 ≤ (ofBox q).2.2) := by
    rintro q ⟨-, -, -, hq | hq⟩
    · exact ⟨fun hc => lt_irrefl _ (hq ▸ hc.2.1 : (0 : ℝ) < 0), Or.inl hq.le⟩
    · have hq' : (ofBox q).2.2 = 1 := hq.trans hT.2.1
      exact ⟨fun hc => lt_irrefl _ (hq' ▸ hc.2.2 : (1 : ℝ) < 1), Or.inr hq'.ge⟩
  have hfixend : ∀ q ∈ TangleB.endLines T.width T.height, boxConj h q = q := by
    intro q hq
    rw [boxConj, hfix _ (hend q hq).1, toBox_ofBox]
  have hframeend : ∀ q ∈ TangleB.endLines T.width T.height,
      boxConjFrame h (q, (0, -1, 0)) = (0, -1, 0) := by
    intro q hq
    rw [boxConjFrame, fderiv_eq_id_of_face hh hfix (hend q hq).2]
    simp
  refine ⟨⟨contDiff_boxConj hh, ?_, ?_, ?_, fun i => hfixend _ (T.arc_zero_mem i),
    fun i => hfixend _ (T.arc_one_mem i)⟩, contDiff_boxConjFrame hh, ?_,
    fun i => hframeend _ (T.arc_zero_mem i), fun i => hframeend _ (T.arc_one_mem i)⟩
  · -- injective on the tangle
    intro p hp p' hp' e
    obtain ⟨z, hz, rfl⟩ := hT.exists_of_mem_carrier hp
    obtain ⟨z', hz', rfl⟩ := hT.exists_of_mem_carrier hp'
    rw [boxConj_toBox, boxConj_toBox] at e
    rw [hinj (D.fst_mem_support_of_mem_figure hz) (D.fst_mem_support_of_mem_figure hz')
      (toBox_injective e)]
  · -- no velocity is annihilated
    intro q hq
    rw [hT.2.2.1] at hq
    obtain ⟨z, hz, rfl⟩ := hq
    rw [fderiv_boxConj hd]
    show boxConjFrame h (toBox z.1, -toBoxL z.2.1) ≠ 0
    rw [← map_neg, boxConjFrame_toBox, map_neg, map_neg, neg_ne_zero]
    intro e
    exact (E.ne_of_mem_figure (himg z hz)).1 (toBoxL_injective (e.trans (map_zero toBoxL).symm))
  · -- the open box is kept
    intro p hp hbox
    obtain ⟨z, hz, rfl⟩ := hT.exists_of_mem_carrier hp
    rw [boxConj_toBox, hT.1, hT.2.1]
    rcases E.mem_openCube_or_of_mem_figure (himg z hz) with h1 | ⟨top, a, ha, h1⟩
    · exact toBox_mem_openBox h1
    · exfalso
      obtain ⟨b, -, hb⟩ := D.boundary_covered top a ha
      have hface : (a.1.1, a.1.2, level top) ∉ openCube := by
        rintro ⟨-, h2, h3⟩
        cases top
        · exact lt_irrefl _ h2
        · exact lt_irrefl _ h3
      have e : z.1 = D.strand b.1 (level b.2) := by
        refine hinj (D.fst_mem_support_of_mem_figure hz)
          (D.strand_mem_support b.1 (level_mem_Icc b.2)) ?_
        rw [hb, hfix _ hface]
        exact h1
      rw [hT.1, hT.2.1, e, hb] at hbox
      obtain ⟨-, -, -, -, h5, h6⟩ := hbox
      cases top
      · exact lt_irrefl _ h5
      · exact lt_irrefl _ h6
  · -- the framing stays nowhere tangent
    intro p ν v hν hv r
    obtain ⟨z, hz, e1⟩ := hT.2.2.2 _ hν
    rw [hT.2.2.1] at hv
    obtain ⟨z', hz', e2⟩ := hv
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj e1
    obtain ⟨e3, rfl⟩ := Prod.mk.inj e2
    have hzz' : z'.1 = z.1 := toBox_injective e3
    have hm := D.mem_figure_of_mem_of_mem hz' hz hzz'
    rw [fderiv_boxConj hd, boxConjFrame_toBox, ← e3, ← map_neg, boxConjFrame_toBox, map_neg,
      map_neg, smul_neg, ← neg_smul, ← map_smul, ← hzz']
    intro e
    exact (E.ne_of_mem_figure (himg _ hm)).2 (-r) (toBoxL_injective e)

/-- The image of a tangle of a diagram under a map that carries the diagram onto a diagram is a
tangle of that diagram. -/
theorem IsTangle.image {D E : Diagram A B} {a c : ℕ} {T : FramedTangleB a c}
    (hT : D.IsTangle T) {h : ℝ × ℝ × ℝ → ℝ × ℝ × ℝ} (hh : ContDiff ℝ ∞ h)
    (hfig : E.figure.1 = (D.figure.map h).1) (hc : T.IsCarriedBy (boxConj h) (boxConjFrame h)) :
    E.IsTangle hc.image := by
  have hd : Differentiable ℝ h := hh.differentiable (by simp)
  rw [Figure.map] at hfig
  refine ⟨hT.1, hT.2.1, ?_, ?_⟩
  · show hc.toTangleB.image.orientedCarrier = _
    rw [hc.toTangleB.orientedCarrier_image, hT.2.2.1, hfig, image_image, image_image]
    refine image_congr fun z _ => ?_
    simp only [boxConj_toBox, fderiv_boxConj hd]
    rw [← map_neg, boxConjFrame_toBox, map_neg, map_neg]
  · intro q hq
    rw [hc.framing_image] at hq
    obtain ⟨q₀, hq₀, rfl⟩ := hq
    obtain ⟨z, hz, rfl⟩ := hT.2.2.2 _ hq₀
    refine ⟨(h z.1, fderiv ℝ h z.1 z.2.1, fderiv ℝ h z.1 z.2.2.1, z.2.2.2), ?_, ?_⟩
    · rw [hfig]
      exact ⟨z, hz, rfl⟩
    · simp only [boxConj_toBox, boxConjFrame_toBox]

/-- **Isotopic diagrams have fixed-end isotopic tangles.** If `H` is an isotopy from the ribbon
diagram `D` to the ribbon diagram `D'`, every tangle of `D` is fixed-end isotopic to every
tangle of `D'` with the same numbers of components. -/
theorem IsTangle.fixedEndIsotopic_of_isIsotopy {D D' : Diagram A B}
    {H : ℝ → ℝ × ℝ × ℝ → ℝ × ℝ × ℝ} (hH : D.IsIsotopy H D') {a c : ℕ} {T T' : FramedTangleB a c}
    (hT : D.IsTangle T) (hT' : D'.IsTangle T') : T.FixedEndIsotopic T' := by
  obtain ⟨hsm, h0, ⟨K, -, hK, hKfix⟩, hstage, hfig⟩ := hH
  have hfix : ∀ t, ∀ p ∉ openCube, H t p = p := fun t p hp =>
    hKfix t p fun hp' => hp (interior_cube_subset_openCube (interior_mono hK hp'))
  have hc : ∀ u ∈ Icc (0 : ℝ) 1, T.IsCarriedBy (boxConj (H u)) (boxConjFrame (H u)) := by
    intro u hu
    obtain ⟨hinj, E, hE⟩ := hstage u hu
    exact hT.isCarriedBy (contDiff_slice hsm u) (hfix u) hinj hE
  have hid : H 0 = id := funext h0
  have h1 := FramedTangleB.fixedEndIsotopic_image T (contDiff_boxConj_family hsm)
    (contDiff_boxConjFrame_family hsm)
    (fun p _ => by rw [boxConj, h0, toBox_ofBox])
    (fun q _ => by rw [boxConjFrame, hid, fderiv_id]; simp) hc
  exact h1.trans ((hT.image (contDiff_slice hsm 1) (congrArg Prod.fst hfig :) _).fixedEndIsotopic hT')

/-- Isotopic diagrams have tangles with the same numbers of arcs and of closed curves. -/
theorem IsTangle.components_eq_of_isIsotopy {D D' : Diagram A B}
    {H : ℝ → ℝ × ℝ × ℝ → ℝ × ℝ × ℝ} (hH : D.IsIsotopy H D') {a c a' c' : ℕ}
    {T : FramedTangleB a c} {T' : FramedTangleB a' c'} (hT : D.IsTangle T)
    (hT' : D'.IsTangle T') : a = a' ∧ c = c' := by
  obtain ⟨hsm, h0, ⟨K, -, hK, hKfix⟩, hstage, hfig⟩ := hH
  have hfix : ∀ p ∉ openCube, H 1 p = p := fun p hp =>
    hKfix 1 p fun hp' => hp (interior_cube_subset_openCube (interior_mono hK hp'))
  obtain ⟨hinj, E, hE⟩ := hstage 1 ⟨zero_le_one, le_rfl⟩
  have hc := hT.isCarriedBy (contDiff_slice hsm 1) hfix hinj hE
  exact (hT.image (contDiff_slice hsm 1) (congrArg Prod.fst hfig :) hc).components_eq hT'

end Diagram

end RibbonGraphB

end
