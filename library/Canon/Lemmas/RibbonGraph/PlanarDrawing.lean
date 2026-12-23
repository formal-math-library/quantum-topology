/-
Ribbon diagrams drawn in the plane of the centres.
-/
import Canon.Lemmas.RibbonGraph.Diagrams
import Canon.Lemmas.RibbonGraph.MovingHomotopy

/-!
# Drawings in the plane of the centres

A coloured ribbon graph is drawn in the plane `x = 1 / 2` of the cube by plane curves for the
ribbons and, for the coupons, by squares with level bases: the second parameter of such a square
is the height, scaled, and the first moves along the level. If the curves are regular and meet
each other and the squares only as the graph says, the drawing is a ribbon diagram, all of whose
ribbons are framed towards the viewer, and the value of the diagram does not change when the
curves and the squares vary smoothly.

## Main definitions

* `RibbonGraphB.PlanarCurves`: the curves and squares.
* `RibbonGraphB.PlanarCurves.IsGood`: conditions under which they form a diagram between two
  centred objects.

## Main results

* `RibbonGraphB.PlanarCurves.IsGood.exists_diagram`: the diagram.
* `RibbonGraphB.PlanarCurves.presentedVal_eq_of_family`: invariance along smooth families.
-/

open CategoryTheory MonoidalCategory Set
open scoped ContDiff Topology

universe v u

noncomputable section

namespace RibbonGraphB

/-- Curves and squares with level bases in the plane, with the coordinates `(y, t)`, for the
ribbons and the coupons of a ribbon graph. -/
structure PlanarCurves (G : RibbonGraphB) where
  /-- The curves of the ribbons. -/
  curve : Fin G.ribbons → ℝ → ℝ × ℝ
  /-- The first coordinates of the squares. -/
  across : Fin G.coupons → ℝ × ℝ → ℝ
  /-- The levels of the bottom bases. -/
  low : Fin G.coupons → ℝ
  /-- The heights of the squares. -/
  high : Fin G.coupons → ℝ

namespace PlanarCurves

variable {G : RibbonGraphB} {C : Type u} [Category.{v} C] [MonoidalCategory C]
  [RightRigidCategory C]

/-- The point of the square of a coupon with the parameters `q`. -/
def square (P : PlanarCurves G) (c : Fin G.coupons) (q : ℝ × ℝ) : ℝ × ℝ :=
  (P.across c q, P.low c + P.high c * q.2)

/-- The curves and squares in the plane of the centres, framed towards the viewer. -/
def shape (P : PlanarCurves G) (col : G.Colouring C) : Shape C :=
  Shape.mk G col (fun r s => (1 / 2, P.curve r s)) (fun _ _ => (1, 0, 0))
    (fun c q => (1 / 2, P.square c q))

/-- The conditions under which the curves and squares form a ribbon diagram between `A` and `B` if
these are centred, see `IsGood.exists_diagram`: the graph has no annulus, curves and squares are
regular, meet only as the graph says and, but for the free ends, lie in the open square; the legs
leave their bases downwards from a bottom base and upwards from a top base; the free ends are
vertical, at the second coordinates of the points of `A` and `B`.  The first coordinates and the
framings of these points are not restricted here. -/
structure IsGood (P : PlanarCurves G) (col : G.Colouring C) (A B : Boundary C) : Prop where
  annular : ∀ r, G.annular r = false
  contDiff : ∀ r, ContDiff ℝ ∞ (P.curve r)
  regular : ∀ r, ∀ s ∈ Icc (0 : ℝ) 1, deriv (P.curve r) s ≠ 0
  injective : ∀ r r', ∀ s ∈ Icc (0 : ℝ) 1, ∀ s' ∈ Icc (0 : ℝ) 1,
    P.curve r s = P.curve r' s' → r = r' ∧ s = s'
  contDiff_across : ∀ c, ContDiff ℝ ∞ (P.across c)
  across_increases : ∀ c, ∀ q ∈ unitSquare, 0 < fderiv ℝ (P.across c) q (1, 0)
  high_pos : ∀ c, 0 < P.high c
  square_mem : ∀ c, ∀ q ∈ unitSquare, P.square c q ∈ openSquare
  square_injective : ∀ c c', ∀ q ∈ unitSquare, ∀ q' ∈ unitSquare,
    P.square c q = P.square c' q' → c = c'
  avoids : ∀ r c, ∀ s ∈ Icc (0 : ℝ) 1, ∀ q ∈ unitSquare, P.curve r s = P.square c q →
    ∃ e top, (r, e) ∈ G.legs c top ∧ s = level e ∧ q.2 = level top
  attached : ∀ c top, ∃ xs : List ℝ, xs.SortedLT ∧ (∀ x ∈ xs, x ∈ Ioo (0 : ℝ) 1) ∧
    List.Forall₂ (fun b x => P.curve b.1 (level b.2) = P.square c (x, level top) ∧
      0 < outward top * (-outward b.2 * (deriv (P.curve b.1) (level b.2)).2)) (G.legs c top) xs
  mem : ∀ r, ∀ s ∈ Icc (0 : ℝ) 1, (∀ e, G.IsFree (r, e) → s ≠ level e) →
    P.curve r s ∈ openSquare
  free : ∀ b, G.IsFree b → ∃ top, ∃ a ∈ (if top then B else A).pts,
    col.ribbon b.1 = a.2.2.1 ∧ a.2.2.2 = G.upward b top ∧
      P.curve b.1 (level b.2) = (a.1.2, level top) ∧
        ∀ᶠ s in 𝓝[Icc 0 1] (level b.2), (P.curve b.1 s).1 = a.1.2
  covered : ∀ top, ∀ a ∈ (if top then B else A).pts, ∃ b, G.IsFree b ∧
    P.curve b.1 (level b.2) = (a.1.2, level top)

/-- A point of the open square, in the plane of the centres, lies in the open cube. -/
theorem mk_mem_openCube {p : ℝ × ℝ} (h : p ∈ openSquare) :
    ((1 / 2 : ℝ), p) ∈ openCube := by
  obtain ⟨h1, h2⟩ := h
  exact ⟨⟨⟨by norm_num, by norm_num⟩, h1⟩, h2⟩

/-- A vector of the plane of the centres that is not zero and the vector towards the viewer are
independent. -/
theorem linearIndependent_inPlane {w : ℝ × ℝ} (hw : w ≠ 0) :
    LinearIndependent ℝ ![((0 : ℝ), w), ((1 : ℝ), (0 : ℝ), (0 : ℝ))] := by
  rw [LinearIndependent.pair_iff]
  intro s t h
  obtain ⟨h1, h2⟩ := Prod.mk.inj h
  simp at h1
  subst h1
  refine ⟨(smul_eq_zero.1 ?_).resolve_right hw, rfl⟩
  simpa using h2

/-- The velocity of a curve in the plane of the centres. -/
theorem deriv_inPlane {f : ℝ → ℝ × ℝ} (hf : ContDiff ℝ ∞ f) (s : ℝ) :
    deriv (fun s => ((1 / 2 : ℝ), f s)) s = (0, deriv f s) :=
  ((hasDerivAt_const s (1 / 2 : ℝ)).prodMk
    ((hf.differentiable (by simp)) s).hasDerivAt).deriv

/-- The derivative of a square with level bases. -/
theorem fderiv_square (P : PlanarCurves G) {c : Fin G.coupons}
    (h : ContDiff ℝ ∞ (P.across c)) (q w : ℝ × ℝ) :
    fderiv ℝ (fun q => ((1 / 2 : ℝ), P.square c q)) q w =
      (0, fderiv ℝ (P.across c) q w, P.high c * w.2) := by
  have h1 : HasFDerivAt (fun q => ((1 / 2 : ℝ), P.square c q))
      ((0 : ℝ × ℝ →L[ℝ] ℝ).prod ((fderiv ℝ (P.across c) q).prod
        (P.high c • ContinuousLinearMap.snd ℝ ℝ ℝ))) q :=
    (hasFDerivAt_const (1 / 2 : ℝ) q).prodMk (((h.differentiable (by simp)) q).hasFDerivAt.prodMk
      ((hasFDerivAt_snd.const_mul (P.high c)).const_add (P.low c)))
  rw [h1.fderiv]
  simp

variable {P : PlanarCurves G} {col : G.Colouring C} {A B : Boundary C}

/-- **The drawing is a ribbon diagram** between centred objects. -/
theorem IsGood.exists_diagram (h : P.IsGood col A B) (hA : A.IsCentred) (hB : B.IsCentred) :
    ∃ D : Diagram A B, D.shape = P.shape col := by
  have hcent : ∀ top : Bool, ∀ a ∈ (if top then B else A).pts, a.1.1 = 1 / 2 ∧ a.2.1 = (1, 0) := by
    intro top a ha
    cases top
    · exact hA a ha
    · exact hB a ha
  have hD := fun c => fderiv_square P (h.contDiff_across c)
  refine ⟨{
    graph := G
    colouring := col
    strand := fun r s => (1 / 2, P.curve r s)
    framing := fun _ _ => (1, 0, 0)
    plaque := fun c q => (1 / 2, P.square c q)
    boundary_covered := fun top a ha => ?_
    plaque_upward := fun c q _ => ?_
    strand_contDiff := fun r => contDiff_const.prodMk (h.contDiff r)
    framing_contDiff := fun _ => contDiff_const
    plaque_contDiff := fun c => contDiff_const.prodMk ((h.contDiff_across c).prodMk
      (contDiff_const.add (contDiff_const.mul contDiff_snd)))
    framing_independent := fun r s hs => ?_
    plaque_immersion := fun c q hq => ?_
    annular_periodic := fun r hr => by simp [h.annular r] at hr
    strand_injective := fun r r' s s' hs hs' e => ?_
    plaque_injective := fun c c' q q' hq hq' e => ?_
    strand_plaque := fun r c s q hs hq e => h.avoids r c s hs q hq (Prod.mk.inj e).2
    legs_attached := fun c top => ?_
    strand_mem_openCube := fun r s hs hf => mk_mem_openCube (h.mem r s hs hf)
    plaque_mem_openCube := fun c q hq => mk_mem_openCube (h.square_mem c q hq)
    free_end := fun b hb => ?_ }, rfl⟩
  · obtain ⟨b, hb, e⟩ := h.covered top a ha
    refine ⟨b, hb, ?_⟩
    rw [e, ← (hcent top a ha).1]
  · rw [hD]
    simpa using h.high_pos c
  · rw [deriv_inPlane (h.contDiff r)]
    exact linearIndependent_inPlane (h.regular r s hs)
  · refine (injective_iff_map_eq_zero _).2 fun w hw => ?_
    rw [hD] at hw
    obtain ⟨-, hw'⟩ := Prod.mk.inj hw
    obtain ⟨h1, h2⟩ := Prod.mk.inj hw'
    obtain ⟨a, b⟩ := w
    have hb : b = 0 := (mul_eq_zero.1 h2).resolve_left (h.high_pos c).ne'
    subst hb
    have e : ((a, 0) : ℝ × ℝ) = a • ((1 : ℝ), (0 : ℝ)) := by simp
    rw [e, map_smul, smul_eq_mul] at h1
    simp [(mul_eq_zero.1 h1).resolve_right (h.across_increases c q hq).ne']
  · obtain ⟨rfl, rfl⟩ := h.injective r r' s hs s' hs' (Prod.mk.inj e).2
    exact ⟨rfl, Or.inl rfl⟩
  · have e' := (Prod.mk.inj e).2
    obtain rfl := h.square_injective c c' q hq q' hq' e'
    obtain ⟨e1, e2⟩ := Prod.mk.inj e'
    have e2 : q.2 = q'.2 := mul_left_cancel₀ (h.high_pos c).ne' (add_left_cancel e2)
    refine ⟨rfl, Prod.ext ?_ e2⟩
    -- along a level the square moves strictly
    have hmono : StrictMonoOn (fun x => P.across c (x, q.2)) (Icc 0 1) := by
      have hline : ∀ x, HasDerivAt (fun x => P.across c (x, q.2))
          (fderiv ℝ (P.across c) (x, q.2) (1, 0)) x := fun x =>
        ((h.contDiff_across c).differentiable (by simp) _).hasFDerivAt.comp_hasDerivAt x
          ((hasDerivAt_id x).prodMk (hasDerivAt_const x q.2))
      refine strictMonoOn_of_deriv_pos (convex_Icc 0 1)
        (fun x _ => (hline x).continuousAt.continuousWithinAt) fun x hx => ?_
      rw [interior_Icc] at hx
      rw [(hline x).deriv]
      exact h.across_increases c _ ⟨⟨hx.1.le, hx.2.le⟩, hq.2⟩
    refine hmono.injOn hq.1 hq'.1 ?_
    show P.across c (q.1, q.2) = P.across c (q'.1, q.2)
    conv_rhs => rw [e2]
    exact e1
  · obtain ⟨xs, h1, h2, h3⟩ := h.attached c top
    refine ⟨xs, h1, h2, ?_⟩
    have h4 := List.forall₂_iff_get.1 h3
    refine List.forall₂_iff_get.2 ⟨h4.1, fun i hi hi' => ?_⟩
    obtain ⟨hpt, hout⟩ := h4.2 i hi hi'
    set b := (G.legs c top).get ⟨i, hi⟩
    set x := xs.get ⟨i, hi'⟩
    have hq : (x, level top) ∈ unitSquare := by
      refine ⟨⟨(h2 x (List.get_mem _ _)).1.le, (h2 x (List.get_mem _ _)).2.le⟩, ?_⟩
      cases top <;> simp [level]
    refine ⟨congrArg (Prod.mk (1 / 2 : ℝ)) hpt, ?_, ?_⟩
    · rw [deriv_inPlane (h.contDiff b.1), hD, hD]
      set d := deriv (P.curve b.1) (level b.2)
      set β := outward top * (-outward b.2 * d.2) / P.high c with hβ
      set g₁ := fderiv ℝ (P.across c) (x, level top) (1, 0)
      set g₂ := fderiv ℝ (P.across c) (x, level top) (0, 1)
      refine ⟨(-outward b.2 * d.1 - β * outward top * g₂) / g₁, β,
        div_pos hout (h.high_pos c), ?_⟩
      have hg : g₁ ≠ 0 := (h.across_increases c _ hq).ne'
      have hh := (h.high_pos c).ne'
      have hsq : ∀ e : Bool, outward e * outward e = 1 := fun e => by cases e <;> simp [outward]
      refine Prod.ext (by simp) (Prod.ext ?_ ?_)
      · simp
        field_simp
        ring
      · simp [hβ]
        field_simp
        linear_combination (outward b.2 * d.2) * hsq top
    · rw [hD, hD]
      simpa [det3] using mul_pos (h.across_increases c _ hq) (h.high_pos c)
  · obtain ⟨top, a, ha, hcol, hdir, hpt, hev⟩ := h.free b hb
    obtain ⟨h1, h2⟩ := hcent top a ha
    refine ⟨top, a, ha, hcol, hdir, ?_, ?_, ?_⟩
    · show ((1 / 2 : ℝ), P.curve b.1 (level b.2)) = _
      rw [hpt, h1]
    · rw [h2]
    · filter_upwards [hev] with s hs using ⟨h1.symm, hs, rfl⟩

variable [Preadditive C] [MonoidalPreadditive C] [BraidedCategory C] {θ : 𝟭 C ≅ 𝟭 C}

/-- **The value is constant along smooth families of drawings.** -/
theorem presentedVal_eq_of_family (hθ : TensorCat.IsRibbon θ) (P : ℝ → PlanarCurves G)
    (hcurve : ∀ r, ContDiff ℝ ∞ fun z : ℝ × ℝ => (P z.1).curve r z.2)
    (hacross : ∀ c, ContDiff ℝ ∞ fun z : ℝ × ℝ × ℝ => (P z.1).across c z.2)
    (hlow : ∀ c, ContDiff ℝ ∞ fun u => (P u).low c)
    (hhigh : ∀ c, ContDiff ℝ ∞ fun u => (P u).high c)
    (hP : ∀ u ∈ Icc (0 : ℝ) 1, (P u).IsGood col A B) (hA : A.IsCentred) (hB : B.IsCentred)
    {D D' : Diagram A B} (hD : D.shape = (P 0).shape col) (hD' : D'.shape = (P 1).shape col) :
    D.presentedVal hθ hA hB = D'.presentedVal hθ hA hB := by
  set c : ℝ → ℝ := smoothStep 0 1
  have hc : ∀ u, c u ∈ Icc (0 : ℝ) 1 := fun u =>
    ⟨smoothStep_nonneg _ _ _, smoothStep_le_one _ _ _⟩
  have hc0 : c 0 = 0 := smoothStep_of_le zero_lt_one le_rfl
  have hc1 : c 1 = 1 := smoothStep_of_ge zero_lt_one le_rfl
  have hcc : ContDiff ℝ ∞ c := contDiff_smoothStep 0 1
  let F : Diagram.Family A B univ :=
    { graph := G
      colouring := col
      strand := fun r z => (1 / 2, (P (c z.1)).curve r z.2)
      framing := fun _ _ => (1, 0, 0)
      plaque := fun k z => (1 / 2, (P (c z.1)).square k z.2)
      strand_contDiffOn := fun r => (contDiff_const.prodMk
        ((hcurve r).comp ((hcc.comp contDiff_fst).prodMk contDiff_snd))).contDiffOn
      framing_contDiffOn := fun _ => contDiffOn_const
      plaque_contDiffOn := fun k => by
        have h1 : ContDiff ℝ ∞ fun z : ℝ × ℝ × ℝ => c z.1 := hcc.comp contDiff_fst
        exact (contDiff_const.prodMk (((hacross k).comp (h1.prodMk contDiff_snd)).prodMk
          (((hlow k).comp h1).add (((hhigh k).comp h1).mul contDiff_snd.snd)))).contDiffOn
      exists_diagram := fun u _ => (hP _ (hc u)).exists_diagram hA hB }
  have e0 : D = F.diagram 0 (mem_univ _) := F.eq_diagram _ (hD.trans (by
    simp only [F, Diagram.Family.shapeAt, shape, hc0]))
  have e1 : D' = F.diagram 1 (mem_univ _) := F.eq_diagram _ (hD'.trans (by
    simp only [F, Diagram.Family.shapeAt, shape, hc1]))
  rw [e0, e1]
  exact Diagram.Family.presentedVal_eq hθ hA hB univ F isOpen_univ ordConnected_univ
    (fun r => (hP 0 (left_mem_Icc.2 zero_le_one)).annular r) 0 1 (mem_univ _) (mem_univ _)

end PlanarCurves

end RibbonGraphB

end
