/-
A diagram inserted in a box in which a diagram shows a row of straight ribbons.
-/
import Canon.Lemmas.RibbonGraph.RowArcs
import Canon.Lemmas.RibbonGraph.StraightLegs
import Canon.Lemmas.RibbonGraph.EvalLaws.InsertCoupon

/-!
# A diagram inserted in a row of straight ribbons

Where a diagram shows in a box the straight ribbons over the points of a boundary, and nothing
else, any diagram between two copies of this boundary takes their place in the box: the segments
are cut one after the other by upright squares, and the squares are replaced by the diagram.

## Main results

* `RibbonGraphB.Diagram.exists_insertRow`.
-/

open CategoryTheory MonoidalCategory Set Filter
open scoped ContDiff Topology

noncomputable section

universe v u

namespace RibbonGraphB.Diagram

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [RightRigidCategory C]
  {A B : Boundary C} {o : ℝ × ℝ × ℝ} {ε w : ℝ} {P : Boundary C}
  {Q : Set ((ℝ × ℝ) × (ℝ × ℝ) × C × Bool)}

namespace HasRow

/-- One more segment is cut. -/
theorem exists_cut {D : Diagram A B} (h : D.HasRow o ε w P Q)
    {a : (ℝ × ℝ) × (ℝ × ℝ) × C × Bool} (ha : a ∈ P.pts) (haQ : a ∉ Q) :
    ∃ D' : Diagram A B, D'.HasRow o ε w P (insert a Q) ∧
      D'.figure.1 = {z ∈ D.figure.1 | z.1 ∉ linePt o ε a '' Ioo 0 1} ∧
      ∃ f, D'.figure.2 = insert (unitSquare.domRestrict (rowSquare o ε w a), f) D.figure.2 := by
  obtain ⟨D₀, hf, r, hin, hout⟩ := h.exists_avoiding ha haQ
  have h₀ := h.congr hf
  obtain ⟨lo, hi, hlo, hlt, hhi, elo, ehi, hIcc, hIoo, honly⟩ := h₀.exists_arc ha haQ hin hout
  have hε := h.ε_pos
  set up := D₀.graph.dir r == a.2.2.2 with hup
  have hI : ∀ t ∈ Icc (0 : ℝ) 1, t ∈ Icc (-(1 / 2) : ℝ) (3 / 2) :=
    fun t ht => ⟨by linarith [ht.1], by linarith [ht.2]⟩
  have hmid : ∀ t, rowSquare o ε w a (1 / 2, t) = linePt o ε a t := fun t => by
    simp [rowSquare, linePt, (h.middle a ha).1]
  have hsq : ∀ q ∈ unitSquare, rowSquare o ε w a q ∈ boxMap o ε '' boxColumn := fun q hq =>
    mem_image_of_mem _ (closedCube_subset_boxColumn (h.square_mem_boxColumn ha hq))
  have hpt : ∀ t ∈ Icc lo hi, ∃ u ∈ Icc (0 : ℝ) 1, D₀.strand r t = linePt o ε a u := fun t ht => by
    obtain ⟨u, hu, e⟩ := hIcc ▸ mem_image_of_mem (D₀.strand r) ht
    exact ⟨u, hu, e.symm⟩
  have htangent : ∀ t ∈ Icc lo hi, ∀ x, ∃ α : ℝ, ∃ β > 0, deriv (D₀.strand r) t =
      α • fderiv ℝ (rowSquare o ε w a) x (1, 0) +
        (β * outward up) • fderiv ℝ (rowSquare o ε w a) x (0, 1) := by
    intro t ht x
    obtain ⟨u, hu, e⟩ := hpt t ht
    obtain ⟨h1, h2, h3⟩ := h₀.height_deriv_pos ha
      (fun _ => ⟨by linarith [ht.1], by linarith [ht.2]⟩) (hI u hu) e
    refine ⟨0, outward up * (deriv (D₀.strand r) t).2.2 / ε, div_pos h1 hε, ?_⟩
    rw [fderiv_rowSquare, fderiv_rowSquare, zero_smul, zero_add, smul_smul]
    have e' : outward up * (deriv (D₀.strand r) t).2.2 / ε * outward up * ε =
        (deriv (D₀.strand r) t).2.2 := by
      field_simp
      linear_combination (deriv (D₀.strand r) t).2.2 * outward_mul_self up
    rw [e']
    refine Prod.ext ?_ (Prod.ext ?_ ?_) <;> simp [h2, h3]
  have hfront : ∀ t ∈ Icc lo hi, ∀ x, 0 < det3 (fderiv ℝ (rowSquare o ε w a) x (1, 0))
      (fderiv ℝ (rowSquare o ε w a) x (0, 1)) (D₀.framing r t) := by
    intro t ht x
    obtain ⟨u, hu, e⟩ := hpt t ht
    have hs : D₀.graph.annular r = false → t ∈ Icc (0 : ℝ) 1 :=
      fun _ => ⟨by linarith [ht.1], by linarith [ht.2]⟩
    obtain ⟨-, -, -, -, -, -, -, -, β, hβ, κ, hfr⟩ :=
      h₀.exists_line hs (e ▸ linePt_mem ha (hI u hu))
    obtain ⟨-, h2, -⟩ := h₀.height_deriv_pos ha hs (hI u hu) e
    rw [fderiv_rowSquare, fderiv_rowSquare, hfr]
    simp [det3, h2]
    have := h.w_pos
    positivity
  have hlo' : lo ∈ Icc lo hi := left_mem_Icc.2 hlt.le
  have hhi' : hi ∈ Icc lo hi := right_mem_Icc.2 hlt.le
  let X : D₀.Cut :=
    { r := r
      lo := lo
      hi := hi
      up := up
      square := rowSquare o ε w a
      xin := 1 / 2
      xout := 1 / 2
      lo_pos := hlo
      lo_lt_hi := hlt
      hi_lt_one := hhi
      square_contDiff := contDiff_rowSquare o ε w a
      square_upward := fun x _ => by
        rw [fderiv_rowSquare]
        simpa using hε
      square_immersion := fun x _ u v huv => by
        rw [fderiv_rowSquare, fderiv_rowSquare] at huv
        have := smul_right_injective _ hε.ne' huv
        simp only [Prod.mk.injEq, true_and] at this
        exact Prod.ext (mul_left_cancel₀ h.w_pos.ne' this.1) this.2
      square_injOn := fun u _ v _ huv => by
        have e := boxMap_injective hε.ne' huv
        simp only [Prod.mk.injEq, true_and] at e
        exact Prod.ext (by
          have := mul_left_cancel₀ h.w_pos.ne' (add_left_cancel e.1)
          linarith) e.2
      square_mem_openCube := fun x hx => h.mem_openCube _
        (closedCube_subset_boxColumn (h.square_mem_boxColumn ha hx))
      square_ne_plaque := fun x hx c y hy he => by
        obtain ⟨b, hb, e⟩ := h₀.coupons _ ⟨c, rfl⟩ ⟨y, hy⟩ (by
          show D₀.plaque c y ∈ _
          rw [← he]
          exact hsq x hx)
        have e' : D₀.plaque c y = rowSquare o ε w b y := congrFun e ⟨y, hy⟩
        have he' := boxMap_injective hε.ne' (he.trans e')
        simp only [Prod.mk.injEq, true_and] at he'
        have hne : a ≠ b := fun h' => haQ (h' ▸ hb)
        have h1 := h.apart a ha b (h.subset hb) hne
        have h2 : |a.1.2 - b.1.2| ≤ w := by
          rw [abs_le]
          have := h.w_pos
          constructor <;> nlinarith [he'.1, hx.1.1, hx.1.2, hy.1.1, hy.1.2]
        linarith
      xin_mem := by norm_num
      xout_mem := by norm_num
      square_entry := by rw [hmid, elo]
      square_exit := by rw [hmid, ehi]
      arc_subset := fun t ht => by
        obtain ⟨u, hu, e⟩ := hpt t ht
        exact ⟨(1 / 2, u), ⟨by norm_num, hu⟩, by rw [hmid, e]⟩
      meets := fun x hx r' s hs he => by
        obtain ⟨b, hb, u, -, -, e, -⟩ := h₀.exists_line (fun _ => hs) (he ▸ hsq x hx)
        obtain ⟨rfl, rfl⟩ := h₀.rowSquare_eq_linePt ha hb hx (he.symm.trans e)
        exact honly r' s hs ⟨u, hx.2, e.symm⟩
      tangent_lo := htangent lo hlo' _
      tangent_hi := htangent hi hhi' _
      front_lo := hfront lo hlo' _
      front_hi := hfront hi hhi' _ }
  have h1 : X.diagram.figure.1 = {z ∈ D.figure.1 | z.1 ∉ linePt o ε a '' Ioo 0 1} := by
    rw [X.figure_diagram_fst, hf, ← hIoo]
  have h2 : X.diagram.figure.2 =
      insert (unitSquare.domRestrict (rowSquare o ε w a), Arrow.mk (𝟙 X.obj)) D.figure.2 := by
    rw [X.figure_diagram_snd, hf]
  refine ⟨X.diagram, ⟨h.ε_pos, h.w_pos, h.middle, h.margin, h.apart,
    insert_subset ha h.subset, h.mem_openCube, fun b hb => ?_, fun x hx q hq => ?_,
    fun z => ?_⟩, h1, _, h2⟩
  · rw [h2]
    rcases hb with rfl | hb
    · exact ⟨_, mem_insert _ _, rfl⟩
    · obtain ⟨x, hx, e⟩ := h.squares b hb
      exact ⟨x, mem_insert_of_mem _ hx, e⟩
  · rw [h2] at hx
    rcases hx with rfl | hx
    · exact ⟨a, mem_insert _ _, rfl⟩
    · obtain ⟨b, hb, e⟩ := h.coupons x hx q hq
      exact ⟨b, mem_insert_of_mem _ hb, e⟩
  · rw [h1]
    constructor
    · rintro ⟨⟨hz, hza⟩, hzc⟩
      obtain ⟨b, hb, t, ht, htQ, hrest⟩ := (h.ribbons z).1 ⟨hz, hzc⟩
      refine ⟨b, hb, t, ht, ?_, hrest⟩
      rintro (rfl | hbQ) htI
      · obtain ⟨x, -, y, -, k, rfl⟩ := hrest
        exact hza ⟨t, htI, rfl⟩
      · exact htQ hbQ htI
    · rintro ⟨b, hb, t, ht, htQ, hrest⟩
      obtain ⟨hz, hzc⟩ := (h.ribbons z).2
        ⟨b, hb, t, ht, fun hbQ => htQ (mem_insert_of_mem _ hbQ), hrest⟩
      refine ⟨⟨hz, ?_⟩, hzc⟩
      rintro ⟨u, hu, e⟩
      obtain ⟨x, -, y, -, k, rfl⟩ := hrest
      obtain ⟨rfl, rfl⟩ := h.linePt_inj ha hb e
      exact htQ (mem_insert _ _) hu

/-- All segments are cut. -/
theorem exists_cut_all {D : Diagram A B} (h : D.HasRow o ε w P ∅) :
    ∃ D' : Diagram A B, D'.HasRow o ε w P P.pts ∧
      D'.figure.1 = {z ∈ D.figure.1 | ∀ a ∈ P.pts, z.1 ∉ linePt o ε a '' Ioo 0 1} ∧
      {x ∈ D'.figure.2 | ∀ a ∈ P.pts, x.1 ≠ unitSquare.domRestrict (rowSquare o ε w a)} =
        D.figure.2 := by
  suffices key : ∀ Q : Set ((ℝ × ℝ) × (ℝ × ℝ) × C × Bool), Q.Finite → Q ⊆ P.pts →
      ∃ D' : Diagram A B, D'.HasRow o ε w P Q ∧
        D'.figure.1 = {z ∈ D.figure.1 | ∀ a ∈ Q, z.1 ∉ linePt o ε a '' Ioo 0 1} ∧
        {x ∈ D'.figure.2 | ∀ a ∈ Q, x.1 ≠ unitSquare.domRestrict (rowSquare o ε w a)} =
          D.figure.2 from key _ P.finite subset_rfl
  intro Q hQ
  refine Set.Finite.induction_on (motive := fun Q _ => Q ⊆ P.pts → ∃ D' : Diagram A B,
    D'.HasRow o ε w P Q ∧
      D'.figure.1 = {z ∈ D.figure.1 | ∀ a ∈ Q, z.1 ∉ linePt o ε a '' Ioo 0 1} ∧
      {x ∈ D'.figure.2 | ∀ a ∈ Q, x.1 ≠ unitSquare.domRestrict (rowSquare o ε w a)} =
        D.figure.2) Q hQ (fun _ => ⟨D, h, by simp, by simp⟩) ?_
  intro a Q haQ _ ih hsub
  obtain ⟨D₁, h₁, e1, e2⟩ := ih ((subset_insert a Q).trans hsub)
  obtain ⟨D₂, h₂, f1, f, f2⟩ := h₁.exists_cut (hsub (mem_insert a Q)) haQ
  refine ⟨D₂, h₂, ?_, ?_⟩
  · rw [f1, e1]
    ext z
    simp only [mem_ofPred_eq, forall_mem_insert]
    tauto
  · rw [← e2, f2]
    refine Set.ext fun x => ⟨fun hx => ?_, fun hx => ⟨Or.inr hx.1, fun b hb e => ?_⟩⟩
    · exact ⟨hx.1.resolve_left fun e => hx.2 a (mem_insert a Q) (by rw [e]),
        fun b hb => hx.2 b (mem_insert_of_mem a hb)⟩
    · rcases hb with rfl | hb
      · have hq : ((1 / 2 : ℝ), (1 / 2 : ℝ)) ∈ unitSquare := by norm_num [unitSquare]
        obtain ⟨c, hc, ec⟩ := h₁.coupons x hx.1 ⟨_, hq⟩ (by
          rw [congrFun e ⟨_, hq⟩]
          exact mem_image_of_mem _
            (closedCube_subset_boxColumn (h.square_mem_boxColumn (hsub (mem_insert b Q)) hq)))
        exact hx.2 c hc ec
      · exact hx.2 b hb e

end HasRow

/-- The legs of the squares of a fully cut row, straight outside the box. -/
theorem HasRow.exists_straight_legs {D : Diagram A B} (h : D.HasRow o ε w P P.pts) :
    ∃ D' : Diagram A B, D'.figure = D.figure ∧
      ∀ c, (∃ a ∈ P.pts, unitSquare.domRestrict (D'.plaque c) =
          unitSquare.domRestrict (rowSquare o ε w a)) →
        ∀ side, ∀ b ∈ D'.graph.legs c side, ∃ a ∈ P.pts, D'.EntersBox o ε b side a := by
  classical
  have hε := h.ε_pos
  let S : Set (Fin D.graph.ribbons × Bool) := {b | ∃ c, (∃ a ∈ P.pts,
    unitSquare.domRestrict (D.plaque c) = unitSquare.domRestrict (rowSquare o ε w a)) ∧
      ∃ side, b ∈ D.graph.legs c side}
  have hS : ∀ b ∈ S, ∃ (side : Bool) (p : ℝ × ℝ), (∃ a ∈ P.pts, a.1 = p ∧
      D.strand b.1 (level b.2) = linePt o ε a (level side)) ∧
      (∃ β > (0 : ℝ), (-outward b.2 • deriv (D.strand b.1) (level b.2)).2.2 = β * outward side) ∧
      ∀ c side', b ∈ D.graph.legs c side' → side' = side := by
    rintro b ⟨c, ⟨a, ha, hca⟩, side, hb⟩
    obtain ⟨xs, -, hxs, hall⟩ := D.legs_attached c side
    obtain ⟨i, hi⟩ := List.get_of_mem hb
    have hi' : i.1 < xs.length := hall.length_eq ▸ i.2
    have hleg := hall.get i.2 hi'
    rw [show (D.graph.legs c side).get ⟨i.1, i.2⟩ = b from hi] at hleg
    set x := xs.get ⟨i.1, hi'⟩
    have hq : (x, level side) ∈ unitSquare :=
      ⟨Ioo_subset_Icc_self (hxs _ (List.get_mem _ _)), level_mem_Icc side⟩
    have e := hleg.1.trans (congrFun hca ⟨_, hq⟩)
    obtain ⟨a', ha', t, -, -, e', -⟩ := h.exists_line (fun _ => level_mem_Icc b.2) (by
      rw [e]
      exact mem_image_of_mem _
        (closedCube_subset_boxColumn (h.square_mem_boxColumn ha hq)))
    obtain ⟨rfl, hqe⟩ := h.rowSquare_eq_linePt ha ha' hq (e.symm.trans e')
    obtain ⟨-, rfl⟩ := Prod.mk.inj hqe
    refine ⟨side, a.1, ⟨a, ha, rfl, e'⟩, ?_, fun c' side' hb' => ?_⟩
    · obtain ⟨α, β, hβ, hd⟩ := hleg.2.1
      have hU : UniqueDiffWithinAt ℝ unitSquare (x, level side) :=
        (UniqueDiffOn.prod uniqueDiffOn_Icc_zero_one uniqueDiffOn_Icc_zero_one) _ hq
      have hpl := fderivWithin_congr (f := rowSquare o ε w a) (f₁ := D.plaque c)
        (fun z hz => congrFun hca ⟨z, hz⟩) (congrFun hca ⟨_, hq⟩) (𝕜 := ℝ)
      rw [((D.plaque_contDiff c).differentiable (by simp) _).fderivWithin hU,
        ((contDiff_rowSquare o ε w a).differentiable (by simp) _).fderivWithin hU] at hpl
      rw [hpl, fderiv_rowSquare, fderiv_rowSquare] at hd
      refine ⟨β * ε, mul_pos hβ hε, ?_⟩
      rw [hd]
      simp
      ring
    · by_contra hne
      exact D.graph.legs_disjoint c' side' c side (fun h' => hne (congrArg Prod.snd h')) hb' hb
  choose! side pos hpos hdir hside using hS
  have hann : ∀ b ∈ S, D.graph.annular b.1 = false ∧ ¬D.graph.IsFree b := by
    rintro b ⟨c, -, sd, hb⟩
    refine ⟨?_, fun h' => h'.2 c sd hb⟩
    by_contra h'
    exact D.graph.annular_not_leg b.1 b.2 c sd (by simpa using h') hb
  have hI : ∀ top, level top ∈ Icc (-(1 / 2) : ℝ) (3 / 2) := fun top => by
    cases top <;> norm_num [level]
  have hcol : ∀ b ∈ S, ∃ a ∈ P.pts, a.1 = pos b ∧
      D.colouring.ribbon b.1 = a.2.2.1 ∧ a.2.2.2 = D.graph.upward b (!side b) := by
    intro b hb
    obtain ⟨a, ha, hap, hlev⟩ := hpos b hb
    obtain ⟨a', ha', t, -, -, e, hc, ⟨x, hx, hd⟩, -⟩ := h.exists_line (fun _ => level_mem_Icc b.2)
      (hlev ▸ linePt_mem ha (hI _))
    obtain ⟨rfl, -⟩ := h.linePt_inj ha' ha (e.symm.trans hlev)
    refine ⟨a', ha, hap, hc, ?_⟩
    obtain ⟨β, hβ, hb2⟩ := hdir b hb
    have hz := congrArg (fun v => v.2.2) hd
    simp only [Prod.smul_snd, smul_eq_mul] at hz hb2
    generalize (deriv (D.strand b.1) (level b.2)).2.2 = v at hz hb2
    show _ = ((b.2 == D.graph.dir b.1) == !side b)
    cases h1 : D.graph.dir b.1 <;> cases h2 : b.2 <;> cases h3 : side b <;>
      cases h4 : a'.2.2.2 <;> simp [h1, h2, h3, h4, outward] at hz hb2 ⊢ <;> linarith
  have hend : ∀ b ∈ S, D.EndsOutside o ε b (side b) (pos b) := by
    intro b hb
    obtain ⟨a, ha, hap, hlev⟩ := hpos b hb
    rw [← hap]
    refine ⟨hlev, ?_⟩
    set g : ℝ → ℝ × ℝ × ℝ := fun t => boxInv o ε (D.strand b.1 (fromEnd b.2 t)) with hg
    have hgc : Continuous g :=
      (((D.strand_contDiff b.1).continuous.comp (continuous_fromEnd b.2)).sub
        continuous_const).const_smul ε⁻¹
    have hg0 : g 0 = (a.1.1, a.1.2, level (side b)) := by
      simp only [hg, fromEnd_zero, hlev, linePt, boxInv_boxMap hε.ne']
    have hsq : ∀ᶠ t in 𝓝 (0 : ℝ), ((g t).1, (g t).2.1) ∈ openSquare :=
      (hgc.fst.prodMk hgc.snd.fst).continuousAt.eventually_mem
        ((isOpen_Ioo.prod isOpen_Ioo).mem_nhds (by rw [hg0]; exact P.mem_openSquare _ ha))
    have hy0 : ∀ᶠ t in 𝓝 (0 : ℝ), |(g t).2.1 - a.1.2| < w :=
      ((hgc.snd.fst.sub continuous_const).abs).continuousAt.eventually_lt continuousAt_const
        (by simp only [Pi.sub_apply, hg0]; simpa using h.w_pos)
    have hz0 : ∀ᶠ t in 𝓝 (0 : ℝ), |(g t).2.2 - level (side b)| < 1 / 2 :=
      ((hgc.snd.snd.sub continuous_const).abs).continuousAt.eventually_lt continuousAt_const
        (by simp only [Pi.sub_apply, hg0]; norm_num)
    filter_upwards [self_mem_nhdsWithin, nhdsWithin_le_nhds hsq, nhdsWithin_le_nhds hz0,
      nhdsWithin_le_nhds hy0,
      nhdsWithin_le_nhds (Ioi_mem_nhds (neg_one_lt_zero (R := ℝ)))] with t ht0 hts htz hty ht1
    have hts' : fromEnd b.2 t ∈ Icc (0 : ℝ) 1 := fromEnd_mem ⟨le_of_lt ht1, ht0⟩
    rw [abs_lt] at htz
    obtain ⟨a', ha', u, -, hQ, e, -, -, β, hβ, κ, hfr⟩ := h.exists_line (fun _ => hts')
      ⟨g t, ⟨⟨Ioo_subset_Icc_self hts.1, Ioo_subset_Icc_self hts.2⟩,
        by constructor <;> cases hs : side b <;> simp [hs, level] at htz ⊢ <;>
          linarith [htz.1, htz.2]⟩,
        by simp only [hg]; rw [boxMap_boxInv hε.ne']⟩
    have hgt : g t = (a'.1.1, a'.1.2, u) := by
      simp only [hg, e, linePt, boxInv_boxMap hε.ne']
    obtain rfl : a' = a := by
      by_contra hne
      have h1 := h.apart a' ha' a ha hne
      rw [hgt] at hty
      exact absurd (h1.trans hty) (lt_irrefl _)
    show (g t).1 = _ ∧ (g t).2.1 = _ ∧ (t < 0 → 0 < _ * ((g t).2.2 - _)) ∧ _
    rw [hgt] at htz ⊢
    refine ⟨rfl, rfl, fun htneg => ?_, β / ε, div_pos hβ hε, κ, ?_⟩
    · have hne : u ≠ level (side b) := fun hu => by
        obtain ⟨-, h4 | ⟨h4, -⟩⟩ := D.strand_injective _ _ _ _ hts' (level_mem_Icc _)
          (e.trans (hu ▸ hlev.symm))
        · have := congrArg (toEnd b.2) h4
          rw [toEnd_fromEnd, toEnd_level] at this
          exact htneg.ne this
        · rw [(hann b hb).1] at h4
          exact Bool.false_ne_true h4
      have hu' := hQ ha
      rw [mem_Ioo, not_and_or, not_lt, not_lt] at hu'
      rcases lt_or_gt_of_ne hne with hu'' | hu'' <;> rcases hu' with hu' | hu' <;>
        cases hs : side b <;> simp [hs, level, outward] at hu'' htz ⊢ <;> linarith
    · rw [hfr, smul_smul, div_mul_cancel₀ _ hε.ne']
  obtain ⟨R, Q₁, Q, hQfig, hQ⟩ := exists_enters hε S side pos hann hend
  refine ⟨Q.diagram, hQfig, fun c hc sd b hb => ?_⟩
  have hbS : b ∈ S := ⟨c, hc, sd, hb⟩
  obtain ⟨a, ha, hap, hc', hup⟩ := hcol b hbS
  exact ⟨a, ha, hside b hbS c sd hb ▸ hQ b hbS a hap (h.middle a ha).2 hc'.symm hup⟩

/-- The figure of a diagram between boundaries, carried into a box in which a diagram shows a
row, takes the place of what the diagram shows in the open box. -/
theorem exists_insertRow {D : Diagram A B} (h : D.HasRow o ε w P ∅) (F : Diagram P P) :
    ∃ D' : Diagram A B,
      D'.figure.1 = {z ∈ D.figure.1 | z.1 ∉ boxMap o ε '' openCube} ∪
        (F.figure.map (boxMap o ε)).1 ∧
      D'.figure.2 = D.figure.2 ∪ (F.figure.map (boxMap o ε)).2 := by
  classical
  have hε := h.ε_pos
  obtain ⟨D₁, h₁, e1, e2⟩ := h.exists_cut_all
  obtain ⟨D₂, hf, hlegs⟩ := h₁.exists_straight_legs
  have h₂ := h₁.congr hf
  obtain ⟨F', hF', hFs⟩ := F.exists_isStraight
  let K₀ : Set (Fin D₂.graph.coupons) := {c | ∃ a ∈ P.pts,
    unitSquare.domRestrict (D₂.plaque c) = unitSquare.domRestrict (rowSquare o ε w a)}
  -- a point of a face of the box is the middle of a base of a square
  have hface : ∀ a ∈ P.pts, ∀ r : Fin D₂.graph.ribbons, ∀ s ∈ Icc (0 : ℝ) 1, ∀ top,
      D₂.strand r s = linePt o ε a (level top) →
        ∃ c ∈ K₀, ∃ e, s = level e ∧ (r, e) ∈ D₂.graph.legs c top := by
    intro a ha r s hs top hst
    obtain ⟨x, hx, hxe⟩ := h₂.squares a ha
    obtain ⟨c, rfl⟩ := hx
    have hq : ((1 / 2 : ℝ), level top) ∈ unitSquare := ⟨by norm_num, level_mem_Icc top⟩
    have hp : D₂.plaque c (1 / 2, level top) = linePt o ε a (level top) :=
      (congrFun hxe ⟨_, hq⟩).trans (by simp [rowSquare, linePt, (h.middle a ha).1])
    obtain ⟨e, sd, hleg, hse, hl⟩ := D₂.strand_plaque r c s _ hs hq (hst.trans hp.symm)
    obtain rfl : top = sd := level_injective hl
    exact ⟨c, ⟨a, ha, hxe⟩, e, hse, hleg⟩
  have hmeet : ∀ r : Fin D₂.graph.ribbons, ∀ s ∈ Icc (0 : ℝ) 1, ∀ p ∈ closedCube,
      D₂.strand r s = boxMap o ε p →
        ∃ a ∈ P.pts, ∃ top, D₂.strand r s = linePt o ε a (level top) := by
    intro r s hs p hp he
    obtain ⟨a, ha, t, -, hQ, e, -⟩ := h₂.exists_line (fun _ => hs)
      (by rw [he]; exact mem_image_of_mem _ (closedCube_subset_boxColumn hp))
    have hpt := boxMap_injective hε.ne' (he.symm.trans e)
    subst hpt
    have hQ' := hQ ha
    rw [mem_Ioo, not_and_or, not_lt, not_lt] at hQ'
    rcases hQ' with ht | ht
    · exact ⟨a, ha, false, by rw [e, show t = level false from le_antisymm ht hp.2.1]⟩
    · exact ⟨a, ha, true, by rw [e, show t = level true from le_antisymm hp.2.2 ht]⟩
  let Y : Replace.Data D₂ F' :=
    { o := o
      ε := ε
      R₀ := ∅
      K₀ := K₀
      ε_pos := hε
      straight := hFs
      mem_openCube := fun p hp => h.mem_openCube p (closedCube_subset_boxColumn hp)
      legs_kept := fun _ _ _ _ _ => notMem_empty _
      not_free := fun _ h => absurd h (notMem_empty _)
      enters := fun b _ hb => by
        obtain ⟨c, hc, sd, hb⟩ := hb
        obtain ⟨a, ha, hEn⟩ := hlegs c hc sd b hb
        exact ⟨sd, a, by cases sd <;> exact ha, hEn⟩
      covered := fun top a ha => by
        have ha' : a ∈ P.pts := by cases top <;> exact ha
        obtain ⟨r, s, hs, hst⟩ := h₂.exists_strand_eq ha'
          (t := level top) (by cases top <;> norm_num [level])
          (fun _ => by cases top <;> simp [level])
        obtain ⟨c, hc, e, rfl, hleg⟩ := hface a ha' r s hs top hst
        refine ⟨(r, e), notMem_empty _, ⟨c, hc, top, hleg⟩, ?_⟩
        obtain ⟨a', ha'', hEn⟩ := hlegs c hc top _ hleg
        obtain ⟨rfl, -⟩ := h₂.linePt_inj ha'' ha' (hEn.strand_level.symm.trans hst)
        exact hEn
      strand_meets := fun r _ s hs p hp he => by
        obtain ⟨a, ha, top, hst⟩ := hmeet r s hs p hp he
        obtain ⟨c, hc, e, hse, hleg⟩ := hface a ha r s hs top hst
        exact ⟨e, hse, c, hc, top, hleg⟩
      plaque_misses := fun c hc q hq p hp he => hc (h₂.coupons _ ⟨c, rfl⟩ ⟨q, hq⟩
        (he ▸ mem_image_of_mem _ (closedCube_subset_boxColumn hp) :
          D₂.plaque c q ∈ boxMap o ε '' boxColumn)) }
  obtain ⟨D', hD'⟩ := exists_replace Y
  refine ⟨D', ?_, ?_⟩
  · rw [hD']
    show (D₂.partFigure (∅ : Set _)ᶜ K₀ᶜ).1 ∪ (F'.figure.map (boxMap o ε)).1 = _
    rw [hF']
    congr 1
    have hpart : (D₂.partFigure (∅ : Set _)ᶜ K₀ᶜ).1 = D₂.figure.1 := by
      ext z
      exact ⟨fun ⟨r', _, h⟩ => ⟨r', h⟩, fun ⟨r', h⟩ => ⟨r', notMem_empty r', h⟩⟩
    rw [hpart, hf, e1]
    ext z
    simp only [mem_ofPred_eq, and_congr_right_iff]
    intro hz
    refine ⟨fun hall hzc => ?_, fun hzc a ha hza => hzc ?_⟩
    · obtain ⟨p, hp, hpz⟩ := hzc
      obtain ⟨a, ha, t, -, -, x, -, y, -, k, rfl⟩ := (h.ribbons z).1 ⟨hz, p,
        closedCube_subset_boxColumn (Replace.openCube_subset_closedCube hp), hpz⟩
      have hpt := boxMap_injective hε.ne' hpz
      subst hpt
      exact hall a ha ⟨t, hp.2, rfl⟩
    · obtain ⟨t, ht, e⟩ := hza
      exact ⟨_, ⟨⟨(P.mem_openSquare a ha).1, (P.mem_openSquare a ha).2⟩, ht⟩, e⟩
  · rw [hD']
    show (D₂.partFigure (∅ : Set _)ᶜ K₀ᶜ).2 ∪ (F'.figure.map (boxMap o ε)).2 = _
    rw [hF', ← e2, ← hf]
    congr 1
    ext x
    constructor
    · rintro ⟨c, hc, rfl⟩
      exact ⟨⟨c, rfl⟩, fun a ha e => hc ⟨a, ha, e⟩⟩
    · rintro ⟨⟨c, rfl⟩, hx⟩
      exact ⟨c, fun ⟨a, ha, e⟩ => hx a ha e, rfl⟩

end RibbonGraphB.Diagram

end
