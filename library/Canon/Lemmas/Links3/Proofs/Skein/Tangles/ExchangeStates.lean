import Canon.Lemmas.Links3.Proofs.Skein.Tangles.CorePair
import Canon.Lemmas.Links3.Proofs.Skein.Tangles.ExchangeOutlet
import Canon.Lemmas.Links3.Proofs.Skein.Tangles.HalfPlaneCharts
import Canon.Lemmas.Links.Proofs.Skein.VerticalPosition
import Canon.Lemmas.Skein.Wall.ExchangeParam
import Canon.Lemmas.Skein.SLnWeb.StandardWall

/-!
# Exchanges of states are boundary triples

The relation at the boundary of the stated skein algebra compares two strands at the boundary, with
both orders of their states, with a cap.  Three tangles of bands in such an exchange of states are
represented by a boundary triple of framed curves.

## Main results

* `Published3.Links.Tangles.arcVelocity_heightMove_ne_zero`: the strands are transverse to the
  boundary.
* `Published3.Links.Tangles.exists_isBoundaryTriple`
-/

open Set Function
open scoped Manifold ContDiff Topology

noncomputable section

namespace Published3.Links.Tangles

open Canon Canon.Skein Skein.KRel
open Published2.Links.StatedTangle (strandArcs turnArc capTurn)
open Skein (IsOrientedHalfDisc IsHeightChange standardHalfBall endStrands endCap lowerEnd upperEnd
  halfPlanePt)

variable {F : Type*} [TopologicalSpace F] [ChartedSpace (EuclideanHalfSpace 2) F]
  [IsManifold (𝓡∂ 2) ∞ F] {o : Manifold.Orientation (𝓡∂ 2) F} {ψ : EuclideanHalfSpace 2 → F}
  {f : ℝ → ℝ} {h : F × ℝ → ℝ} {n m : ℕ} {c : Fin n → ℝ × ℝ → F × ℝ} {a : Fin m → ℝ × ℝ → F × ℝ}
  {ju jl : Fin m} {eu el : Bool} {μu μl : ℝ}

/-- **The standard strands leave the boundary transversally**, after every change of heights. -/
theorem arcVelocity_heightMove_ne_zero (hP : IsStrandParam o ψ f c a ju jl eu el μu μl)
    (hψ : IsPositiveHalfPlaneChart o.toOther ψ)
    (hh : ContMDiff ((𝓡∂ 2).prod 𝓘(ℝ, ℝ)) 𝓘(ℝ, ℝ) ∞ h) {j : Fin m} {b : Bool}
    (hm : a j (endTime b, 0) ∈ exchangeZone ψ f) :
    (arcVelocity (fun t => heightMove h (a j (t, 0))) (endTime b)).1 0 ≠ 0 := by
  have hb : endTime b ∈ ({0, 1} : Set ℝ) := by cases b <;> simp [endTime]
  have hbd : (a j (endTime b, 0)).1 ∈ (𝓡∂ 2).boundary F := (hP.param.2.1 j _ hb 0 (by norm_num)).1
  rw [exchangeZone, image_halfBall_le_eq] at hm
  obtain ⟨z, ⟨hz, hz52⟩, e⟩ := hm
  have hz0 : z.1.1 = 0 := by
    have := hψ.zero_of_isBoundaryPoint (p := halfPlanePt z.1.1 z.1.2)
      (show (halfChart ψ f z).1 ∈ (𝓡∂ 2).boundary F by rw [e]; exact hbd)
    rwa [Skein.halfPlanePt_val_zero, max_eq_left hz.1] at this
  have hend : ∀ {b e : Bool} {μ : ℝ}, endTime b = fromEnd e (z.1.1 / μ) → b = e := by
    intro b e μ he
    rw [hz0, zero_div] at he
    cases b <;> cases e <;> first | rfl | norm_num [endTime, fromEnd] at he
  have ha : ContMDiffOn 𝓘(ℝ, ℝ) ((𝓡∂ 2).prod 𝓘(ℝ, ℝ)) ∞ (fun t => a j (t, 0)) (Icc 0 1) :=
    (hP.param.1.2.1 j).comp (contDiff_id.prodMk contDiff_const).contMDiff.contMDiffOn
      fun t ht => ⟨ht, by norm_num⟩
  have h1 : ContMDiffOn 𝓘(ℝ, ℝ) (𝓡∂ 2) ∞ (fun t => (a j (t, 0)).1) (Icc 0 1) :=
    contMDiff_fst.comp_contMDiffOn ha
  have h2 : ContMDiffOn 𝓘(ℝ, ℝ) 𝓘(ℝ, ℝ) ∞ (fun t => h (a j (t, 0))) (Icc 0 1) :=
    hh.comp_contMDiffOn ha
  have hI := endTime_mem b
  refine fun h0 => Published.Links.MullerDiagram.shadowVelocity_apply_zero_ne_zero (o := o)
    (γ := fun j t => (a j (t, 0)).1) (q := (j, b)) h1 ?_ (Eq.trans ?_ h0)
  · have hlin : ∀ (μ : ℝ), ContDiff ℝ ∞ fun τ => μ * τ := fun μ => by fun_prop
    have hder : ∀ (μ : ℝ), 0 < μ → deriv (fun τ => μ * τ) 0 ≠ 0 := fun μ hμ h0 =>
      (mul_pos hμ one_pos).ne' (((hasDerivAt_id (0 : ℝ)).const_mul μ).deriv.symm.trans h0)
    rcases hP.eq_of_eq_halfChart (p := (endTime b, 0)) ⟨hI, by norm_num⟩ hz hz52 e.symm with
      ⟨rfl, h3, -⟩ | ⟨rfl, h3, -⟩
    · obtain rfl := hend h3
      have hμ := hP.speed_upper_pos
      exact ⟨ψ, 5 / 2 / μu, fun τ => μu * τ, fun _ => -1, hP.chart, by positivity, hlin μu,
        contDiff_const, mul_zero _, hder μu hμ, fun τ hτ => ⟨mul_nonneg hμ.le hτ.1,
          congrArg Prod.fst (hP.upper τ hτ 0 (by norm_num))⟩⟩
    · obtain rfl := hend h3
      have hμ := hP.speed_lower_pos
      exact ⟨ψ, 5 / 2 / μl, fun τ => μl * τ, fun _ => 1, hP.chart, by positivity, hlin μl,
        contDiff_const, mul_zero _, hder μl hμ, fun τ hτ => ⟨mul_nonneg hμ.le hτ.1,
          congrArg Prod.fst (hP.lower τ hτ 0 (by norm_num))⟩⟩
  · exact congrArg (fun v : EuclideanSpace ℝ (Fin 2) => v 0) (arcVelocity_prodMk_fst hI
      ((h1 _ hI).mdifferentiableWithinAt (by simp))
      ((h2 _ hI).mdifferentiableWithinAt (by simp))).symm

/-- **A tangle of bands after the change of heights.** -/
theorem IsExchangeShift.exists_isTangleParam (hh : IsExchangeShift ψ f h)
    (hp : Skein.IsTangleParam (𝓡∂ 2) ((𝓡∂ 2).boundary F) c a) :
    ∃ hp' : Skein.IsTangleParam (𝓡∂ 2) ((𝓡∂ 2).boundary F) (fun i => heightMove h ∘ c i)
        fun j => heightMove h ∘ a j, ∀ σ : Fin m → Bool → ℤˣ,
        bandClass (Skein.StatedTangle.ofParam hp' σ) =
          bandClass (Skein.StatedTangle.ofParam hp σ) := by
  refine ⟨hp.comp_heightChange hh.contMDiff hh.deriv_pos fun p hp₁ q hq hpb hqb hcc e => ?_,
    fun σ => ?_⟩
  · rcases lt_trichotomy p.2 q.2 with h1 | h1 | h1
    · exact absurd e (hh.lt_of_mem_boundary _ hpb _ hqb _ _ h1).ne
    · exact hp.2.2.2 p hp₁ q hq (mem_boundary_prod_line_iff.2 hpb)
        (mem_boundary_prod_line_iff.2 hqb) hcc h1
    · exact absurd e (hh.lt_of_mem_boundary _ hqb _ hpb _ _ h1).ne'
  · obtain ⟨T, hT, hB, he⟩ := exists_isotopicB_heightImage hh.contMDiff hh.deriv_pos
      (Skein.StatedTangle.ofParam hp σ) fun p _ q _ hpb hqb _ h1 =>
        hh.lt_of_mem_boundary _ hpb _ hqb _ _ h1
    refine (congrArg bandClass (Subtype.ext (Prod.ext ?_ (funext fun l => ?_)))).trans
      (Quot.sound hT).symm
    · exact (Skein.TangleStack.bandSystemSet_comp (heightMove h) c a).trans hB.symm
    · exact (Skein.TangleStack.bandEnds_comp (heightMove h) a σ l).trans (he l).symm

variable [T2Space F]

/-- **Exchanges of states are boundary triples.** -/
theorem exists_isBoundaryTriple {T T' T₃ : Skein.StatedTangle (𝓡∂ 2) ((𝓡∂ 2).boundary F) ℤˣ}
    (hT : T.IsStateExchange o (-1) 1 T' T₃) :
    ∃ α α' β : Canon.Skein.StatedTangle F, Represents α T ∧ Represents α' T' ∧ Represents β T₃ ∧
      IsBoundaryTriple o.toOther α α' β := by
  obtain ⟨ψ₀, f, hψ₀, hf, h₁, h₃, hout, h₂, hgap, he, he'⟩ := hT
  obtain ⟨ψ, hψ, hinj, heq⟩ := Skein.SLnCounit.exists_injective_halfDisc hψ₀
  have him : ∀ A ⊆ standardHalfBall, Prod.map ψ₀ f '' A = Prod.map ψ f '' A := fun A hA =>
    image_congr fun p hp => Prod.ext (heq (hA hp).1).symm rfl
  rw [him _ subset_rfl, him _ inter_subset_right] at h₁ h₃
  rw [him _ subset_rfl] at hout
  rw [him _ Skein.upperEnd_subset_standardHalfBall, him _ Skein.lowerEnd_subset_standardHalfBall]
    at hgap he he'
  rw [← heq (show (0 : EuclideanHalfSpace 2) ∈ Skein.standardHalfDisc from fun k =>
    (abs_zero (α := ℝ)).trans_le (by norm_num))] at hgap
  clear him heq hψ₀ ψ₀
  have hψ' := isPositiveHalfPlaneChart_of_injective hψ hinj
  obtain ⟨h, hh⟩ := exists_isExchangeShift hψ' hf
  obtain ⟨W, A, B, hW⟩ := exists_isExchangeSlot hψ'
  obtain ⟨n, m, c, a, σ, ju, jl, eu, el, μu, μl, hP, rfl⟩ := exists_param_standard_strands hψ hf h₁
  obtain ⟨σ', hσ'⟩ := T'.exists_labels_of_bandSystemSet_eq hP.param h₂
  obtain rfl : T' = Skein.StatedTangle.ofParam hP.param σ' := Subtype.ext (Prod.ext h₂ hσ')
  obtain ⟨q, n₃, m₃, c₃, a₃, σ₃, hp₃, -, -, -, -, rfl, -, hcov, -, -, htr, hrun, hrun₃⟩ :=
    hP.exists_capParam_windows h₃ hout
  have hY := standsOver_strandLines hP
  have hY₃ := standsOver_capLine hinj hP h₃ rfl hcov htr
  obtain ⟨hm, hcl⟩ := hh.exists_isTangleParam hP.param
  obtain ⟨hm₃, hcl₃⟩ := hh.exists_isTangleParam hp₃
  have hcap : ∀ p ∈ Skein.bandSystemSet c₃ a₃, p ∈ exchangeZone ψ f → p.1 ∉ (𝓡∂ 2).boundary F := by
    intro p hp hz hb
    obtain ⟨x, t, ht, s, hs, rfl⟩ := Skein.KRel.mem_bandSystemSet_iff_elim.1 hp
    obtain ⟨y, hy, e⟩ := hY₃.exchangeFibre_of_mem x t ht (by
      have := htr x t ht s hs 0 (by norm_num) hz
      cases x <;> exact this)
    rw [e s hs] at hb
    have h0 := hψ'.zero_of_isBoundaryPoint (p := y) hb
    have h1 := hy.2
    rw [h0, Real.smoothTransition.one_of_one_le (by norm_num)] at h1
    nlinarith [sq_nonneg (y.1 1)]
  have hsub : ∀ p ∈ Skein.bandSystemSet c a, p ∉ exchangeZone ψ f →
      p ∈ Skein.bandSystemSet c₃ a₃ := by
    intro p hp hz
    by_cases hb : p ∈ Prod.map ψ f '' standardHalfBall
    · obtain ⟨⟨y, t⟩, ⟨hy, hyb⟩, rfl⟩ := h₁.subset ⟨hp, hb⟩
      have h0 : 5 / 2 < y.1 0 := not_le.1 fun h0 => hz ⟨(y, t), ⟨hyb, h0⟩, rfl⟩
      refine (h₃.symm.subset ⟨(y, t), ⟨?_, hyb⟩, rfl⟩).1
      have e1 : Real.smoothTransition (1 - y.1 0) = 0 :=
        Real.smoothTransition.zero_of_nonpos (by linarith)
      have e2 : Real.smoothTransition (2 - y.1 0) = 0 :=
        Real.smoothTransition.zero_of_nonpos (by linarith)
      rcases hy with ⟨h1, h2⟩ | ⟨h1, h2⟩
      · exact ⟨by simp [show y.1 1 = -1 from h1, e2], by simpa [e1] using h2⟩
      · exact ⟨by simp [show y.1 1 = 1 from h1, e2], h2⟩
    · exact (hout.subset ⟨hp, hb⟩).1
  have hmem : ∀ p, heightMove h p ∈ heightMove h '' exchangeZone ψ f ↔ p ∈ exchangeZone ψ f :=
    fun p => hh.injective.mem_set_image
  have hK : IsClosed (heightMove h '' exchangeZone ψ f) := by
    have hc : IsCompact (standardHalfBall ∩ {p : EuclideanHalfSpace 2 × ℝ | p.1.1 0 ≤ 5 / 2}) :=
      ((Skein.isCompact_halfSquare 3).prod isCompact_Icc).inter_right
        (isClosed_le (by fun_prop) continuous_const)
    exact ((hc.image (hψ.1.continuous.prodMap hf.1.continuous)).image
      (continuous_fst.prodMk hh.contMDiff.continuous)).isClosed
  have hcomp := fun {n m : ℕ} (c : Fin n → ℝ × ℝ → F × ℝ) (a : Fin m → ℝ × ℝ → F × ℝ) =>
    Skein.TangleStack.bandSystemSet_comp (heightMove h) c a
  obtain ⟨α, β, hα, hβ, hαK, hβK, hαβ, hαe, hβe⟩ := exists_cores_pair hm hm₃
    (fun x t ht => by cases x <;> exact hh.mem _) (fun x t ht => by cases x <;> exact hh.mem _) hK
    (by
      rintro _ ⟨p, hp, rfl⟩ hB
      rw [hcomp, hh.injective.mem_set_image] at hB
      exact hcap p hB hp)
    (by
      rintro p ⟨hp, hpK⟩
      rw [hcomp] at hp ⊢
      obtain ⟨p, hp, rfl⟩ := hp
      exact mem_image_of_mem _ (hsub p hp fun hz => hpK ((hmem p).2 hz)))
    (fun x s hs hsK hsb => RunsAlongAt.comp_left (hrun x s hs (fun hz => hsK (by
      cases x <;> exact (hmem _).2 hz)) (by cases x <;> exact hsb)) (heightMove h))
    (fun x s hs hsK hsb => RunsAlongAt.comp_left (hrun₃ x s hs (fun hz => hsK (by
      cases x <;> exact (hmem _).2 hz)) (by cases x <;> exact hsb)) (heightMove h))
    (fun j b hm => arcVelocity_heightMove_ne_zero hP hψ' hh.contMDiff ((hmem _).1 hm))
    (κ := 8) (by norm_num) (fun b : Bool => cond b σ σ') σ₃
  have hαY : ∀ b z, z.proj ∈ heightMove h '' exchangeZone ψ f →
      (z ∈ (α b).support ↔ ∃ y ∈ strandLines, slantFrame ψ y = z) := fun b z hz =>
    (hαK b z hz).trans (hY.exists_crossFrame_iff hh (fun y hy => lines_le (.inl hy)) hz)
  have hβY : ∀ z, z.proj ∈ heightMove h '' exchangeZone ψ f →
      (z ∈ β.support ↔ ∃ y ∈ capLine, slantFrame ψ y = z) := fun z hz =>
    (hβK z hz).trans (hY₃.exists_crossFrame_iff hh (fun y hy => lines_le (.inr hy)) hz)
  have hbe := fun {m : ℕ} (a : Fin m → ℝ × ℝ → F × ℝ) (σ : Fin m → Bool → ℤˣ) (l : ℤˣ) =>
    Skein.TangleStack.bandEnds_comp (heightMove h) a σ l
  have hend : ∀ l, ∀ p ∈ Skein.bandEnds a₃ σ₃ l, p ∈ Skein.bandSystemSet c₃ a₃ ∧
      p.1 ∈ (𝓡∂ 2).boundary F := fun l p hp => by
    have := (Skein.StatedTangle.ofParam hp₃ σ₃).iUnion_ends_eq_inter_boundary.subset ⟨l, hp⟩
    exact ⟨this.1, mem_boundary_prod_line_iff.1 this.2⟩
  obtain ⟨O, hOW, hO, hOe⟩ := exists_outlet W β fun e he => by
    rw [hβe] at he
    obtain ⟨-, he⟩ := he
    rw [hbe] at he
    obtain ⟨p, hp, e⟩ := he
    obtain ⟨hpB, hpb⟩ := hend _ p hp
    rw [← e]
    refine ⟨fun hi => hcap p hpB ((hmem p).1 (hW.inner_subset hh hf.1.continuous hi)) hpb,
      fun hs hI => ?_⟩
    have e0 : W.surf 0 0 = ψ 0 := by
      rw [hW.surf_eq 0 0 le_rfl, hW.map_zero, hW.map_of_abs_le 0 (by norm_num), mul_zero]
      exact congrArg ψ (planeCoords_val 0)
    rw [e0] at hs
    rw [hW.center_eq, hW.size_eq] at hI
    by_cases h4 : p.2 ≤ f (-(1 / 4))
    · have := hI.1.trans_le (hh.apply_low p.1 p.2 h4)
      norm_num at this
    · refine hgap p hpB hpb (connectedComponentIn_eq hs).symm _ ⟨(planeCoords 0 1, -(1 / 4)),
        ⟨planeCoords_zero le_rfl, planeCoords_one le_rfl, by norm_num⟩, rfl⟩ _
        ⟨(planeCoords 0 (-1), 5 / 4),
          ⟨planeCoords_zero le_rfl, planeCoords_one le_rfl, by norm_num⟩, rfl⟩
        ⟨(not_le.1 h4).le, not_lt.1 fun h5 => ?_⟩
      have := (hh.apply_high p.1 p.2 h5.le).trans_lt hI.2
      norm_num at this
  subst hOW
  have hfill : ∀ (b : Bool) (ε ε' : ℤˣ), (Skein.bandEnds a (cond b σ σ')) = Skein.addEnds
      (Skein.bandEnds a₃ σ₃) (Prod.map ψ f '' upperEnd) (Prod.map ψ f '' lowerEnd) ε ε' →
      O.IsFilled (fun i : Fin 0 => i.elim0) (strandArcs (1 / 4)) ![ε, ε'] ![1, 1] (α b) := by
    intro b ε ε' hb
    refine ⟨?_, ?_⟩
    · rw [hO]
      exact support_eq_of_lines hinj hW hh hf.1.continuous (hαY b) hβY (hαβ b)
        (fun y hy => lines_le (.inl hy)) (fun y hy => (lines_le (.inr hy)).2)
        (fun y hy => mem_strandLines_iff hy) (fun q hq => hW.exists_strandLines hq)
        fun y hy h0 => hW.slantFrame_mem_strandArcs hy h0
    · rw [hOe]
      refine statedEnds_strands hinj hh hW (hαY b) (hαβ b) (E := Skein.bandEnds a₃ σ₃)
        (fun l p hp hz => hcap p (hend l p hp).1 hz (hend l p hp).2) ?_ ?_
      · rw [hαe, ← hb]
        exact ext fun e => and_congr_right fun _ => by rw [hbe]
      · rw [hβe]
        exact ext fun e => and_congr_right fun _ => by rw [hbe]
  have hβf : O.IsFilled (fun i : Fin 0 => i.elim0) (turnArc (1 / 4) capTurn) 1 1 β := by
    refine ⟨?_, ?_⟩
    · rw [hO]
      exact support_eq_of_lines hinj hW hh hf.1.continuous hβY hβY (fun _ _ => Iff.rfl)
        (fun y hy => lines_le (.inr hy)) (fun y hy => (lines_le (.inr hy)).2) (fun _ _ => Iff.rfl)
        (fun q hq => hW.exists_capLine hq) fun y hy h0 => hW.slantFrame_mem_turnArc hy h0
    · rw [hOe, Published2.Links.StatedTangle.edgeEnds_turnArc, image_empty, union_empty]
  obtain ⟨β', hβ', hiso⟩ := Published2.Links.StatedTangle.exists_turnArc (by norm_num)
    Published2.Links.StatedTangle.isTurnProfile_capTurn
    Published2.Links.StatedTangle.isTurnProfile_modelTurn hβf
  exact ⟨α true, α false, β', (hα true).congr (hcl σ), (hα false).congr (hcl σ'),
    (Represents.of_isIsotopic (.symm _ _ hiso) hβ).congr (hcl₃ σ₃),
    Published2.Links.StatedTangle.isBoundaryTriple_of_isFilled (hfill true (-1) 1 he)
      (hfill false 1 (-1) he') hβ'⟩

end Published3.Links.Tangles
