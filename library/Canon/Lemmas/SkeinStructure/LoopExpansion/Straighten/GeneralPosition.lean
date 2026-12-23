/-
A plane curve moved into general position with respect to a tangle diagram.
-/
import Canon.Lemmas.Kontsevich.Combinatorial.DiagramExists.DrawnWrithe
import Canon.Lemmas.Tangle.MorseBridge
import Mathlib.MeasureTheory.Function.Jacobian
import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar

/-!
# Adding a curve to a diagram in general position

Let a closed curve be such that its horizontal points are above or below a diagram and that it
has one point at a height over the diagram.  Almost every small translate of the curve in the
vertical plane makes, with the diagram, a diagram in general position with respect to the height:
the translations to avoid are critical values of differences of two curves and images of curves.

## Main results

* `SkeinStructure.LoopExpansion.null_image_diff`: the critical values of a difference of plane
  curves are null.
* `SkeinStructure.LoopExpansion.exists_translate_isMorseWord`.
-/

open Set Autonomous.WordCat MeasureTheory Kontsevich.CutWalk
open scoped ContDiff

namespace SkeinStructure.LoopExpansion

open TangleB

/-- The critical values of the difference of two differentiable plane curves, as a map of two
parameters, form a null set. -/
theorem null_image_diff {f g : ℝ → ℝ × ℝ} (hf : Differentiable ℝ f) (hg : Differentiable ℝ g) :
    volume ((fun p : ℝ × ℝ => f p.1 - g p.2) '' {p | det2 (deriv f p.1) (deriv g p.2) = 0})
        = 0 := by
  let D : ℝ × ℝ → (ℝ × ℝ →L[ℝ] ℝ × ℝ) := fun p =>
    (ContinuousLinearMap.fst ℝ ℝ ℝ).smulRight (deriv f p.1) -
      (ContinuousLinearMap.snd ℝ ℝ ℝ).smulRight (deriv g p.2)
  refine addHaar_image_eq_zero_of_det_fderivWithin_eq_zero volume (f' := D) (fun p _ => ?_) ?_
  · have h1 := (hf p.1).hasDerivAt.hasFDerivAt.comp p hasFDerivAt_fst
    have h2 := (hg p.2).hasDerivAt.hasFDerivAt.comp p hasFDerivAt_snd
    refine HasFDerivAt.hasFDerivWithinAt ((h1.fun_sub h2).congr_fderiv ?_)
    ext <;> simp [D]
  · intro p hp
    rw [ContinuousLinearMap.det]
    refine LinearMap.det_eq_zero_iff_ker_ne_bot.2 ((Submodule.ne_bot_iff _).2 ?_)
    by_cases hu : deriv f p.1 = 0
    · exact ⟨(1, 0), by simp [D, hu], by simp⟩
    · obtain ⟨u₁, u₂, he⟩ : ∃ u₁ u₂, deriv f p.1 = (u₁, u₂) := ⟨_, _, rfl⟩
      obtain ⟨v₁, v₂, he'⟩ : ∃ v₁ v₂, deriv g p.2 = (v₁, v₂) := ⟨_, _, rfl⟩
      replace hp : u₁ * v₂ - u₂ * v₁ = 0 := by simpa [det2, he, he'] using hp
      rcases not_and_or.1 (fun h : u₁ = 0 ∧ u₂ = 0 => hu (by simp [he, h.1, h.2])) with h | h
      · refine ⟨(v₁, u₁), ?_, by simp [h]⟩
        simp [D, he, he', Prod.ext_iff, mul_comm]
        linarith
      · refine ⟨(v₂, u₂), ?_, by simp [h]⟩
        simp [D, he, he', Prod.ext_iff, mul_comm]
        linarith

/-- The translates of one point by the negatives of the points of a differentiable plane curve
form a null set. -/
theorem null_image_point {g : ℝ → ℝ × ℝ} (hg : Differentiable ℝ g) (a : ℝ × ℝ) :
    volume (range fun τ => a - g τ) = 0 := by
  refine measure_mono_null ?_ (null_image_diff (differentiable_const a) hg)
  rintro _ ⟨τ, rfl⟩
  exact ⟨(0, τ), by simp [det2], rfl⟩

/-- The heights of the nodes of a diagram with a word are finitely many. -/
theorem finite_node_heights {a c : ℕ} {T : TangleB a c}
    {w : List (Slab RibbonCat.sig)} (h : T.IsMorseWord w) :
    (Prod.snd '' {q | IsNodeOver (fun _ : ℝ => T) 0 q}).Finite := by
  obtain ⟨zs, ws, -, -, -, -, ho⟩ := h
  refine zs.finite_toSet.subset ?_
  rintro _ ⟨q, hq, rfl⟩
  by_contra hn
  obtain ⟨j, hj, hjq, hcase⟩ := hq.exists_mem_jets
  have hI : q.2 ∈ Icc 0 T.height := hjq ▸ T.height_mem_Icc_of_mem_jets hj
  obtain ⟨l, hl⟩ := (ho q.2 hI hn).1
  rcases hcase with h0 | ⟨j', hj', hne, hj'q⟩
  · obtain ⟨js, hm, -, hv, -⟩ := hl.2
    exact hv j ((hm j).2 ⟨hj, (congrArg Prod.snd hjq :), (T.fst_mem_Ioo_of_mem_jets hj).1,
      (T.fst_mem_Ioo_of_mem_jets hj).2⟩) h0
  · exact hne (congrArg Prod.fst (hl.eq_of_proj_eq hj hj' (congrArg Prod.snd hjq :)
      (hjq.trans hj'q.symm))).symm

variable {m : ℕ} {C : TangleB 0 m}

/-- **A curve in general position with a diagram.** Let `γ` be a closed curve with nondegenerate
horizontal points on different levels outside the heights `(lo, hi)`, and with one point at each
of these heights over the abscissas `(a, b)`.  If the diagram `C` lies over this rectangle, with
the margin `η`, then some translate of `γ` by less than `η` in the vertical plane makes with `C`
a diagram in general position with respect to the height. -/
theorem exists_translate_isMorseWord {wC : List (Slab RibbonCat.sig)} (hC : C.IsMorseWord wC)
    {γ : ℝ → ℝ × ℝ × ℝ} (hγ : ContDiff ℝ ∞ γ)
    (hreg : ∀ τ, proj (deriv γ τ) ≠ 0)
    (hinj : ∀ τ τ', proj (γ τ) = proj (γ τ') → ∃ n : ℤ, τ - τ' = n) {a b lo hi η : ℝ} (hη : 0 < η)
    (hcrit : ∀ τ, (deriv γ τ).2.2 = 0 →
      iteratedDeriv 2 (fun u => (γ u).2.2) τ ≠ 0 ∧ (γ τ).2.2 ∉ Ioo lo hi)
    (hlev : ∀ τ τ', (deriv γ τ).2.2 = 0 → (deriv γ τ').2.2 = 0 → (γ τ).2.2 = (γ τ').2.2 →
      ∃ n : ℤ, τ - τ' = n)
    (hone : ∀ τ τ', (γ τ).2.2 = (γ τ').2.2 → (γ τ).2.2 ∈ Ioo lo hi → (γ τ).1 ∈ Ioo a b →
      (γ τ').1 ∈ Ioo a b → ∃ n : ℤ, τ - τ' = n)
    (hbox : ∀ c σ, (C.circle c σ).1 ∈ Icc (a + η) (b - η) ∧
      (C.circle c σ).2.2 ∈ Icc (lo + η) (hi - η)) :
    ∃ l μ : ℝ, |l| < η ∧ |μ| < η ∧ ∀ S : TangleB 0 (m + 1),
      (∀ τ, S.circle 0 τ = γ τ + (l, 0, μ)) → (∀ c σ, S.circle c.succ σ = C.circle c σ) →
        ∃ w, S.IsMorseWord w := by
  have hgen := hC.hasGenericProjection
  have hMC : IsMorseAt (fun _ : ℝ => C) 0 := IsMorseWord.isMorseAt (G := fun _ => C) hC
  have dp : ∀ {δ : ℝ → ℝ × ℝ × ℝ}, ContDiff ℝ ∞ δ → Differentiable ℝ fun t => proj (δ t) :=
    fun hδ => (hδ.differentiable (by simp)).fst.prodMk
      (hδ.differentiable (by simp)).snd.snd
  have hvel : ∀ {δ : ℝ → ℝ × ℝ × ℝ}, ContDiff ℝ ∞ δ → ∀ t,
      deriv (fun t => proj (δ t)) t = proj (deriv δ t) := by
    intro δ hδ t
    have h := (hδ.differentiable (by simp) t).hasDerivAt
    have h1 := ((ContinuousLinearMap.fst ℝ ℝ (ℝ × ℝ)).hasFDerivAt.comp_hasDerivAt t h)
    have h2 := (((ContinuousLinearMap.snd ℝ ℝ ℝ).comp
      (ContinuousLinearMap.snd ℝ ℝ (ℝ × ℝ))).hasFDerivAt.comp_hasDerivAt t h)
    exact (h1.prodMk h2).deriv
  -- the points of `C` at the levels of its nodes
  set P : Set (ℝ × ℝ) := (fun j => proj j.1) '' ⋃ z ∈ Prod.snd '' {q | IsNodeOver (fun _ :
      ℝ => C) 0 q},
    {j | j ∈ C.jets ∧ j.1.2.2 = z} with hPdef
  have hP : P.Finite := by
    refine ((finite_node_heights hC).biUnion fun z _ => ?_).image _
    refine C.finite_jets_height_eq_of_nondegenerate fun κ t ht _ h0 => ?_
    exact hC.iteratedDeriv_two_ne_zero (by rcases κ with i | j; exacts [i.elim0, mem_univ t]) h0
  have hPmem : ∀ c σ, (∃ q, IsNodeOver (fun _ : ℝ => C) 0 q ∧ q.2 = (C.circle c σ).2.2) →
      proj (C.circle c σ) ∈ P := by
    rintro c σ ⟨q, hq, hqz⟩
    exact ⟨(C.circle c σ, deriv (C.circle c) σ), mem_biUnion (mem_image_of_mem _ hq)
      ⟨Or.inr ⟨c, σ, rfl⟩, hqz.symm⟩, rfl⟩
  -- the translations to avoid
  let B : Set (ℝ × ℝ) := (⋃ c : Fin m,
    (fun p : ℝ × ℝ => proj (C.circle c p.1) - proj (γ p.2)) ''
      {p | det2 (deriv (fun t => proj (C.circle c t)) p.1) (deriv (fun t => proj (γ t)) p.2) = 0}) ∪
    ⋃ q ∈ P, range fun τ => q - proj (γ τ)
  have hB : volume B = 0 := measure_union_null
    (measure_iUnion_null fun c => null_image_diff (dp (C.circle_contDiff c)) (dp hγ))
    ((measure_biUnion_null_iff hP.countable).2 fun q _ => null_image_point (dp hγ) q)
  obtain ⟨⟨l, μ⟩, hv, hvB⟩ : ∃ v ∈ Metric.ball (0 : ℝ × ℝ) η, v ∉ B := by
    refine Set.not_subset.1 fun hsub => ?_
    exact (Metric.measure_ball_pos volume (0 : ℝ × ℝ) hη).ne' (measure_mono_null hsub hB)
  rw [Metric.mem_ball, dist_zero_right, Prod.norm_def, max_lt_iff] at hv
  have hl : |l| < η := hv.1
  have hμ : |μ| < η := hv.2
  refine ⟨l, μ, hl, hμ, fun S h0 hs => ?_⟩
  -- the facts about the translate and the diagram
  have hB1 : ∀ τ c σ, proj (C.circle c σ) = proj (S.circle 0 τ) →
      det2 (proj (deriv (C.circle c) σ)) (proj (deriv γ τ)) ≠ 0 := by
    intro τ c σ he hd
    refine hvB (Or.inl (mem_iUnion.2 ⟨c, (σ, τ), ?_, ?_⟩))
    · show det2 _ _ = 0
      rw [hvel (C.circle_contDiff c), hvel hγ]
      exact hd
    · show proj (C.circle c σ) - proj (γ τ) = (l, μ)
      rw [he, h0]
      simp [proj]
  have hB2 : ∀ τ c σ, proj (C.circle c σ) = proj (S.circle 0 τ) →
      ∀ q, IsNodeOver (fun _ : ℝ => C) 0 q → q.2 ≠ (C.circle c σ).2.2 := by
    intro τ c σ he q hq hqz
    refine hvB (Or.inr (mem_biUnion (hPmem c σ ⟨q, hq, hqz⟩) ⟨τ, ?_⟩))
    show proj (C.circle c σ) - proj (γ τ) = (l, μ)
    rw [he, h0]
    simp [proj]
  have hd0 : ∀ τ, deriv (S.circle 0) τ = deriv γ τ := fun τ => by
    rw [show S.circle 0 = fun t => γ t + (l, 0, μ) from funext h0, deriv_add_const]
  have hds : ∀ c σ, deriv (S.circle c.succ) σ = deriv (C.circle c) σ := fun c σ => by
    rw [show S.circle c.succ = C.circle c from funext (hs c)]
  have hcong : ∀ {τ τ' : ℝ}, (∃ n : ℤ, τ - τ' = n) → S.circle 0 τ = S.circle 0 τ' := by
    rintro τ τ' ⟨n, hn⟩
    have h := (S.circle_periodic 0).sub_int_mul_eq (x := τ) n
    rw [mul_one, ← hn, sub_sub_cancel] at h
    exact h.symm
  have hUU : ∀ {τ τ' : ℝ}, proj (S.circle 0 τ) = proj (S.circle 0 τ') →
      S.circle 0 τ = S.circle 0 τ' := fun {τ τ'} h => hcong (hinj τ τ' (by
    simpa [proj, h0, Prod.ext_iff] using h))
  have hUcrit : ∀ τ c σ, (deriv γ τ).2.2 = 0 → (S.circle 0 τ).2.2 ≠ (C.circle c σ).2.2 := by
    intro τ c σ hτ he
    rw [h0] at he
    have h1 := (hbox c σ).2
    refine (hcrit τ hτ).2 ⟨?_, ?_⟩ <;> simp only [Prod.snd_add] at he <;>
      linarith [(abs_lt.1 hμ).1, (abs_lt.1 hμ).2, h1.1, h1.2]
  have hregion : ∀ τ c σ, proj (C.circle c σ) = proj (S.circle 0 τ) →
      (γ τ).2.2 ∈ Ioo lo hi ∧ (γ τ).1 ∈ Ioo a b := by
    intro τ c σ he
    rw [h0] at he
    simp only [proj, Prod.fst_add, Prod.snd_add, Prod.mk.injEq] at he
    obtain ⟨⟨h1, h2⟩, h3, h4⟩ := hbox c σ
    refine ⟨⟨?_, ?_⟩, ?_, ?_⟩ <;>
      linarith [(abs_lt.1 hμ).1, (abs_lt.1 hμ).2, (abs_lt.1 hl).1, (abs_lt.1 hl).2, he.1, he.2]
  have hCcrit : ∀ c σ, (deriv (C.circle c) σ).2.2 = 0 →
      IsNodeOver (fun _ : ℝ => C) 0 (proj (C.circle c σ)) := fun c σ h =>
    Or.inl ⟨Sum.inr c, σ, mem_univ _, rfl, by
      rw [snd_deriv_projCurve]; exact h⟩
  -- the points of the diagram `S`
  have hjets : ∀ {j}, j ∈ S.jets → (∃ τ, j = (S.circle 0 τ, deriv γ τ)) ∨
      ∃ c σ, j = (C.circle c σ, deriv (C.circle c) σ) := by
    intro j hj
    obtain ⟨c, σ, rfl⟩ := exists_circle_of_mem_jets hj
    rcases Fin.eq_zero_or_eq_succ c with rfl | ⟨d, rfl⟩
    · exact Or.inl ⟨σ, by rw [hd0]⟩
    · exact Or.inr ⟨d, σ, by rw [hs, hds]⟩
  have hcar : ∀ {p}, p ∈ S.carrier → (∃ τ, p = S.circle 0 τ) ∨ ∃ c σ, p = C.circle c σ := by
    intro p hp
    rw [carrier_eq_image_jets] at hp
    obtain ⟨j, hj, rfl⟩ := hp
    rcases hjets hj with ⟨τ, rfl⟩ | ⟨c, σ, rfl⟩
    · exact Or.inl ⟨τ, rfl⟩
    · exact Or.inr ⟨c, σ, rfl⟩
  have hCC : ∀ c σ, C.circle c σ ∈ C.carrier := fun c σ => Or.inr (mem_iUnion.2 ⟨c, σ, rfl⟩)
  have hCj : ∀ c σ, (C.circle c σ, deriv (C.circle c) σ) ∈ C.jets := fun c σ =>
    Or.inr ⟨c, σ, rfl⟩
  have hdet : ∀ u v : ℝ × ℝ, det2 v u ≠ 0 → det2 u v ≠ 0 := fun u v h h' =>
    h (by unfold det2 at *; linarith)
  have hCnode : ∀ {c c' σ σ'}, C.circle c σ ≠ C.circle c' σ' →
      proj (C.circle c σ) = proj (C.circle c' σ') →
      IsNodeOver (fun _ : ℝ => C) 0 (proj (C.circle c σ)) := fun {c c' σ σ'} hne he =>
    Or.inr ⟨Sum.inr c, σ, Sum.inr c', σ', mem_univ _, mem_univ _, hne, rfl, he.symm⟩
  have htri : ∀ τ c σ c' σ', proj (C.circle c σ) = proj (S.circle 0 τ) →
      proj (C.circle c σ) = proj (C.circle c' σ') → C.circle c σ = C.circle c' σ' := by
    intro τ c σ c' σ' he he'
    by_contra hne
    exact hB2 τ c σ he _ (hCnode hne he') rfl
  -- the nodes
  have hnodes : ∀ {q}, IsNodeOver (fun _ : ℝ => S) 0 q →
      (∃ τ, (deriv γ τ).2.2 = 0 ∧ proj (S.circle 0 τ) = q) ∨
      IsNodeOver (fun _ : ℝ => C) 0 q ∨
      ∃ τ c σ, proj (C.circle c σ) = proj (S.circle 0 τ) ∧ proj (S.circle 0 τ) = q := by
    intro q hq
    obtain ⟨j, hj, hjq, hcase⟩ := hq.exists_mem_jets
    rcases hjets hj with ⟨τ, rfl⟩ | ⟨c, σ, rfl⟩
    · rcases hcase with h | ⟨j', hj', hne, hj'q⟩
      · exact Or.inl ⟨τ, h, hjq⟩
      · rcases hjets hj' with ⟨τ', rfl⟩ | ⟨c', σ', rfl⟩
        · exact absurd (hUU (hj'q.trans hjq.symm)) hne
        · exact Or.inr (Or.inr ⟨τ, c', σ', hj'q.trans hjq.symm, hjq⟩)
    · rcases hcase with h | ⟨j', hj', hne, hj'q⟩
      · exact Or.inr (Or.inl (hjq ▸ hCcrit c σ h))
      · rcases hjets hj' with ⟨τ', rfl⟩ | ⟨c', σ', rfl⟩
        · exact Or.inr (Or.inr ⟨τ', c, σ, hjq.trans hj'q.symm, hj'q⟩)
        · exact Or.inr (Or.inl (hjq ▸ hCnode hne.symm (hjq.trans hj'q.symm)))
  have hCnz : ∀ {q}, IsNodeOver (fun _ : ℝ => C) 0 q → ∃ c σ, (C.circle c σ).2.2 = q.2 := by
    intro q hq
    obtain ⟨j, hj, hjq, -⟩ := hq.exists_mem_jets
    obtain ⟨c, σ, rfl⟩ := exists_circle_of_mem_jets hj
    exact ⟨c, σ, (congrArg Prod.snd hjq :)⟩
  have hS : IsMorseAt (fun _ : ℝ => S) 0 := by
    constructor
    · refine ⟨fun j hj => ?_, fun j hj j' hj' hne he => ?_, fun p hp q hq r hr hpq hqr => ?_⟩
      · rcases hjets hj with ⟨τ, rfl⟩ | ⟨c, σ, rfl⟩
        exacts [hreg τ, hgen.1 _ (hCj c σ)]
      · rcases hjets hj with ⟨τ, rfl⟩ | ⟨c, σ, rfl⟩ <;>
          rcases hjets hj' with ⟨τ', rfl⟩ | ⟨c', σ', rfl⟩
        · exact absurd (hUU he) hne
        · exact hdet _ _ (hB1 τ c' σ' he.symm)
        · exact hB1 τ' c σ he
        · exact hgen.2.1 _ (hCj c σ) _ (hCj c' σ') hne he
      · rcases hcar hp with ⟨τ₁, rfl⟩ | ⟨c₁, σ₁, rfl⟩ <;>
          rcases hcar hq with ⟨τ₂, rfl⟩ | ⟨c₂, σ₂, rfl⟩ <;>
          rcases hcar hr with ⟨τ₃, rfl⟩ | ⟨c₃, σ₃, rfl⟩
        · exact Or.inl (hUU hpq)
        · exact Or.inl (hUU hpq)
        · exact Or.inr (Or.inr (hUU (hpq.trans hqr)))
        · exact Or.inr (Or.inl (htri τ₁ c₂ σ₂ c₃ σ₃ hpq.symm hqr))
        · exact Or.inr (Or.inl (hUU hqr))
        · exact Or.inr (Or.inr (htri τ₂ c₁ σ₁ c₃ σ₃ hpq (hpq.trans hqr)))
        · exact Or.inl (htri τ₃ c₁ σ₁ c₂ σ₂ (hpq.trans hqr) hpq)
        · exact hgen.2.2 _ (hCC c₁ σ₁) _ (hCC c₂ σ₂) _ (hCC c₃ σ₃) hpq hqr
    · rintro (i | c) t ht h
      · exact i.elim0
      rw [snd_iteratedDeriv_projCurve]
      rw [snd_deriv_projCurve] at h
      rcases Fin.eq_zero_or_eq_succ c with rfl | ⟨d, rfl⟩
      · show iteratedDeriv 2 (fun τ => (S.circle 0 τ).2.2) t ≠ 0
        replace h : (deriv (S.circle 0) t).2.2 = 0 := h
        rw [hd0] at h
        rw [show (fun τ => (S.circle 0 τ).2.2) = fun τ => μ + (γ τ).2.2 from
          funext fun τ => by simp [h0, add_comm], iteratedDeriv_const_add (by norm_num)]
        exact (hcrit t h).1
      · show iteratedDeriv 2 (fun τ => (S.circle d.succ τ).2.2) t ≠ 0
        replace h : (deriv (S.circle d.succ) t).2.2 = 0 := h
        rw [hds] at h
        rw [show (fun τ => (S.circle d.succ τ).2.2) = fun τ => (C.circle d τ).2.2 from
          funext fun τ => by rw [hs]]
        exact hC.iteratedDeriv_two_ne_zero (κ := Sum.inr d) (mem_univ t) h
    · rintro (i | c) t₁ (i' | c') t₂ - - hne he
      all_goals try exact Fin.elim0 (by assumption)
      rw [snd_deriv_projCurve]
      replace hne : S.circle c t₁ ≠ S.circle c' t₂ := hne
      replace he : proj (S.circle c t₁) = proj (S.circle c' t₂) := he
      show (deriv (S.circle c) t₁).2.2 ≠ 0
      intro h
      rcases Fin.eq_zero_or_eq_succ c with rfl | ⟨d, rfl⟩ <;>
        rcases Fin.eq_zero_or_eq_succ c' with rfl | ⟨d', rfl⟩
      · exact hne (hUU he)
      · rw [hd0] at h
        rw [hs] at he
        exact hUcrit t₁ d' t₂ h (congrArg Prod.snd he :)
      · rw [hds] at h
        rw [hs] at he
        exact hB2 t₂ d t₁ he _ (hCcrit d t₁ h) rfl
      · rw [hds] at h
        rw [hs, hs] at hne he
        have := hMC.crossing (Sum.inr d) t₁ (Sum.inr d') t₂ (mem_univ _) (mem_univ _) hne he
        rw [snd_deriv_projCurve] at this
        exact this h
    · intro x y hx hy hxy
      rcases hnodes hx with ⟨τ, hτ, rfl⟩ | hx | ⟨τ, c, σ, he, rfl⟩ <;>
        rcases hnodes hy with ⟨τ', hτ', rfl⟩ | hy | ⟨τ', c', σ', he', rfl⟩
      · exact congrArg proj (hcong (hlev τ τ' hτ hτ' (by
          simpa [proj, h0] using hxy)))
      · obtain ⟨c, σ, e⟩ := hCnz hy
        exact absurd (hxy.trans e.symm) (hUcrit τ c σ hτ)
      · exact absurd (hxy.trans (congrArg Prod.snd he' :).symm) (hUcrit τ c' σ' hτ)
      · obtain ⟨c, σ, e⟩ := hCnz hx
        exact absurd (hxy.symm.trans e.symm) (hUcrit τ' c σ hτ')
      · exact hMC.level x y hx hy hxy
      · exact absurd (hxy.trans (congrArg Prod.snd he' :).symm) (hB2 τ' c' σ' he' x hx)
      · exact absurd (hxy.symm.trans (congrArg Prod.snd he :).symm) (hUcrit τ' c σ hτ')
      · exact absurd (hxy.symm.trans (congrArg Prod.snd he :).symm) (hB2 τ c σ he y hy)
      · obtain ⟨h1, h2⟩ := hregion τ c σ he
        obtain ⟨-, h4⟩ := hregion τ' c' σ' he'
        exact congrArg proj (hcong (hone τ τ' (by simpa [proj, h0] using hxy) h1 h2 h4))
  exact IsMorseAt.exists_isMorseWord (G := fun _ => S) hS fun i => i.elim0

end SkeinStructure.LoopExpansion
