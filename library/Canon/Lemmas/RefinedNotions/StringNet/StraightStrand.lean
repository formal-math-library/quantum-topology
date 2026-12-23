import Canon.Lemmas.BordismPresentation.StringNet.Invariance.LegsCongr
import Canon.Lemmas.RefinedNotions.StringNet.DoubleTurn

/-!
# A straight strand

When a graph lies, in a disc, on a vertical line and has no vertex there, it is one strand along the
line, as soon as a graph that agrees with it near the rim of the disc has the two legs of a strand.

## Main result

* `RefinedNotions.StringNet.hasValue_of_line`: the value of the strand.
-/

open CategoryTheory MonoidalCategory Set Filter Topology
open BordismPresentation.StringNet BordismPresentation.StringNets
open scoped Manifold

universe s v u

namespace RefinedNotions.StringNet

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [RightRigidCategory C]
  [PivotalCategoryB C] {S : Type s} [TopologicalSpace S] [T2Space S] [ChartedSpace ℂ S]
  [HasGroupoid S (PL.plGroupoid 𝓘(ℝ, ℂ))] {σ : SurfaceOrientation S} {U U' U'' : Set S}
  {h : ℂ → S} {x p q : ℝ}

/-- **A straight strand.** In the disc `h` the graph `G` lies on the vertical line over `x` and has
no vertex, and outside a closed set `K` off the rim of the disc it agrees with a graph `G'` that has
the legs of a strand with the colour `Y` from the height `p` to the height `q`. Then `G` has the
value of this strand. -/
theorem hasValue_of_line (G : ColouredGraph C σ U') {G' : ColouredGraph C σ U''}
    (hd : IsEmbeddedDisc σ U h) (hx : x ∈ Ioo (0 : ℝ) 1) (hpq : p = 0 ∧ q = 1 ∨ p = 1 ∧ q = 0)
    (hv : ∀ w, G.vertex w ∉ h '' unitSquare)
    (hs : G.support ∩ h '' unitSquare ⊆ h '' {z ∈ unitSquare | z.re = x}) {K : Set S}
    (hK : IsClosed K) (hfr : Disjoint (h '' frontier unitSquare) K)
    (ha : G'.AgreeOutside G.toGraphData K) {Y : C}
    {y : 𝟙_ C ⟶ lineObj [(Y, true), (Y, false)]}
    (hy : HasValue G'.toGraphData h unitSquare [⟨⟨x, q⟩, (Y, true)⟩, ⟨⟨x, p⟩, (Y, false)⟩] y) :
    HasValue G.toGraphData h unitSquare [⟨⟨x, q⟩, (Y, true)⟩, ⟨⟨x, p⟩, (Y, false)⟩]
      (turnOn (Y, true)) := by
  have hp : p ∈ Icc (0 : ℝ) 1 := by rcases hpq with ⟨rfl, -⟩ | ⟨rfl, -⟩ <;> simp
  have hq : q ∈ Icc (0 : ℝ) 1 := by rcases hpq with ⟨-, rfl⟩ | ⟨-, rfl⟩ <;> simp
  have hsq : ∀ {y : ℝ}, y ∈ Icc (0 : ℝ) 1 → (⟨x, y⟩ : ℂ) ∈ unitSquare := fun hy =>
    ⟨Ioo_subset_Icc_self hx, hy⟩
  have hL := (hasLegs_of_hasValue G' hd hy isPiece_unitSquare).of_agreeOutside G hK ha hfr
  obtain ⟨e, τ, hτ, heτ, hc, hev⟩ := hL.isLegAt ⟨⟨x, p⟩, (Y, false)⟩ (by simp)
  obtain rfl : G.colour e = Y := hc
  have heτ : G.edge e τ = h ⟨x, p⟩ := heτ
  have hcont := continuousOn_graph_edge G e
  have hline : ∀ t ∈ Icc (0 : ℝ) 1, G.edge e t ∈ h '' unitSquare →
      G.edge e t ∈ h '' {z ∈ unitSquare | z.re = x} := fun t ht h' =>
    hs ⟨edge_mem_support _ e ht, h'⟩
  -- the edge enters the disc at the time `τ`
  obtain ⟨t₁, ⟨hτ₁, ht₁⟩, hin⟩ : ∃ t₁ ∈ Ioo τ 1, ∀ t ∈ Icc τ t₁, G.edge e t ∈ h '' unitSquare := by
    obtain ⟨ε, hε, hev⟩ := Metric.eventually_nhds_iff.1 (eventually_nhdsWithin_iff.1 hev)
    obtain ⟨t₁, h1, h2⟩ := exists_between (lt_min (lt_add_of_pos_right τ hε) hτ.2)
    refine ⟨t₁, ⟨h1, h2.trans_le (min_le_right _ _)⟩, fun t ht => ?_⟩
    rcases ht.1.eq_or_lt with rfl | h3
    · exact heτ ▸ mem_image_of_mem h (hsq hp)
    · have h4 : dist t τ < ε := by
        rw [Real.dist_eq, abs_of_pos (sub_pos.2 h3)]
        linarith [ht.2, h2.trans_le (min_le_left _ _)]
      exact (hev h4 h3.ne').2 (by simp [h3.not_gt])
  have hsub₁ : Icc τ t₁ ⊆ Icc (0 : ℝ) 1 := Icc_subset_Icc hτ.1.le ht₁.le
  obtain ⟨y₁, hy₁, hyl⟩ := exists_lineHeight hd (hcont.mono hsub₁) fun t ht =>
    hline t (hsub₁ ht) (hin t ht)
  have hττ : τ ∈ Icc τ t₁ := ⟨le_rfl, hτ₁.le⟩
  have htt : t₁ ∈ Icc τ t₁ := ⟨hτ₁.le, le_rfl⟩
  have hyτ : y₁ τ = p :=
    congrArg Complex.im (hd.injOn (hyl τ hττ).1 (hsq hp) ((hyl τ hττ).2.symm.trans heτ))
  have hyne : y₁ t₁ ≠ p := fun h1 => hτ₁.ne' (eq_of_edge_eq G hτ (hsub₁ htt)
    (heτ.trans ((hyl t₁ htt).2.trans (by rw [h1])).symm)).2
  have hy₁I : y₁ t₁ ∈ Icc (0 : ℝ) 1 := (hyl t₁ htt).1.2
  -- heights between the start and the height at the time `t₁`
  have hivt : ∀ t' ∈ Icc τ t₁, ∀ r ∈ Icc (0 : ℝ) 1, ∃ t ∈ Icc τ t', y₁ t = p + r * (y₁ t' - p) :=
    fun t' ht' r hr => by
    have := intermediate_value_uIcc (f := y₁) (a := τ) (b := t')
      (by rw [uIcc_of_le ht'.1]; exact hy₁.mono (Icc_subset_Icc_right ht'.2))
    rw [uIcc_of_le ht'.1] at this
    refine this ?_
    rw [hyτ, ← segment_eq_uIcc, segment_eq_image']
    exact ⟨r, hr, by simp⟩
  have hmem : ∀ {r : ℝ}, r ∈ Ioo (0 : ℝ) 1 → p + r * (y₁ t₁ - p) ∈ Ioo (0 : ℝ) 1 := fun {r} hr => by
    rcases hpq with ⟨rfl, -⟩ | ⟨rfl, -⟩
    · have : 0 < y₁ t₁ := hy₁I.1.lt_of_ne hyne.symm
      constructor <;> nlinarith [hr.1, hr.2, hy₁I.2]
    · have : y₁ t₁ < 1 := hy₁I.2.lt_of_ne hyne
      constructor <;> nlinarith [hr.1, hr.2, hy₁I.1]
  obtain ⟨t₀, ht₀, e₀⟩ := hivt t₁ htt (1 / 2) (by constructor <;> norm_num)
  obtain ⟨t₂, ht₂, e₂⟩ := hivt t₀ ht₀ (3 / 4) (by constructor <;> norm_num)
  have ht₂' : t₂ ∈ Icc τ t₁ := ⟨ht₂.1, ht₂.2.trans ht₀.2⟩
  have hd0 : y₁ t₁ - p ≠ 0 := sub_ne_zero.2 hyne
  have hτ₀ : τ < t₀ := ht₀.1.lt_of_ne fun h1 => by
    rw [← h1, hyτ] at e₀
    exact hd0 (by linarith)
  have h₀₁ : t₀ < 1 := ht₀.2.trans_lt ht₁
  -- from there it runs to the other side
  have hsub₀ : ∀ {r : ℝ}, r ∈ Icc (0 : ℝ) 1 → t₀ + r * (1 - t₀) ∈ Icc t₀ 1 := fun {r} hr =>
    ⟨by nlinarith [hr.1], by nlinarith [hr.2]⟩
  have hI₀ : Icc t₀ 1 ⊆ Icc (0 : ℝ) 1 := Icc_subset_Icc_left (hτ.1.trans hτ₀).le
  obtain ⟨T, hT, hTl, hTq⟩ := exists_lineExit (γ := fun r => G.edge e (t₀ + r * (1 - t₀)))
    (a := p + 1 / 2 * (y₁ t₁ - p)) (b := p + 1 / 4 * (y₁ t₁ - p)) hd
    (hcont.comp (by fun_prop) fun r hr => hI₀ (hsub₀ hr))
    (fun r hr h' => hline _ (hI₀ (hsub₀ hr)) h') hx (hmem (by constructor <;> norm_num))
    (hmem (by constructor <;> norm_num))
    (by simp only [zero_mul, add_zero]; rw [(hyl t₀ ht₀).2, e₀])
    (fun h' => by
      simp only [one_mul, add_sub_cancel, G.edge_one] at h'
      exact (hv _ h').elim)
    (fun r hr h' => by
      have h2 : G.edge e t₂ = G.edge e (t₀ + r * (1 - t₀)) := by
        rw [(hyl t₂ ht₂').2, e₂, e₀]
        refine Eq.trans ?_ h'.symm
        congr 2
        ring
      have h3 := (eq_of_edge_eq G ⟨hτ.1.trans_le ht₂.1, ht₂'.2.trans_lt ht₁⟩ (hI₀ (hsub₀ hr)) h2).2
      obtain rfl : t₂ = t₀ := le_antisymm ht₂.2 (h3 ▸ (hsub₀ hr).1)
      exact hd0 (by linarith))
  set t₃ := t₀ + T * (1 - t₀)
  have h₀₃ : t₀ < t₃ := lt_add_of_pos_right _ (mul_pos hT.1 (sub_pos.2 h₀₁))
  have h₃₁ : t₃ < 1 := by
    have := mul_lt_mul_of_pos_right hT.2 (sub_pos.2 h₀₁)
    linarith
  have hτ₃ : τ < t₃ := hτ₀.trans h₀₃
  have hend : (if p + 1 / 2 * (y₁ t₁ - p) < p + 1 / 4 * (y₁ t₁ - p) then (0 : ℝ) else 1) = q := by
    rcases hpq with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · exact if_neg (by linarith [hy₁I.1])
    · exact if_pos (by linarith [hy₁I.2.lt_of_ne hyne])
  rw [hend] at hTq
  -- the strand
  have hline' : ∀ t ∈ Icc τ t₃, G.edge e t ∈ h '' {z ∈ unitSquare | z.re = x} := fun t ht => by
    rcases le_total t t₀ with h1 | h1
    · have h2 : t ∈ Icc τ t₁ := ⟨ht.1, h1.trans ht₀.2⟩
      exact hline t (hsub₁ h2) (hin t h2)
    · have h2 := hTl ((t - t₀) / (1 - t₀)) ⟨div_nonneg (sub_nonneg.2 h1) (sub_pos.2 h₀₁).le,
        (div_le_iff₀ (sub_pos.2 h₀₁)).2 (by linarith [ht.2])⟩
      simpa [div_mul_cancel₀ _ (sub_pos.2 h₀₁).ne'] using h2
  have hI₃ : ∀ {r : ℝ}, r ∈ Icc 0 (t₃ - τ) → τ + r ∈ Ioo (0 : ℝ) 1 ∧ τ + r ∈ Icc τ t₃ := fun hr =>
    ⟨⟨by linarith [hτ.1, hr.1], by linarith [hr.2]⟩, by linarith [hr.1], by linarith [hr.2]⟩
  obtain ⟨ψ, hψ0, hψm, hψc, hψI, hψ⟩ := exists_lineArm (γ := fun r => G.edge e (τ + r)) (c := q) hd
    (sub_pos.2 hτ₃).le (hcont.comp (by fun_prop) fun r hr => Ioo_subset_Icc_self (hI₃ hr).1)
    (fun r hr r' hr' h' => by
      simpa using ((eq_of_edge_eq G (hI₃ hr).1 (Ioo_subset_Icc_self (hI₃ hr').1) h').2).symm)
    (fun r hr => hline' _ (hI₃ hr).2) (hsq hp) (hsq hq) (by simpa using heτ)
    (by simpa using hTq) right_mem_uIcc (by rcases hpq with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> norm_num)
  have hpq' : p + q = 1 := by rcases hpq with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> norm_num
  have hfrI : ∀ {y : ℝ}, y = p ∨ y = q → (⟨x, y⟩ : ℂ) ∈ frontier unitSquare := fun {y} hy => by
    have hy' : y = 0 ∨ y = 1 := by
      rcases hpq with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      exacts [hy, hy.symm]
    refine ⟨subset_closure (hsq ?_), ?_⟩
    · rcases hy' with rfl | rfl <;> simp
    · rw [interior_unitSquare]
      rintro ⟨-, h1, h2⟩
      rcases hy' with rfl | rfl <;> simp at h1 h2
  have hlo : MapsTo (fun r : ℝ => r / 2) (Icc 0 1) (Icc 0 1) := fun r hr =>
    ⟨by linarith [hr.1], by linarith [hr.2]⟩
  have hhi : MapsTo (fun r : ℝ => (1 + r) / 2) (Icc 0 1) (Icc 0 1) := fun r hr =>
    ⟨by linarith [hr.1], by linarith [hr.2]⟩
  refine HasValue.strand e ⟨x, p⟩ ⟨x, 1 / 2⟩ ⟨x, q⟩ (fun r => τ + ψ (r / 2))
    (fun r => τ + ψ ((1 + r) / 2)) ?_ (hfrI (.inl rfl)) (hfrI (.inr rfl)) (by simp)
    (fun r hr r' hr' hrr => add_lt_add_right (hψm (hlo hr) (hlo hr') (by linarith)) τ)
    (continuousOn_const.add (hψc.comp (by fun_prop) hlo))
    (fun r hr => Ioo_subset_Icc_self (hI₃ (hψI (hlo hr))).1)
    (fun r hr r' hr' hrr => add_lt_add_right (hψm (hhi hr) (hhi hr') (by linarith)) τ)
    (continuousOn_const.add (hψc.comp (by fun_prop) hhi))
    (fun r hr => Ioo_subset_Icc_self (hI₃ (hψI (hhi hr))).1)
    (fun r hr => ⟨(hψ _ (hlo hr)).trans (congrArg h ?_), (hψ _ (hhi hr)).trans (congrArg h ?_)⟩)
    ?_ ?_
  · rw [interior_unitSquare]
    exact ⟨hx, by constructor <;> norm_num⟩
  · obtain rfl : q = 1 - p := by linarith
    apply Complex.ext <;> simp <;> ring
  · obtain rfl : q = 1 - p := by linarith
    apply Complex.ext <;> simp <;> ring
  · refine hs.trans (image_mono ?_)
    rintro ⟨_, r⟩ ⟨hz, rfl⟩
    have hr : r ∈ Icc (0 : ℝ) 1 := hz.2
    rcases hpq with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> rcases le_total r (1 / 2) with h1 | h1
    · exact .inl (mem_segment_line (Icc_subset_uIcc ⟨hr.1, h1⟩))
    · exact .inr (mem_segment_line (Icc_subset_uIcc ⟨h1, hr.2⟩))
    · exact .inr (mem_segment_line (Icc_subset_uIcc' ⟨hr.1, h1⟩))
    · exact .inl (mem_segment_line (Icc_subset_uIcc' ⟨h1, hr.2⟩))
  · exact disjoint_left.2 fun _ ⟨w, hw⟩ h' => hv w (hw ▸ h')

end RefinedNotions.StringNet
