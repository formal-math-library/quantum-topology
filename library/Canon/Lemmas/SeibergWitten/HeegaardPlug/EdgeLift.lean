/-
Discs near one of their edges, in the coordinates of a collar.
-/
import Canon.Lemmas.FloerAnalysis.Orientation.Torsor.StaticMap
import Canon.Lemmas.SeibergWitten.HeegaardPlug.CollarLift

/-!
# The coordinates of a disc near one of its edges

Let an edge of a Whitney disc be in an open set with a map to the collar of a curve in a surface.
Near the edge this map is given by continuous coordinates, which converge at both ends of the edge.

## Main results

* `SeibergWitten.HeegaardPlug.exists_forall_stripForm_mem`: near the edge the disc is in the set.
* `SeibergWitten.HeegaardPlug.IsCollar.exists_edge_lift`: the coordinates.
-/

open Filter FloerAnalysis FloerAnalysis.GLUB HeegaardFloer Metric Set Topology

noncomputable section

namespace SeibergWitten.HeegaardPlug

variable {X : Type*} [TopologicalSpace X] {Tα Tβ : Set X} {x y : X}
  {u : C(closedBall (0 : ℂ) 1, X)} {σ : ℝ}

/-- A disc near an edge, with its ends. -/
private theorem exists_edgeMap (hu : IsWhitneyDisk Tα Tβ x y u) (hσ : σ = 1 ∨ σ = -1) :
    ∃ v : ℝ × ℝ → X, Continuous v ∧ (∀ s, ∀ r ∈ Icc (0 : ℝ) 1,
      v (squareTime s, r) = stripForm u (1 / 2 + σ * (1 / 2 - r), s)) ∧
        ∀ r, v (0, r) = x ∧ v (1, r) = y := by
  refine ⟨fun p => u (squarePoint (projIcc 0 1 zero_le_one p.1,
    projIcc 0 1 zero_le_one (1 / 2 + σ * (1 / 2 - p.2)))), ?_, fun s r hr => ?_, fun r => ⟨?_, ?_⟩⟩
  · refine u.continuous.comp (squarePoint.continuous.comp ?_)
    exact (continuous_projIcc.comp continuous_fst).prodMk (continuous_projIcc.comp (by fun_prop))
  · have h1 : 1 / 2 + σ * (1 / 2 - r) ∈ Icc (0 : ℝ) 1 := by
      rcases hσ with rfl | rfl <;> constructor <;> linarith [hr.1, hr.2]
    have h2 := squareTime_mem s
    simp only [projIcc_of_mem zero_le_one h1, projIcc_of_mem zero_le_one (Ioo_subset_Icc_self h2)]
    exact (stripForm_eq u ⟨_, h1⟩ ⟨_, Ioo_subset_Icc_self h2⟩ s rfl).symm
  · exact hu.1 _ (by simp only [projIcc_left]; exact coe_squarePoint_zero _)
  · exact hu.2.1 _ (by simp only [projIcc_right]; exact coe_squarePoint_one _)

/-- Near an edge that lies in an open set, a disc is in this set. -/
theorem exists_forall_stripForm_mem (hu : IsWhitneyDisk Tα Tβ x y u) (hσ : σ = 1 ∨ σ = -1)
    {N : Set X} (hN : IsOpen N) (hx : x ∈ N) (hy : y ∈ N)
    (h0 : ∀ s, stripForm u (1 / 2 + σ * (1 / 2 - 0), s) ∈ N) :
    ∃ ℓ ∈ Ioc (0 : ℝ) 1, ∀ s, ∀ r ∈ Icc 0 ℓ, stripForm u (1 / 2 + σ * (1 / 2 - r), s) ∈ N := by
  obtain ⟨v, hv, h1, h2⟩ := exists_edgeMap hu hσ
  have h3 : Icc (0 : ℝ) 1 ×ˢ {(0 : ℝ)} ⊆ v ⁻¹' N := by
    rintro ⟨τ, r⟩ ⟨⟨h3, h4⟩, h5⟩
    obtain rfl : r = 0 := h5
    rw [mem_preimage]
    rcases h3.eq_or_lt with rfl | h3
    · rwa [(h2 0).1]
    rcases h4.eq_or_lt with h4 | h4
    · have h4 : τ = 1 := h4
      rwa [h4, (h2 0).2]
    · have h5 := h1 (stripTime τ) 0 ⟨le_rfl, zero_le_one⟩
      rw [squareTime_stripTime h3 h4] at h5
      rw [h5]
      exact h0 _
  obtain ⟨a, b, -, hb, ha, h0b, hab⟩ := generalized_tube_lemma isCompact_Icc isCompact_singleton
    (hN.preimage hv) h3
  obtain ⟨ε, hε, hεb⟩ := nhds_basis_closedBall.mem_iff.1 (hb.mem_nhds (h0b rfl))
  refine ⟨min ε 1, ⟨lt_min hε one_pos, min_le_right _ _⟩, fun s r hr => ?_⟩
  rw [← h1 s r ⟨hr.1, hr.2.trans (min_le_right _ _)⟩]
  refine hab (mk_mem_prod (ha (Ioo_subset_Icc_self (squareTime_mem s))) (hεb ?_))
  rw [mem_closedBall_zero_iff, Real.norm_of_nonneg hr.1]
  exact hr.2.trans (min_le_left _ _)

variable {S : Type*} [TopologicalSpace S] [ChartedSpace ℂ S] [RiemannSurface S] {C : Set S}
  {w δ : ℝ} {P : ℂ → S}

/-- **The coordinates of a disc near an edge.** -/
theorem IsCollar.exists_edge_lift (h : IsCollar C w δ P) (hw : w ≠ 0)
    (hu : IsWhitneyDisk Tα Tβ x y u) (hσ : σ = 1 ∨ σ = -1) {q : X → S} {N : Set X}
    (hq : ContinuousOn q N) (hqN : MapsTo q N (P '' {z | |z.im| < δ})) (hx : x ∈ N) (hy : y ∈ N)
    {ℓ : ℝ} (hℓ : ℓ ∈ Ioc (0 : ℝ) 1)
    (hN : ∀ s, ∀ r ∈ Icc 0 ℓ, stripForm u (1 / 2 + σ * (1 / 2 - r), s) ∈ N) {z : ℂ}
    (hz : |z.im| < δ) (hzx : P z = q x) :
    ∃ (f : ℝ × ℝ → ℂ) (c : ℂ), Continuous f ∧ (∀ s, ∀ r ∈ Icc 0 ℓ, |(f (s, r)).im| < δ ∧
      P (f (s, r)) = q (stripForm u (1 / 2 + σ * (1 / 2 - r), s))) ∧
        Tendsto f (atBot ×ˢ 𝓟 (Icc 0 ℓ)) (𝓝 z) ∧ Tendsto f (atTop ×ˢ 𝓟 (Icc 0 ℓ)) (𝓝 c) ∧
          |c.im| < δ ∧ P c = q y := by
  obtain ⟨v, hv, h1, h2⟩ := exists_edgeMap hu hσ
  let k (p : ℝ × ℝ) : ℝ × ℝ := (max 0 (min p.1 1), max 0 (min p.2 ℓ))
  have hk : Continuous k := by fun_prop
  have h3 (p : ℝ × ℝ) : v (k p) ∈ N := by
    have h3 : (k p).2 ∈ Icc 0 ℓ := ⟨le_max_left _ _, max_le hℓ.1.le (min_le_right _ _)⟩
    have h4 : (k p).1 ∈ Icc (0 : ℝ) 1 :=
      ⟨le_max_left _ _, max_le zero_le_one (min_le_right _ _)⟩
    generalize k p = a at h3 h4
    obtain ⟨τ, r⟩ := a
    rcases h4.1.eq_or_lt with h5 | h5
    · obtain rfl : 0 = τ := h5
      rwa [(h2 r).1]
    rcases h4.2.eq_or_lt with h6 | h6
    · obtain rfl : τ = 1 := h6
      rwa [(h2 r).2]
    · have h7 := h1 (stripTime τ) r ⟨h3.1, h3.2.trans hℓ.2⟩
      rw [squareTime_stripTime h5 h6] at h7
      rw [h7]
      exact hN _ r h3
  have h4 : Continuous (q ∘ v ∘ k) := hq.comp_continuous (hv.comp hk) h3
  obtain ⟨F, h5, h6, h7⟩ := h.exists_lift hw h4 (fun p => hqN (h3 p)) hz (a := 0) (by
    simp [k, hℓ.1.le, hzx, (h2 0).1])
  have h8 (τ : ℝ) (hτ : τ = 0 ∨ τ = 1) : (fun r => F (τ, r)) = fun _ => F (τ, 0) := by
    refine h.eq_of_comp_eq hw (by fun_prop) continuous_const (fun r => (h7 _).1) (fun r => (h7 _).1)
      (fun r => ?_) (a := 0) rfl
    rw [(h7 _).2, (h7 _).2]
    rcases hτ with rfl | rfl <;> simp [k, h2]
  have h9 : Continuous squareTime :=
    continuous_const.div (by fun_prop) fun t => (by positivity : (1 + Real.exp _) ≠ (0 : ℝ))
  have h10 {l : Filter ℝ} {τ : ℝ} (hτ : τ = 0 ∨ τ = 1) (hl : Tendsto squareTime l (𝓝 τ)) :
      Tendsto (fun p : ℝ × ℝ => F (squareTime p.1, p.2)) (l ×ˢ 𝓟 (Icc 0 ℓ)) (𝓝 (F (τ, 0))) := by
    have h10 : MapsTo F ({τ} ×ˢ Icc 0 ℓ) {F (τ, 0)} := by
      rintro ⟨τ', r⟩ ⟨h10, -⟩
      obtain rfl : τ' = τ := h10
      exact congrFun (h8 _ hτ) r
    have h11 := h5.tendsto_nhdsSet h10
    rw [isCompact_singleton.nhdsSet_prod_eq isCompact_Icc, nhdsSet_singleton, nhdsSet_singleton]
      at h11
    exact h11.comp (hl.prodMap (tendsto_id.mono_left principal_le_nhdsSet))
  have h11 := h10 (.inl rfl) Orientation.tendsto_squareTime_atBot
  have h12 : F (0, 0) = z := h6
  rw [h12] at h11
  refine ⟨fun p => F (squareTime p.1, p.2), F (1, 0), by fun_prop, fun s r hr => ⟨(h7 _).1, ?_⟩,
    h11, h10 (.inr rfl) Orientation.tendsto_squareTime_atTop, (h7 _).1, ?_⟩
  · have h13 := squareTime_mem s
    have h14 : k (squareTime s, r) = (squareTime s, r) := by
      simp [k, h13.1.le, h13.2.le, hr.1, hr.2]
    rw [(h7 _).2, Function.comp_apply, Function.comp_apply, h14, h1 s r ⟨hr.1, hr.2.trans hℓ.2⟩]
  · rw [(h7 _).2]
    simp [k, h2]

end SeibergWitten.HeegaardPlug
