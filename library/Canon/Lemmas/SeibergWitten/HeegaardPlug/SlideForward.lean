/-
Lines that slide slowly run forward.
-/
import Canon.Lemmas.SeibergWitten.HeegaardPlug.ForwardField
import Canon.Lemmas.SeibergWitten.HeegaardPlug.SlideSleeve

/-!
# Lines that slide run forward

A family of fields is equal to an aligned field off a closed set without zeros. If a function grows
along one of the fields off some closed pages, then all moving fields near this one run forward. So
do the fields of lines that slide slowly and not far.

## Main results

* `SeibergWitten.HeegaardPlug.AlignedField.exists_mem_nhds_runsForward`: families of fields.
* `SeibergWitten.HeegaardPlug.AlignedField.IsSlide.exists_runsForward`: lines that slide.
-/

open Manifold Metric Set Topology
open scoped ContDiff

noncomputable section

namespace SeibergWitten.HeegaardPlug.AlignedField

variable {M S : Type*} [TopologicalSpace M] [T2Space M] [CompactSpace M]
  [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M] [IsManifold (𝓡 3) ∞ M] [TopologicalSpace S]
  [ChartedSpace ℂ S] {g : ℕ} {o : Manifold.Orientation (𝓡 3) M} {ι : S → M}
  {a b : Fin g → Circle → S} {c : OpenPartialHomeomorph S ℂ} {thin : Set (S × ℝ)} {T L w d : ℝ}
  {F : PlugField o ι a b c thin T L} {A : Set M} {H : Handle w d} {P : Fin g ⊕ Fin g → ℂ → S}
  {ν : Fin g ⊕ Fin g → ℂ × ℝ → ℂ} {ε δ μ B : ℝ} {N : AlignedField F A H P ν ε δ μ B}

/-- **The fields of a family run forward** near a field along which some function grows. -/
theorem exists_mem_nhds_runsForward (hB : H.core < B) (hFA : Disjoint F.screen A) {C : Set M}
    (hC : IsClosed C) (hCA : C ⊆ A) (hCN : ∀ j, N.handle j 0 ∉ C) {Y : Type*} [TopologicalSpace Y]
    {Γ : Y → ExactField o} {p₀ : Y} (hΓ : ∀ p, (Γ p).frame = (Γ p₀).frame)
    (hΓc : Continuous fun q : Y × M => (Γ q.1).field q.2)
    (hΓN : ∀ p, ∀ x ∉ C, (Γ p).field x = N.field x ∧ ∀ k, (Γ p).frame k x = N.frame k x)
    (h₀ : ∀ x ∈ C, (Γ p₀).field x ≠ 0) {τ : M → ℝ} (hτ : ContMDiff (𝓡 3) 𝓘(ℝ) ∞ τ)
    (hτ₀ : ∀ x ∉ interior F.screen, (Γ p₀).field x ≠ 0 →
      0 < (Γ p₀).gradient τ x ⬝ᵥ (Γ p₀).field x) :
    ∃ V ∈ 𝓝 p₀, ∀ γ : ℝ → Y, (∀ t, γ t ∈ V) → N.RunsForward (Γ p₀).frame C fun t => Γ (γ t) := by
  obtain ⟨f, hf, hf0, hfG⟩ := (Γ p₀).exists_growsAt (Z := range fun j => N.handle j 0) (O := Cᶜ)
    isOpen_interior.isClosed_compl (finite_range _) hC.isOpen_compl (range_subset_iff.2 hCN) hτ
    fun x hx hxZ => hτ₀ x hx fun h1 => by
      by_cases hxC : x ∈ C
      · exact h₀ x hxC h1
      · exact hxZ (N.exists_handle_eq hB ((hΓN p₀ x hxC).1 ▸ h1))
  obtain ⟨r, hr, h1⟩ := hC.isCompact.exists_forall_le' (a := 0)
    ((Γ p₀).continuous_gradient_dotProduct hf).continuousOn fun x hx => by
      obtain ⟨c, hc, h1⟩ := hfG x fun h => disjoint_left.1 hFA (interior_subset h) (hCA hx)
      exact hc.trans_le ((h1.self_of_nhds 0).2 fun h => h hx)
  have hcont : Continuous fun q : Y × M => (Γ p₀).gradient f q.2 ⬝ᵥ (Γ q.1).field q.2 :=
    ((FrameHodge.contMDiff_frameDeriv_pi (Γ p₀).isFrame hf).continuous.comp
      continuous_snd).dotProduct hΓc
  have h2 : ∀ᶠ p in 𝓝 p₀, ∀ x ∈ C, r / 2 < (Γ p₀).gradient f x ⬝ᵥ (Γ p).field x :=
    hC.isCompact.eventually_forall_of_forall_eventually fun x hx =>
      hcont.continuousAt.eventually (lt_mem_nhds ((half_lt_self hr).trans_le (h1 x hx)))
  obtain ⟨D, hD⟩ := isCompact_univ.exists_bound_of_continuousOn
    (Γ p₀).contMDiff.continuous.continuousOn
  have h3 : ∀ᶠ p in 𝓝 p₀, ∀ x ∈ univ, ‖(Γ p).field x‖ < D + 1 :=
    isCompact_univ.eventually_forall_of_forall_eventually fun x hx =>
      hΓc.norm.continuousAt.eventually (gt_mem_nhds ((hD x hx).trans_lt (lt_add_one D)))
  refine ⟨_, h2.and h3, fun γ hγ => ⟨hC, hCA, fun t => hΓ _, fun x hx => (hΓN p₀ x hx).2,
    fun t _ hx => (hΓN _ _ hx).1, ⟨D + 1, fun t x => ((hγ t).2 x trivial).le⟩, f, hf,
    fun j => hf0 _ (mem_range_self j), fun x hx hxC => ?_, r / 2, half_pos hr, fun t x hx => ?_⟩⟩
  · obtain ⟨c, hc, h4⟩ := hfG x hx
    have h5 : N.gradient f x = (Γ p₀).gradient f x := funext fun k => by
      rw [ExactField.gradient, ExactField.gradient, frameDeriv, frameDeriv, (hΓN p₀ x hxC).2]
    rw [h5, ← (hΓN p₀ x hxC).1]
    exact (mul_nonneg hc.le (Finset.sum_nonneg fun _ _ => mul_self_nonneg _)).trans
      (h4.self_of_nhds 0).1
  · have h5 : (Γ (γ t)).gradient f x = (Γ p₀).gradient f x := funext fun k => by
      rw [ExactField.gradient, ExactField.gradient, hΓ]
    rw [h5]
    exact ((hγ t).1 x hx).le

/-- **Lines that slide slowly, and not far, run forward**, if functions grow along the fields of the
slide. -/
theorem IsSlide.exists_runsForward (hA : IsClosed A) (hFA : Disjoint F.screen A)
    (hB : H.radius (d + 1) + 1 ≤ B) {K κ ℓ η : ℝ} {q : ℂ → SymmetricProductSpace S g}
    {G : ExactField o} {ξ : Fin g ⊕ Fin g → ℝ × ℝ → ℂ}
    {X : Fin g ⊕ Fin g → ℝ × ℂ × ℝ → ℂ × ℝ} (hG : N.IsGuided K κ ℓ η q (fun _ => G) ξ X)
    {E : Slide} {j : Fin g ⊕ Fin g} {Θ : ℝ → M ≃ₘ⟮𝓡 3, 𝓡 3⟯ M} {K' : ℝ → ExactField o}
    (hK : N.IsSlide j E Θ K') {x : SymmetricProductSpace S g} {x' : Fin g ⊕ Fin g → ℝ} {s₁ : ℝ}
    (hKG : N.IsStillAt j E K' x x' G s₁) {Z : ℝ → M → Fin 3 → ℝ} {n : ℂ × ℝ → M} {ζ : ℝ}
    (hn : n '' (closedBall 0 (ζ / 2) ×ˢ Icc (E.first - ζ / 2) (E.last + ζ / 2)) ⊆
      N.handle j '' (ball 0 B \ ball 0 (H.radius 0))) {Γ : ℝ → ℝ → ExactField o}
    (hΓ : IsSpeedFamily K' Θ Z n E.first E.last ζ Γ)
    (hf : ∀ s ∈ Icc (0 : ℝ) 1, ∃ f : M → ℝ, ContMDiff (𝓡 3) 𝓘(ℝ) ∞ f ∧
      ∀ y ∉ interior F.screen, (K' s).field y ≠ 0 → 0 < (K' s).gradient f y ⬝ᵥ (K' s).field y) :
    ∃ κ' > 0, ∀ s₀ ∈ Icc (0 : ℝ) 1, ∃ C, (∀ s r, ∀ y ∉ C, (Γ s r).form y = (Γ 0 0).form y) ∧
      ∀ G' : ℝ → ExactField o,
        (∀ t, ∃ s ∈ Icc (0 : ℝ) 1, ∃ r, |s - s₀| ≤ κ' ∧ |r| ≤ κ' ∧ G' t = Γ s r) →
          N.RunsForward (K' 0).frame C G' := by
  have hd : 0 < d + 1 := by linarith [hK.isFlat.one_le, hK.isFlat.lt, hK.isFlat.le_sub]
  have hBr : H.radius 0 < B := by linarith [H.strictMono_radius hd]
  have hBc : H.core < B := (H.le_radius 0 le_rfl).trans_lt hBr
  -- the field does not move off this set
  set C := N.sleeve j ∪ closure {y | G.field y ≠ N.field y}
  have hCN (y : M) (hy : y ∈ C) : N.field y ≠ 0 := by
    obtain hy | hy := hy
    · rintro h0
      obtain ⟨i, rfl⟩ := N.exists_handle_eq hBc h0
      exact handle_zero_notMem_sleeve hBr i hy
    · have h1 : y ∈ {y | N.field y ⬝ᵥ N.field y = 1} :=
        closure_minimal (fun z hz => ((hG.field_eq_or 0 z).resolve_left hz).1) (isClosed_eq
          (N.contMDiff.continuous.dotProduct N.contMDiff.continuous) continuous_const) hy
      rintro h0
      simp [h0] at h1
  have hCA : C ⊆ A := union_subset (sleeve_subset hA) (closure_minimal (fun y hy => by
    by_contra hyA
    refine hy (ExactField.field_eq_of_eventually ?_ fun k => by rw [hG.frame_eq 0])
    filter_upwards [hA.isOpen_compl.mem_nhds hyA] with z hz
    exact hG.form_eq 0 z fun i p hp ht hpz => hz (hpz ▸
      N.line_mem i p (hG.mem_lineDomain i p hp.1 hp.2.le) hp.1.1)) hA)
  have hC : IsClosed C := isClosed_closure.union isClosed_closure
  have hCz (i : Fin g ⊕ Fin g) : N.handle i 0 ∉ C := fun hi => hCN _ hi (by
    rw [(N.isScaled i).field_apply 0 (mem_ball_self (H.core_pos.trans hBc)), H.field_zero,
      smul_zero])
  have hΓN (p : ℝ × ℝ) (y : M) (hy : y ∉ C) :
      (Γ p.1 p.2).field y = N.field y ∧ ∀ k, (Γ p.1 p.2).frame k y = N.frame k y := by
    obtain ⟨h1, h2⟩ := not_or.1 hy
    refine ⟨(hKG.field_eq hK hB hn hΓ _ _ h1).trans (not_not.1 fun h3 => h2 (subset_closure h3)),
      fun k => ?_⟩
    rw [hΓ.frame_eq, (hK.eq_of_notMem_sleeve hB h1).2]
  have hΓf (s r : ℝ) (y : M) (hy : y ∉ C) : (Γ s r).form y = (K' 0).form y :=
    hK.form_eq hB hn hΓ _ _ fun h => hy (.inl h)
  have hΓ0 (s : ℝ) (y : M) (hy : y ∈ C) : (Γ s 0).field y ≠ 0 := by
    rw [hΓ.eq_static]
    exact hKG.field_ne_zero hK hB (fun z h0 => by_contra fun h1 => by
      simpa [h0] using hG.dotProduct_pos 0 h1) s (hCN y hy)
  choose! f hf hfs using hf
  choose! V hV hγ using fun s hs => exists_mem_nhds_runsForward hBc hFA hC hCA hCz
    (Γ := fun p : ℝ × ℝ => Γ p.1 p.2) (p₀ := (s, 0)) (fun p => by simp only [hΓ.frame_eq])
      hΓ.continuous_field hΓN (hΓ0 s) (hf s hs) (by simpa only [hΓ.eq_static] using hfs s hs)
  obtain ⟨κ', hκ', h1⟩ := exists_pos_forall_exists_mem hV
  refine ⟨κ', hκ', fun s₀ hs₀ => ⟨C, fun s r y hy => (hΓf s r y hy).trans (hΓf 0 0 y hy).symm,
    fun G' hG' => ?_⟩⟩
  obtain ⟨s, hs, h2⟩ := h1 s₀ hs₀
  choose ρ _ σ hρ hσ hG' using hG'
  obtain rfl : G' = fun t => Γ (ρ t) (σ t) := funext hG'
  simpa only [hΓ.frame_eq] using hγ s hs (fun t => (ρ t, σ t)) fun t => h2 _ ⟨hρ t, hσ t⟩

end SeibergWitten.HeegaardPlug.AlignedField
