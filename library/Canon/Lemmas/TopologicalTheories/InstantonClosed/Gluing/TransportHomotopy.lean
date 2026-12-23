/-
Transported signs from framings that work near each parameter: existence and homotopy invariance.
-/
import Canon.Lemmas.InstantonFloer.TransportCompose
import Mathlib.Topology.MetricSpace.Basic

/-!
# Transported signs from local framings

If near every parameter of a path of linear maps one border frames all the maps and its solutions
depend continuously on the parameter, then any framings of the two ends differ by a unit sign
after transport along the path.  If this holds near every point of a square of parameters and the
framings of the two edges keep their orientations, then all rows of the square carry one sign.

## Main results

* `FarTopology.InstantonClosed.exists_transportSign_of_local`.
* `FarTopology.InstantonClosed.transportSign_eq_of_square`.
-/

open Set Filter Topology
open SingularInstanton (Border relSign TransportSign relSign_eq_of_continuousOn relSign_mul
  relSign_eq relSign_ne_zero)

noncomputable section

namespace FarTopology.InstantonClosed

variable {U T : Type*} [AddCommGroup U] [Module ℝ U] [AddCommGroup T] [Module ℝ T]
  {U0 : Submodule ℝ U} {T0 : Submodule ℝ T} {Q0 : Set (U → ℝ)}

/-- The border frames every map of the family on the set, with solutions that are continuous in
the parameter. -/
def IsContinuousFraming {X : Type*} [TopologicalSpace X] (D : X → U → T) (U0 : Set U) (T0 : Set T)
    (Q0 : Set (U → ℝ)) (S : Set X) (g : Border U T) : Prop :=
  (∀ x ∈ S, g.IsFraming (D x) U0 T0 Q0) ∧ ∀ f ∈ T0, ∀ y : Fin g.n → ℝ,
    ContinuousOn (fun x => (Border.solve (D x) U0 g.ψ g.Q g.M (f, y)).2) S ∧
      ∀ q ∈ Q0, ContinuousOn (fun x => q (Border.solve (D x) U0 g.ψ g.Q g.M (f, y)).1) S

/-- A border which frames continuously a family does so along a continuous reparametrisation. -/
theorem IsContinuousFraming.comp {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y]
    {D : X → U → T} {S : Set X} {g : Border U T} (h : IsContinuousFraming D U0 T0 Q0 S g)
    {γ : Y → X} {R : Set Y} (hγ : ContinuousOn γ R) (hm : MapsTo γ R S) :
    IsContinuousFraming (fun y => D (γ y)) U0 T0 Q0 R g :=
  ⟨fun _ hy => h.1 _ (hm hy), fun f hf y =>
    ⟨(h.2 f hf y).1.comp hγ hm, fun q hq => ((h.2 f hf y).2 q hq).comp hγ hm⟩⟩

/-- The relative sign of two framings of one linear map is a unit. -/
theorem isUnit_relSign {D : U → T} (hD : IsLinearMap ℝ fun u : U0 => D u) {f g : Border U T}
    (hf : f.IsFraming D U0 T0 Q0) (hg : g.IsFraming D U0 T0 Q0) :
    IsUnit (relSign D U0 T0 Q0 f g) := by
  have hne := relSign_ne_zero hD hf hg (hf.index_eq hD hg)
  obtain ⟨s, hs⟩ : ∃ s : SignType, relSign D U0 T0 Q0 f g = (s : ℤ) :=
    ⟨_, relSign_eq hD hf hg (a := g.m) (b := f.m) rfl rfl (by omega) (hf.index_eq hD hg)⟩
  rw [hs] at hne ⊢
  cases s <;> simp at hne ⊢

/-- The relative sign of two continuous framings is constant on an interval. -/
theorem IsContinuousFraming.relSign_eq_of_mem {D : ℝ → U → T} {a b : ℝ} {f g : Border U T}
    (hD : ∀ t ∈ Icc a b, IsLinearMap ℝ fun u : U0 => D t u)
    (hf : IsContinuousFraming D U0 T0 Q0 (Icc a b) f)
    (hg : IsContinuousFraming D U0 T0 Q0 (Icc a b) g) {s t : ℝ} (hs : s ∈ Icc a b)
    (ht : t ∈ Icc a b) :
    relSign (D s) U0 T0 Q0 f g = relSign (D t) U0 T0 Q0 f g :=
  relSign_eq_of_continuousOn hD hf.1 hg.1 ((hf.1 s hs).index_eq (hD s hs) (hg.1 s hs))
    (fun w hw y => hg.2 w hw y) hs ht

/-- The points of the equal subdivision of the unit interval. -/
def gridPoint (N : ℕ) (i : Fin (N + 2)) : ℝ :=
  (i : ℕ) / (N + 1 : ℕ)

/-- The equal subdivision goes from zero to one, increasing. -/
theorem gridPoint_spec (N : ℕ) :
    gridPoint N 0 = 0 ∧ gridPoint N (Fin.last (N + 1)) = 1 ∧ StrictMono (gridPoint N) ∧
      ∀ i, gridPoint N i ∈ Icc (0 : ℝ) 1 := by
  have hN : (0 : ℝ) < (N + 1 : ℕ) := by positivity
  refine ⟨by simp [gridPoint], by rw [gridPoint, Fin.val_last, div_self hN.ne'],
    fun i j hij => ?_, fun i => ⟨div_nonneg (Nat.cast_nonneg _) hN.le,
      (div_le_one hN).2 (by exact_mod_cast Nat.le_of_lt_succ i.2)⟩⟩
  exact div_lt_div_of_pos_right (by exact_mod_cast hij) hN

/-- Near a row of a square of parameters one chain of borders serves. -/
theorem exists_chain {D : ℝ × ℝ → U → T}
    (hloc : ∀ p ∈ Icc (0 : ℝ) 1 ×ˢ Icc (0 : ℝ) 1, ∃ g, ∃ S ∈ 𝓝[Icc (0 : ℝ) 1 ×ˢ Icc (0 : ℝ) 1] p,
      IsContinuousFraming D U0 T0 Q0 S g)
    {σ₀ : ℝ} (hσ₀ : σ₀ ∈ Icc (0 : ℝ) 1) :
    ∃ ε > 0, ∃ (N : ℕ) (g : Fin (N + 1) → Border U T), ∀ i,
      IsContinuousFraming D U0 T0 Q0 ((Icc 0 1 ∩ Metric.ball σ₀ ε) ×ˢ
        Icc (gridPoint N i.castSucc) (gridPoint N i.succ)) (g i) := by
  set I := Icc (0 : ℝ) 1 with hI
  choose g S hS hg using hloc
  choose W hW using fun p hp => mem_nhdsWithin.1 (hS p hp)
  obtain ⟨δ, hδ, hcov⟩ := lebesgue_number_lemma_of_metric
    ((isCompact_singleton (x := σ₀)).prod (isCompact_Icc (a := (0 : ℝ)) (b := 1)))
    (c := fun p : I ×ˢ I => W p.1 p.2) (fun p => (hW p.1 p.2).1) fun x hx =>
      mem_iUnion.2 ⟨⟨x, (mem_singleton_iff.1 hx.1) ▸ hσ₀, hx.2⟩, (hW x _).2.1⟩
  obtain ⟨N, hN⟩ := exists_nat_gt (1 / δ)
  obtain ⟨g0, g1, hmono, hmem⟩ := gridPoint_spec N
  choose c hc using fun i : Fin (N + 1) =>
    hcov (σ₀, gridPoint N i.castSucc) ⟨rfl, hmem _⟩
  refine ⟨δ, hδ, N, fun i => g (c i).1 (c i).2, fun i => ?_⟩
  have hstep : gridPoint N i.succ - gridPoint N i.castSucc < δ := by
    have hN1 : (0 : ℝ) < (N + 1 : ℕ) := by positivity
    have h1 : 1 < δ * (N + 1 : ℕ) := by
      have := (div_lt_iff₀ hδ).1 hN
      push_cast
      nlinarith
    rw [gridPoint, gridPoint, ← sub_div, div_lt_iff₀ hN1]
    simpa using h1
  refine (hg _ _).comp (R := (I ∩ Metric.ball σ₀ δ) ×ˢ _) continuousOn_id fun x hx => ?_
  refine (hW _ _).2.2 ⟨hc i ?_, hx.1.1, Icc_subset_Icc (hmem _).1 (hmem _).2 hx.2⟩
  rw [Metric.mem_ball, Prod.dist_eq, max_lt_iff]
  refine ⟨hx.1.2, ?_⟩
  show dist x.2 (gridPoint N i.castSucc) < δ
  rw [Real.dist_eq, abs_lt]
  constructor <;> linarith [hx.2.1, hx.2.2]

/-- The product of relative signs along a chain on the equal subdivision. -/
def chainSign (D : ℝ → U → T) (U0 : Set U) (T0 : Set T) (Q0 : Set (U → ℝ)) {N : ℕ}
    (g : Fin (N + 1) → Border U T) (f₀ f₁ : Border U T) : ℤ :=
  relSign (D 0) U0 T0 Q0 f₀ (g 0) *
    (∏ i : Fin N, relSign (D (gridPoint N i.succ.castSucc)) U0 T0 Q0 (g i.castSucc) (g i.succ)) *
    relSign (D 1) U0 T0 Q0 (g (Fin.last N)) f₁

/-- A chain of continuous framings gives a transported sign, which is a unit. -/
theorem transportSign_chainSign {D : ℝ → U → T}
    (hlin : ∀ t ∈ Icc (0 : ℝ) 1, IsLinearMap ℝ fun u : U0 => D t u) {N : ℕ}
    {g : Fin (N + 1) → Border U T}
    (hg : ∀ i, IsContinuousFraming D U0 T0 Q0
      (Icc (gridPoint N i.castSucc) (gridPoint N i.succ)) (g i)) {f₀ f₁ : Border U T}
    (hf₀ : f₀.IsFraming (D 0) U0 T0 Q0) (hf₁ : f₁.IsFraming (D 1) U0 T0 Q0) :
    TransportSign D U0 T0 Q0 f₀ f₁ (chainSign D U0 T0 Q0 g f₀ f₁) ∧
      IsUnit (chainSign D U0 T0 Q0 g f₀ f₁) := by
  obtain ⟨h0, h1, hm, hI⟩ := gridPoint_spec N
  refine ⟨⟨fun t ht => ⟨⟨U0, rfl, hlin t ht⟩, T0, rfl⟩, N, gridPoint N, g, h0, h1, hm,
    fun i t ht => (hg i).1 t ht, fun i => (hg i).2, rfl⟩, ?_⟩
  refine ((isUnit_relSign (hlin 0 ⟨le_rfl, zero_le_one⟩) hf₀ ((hg 0).1 0 ?_)).mul
    (IsUnit.prod_iff.2 fun i _ => ?_)).mul
      (isUnit_relSign (hlin 1 ⟨zero_le_one, le_rfl⟩) ((hg _).1 1 ?_) hf₁)
  · exact ⟨le_of_eq h0, (hI _).1⟩
  · exact isUnit_relSign (hlin _ (hI _))
      ((hg i.castSucc).1 _ ⟨hm.monotone (Fin.castSucc_le_succ i.castSucc), le_rfl⟩)
      ((hg i.succ).1 _ ⟨le_rfl, hm.monotone (Fin.castSucc_le_succ i.succ)⟩)
  · exact ⟨(hI _).2, by rw [Fin.succ_last, h1]⟩

/-- **Existence of the transported sign.**  If near every parameter some border frames
continuously, framings of the two ends differ by a unit sign after transport. -/
theorem exists_transportSign_of_local {D : ℝ → U → T}
    (hlin : ∀ t ∈ Icc (0 : ℝ) 1, IsLinearMap ℝ fun u : U0 => D t u)
    (hloc : ∀ t ∈ Icc (0 : ℝ) 1, ∃ g, ∃ S ∈ 𝓝[Icc (0 : ℝ) 1] t,
      IsContinuousFraming D U0 T0 Q0 S g)
    {f₀ f₁ : Border U T} (hf₀ : f₀.IsFraming (D 0) U0 T0 Q0)
    (hf₁ : f₁.IsFraming (D 1) U0 T0 Q0) :
    ∃ s, IsUnit s ∧ TransportSign D U0 T0 Q0 f₀ f₁ s := by
  obtain ⟨ε, hε, N, g, hg⟩ := exists_chain (D := fun p => D p.2) (U0 := U0) (T0 := T0) (Q0 := Q0)
    (fun p hp => by
      obtain ⟨g, S, hS, hg⟩ := hloc p.2 hp.2
      refine ⟨g, Prod.snd ⁻¹' S, ?_, hg.comp continuousOn_snd fun _ h => h⟩
      exact (continuous_snd.continuousWithinAt.tendsto_nhdsWithin fun q hq => hq.2) hS)
    (σ₀ := 0) ⟨le_rfl, zero_le_one⟩
  have h := transportSign_chainSign hlin (fun i => (hg i).comp (γ := fun t => ((0 : ℝ), t))
    (continuous_const.prodMk continuous_id).continuousOn fun t ht =>
      ⟨⟨⟨le_rfl, zero_le_one⟩, Metric.mem_ball_self hε⟩, ht⟩) hf₀ hf₁
  exact ⟨_, h.2, h.1⟩

/-- **Homotopy invariance.**  If near every point of the square some border frames continuously
and the framings of the two edges keep their orientations, all rows carry one sign. -/
theorem transportSign_eq_of_square {D : ℝ × ℝ → U → T}
    (hlin : ∀ p ∈ Icc (0 : ℝ) 1 ×ˢ Icc (0 : ℝ) 1, IsLinearMap ℝ fun u : U0 => D p u)
    (hloc : ∀ p ∈ Icc (0 : ℝ) 1 ×ˢ Icc (0 : ℝ) 1, ∃ g, ∃ S ∈ 𝓝[Icc (0 : ℝ) 1 ×ˢ Icc (0 : ℝ) 1] p,
      IsContinuousFraming D U0 T0 Q0 S g)
    {f₀ f₁ : ℝ → Border U T}
    (hf₀ : ∀ σ₀ ∈ Icc (0 : ℝ) 1, ∃ b, ∃ S ∈ 𝓝[Icc (0 : ℝ) 1] σ₀,
      IsContinuousFraming (fun σ => D (σ, 0)) U0 T0 Q0 S b ∧ ∀ σ ∈ S,
        (f₀ σ).IsFraming (D (σ, 0)) U0 T0 Q0 ∧
          relSign (D (σ, 0)) U0 T0 Q0 (f₀ σ) b = relSign (D (σ₀, 0)) U0 T0 Q0 (f₀ σ₀) b)
    (hf₁ : ∀ σ₀ ∈ Icc (0 : ℝ) 1, ∃ b, ∃ S ∈ 𝓝[Icc (0 : ℝ) 1] σ₀,
      IsContinuousFraming (fun σ => D (σ, 1)) U0 T0 Q0 S b ∧ ∀ σ ∈ S,
        (f₁ σ).IsFraming (D (σ, 1)) U0 T0 Q0 ∧
          relSign (D (σ, 1)) U0 T0 Q0 b (f₁ σ) = relSign (D (σ₀, 1)) U0 T0 Q0 b (f₁ σ₀))
    {s s' : ℤ} (hs : TransportSign (fun τ => D (0, τ)) U0 T0 Q0 (f₀ 0) (f₁ 0) s)
    (hs' : TransportSign (fun τ => D (1, τ)) U0 T0 Q0 (f₀ 1) (f₁ 1) s') : s = s' := by
  set I := Icc (0 : ℝ) 1 with hI
  have hI0 : (0 : ℝ) ∈ I := ⟨le_rfl, zero_le_one⟩
  have hI1 : (1 : ℝ) ∈ I := ⟨zero_le_one, le_rfl⟩
  have hrow : ∀ σ ∈ I, ∃ v, TransportSign (fun τ => D (σ, τ)) U0 T0 Q0 (f₀ σ) (f₁ σ) v := by
    intro σ hσ
    obtain ⟨b, S, hS, -, hb⟩ := hf₀ σ hσ
    obtain ⟨b', S', hS', -, hb'⟩ := hf₁ σ hσ
    obtain ⟨ε, hε, N, g, hg⟩ := exists_chain hloc hσ
    exact ⟨_, (transportSign_chainSign (fun τ hτ => hlin _ ⟨hσ, hτ⟩)
      (fun i => (hg i).comp (γ := fun τ => (σ, τ))
        (continuous_const.prodMk continuous_id).continuousOn fun τ hτ =>
          ⟨⟨hσ, Metric.mem_ball_self hε⟩, hτ⟩)
      (hb σ (mem_of_mem_nhdsWithin hσ hS)).1 (hb' σ (mem_of_mem_nhdsWithin hσ hS')).1).1⟩
  choose! v hv using hrow
  rw [hs.eq_sign (hv 0 hI0), hs'.eq_sign (hv 1 hI1)]
  refine isPreconnected_Icc.constant (fun σ₀ hσ₀ => ?_) hI0 hI1
  obtain ⟨ε, hε, N, g, hg⟩ := exists_chain hloc hσ₀
  obtain ⟨b, S, hS, hbc, hb⟩ := hf₀ σ₀ hσ₀
  obtain ⟨b', S', hS', hbc', hb'⟩ := hf₁ σ₀ hσ₀
  obtain ⟨η, hη, hηsub⟩ := Metric.mem_nhdsWithin_iff.1 (inter_mem
    (inter_mem hS hS') (inter_mem_nhdsWithin I (Metric.ball_mem_nhds σ₀ hε)))
  refine ContinuousWithinAt.congr_of_eventuallyEq (f := fun _ => v σ₀) continuousWithinAt_const
    ?_ rfl
  filter_upwards [inter_mem_nhdsWithin I (Metric.ball_mem_nhds σ₀ hη)] with σ hσ
  -- the segment of parameters between `σ₀` and `σ`
  obtain ⟨lo, hlo⟩ : ∃ lo, lo = min σ₀ σ := ⟨_, rfl⟩
  obtain ⟨hi, hhi⟩ : ∃ hi, hi = max σ₀ σ := ⟨_, rfl⟩
  have hseg : ∀ x ∈ Icc lo hi, x ∈ (S ∩ S') ∩ (I ∩ Metric.ball σ₀ ε) := fun x hx => by
    refine hηsub ⟨?_, uIcc_subset_Icc hσ₀ hσ.1 (by subst hlo hhi; exact hx)⟩
    have h := hσ.2
    rw [Metric.mem_ball, Real.dist_eq, abs_lt] at h ⊢
    subst hlo hhi
    rcases le_total σ₀ σ with h' | h'
    · rw [min_eq_left h', max_eq_right h'] at hx
      constructor <;> linarith [hx.1, hx.2]
    · rw [min_eq_right h', max_eq_left h'] at hx
      constructor <;> linarith [hx.1, hx.2]
  have hσ₀s : σ₀ ∈ Icc lo hi := ⟨hlo ▸ min_le_left _ _, hhi ▸ le_max_left _ _⟩
  have hσs : σ ∈ Icc lo hi := ⟨hlo ▸ min_le_right _ _, hhi ▸ le_max_right _ _⟩
  have hrowv : ∀ x ∈ Icc lo hi, v x = chainSign (fun τ => D (x, τ)) U0 T0 Q0 g (f₀ x) (f₁ x) :=
    fun x hx => (hv x (hseg x hx).2.1).eq_sign (transportSign_chainSign
      (fun τ hτ => hlin _ ⟨(hseg x hx).2.1, hτ⟩)
      (fun i => (hg i).comp (γ := fun τ => (x, τ))
        (continuous_const.prodMk continuous_id).continuousOn fun τ hτ => ⟨(hseg x hx).2, hτ⟩)
      (hb x (hseg x hx).1.1).1 (hb' x (hseg x hx).1.2).1).1
  obtain ⟨g0, g1, hm, hmem⟩ := gridPoint_spec N
  have hcol : ∀ (i : Fin (N + 1)) τ, τ ∈ Icc (gridPoint N i.castSucc) (gridPoint N i.succ) →
      IsContinuousFraming (fun x => D (x, τ)) U0 T0 Q0 (Icc lo hi) (g i) := fun i τ hτ =>
    (hg i).comp (γ := fun x => (x, τ)) (continuous_id.prodMk continuous_const).continuousOn
      fun x hx => ⟨(hseg x hx).2, hτ⟩
  have hl : ∀ {τ}, τ ∈ I → ∀ x ∈ Icc lo hi, IsLinearMap ℝ fun u : U0 => D (x, τ) u :=
    fun hτ x hx => hlin _ ⟨(hseg x hx).2.1, hτ⟩
  have h0 : (0 : ℝ) ∈ Icc (gridPoint N (Fin.castSucc 0)) (gridPoint N (Fin.succ 0)) :=
    ⟨le_of_eq g0, (hmem _).1⟩
  have h1 : (1 : ℝ) ∈ Icc (gridPoint N (Fin.last N).castSucc) (gridPoint N (Fin.last N).succ) :=
    ⟨(hmem _).2, by rw [Fin.succ_last, g1]⟩
  have e0 : relSign (D (σ, 0)) U0 T0 Q0 (f₀ σ) (g 0) =
      relSign (D (σ₀, 0)) U0 T0 Q0 (f₀ σ₀) (g 0) := by
    have hb0 := hbc.comp (γ := id) (R := Icc lo hi) continuousOn_id fun x hx => (hseg x hx).1.1
    have hc := (hb0.relSign_eq_of_mem (hl hI0) (hcol 0 0 h0) hσs hσ₀s)
    have m : ∀ x ∈ Icc lo hi, relSign (D (x, 0)) U0 T0 Q0 (f₀ x) b *
        relSign (D (x, 0)) U0 T0 Q0 b (g 0) = relSign (D (x, 0)) U0 T0 Q0 (f₀ x) (g 0) :=
      fun x hx => relSign_mul (hl hI0 x hx) (hb x (hseg x hx).1.1).1 (hb0.1 x hx)
        ((hcol 0 0 h0).1 x hx) ((hb x (hseg x hx).1.1).1.index_eq (hl hI0 x hx) (hb0.1 x hx))
        ((hb0.1 x hx).index_eq (hl hI0 x hx) ((hcol 0 0 h0).1 x hx))
    rw [← m σ hσs, ← m σ₀ hσ₀s, (hb σ (hseg σ hσs).1.1).2]
    exact congrArg _ hc
  have e1 : relSign (D (σ, 1)) U0 T0 Q0 (g (Fin.last N)) (f₁ σ) =
      relSign (D (σ₀, 1)) U0 T0 Q0 (g (Fin.last N)) (f₁ σ₀) := by
    have hb1 := hbc'.comp (γ := id) (R := Icc lo hi) continuousOn_id fun x hx => (hseg x hx).1.2
    have hc := ((hcol _ 1 h1).relSign_eq_of_mem (hl hI1) hb1 hσs hσ₀s)
    have m : ∀ x ∈ Icc lo hi, relSign (D (x, 1)) U0 T0 Q0 (g (Fin.last N)) b' *
        relSign (D (x, 1)) U0 T0 Q0 b' (f₁ x) =
          relSign (D (x, 1)) U0 T0 Q0 (g (Fin.last N)) (f₁ x) :=
      fun x hx => relSign_mul (hl hI1 x hx) ((hcol _ 1 h1).1 x hx) (hb1.1 x hx)
        (hb' x (hseg x hx).1.2).1 (((hcol _ 1 h1).1 x hx).index_eq (hl hI1 x hx) (hb1.1 x hx))
        ((hb1.1 x hx).index_eq (hl hI1 x hx) (hb' x (hseg x hx).1.2).1)
    rw [← m σ hσs, ← m σ₀ hσ₀s, (hb' σ (hseg σ hσs).1.2).2]
    exact congrArg (· * _) hc
  rw [hrowv σ hσs, hrowv σ₀ hσ₀s]
  simp only [chainSign, e0, e1]
  congr 2
  refine Finset.prod_congr rfl fun i _ => ?_
  exact (hcol i.castSucc _ ⟨hm.monotone (Fin.castSucc_le_succ i.castSucc), le_rfl⟩).relSign_eq_of_mem
    (hl (hmem _)) (hcol i.succ _ ⟨le_rfl, hm.monotone (Fin.castSucc_le_succ i.succ)⟩) hσs hσ₀s

end FarTopology.InstantonClosed

end
