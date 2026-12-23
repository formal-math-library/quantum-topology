import Mathlib.Analysis.Normed.Group.Constructions
import Mathlib.Analysis.Normed.Ring.Basic
import Mathlib.Topology.MetricSpace.ProperSpace
import Mathlib.Topology.Order.Compact
import Mathlib.Topology.MetricSpace.Pseudo.Lemmas

/-!
# Pullbacks of locally trivial maps to the plane

For maps `p : E → B` and `f : B' → B`, a trivialisation of the pullback of `p` along `f` over a
set `A` is given by fibre coordinates `Φ : E × B' → F` and a parametrisation `Ψ : B' × F → E`.
Trivialisations over two closed sets glue when one of them retracts to their intersection, so a
pullback to the plane that is locally trivial is trivial over squares, and over the whole plane.

* `Topology.IsTrivialPullback`: trivialisations of pullbacks.
* `Topology.IsTrivialPullback.exists_glue`: gluing along a retraction.
* `Topology.exists_isTrivialPullback_univ`: local triviality over the plane gives triviality.
* `Topology.isOpenEmbedding_of_comp_eq`: a parametrisation of the fibres over an open piece of
  the base is an open embedding when the fibre is compact.
-/

open Set Filter Topology

namespace Topology

variable {E B B' F : Type*} [TopologicalSpace E] [TopologicalSpace B']
  [TopologicalSpace F]

/-- The maps `Φ` and `Ψ` trivialise the pullback of `p` along `f` over the set `A`. -/
structure IsTrivialPullback (p : E → B) (f : B' → B) (A : Set B') (Φ : E × B' → F)
    (Ψ : B' × F → E) : Prop where
  /-- The fibre coordinate is continuous on the pullback over the set. -/
  continuousOn_coord : ContinuousOn Φ {x | x.2 ∈ A ∧ p x.1 = f x.2}
  /-- The parametrisation is continuous over the set. -/
  continuousOn_param : ContinuousOn Ψ (A ×ˢ univ)
  /-- The parametrisation lies over `f`. -/
  proj_param : ∀ b ∈ A, ∀ v, p (Ψ (b, v)) = f b
  /-- The coordinate undoes the parametrisation. -/
  coord_param : ∀ b ∈ A, ∀ v, Φ (Ψ (b, v), b) = v
  /-- The parametrisation undoes the coordinate. -/
  param_coord : ∀ x, ∀ b ∈ A, p x = f b → Ψ (b, Φ (x, b)) = x

namespace IsTrivialPullback

variable {p : E → B} {f : B' → B} {A A' : Set B'} {Φ : E × B' → F} {Ψ : B' × F → E}

/-- A trivialisation restricts to smaller sets. -/
theorem mono (h : IsTrivialPullback p f A Φ Ψ) (hA : A' ⊆ A) : IsTrivialPullback p f A' Φ Ψ where
  continuousOn_coord := h.continuousOn_coord.mono fun _ hx => ⟨hA hx.1, hx.2⟩
  continuousOn_param := h.continuousOn_param.mono (prod_mono hA Subset.rfl)
  proj_param b hb := h.proj_param b (hA hb)
  coord_param b hb := h.coord_param b (hA hb)
  param_coord x b hb := h.param_coord x b (hA hb)

/-- A trivialisation pulls back along a continuous map. -/
theorem comp (h : IsTrivialPullback p f A Φ Ψ) {B'' : Type*} [TopologicalSpace B'']
    {k : B'' → B'} (hk : Continuous k) :
    IsTrivialPullback p (f ∘ k) (k ⁻¹' A) (fun x => Φ (x.1, k x.2))
      (fun q => Ψ (k q.1, q.2)) where
  continuousOn_coord := h.continuousOn_coord.comp
    (continuous_fst.prodMk (hk.comp continuous_snd)).continuousOn fun _ hx => ⟨hx.1, hx.2⟩
  continuousOn_param := h.continuousOn_param.comp
    ((hk.comp continuous_fst).prodMk continuous_snd).continuousOn fun _ hx => ⟨hx.1, mem_univ _⟩
  proj_param b hb := h.proj_param (k b) hb
  coord_param b hb := h.coord_param (k b) hb
  param_coord x b hb := h.param_coord x (k b) hb

/-- A map is continuous on a set that two closed sets cover when it is so on the two parts. -/
theorem continuousOn_of_cover {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y] {g : X → Y}
    {s C₁ C₂ : Set X} (h₁ : IsClosed C₁) (h₂ : IsClosed C₂) (hs : s ⊆ C₁ ∪ C₂)
    (hg₁ : ContinuousOn g (s ∩ C₁)) (hg₂ : ContinuousOn g (s ∩ C₂)) : ContinuousOn g s := by
  intro x hx
  have key : ∀ C : Set X, IsClosed C → ContinuousOn g (s ∩ C) →
      ContinuousWithinAt g (s ∩ C) x := by
    intro C hC hg
    by_cases hxC : x ∈ C
    · exact hg x ⟨hx, hxC⟩
    · exact continuousWithinAt_of_notMem_closure fun h =>
        hxC (closure_minimal inter_subset_right hC h)
  have h := (key C₁ h₁ hg₁).union (key C₂ h₂ hg₂)
  rwa [← inter_union_distrib_left, inter_eq_self_of_subset_left hs] at h

/-- Trivialisations over two closed sets glue, keeping the first one, when the second set
retracts to the intersection. -/
theorem exists_glue {A₁ A₂ : Set B'} {Φ₁ Φ₂ : E × B' → F} {Ψ₁ Ψ₂ : B' × F → E}
    (h₁ : IsTrivialPullback p f A₁ Φ₁ Ψ₁) (h₂ : IsTrivialPullback p f A₂ Φ₂ Ψ₂)
    (hA₁ : IsClosed A₁) (hA₂ : IsClosed A₂) {r : B' → B'} (hr : ContinuousOn r A₂)
    (hrA : MapsTo r A₂ (A₁ ∩ A₂)) (hrfix : ∀ b ∈ A₁ ∩ A₂, r b = b) :
    ∃ (Φ : E × B' → F) (Ψ : B' × F → E), IsTrivialPullback p f (A₁ ∪ A₂) Φ Ψ ∧
      (∀ x b, b ∈ A₁ → Φ (x, b) = Φ₁ (x, b)) ∧ ∀ b v, b ∈ A₁ → Ψ (b, v) = Ψ₁ (b, v) := by
  classical
  -- the change of coordinates over the intersection, moved along the retraction
  let Φ' : E × B' → F := fun x => Φ₁ (Ψ₂ (r x.2, Φ₂ x), r x.2)
  let Ψ' : B' × F → E := fun q => Ψ₂ (q.1, Φ₂ (Ψ₁ (r q.1, q.2), r q.1))
  let Φ : E × B' → F := fun x => if x.2 ∈ A₁ then Φ₁ x else Φ' x
  let Ψ : B' × F → E := fun q => if q.1 ∈ A₁ then Ψ₁ q else Ψ' q
  have hΦ₂ : ∀ x : E × B', x.2 ∈ A₂ → p x.1 = f x.2 → Φ x = Φ' x := by
    intro x hb hx
    by_cases h : x.2 ∈ A₁
    · simp only [Φ, Φ', if_pos h, hrfix x.2 ⟨h, hb⟩]
      rw [h₂.param_coord x.1 x.2 hb hx]
    · simp only [Φ, if_neg h]
  have hΨ₂ : ∀ q : B' × F, q.1 ∈ A₂ → Ψ q = Ψ' q := by
    intro q hb
    by_cases h : q.1 ∈ A₁
    · simp only [Ψ, Ψ', if_pos h, hrfix q.1 ⟨h, hb⟩]
      rw [h₂.param_coord _ q.1 hb (h₁.proj_param q.1 h q.2)]
    · simp only [Ψ, if_neg h]
  refine ⟨Φ, Ψ, ⟨?_, ?_, ?_, ?_, ?_⟩, fun x b hb => if_pos hb, fun b v hb => if_pos hb⟩
  · refine continuousOn_of_cover (C₁ := Prod.snd ⁻¹' A₁) (C₂ := Prod.snd ⁻¹' A₂)
      (hA₁.preimage continuous_snd) (hA₂.preimage continuous_snd) (fun x hx => hx.1) ?_ ?_
    · exact (h₁.continuousOn_coord.mono fun x hx => ⟨hx.2, hx.1.2⟩).congr fun x hx => if_pos hx.2
    · have hr' : ContinuousOn (fun x : E × B' => r x.2)
          {x | x.2 ∈ A₂ ∧ p x.1 = f x.2} :=
        hr.comp continuous_snd.continuousOn fun x hx => hx.1
      have hc : ContinuousOn Φ' {x | x.2 ∈ A₂ ∧ p x.1 = f x.2} := by
        refine h₁.continuousOn_coord.comp ((h₂.continuousOn_param.comp
          (hr'.prodMk h₂.continuousOn_coord) fun x hx => ⟨(hrA hx.1).2, mem_univ _⟩).prodMk hr')
          fun x hx => ⟨(hrA hx.1).1, h₂.proj_param _ (hrA hx.1).2 _⟩
      exact (hc.mono fun x hx => ⟨hx.2, hx.1.2⟩).congr fun x hx => hΦ₂ x hx.2 hx.1.2
  · refine continuousOn_of_cover (C₁ := Prod.fst ⁻¹' A₁) (C₂ := Prod.fst ⁻¹' A₂)
      (hA₁.preimage continuous_fst) (hA₂.preimage continuous_fst) (fun x hx => hx.1) ?_ ?_
    · exact (h₁.continuousOn_param.mono fun x hx => ⟨hx.2, mem_univ _⟩).congr
        fun x hx => if_pos hx.2
    · have hr' : ContinuousOn (fun q : B' × F => r q.1) (A₂ ×ˢ univ) :=
        hr.comp continuous_fst.continuousOn fun x hx => hx.1
      have hc : ContinuousOn Ψ' (A₂ ×ˢ univ) := by
        refine h₂.continuousOn_param.comp (continuous_fst.continuousOn.prodMk
          (h₂.continuousOn_coord.comp ((h₁.continuousOn_param.comp
            (hr'.prodMk continuous_snd.continuousOn) fun x hx => ⟨(hrA hx.1).1, mem_univ _⟩).prodMk
            hr') fun x hx => ⟨(hrA hx.1).2, h₁.proj_param _ (hrA hx.1).1 _⟩))
          fun x hx => ⟨hx.1, mem_univ _⟩
      exact (hc.mono fun x hx => ⟨hx.2, mem_univ _⟩).congr fun x hx => hΨ₂ x hx.2
  · intro b hb v
    by_cases h : b ∈ A₁
    · simp only [Ψ, if_pos h]
      exact h₁.proj_param b h v
    · simp only [Ψ, if_neg h]
      exact h₂.proj_param b (hb.resolve_left h) _
  · intro b hb v
    by_cases h : b ∈ A₁
    · simp only [Φ, Ψ, if_pos h]
      exact h₁.coord_param b h v
    · have h2 : b ∈ A₂ := hb.resolve_left h
      simp only [Φ, Φ', Ψ, Ψ', if_neg h]
      rw [h₂.coord_param b h2,
        h₂.param_coord _ (r b) (hrA h2).2 (h₁.proj_param _ (hrA h2).1 v),
        h₁.coord_param _ (hrA h2).1]
  · intro x b hb hx
    by_cases h : b ∈ A₁
    · simp only [Φ, Ψ, if_pos h]
      exact h₁.param_coord x b h hx
    · have h2 : b ∈ A₂ := hb.resolve_left h
      simp only [Φ, Φ', Ψ, Ψ', if_neg h]
      rw [h₁.param_coord _ (r b) (hrA h2).1 (h₂.proj_param _ (hrA h2).2 _),
        h₂.coord_param _ (hrA h2).2, h₂.param_coord x b h2 hx]

end IsTrivialPullback

variable {p : E → B} {f : ℝ × ℝ → B}

/-- A locally trivial pullback to the plane is trivial over every rectangle. -/
theorem exists_isTrivialPullback_rectangle
    (h : ∀ b, ∃ A ∈ 𝓝 b, ∃ (Φ : E × (ℝ × ℝ) → F) (Ψ : (ℝ × ℝ) × F → E),
      IsTrivialPullback p f A Φ Ψ) {a a' c c' : ℝ} (ha : a ≤ a') (hc : c ≤ c') :
    ∃ (Φ : E × (ℝ × ℝ) → F) (Ψ : (ℝ × ℝ) × F → E),
      IsTrivialPullback p f (Icc a a' ×ˢ Icc c c') Φ Ψ := by
  choose A hA Φ Ψ hΦ using h
  obtain ⟨δ, hδ, hball⟩ := lebesgue_number_lemma_of_metric
    (isCompact_Icc.prod isCompact_Icc (s := Icc a a') (t := Icc c c'))
    (fun b => isOpen_interior (s := A b))
    (fun b _ => mem_iUnion.2 ⟨b, mem_interior_iff_mem_nhds.2 (hA b)⟩)
  have hsmall : ∀ x x' y y', a ≤ x → x ≤ a' → c ≤ y → y ≤ c' → x' < x + δ → y' < y + δ →
      ∃ (Φ : E × (ℝ × ℝ) → F) (Ψ : (ℝ × ℝ) × F → E),
        IsTrivialPullback p f (Icc x x' ×ˢ Icc y y') Φ Ψ := by
    intro x x' y y' hx hx' hy hy' hxδ hyδ
    obtain ⟨i, hi⟩ := hball (x, y) ⟨⟨hx, hx'⟩, hy, hy'⟩
    refine ⟨Φ i, Ψ i, (hΦ i).mono fun z hz => interior_subset (hi ?_)⟩
    rw [Metric.mem_ball, Prod.dist_eq, Real.dist_eq, Real.dist_eq, max_lt_iff,
      abs_lt, abs_lt]
    obtain ⟨⟨h1, h2⟩, h3, h4⟩ := hz
    exact ⟨⟨by linarith, by linarith⟩, by linarith, by linarith⟩
  -- strips of width less than `δ` first, in steps of length `δ / 2`
  have hcol : ∀ x x', a ≤ x → x ≤ a' → x ≤ x' → x' < x + δ → ∀ (n : ℕ) (y : ℝ), c ≤ y → y ≤ c' →
      y ≤ c + n * (δ / 2) → ∃ (Φ : E × (ℝ × ℝ) → F) (Ψ : (ℝ × ℝ) × F → E),
        IsTrivialPullback p f (Icc x x' ×ˢ Icc c y) Φ Ψ := by
    intro x x' hx hx' hxx hxδ n
    induction n with
    | zero =>
      intro y hy hy' hyn
      rw [Nat.cast_zero] at hyn
      exact hsmall x x' c y hx hx' le_rfl (by linarith) hxδ (by linarith)
    | succ n ih =>
      intro y hy hy' hyn
      push_cast at hyn
      rcases le_or_gt y (c + n * (δ / 2)) with hle | hlt
      · exact ih y hy hy' hle
      obtain ⟨Φ₁, Ψ₁, h₁⟩ := ih (c + n * (δ / 2)) (by nlinarith) (by linarith) le_rfl
      obtain ⟨Φ₂, Ψ₂, h₂⟩ := hsmall x x' (c + n * (δ / 2)) y hx hx' (by nlinarith)
        (by linarith) hxδ (by linarith)
      obtain ⟨Φ₀, Ψ₀, h₀, -, -⟩ := h₁.exists_glue h₂ (isClosed_Icc.prod isClosed_Icc)
        (isClosed_Icc.prod isClosed_Icc)
        (r := fun z => (z.1, c + n * (δ / 2)))
        (continuous_fst.prodMk continuous_const).continuousOn
        (fun z hz => ⟨⟨hz.1, by constructor <;> nlinarith⟩, hz.1, le_rfl, hlt.le⟩)
        (fun z hz => Prod.ext rfl (le_antisymm hz.2.2.1 hz.1.2.2))
      refine ⟨Φ₀, Ψ₀, h₀.mono fun z hz => ?_⟩
      rcases le_or_gt z.2 (c + n * (δ / 2)) with h' | h'
      · exact Or.inl ⟨hz.1, hz.2.1, h'⟩
      · exact Or.inr ⟨hz.1, h'.le, hz.2.2⟩
  obtain ⟨m, hm⟩ := exists_nat_gt ((c' - c) / (δ / 2))
  rw [div_lt_iff₀ (by linarith)] at hm
  have hrow : ∀ (n : ℕ) (x : ℝ), a ≤ x → x ≤ a' → x ≤ a + n * (δ / 2) →
      ∃ (Φ : E × (ℝ × ℝ) → F) (Ψ : (ℝ × ℝ) × F → E),
        IsTrivialPullback p f (Icc a x ×ˢ Icc c c') Φ Ψ := by
    intro n
    induction n with
    | zero =>
      intro x hx hx' hxn
      rw [Nat.cast_zero] at hxn
      exact hcol a x le_rfl (by linarith) hx (by linarith) m c' hc le_rfl (by linarith)
    | succ n ih =>
      intro x hx hx' hxn
      push_cast at hxn
      rcases le_or_gt x (a + n * (δ / 2)) with hle | hlt
      · exact ih x hx hx' hle
      obtain ⟨Φ₁, Ψ₁, h₁⟩ := ih (a + n * (δ / 2)) (by nlinarith) (by linarith) le_rfl
      obtain ⟨Φ₂, Ψ₂, h₂⟩ := hcol (a + n * (δ / 2)) x (by nlinarith) (by linarith) hlt.le
        (by linarith) m c' hc le_rfl (by linarith)
      obtain ⟨Φ₀, Ψ₀, h₀, -, -⟩ := h₁.exists_glue h₂ (isClosed_Icc.prod isClosed_Icc)
        (isClosed_Icc.prod isClosed_Icc)
        (r := fun z => (a + n * (δ / 2), z.2))
        (continuous_const.prodMk continuous_snd).continuousOn
        (fun z hz => ⟨⟨by constructor <;> nlinarith, hz.2⟩, ⟨le_rfl, hlt.le⟩, hz.2⟩)
        (fun z hz => Prod.ext (le_antisymm hz.2.1.1 hz.1.1.2) rfl)
      refine ⟨Φ₀, Ψ₀, h₀.mono fun z hz => ?_⟩
      rcases le_or_gt z.1 (a + n * (δ / 2)) with h' | h'
      · exact Or.inl ⟨⟨hz.1.1, h'⟩, hz.2⟩
      · exact Or.inr ⟨⟨h'.le, hz.1.2⟩, hz.2⟩
  obtain ⟨l, hl⟩ := exists_nat_gt ((a' - a) / (δ / 2))
  rw [div_lt_iff₀ (by linarith)] at hl
  exact hrow l a' ha le_rfl (by linarith)

/-- A locally trivial pullback to the plane is trivial. -/
theorem exists_isTrivialPullback_univ
    (h : ∀ b, ∃ A ∈ 𝓝 b, ∃ (Φ : E × (ℝ × ℝ) → F) (Ψ : (ℝ × ℝ) × F → E),
      IsTrivialPullback p f A Φ Ψ) :
    ∃ (Φ : E × (ℝ × ℝ) → F) (Ψ : (ℝ × ℝ) × F → E), IsTrivialPullback p f univ Φ Ψ := by
  let Q : ℕ → Set (ℝ × ℝ) := fun k => Icc (-(k + 1 : ℝ)) (k + 1) ×ˢ Icc (-(k + 1 : ℝ)) (k + 1)
  have hQc : ∀ k, IsClosed (Q k) := fun k => isClosed_Icc.prod isClosed_Icc
  have hQmono : Monotone Q := fun i j hij => by
    have : (i : ℝ) ≤ j := by exact_mod_cast hij
    exact prod_mono (Icc_subset_Icc (by linarith) (by linarith))
      (Icc_subset_Icc (by linarith) (by linarith))
  let T := fun k : ℕ => {u : (E × (ℝ × ℝ) → F) × ((ℝ × ℝ) × F → E) //
    IsTrivialPullback p f (Q k) u.1 u.2}
  have step : ∀ k (u : T k), ∃ u' : T (k + 1),
      (∀ x b, b ∈ Q k → u'.1.1 (x, b) = u.1.1 (x, b)) ∧
        ∀ b v, b ∈ Q k → u'.1.2 (b, v) = u.1.2 (b, v) := by
    intro k u
    obtain ⟨Φ₂, Ψ₂, h₂⟩ := exists_isTrivialPullback_rectangle h
      (show -((k + 1 : ℕ) + 1 : ℝ) ≤ (k + 1 : ℕ) + 1 by push_cast; linarith)
      (show -((k + 1 : ℕ) + 1 : ℝ) ≤ (k + 1 : ℕ) + 1 by push_cast; linarith)
    let cl : ℝ → ℝ := fun s => max (-(k + 1 : ℝ)) (min (k + 1) s)
    have hcl : ∀ s, cl s ∈ Icc (-(k + 1 : ℝ)) (k + 1) := fun s =>
      ⟨le_max_left _ _, max_le (by linarith) (min_le_left _ _)⟩
    have hclfix : ∀ s ∈ Icc (-(k + 1 : ℝ)) (k + 1), cl s = s := fun s hs => by
      simp only [cl, min_eq_right hs.2, max_eq_right hs.1]
    have hsub : Q k ⊆ Q (k + 1) := hQmono k.le_succ
    obtain ⟨Φ, Ψ, h₀, hΦ, hΨ⟩ := u.2.exists_glue (A₂ := Q (k + 1)) h₂ (hQc k) (hQc (k + 1))
      (r := fun z => (cl z.1, cl z.2)) (by fun_prop)
      (fun z _ => ⟨⟨hcl _, hcl _⟩, hsub ⟨hcl _, hcl _⟩⟩)
      (fun z hz => Prod.ext (hclfix _ hz.1.1) (hclfix _ hz.1.2))
    exact ⟨⟨(Φ, Ψ), h₀.mono subset_union_right⟩, hΦ, hΨ⟩
  choose next hnextΦ hnextΨ using step
  obtain ⟨Φ₀, Ψ₀, h₀⟩ := exists_isTrivialPullback_rectangle h
    (show -((0 : ℕ) + 1 : ℝ) ≤ (0 : ℕ) + 1 by simp)
    (show -((0 : ℕ) + 1 : ℝ) ≤ (0 : ℕ) + 1 by simp)
  let u : ∀ k, T k := fun k => Nat.rec ⟨(Φ₀, Ψ₀), h₀⟩ next k
  have hagree : ∀ i j, i ≤ j → ∀ b ∈ Q i,
      (∀ x, (u j).1.1 (x, b) = (u i).1.1 (x, b)) ∧ ∀ v, (u j).1.2 (b, v) = (u i).1.2 (b, v) := by
    intro i j hij
    induction j, hij using Nat.le_induction with
    | base => exact fun b _ => ⟨fun _ => rfl, fun _ => rfl⟩
    | succ j hij ih =>
      exact fun b hb => ⟨fun x => (hnextΦ j (u j) x b (hQmono hij hb)).trans ((ih b hb).1 x),
        fun v => (hnextΨ j (u j) b v (hQmono hij hb)).trans ((ih b hb).2 v)⟩
  let N : ℝ × ℝ → ℕ := fun b => ⌈‖b‖⌉₊
  have hN : ∀ (b : ℝ × ℝ) (k : ℕ), ‖b‖ ≤ k + 1 → b ∈ Q k := fun b k hb => by
    rw [Prod.norm_def, max_le_iff, Real.norm_eq_abs, Real.norm_eq_abs, abs_le, abs_le] at hb
    exact hb
  have hNQ : ∀ b, b ∈ Q (N b) := fun b =>
    hN b _ (by linarith [Nat.le_ceil ‖b‖])
  have hNk : ∀ b k, b ∈ Q k →
      (∀ x, (u (N b)).1.1 (x, b) = (u k).1.1 (x, b)) ∧
        ∀ v, (u (N b)).1.2 (b, v) = (u k).1.2 (b, v) := by
    intro b k hb
    obtain ⟨h1, h1'⟩ := hagree _ _ (le_max_left (N b) k) b (hNQ b)
    obtain ⟨h2, h2'⟩ := hagree _ _ (le_max_right (N b) k) b hb
    exact ⟨fun x => (h1 x).symm.trans (h2 x), fun v => (h1' v).symm.trans (h2' v)⟩
  have hnhds : ∀ b : ℝ × ℝ, Q (N b + 1) ∈ 𝓝 b := fun b => by
    refine mem_of_superset (Metric.ball_mem_nhds b one_pos) fun z hz => hN z _ ?_
    rw [mem_ball_iff_norm] at hz
    push_cast
    linarith [norm_le_norm_add_norm_sub' z b, Nat.le_ceil ‖b‖]
  refine ⟨fun x => (u (N x.2)).1.1 x, fun q => (u (N q.1)).1.2 q, ?_, ?_,
    fun b _ v => (u (N b)).2.proj_param b (hNQ b) v,
    fun b _ v => (u (N b)).2.coord_param b (hNQ b) v,
    fun x b _ hx => (u (N b)).2.param_coord x b (hNQ b) hx⟩
  · intro x hx
    have hU := continuous_snd.continuousAt.preimage_mem_nhds (x := x) (hnhds x.2)
    refine (continuousWithinAt_inter hU).1 ?_
    refine ContinuousWithinAt.congr
      ((((u (N x.2 + 1)).2.continuousOn_coord).continuousWithinAt
        ⟨mem_of_mem_nhds (hnhds x.2), hx.2⟩).mono
        fun z hz => ⟨hz.2, hz.1.2⟩) (fun z hz => (hNk z.2 _ hz.2).1 z.1)
      ((hNk x.2 _ (mem_of_mem_nhds (hnhds x.2))).1 x.1)
  · intro q hq
    have hU := continuous_fst.continuousAt.preimage_mem_nhds (x := q) (hnhds q.1)
    refine (continuousWithinAt_inter hU).1 ?_
    refine ContinuousWithinAt.congr
      ((((u (N q.1 + 1)).2.continuousOn_param).continuousWithinAt
        ⟨mem_of_mem_nhds (hnhds q.1), mem_univ _⟩).mono
        fun z hz => ⟨hz.2, mem_univ _⟩) (fun z hz => (hNk z.1 _ hz.2).2 z.2)
      ((hNk q.1 _ (mem_of_mem_nhds (hnhds q.1))).2 q.2)

/-- A continuous family of parametrisations of the fibres of `p` over an open piece `f` of the
base, with compact fibre, is an open embedding onto the preimage of the piece. -/
theorem isOpenEmbedding_of_comp_eq [TopologicalSpace B] [T2Space E] [CompactSpace F]
    [LocallyCompactSpace B']
    (hp : Continuous p) {f : B' → B} (hf : IsOpenEmbedding f) {e : B' × F → E}
    (he : Continuous e) (hpe : ∀ q, p (e q) = f q.1)
    (hinj : ∀ b, Function.Injective fun v => e (b, v))
    (hsurj : ∀ b x, p x = f b → ∃ v, e (b, v) = x) :
    IsOpenEmbedding e ∧ range e = p ⁻¹' range f := by
  refine ⟨.of_continuous_injective_isOpenMap he ?_ fun W hW => isOpen_iff_mem_nhds.2 ?_, ?_⟩
  · rintro ⟨b, v⟩ ⟨b', v'⟩ hq
    obtain rfl : b = b' := hf.injective (by rw [← hpe (b, v), hq, hpe])
    exact Prod.ext rfl (hinj b hq)
  · rintro _ ⟨⟨b, v⟩, hbv, rfl⟩
    obtain ⟨K, hK, hbK⟩ := exists_compact_mem_nhds b
    have hC : IsClosed (e '' ((K ×ˢ univ) \ W)) :=
      (((hK.prod isCompact_univ).diff hW).image he).isClosed
    have hO : p ⁻¹' (f '' interior K) ∈ 𝓝 (e (b, v)) :=
      ((hf.isOpenMap _ isOpen_interior).preimage hp).mem_nhds
        ⟨b, mem_interior_iff_mem_nhds.2 hbK, (hpe (b, v)).symm⟩
    have hnC : e (b, v) ∉ e '' ((K ×ˢ univ) \ W) := by
      rintro ⟨⟨b', v'⟩, ⟨-, hnW⟩, hq⟩
      obtain rfl : b' = b := hf.injective (by rw [← hpe (b', v'), hq, hpe])
      obtain rfl : v' = v := hinj b' hq
      exact hnW hbv
    refine mem_of_superset (inter_mem hO (hC.isOpen_compl.mem_nhds hnC)) ?_
    rintro x ⟨⟨b', hb', hbx⟩, hxC⟩
    obtain ⟨v', rfl⟩ := hsurj b' x hbx.symm
    by_contra h
    exact hxC ⟨(b', v'), ⟨⟨interior_subset hb', mem_univ _⟩,
      fun hW' => h ⟨_, hW', rfl⟩⟩, rfl⟩
  · ext x
    constructor
    · rintro ⟨q, rfl⟩
      exact ⟨q.1, (hpe q).symm⟩
    · rintro ⟨b, hb⟩
      obtain ⟨v, hv⟩ := hsurj b x hb.symm
      exact ⟨_, hv⟩

end Topology
