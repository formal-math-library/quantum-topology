/-
The number of events of a chain of slides in general position.
-/
import Canon.Lemmas.LowDimensionalTopology.Moves.SlideEvents
import Canon.Lemmas.Reidemeister.Genericity

/-!
# Counting along a chain of slides

A chain of `S` slides of polygons with `n` vertices can be shadowed by slides in general
position.  Every given slide becomes some slides without event and one slide with at most
`n ^ 2 + n ^ 3` events.  So a relation that composes additively and costs the number of events
along a slide in general position costs at most `S * (n ^ 2 + n ^ 3)` along the whole chain.

## Main results

* `LowDimensionalTopology.rel_of_slides`.
-/

open Set Reidemeister

namespace LowDimensionalTopology

variable {ι E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [Fintype ι] [DecidableEq ι]
  {π : E →L[ℝ] EuclideanSpace ℝ (Fin 2)} {next : ι → ι} {U : Set (ι → E)}
  {r : ℕ → (ι → E) → (ι → E) → Prop}

/-- Configurations of a ball of configurations in general position are related with count zero,
if a slide without event is. -/
theorem rel_zero_of_ball {c : ι → E} {ε : ℝ}
    (hball : ∀ x : ι → E, (∀ a, ‖x a - c a‖ ≤ ε) →
      IsEmbedded next x ∧ x ∈ U ∧ IncidenceFree next fun a => π (x a))
    (hrefl : ∀ x : ι → E, IsEmbedded next x → x ∈ U →
      IncidenceFree next (fun a => π (x a)) → r 0 x x)
    (htrans : ∀ {b b' : ℕ} {x y z : ι → E}, IsEmbedded next y → y ∈ U →
      IncidenceFree next (fun a => π (y a)) → r b x y → r b' y z → r (b + b') x z)
    (hstep : ∀ (x : ι → E) (m : ι) (p : E),
      (∀ τ ∈ Icc (0 : ℝ) 1, IsEmbedded next (slideAt x m p τ) ∧ slideAt x m p τ ∈ U ∧
        IncidenceFree next fun a => π (slideAt x m p τ a)) → r 0 x (Function.update x m p))
    {v w : ι → E} (hv : ∀ a, ‖v a - c a‖ ≤ ε) (hw : ∀ a, ‖w a - c a‖ ≤ ε) : r 0 v w := by
  have h := chainWithin_of_ball (U := Set.univ)
    (R := fun x y => r 0 x y ∧ ∀ a, ‖y a - c a‖ ≤ ε) (fun _ _ => mem_univ _)
    (fun x m p hin => ⟨hstep x m p fun τ hτ => hball _ (hin τ hτ),
      slideAt_one x m p ▸ hin 1 (right_mem_Icc.2 zero_le_one)⟩) hv hw
  suffices r 0 v w ∧ ∀ a, ‖w a - c a‖ ≤ ε from this.1
  clear hw
  induction h with
  | refl =>
    obtain ⟨h₁, h₂, h₃⟩ := hball v hv
    exact ⟨hrefl v h₁ h₂ h₃, hv⟩
  | tail _ hbc ih =>
    obtain ⟨h₁, h₂, h₃⟩ := hball _ ih.2
    exact ⟨htrans h₁ h₂ h₃ ih.1 hbc.1.1, hbc.1.2⟩

/-- **Counting along a chain of slides.**  Let `γ` be a chain of `S` slides inside the open set
`U` with both ends in general position.  Let the relations `r b` compose additively at
configurations in general position, be reflexive there for `b = 0`, and let a slide in `U` in
general position be related with the number of its events.  Then the ends of the chain are related
with `S * (n ^ 2 + n ^ 3)`, `n` being the number of vertices. -/
theorem rel_of_slides (hπ : Function.Surjective π) (hinj : Function.Injective next)
    (hU : IsOpen U)
    (hrefl : ∀ x : ι → E, IsEmbedded next x → x ∈ U →
      IncidenceFree next (fun a => π (x a)) → r 0 x x)
    (htrans : ∀ {b b' : ℕ} {x y z : ι → E}, IsEmbedded next y → y ∈ U →
      IncidenceFree next (fun a => π (y a)) → r b x y → r b' y z → r (b + b') x z)
    (hmono : ∀ {b b' : ℕ} {x y : ι → E}, b ≤ b' → r b x y → r b' x y)
    (hslide : ∀ (x : ι → E) (m : ι) (p : E) (T : Finset ℝ),
      (∀ τ ∈ Icc (0 : ℝ) 1, IsEmbedded next (slideAt x m p τ) ∧ slideAt x m p τ ∈ U) →
      (∀ τ ∈ Icc (0 : ℝ) 1, τ ∉ T → IncidenceFree next fun a => π (slideAt x m p τ a)) →
      (∀ τ ∈ T, τ ∈ Ioo (0 : ℝ) 1 ∧ SingleEvent next fun a => π (slideAt x m p τ a)) →
      r T.card x (Function.update x m p))
    {S : ℕ} {γ : ℕ → ι → E}
    (hγ : ∀ i < S, Slide next (γ i) (γ (i + 1)) ∧ segment ℝ (γ i) (γ (i + 1)) ⊆ U)
    (h₀ : IsEmbedded next (γ 0)) (h₀U : γ 0 ∈ U) (h₀f : IncidenceFree next fun a => π (γ 0 a))
    (hSf : IncidenceFree next fun a => π (γ S a)) :
    r (S * (Fintype.card ι ^ 2 + Fintype.card ι ^ 3)) (γ 0) (γ S) := by
  set B := Fintype.card ι ^ 2 + Fintype.card ι ^ 3
  have hstep : ∀ (x : ι → E) (m : ι) (p : E),
      (∀ τ ∈ Icc (0 : ℝ) 1, IsEmbedded next (slideAt x m p τ) ∧ slideAt x m p τ ∈ U ∧
        IncidenceFree next fun a => π (slideAt x m p τ a)) → r 0 x (Function.update x m p) :=
    fun x m p h => hslide x m p ∅ (fun τ hτ => ⟨(h τ hτ).1, (h τ hτ).2.1⟩)
      (fun τ hτ _ => (h τ hτ).2.2) (by simp)
  suffices key : ∀ S, ∀ γ : ℕ → ι → E,
      (∀ i < S, Slide next (γ i) (γ (i + 1)) ∧ segment ℝ (γ i) (γ (i + 1)) ⊆ U) →
      IsEmbedded next (γ 0) → γ 0 ∈ U → IncidenceFree next (fun a => π (γ S a)) →
      ∃ δ > 0, ∀ v' : ι → E, IsEmbedded next v' → IncidenceFree next (fun a => π (v' a)) →
        (∀ a, ‖v' a - γ 0 a‖ < δ) → r (S * B) v' (γ S) by
    obtain ⟨δ, hδ, H⟩ := key S γ hγ h₀ h₀U hSf
    exact H _ h₀ h₀f fun a => by simp [hδ]
  clear hγ h₀ h₀U h₀f hSf γ S
  intro S
  induction S with
  | zero =>
    intro γ _ he hU₀ hf
    obtain ⟨ρ₀, hρ₀, hb₀⟩ := exists_regular_ball π hinj he hf
    obtain ⟨ρ₁, hρ₁, hb₁⟩ := exists_forall_norm_sub_le_mem hU hU₀
    refine ⟨min ρ₀ ρ₁, lt_min hρ₀ hρ₁, fun v' _ _ hclose => ?_⟩
    rw [zero_mul]
    refine rel_zero_of_ball (c := γ 0) (ε := min ρ₀ ρ₁) (fun x hx => ?_) hrefl htrans hstep
      (fun a => (hclose a).le) fun a => by simp [hρ₀.le, hρ₁.le]
    obtain ⟨h₁, h₂⟩ := hb₀ x fun a => (hx a).trans (min_le_left _ _)
    exact ⟨h₁, hb₁ x fun a => (hx a).trans (min_le_right _ _), h₂⟩
  | succ S ih =>
    intro γ hγ _ _ hf
    obtain ⟨⟨m, q, hq, hemb⟩, hseg⟩ := hγ 0 S.succ_pos
    rw [hq, segment_update_subset_iff] at hseg
    have h1 : γ 1 = slideAt (γ 0) m q 1 := by rw [slideAt_one]; exact hq
    obtain ⟨δ₁, hδ₁, ih'⟩ := ih (fun i => γ (i + 1)) (fun i hi => hγ (i + 1) (by omega))
      (by rw [h1]; exact hemb 1 (right_mem_Icc.2 zero_le_one))
      (by rw [h1]; exact hseg 1 (right_mem_Icc.2 zero_le_one)) hf
    obtain ⟨ε, hε, hmargin⟩ := exists_margin ((isOpen_setOf_isEmbedded hinj).inter hU)
      fun τ hτ => show slideAt (γ 0) m q τ ∈ _ ∩ U from ⟨hemb τ hτ, hseg τ hτ⟩
    have hμ : 0 < min δ₁ ε := lt_min hδ₁ hε
    refine ⟨min δ₁ ε / 2, by positivity, fun v' hev' hv' hclose => ?_⟩
    have hv'U : v' ∈ U := by
      have h := (hmargin v' q (fun a => (hclose a).trans_le (by linarith [min_le_right δ₁ ε]))
        (by simpa using hε) 0 (left_mem_Icc.2 zero_le_one)).2
      rwa [slideAt_zero] at h
    -- a small ball around the configuration, inside which the pivots are put
    obtain ⟨ρ₀, hρ₀, hb₀⟩ := exists_regular_ball π hinj hev' hv'
    obtain ⟨ρ₁, hρ₁, hb₁⟩ := exists_forall_norm_sub_le_mem hU hv'U
    set ρ := min (min ρ₀ ρ₁) (min δ₁ ε / 4) with hρdef
    have hρ : 0 < ρ := lt_min (lt_min hρ₀ hρ₁) (by positivity)
    have hball : ∀ x : ι → E, (∀ a, ‖x a - v' a‖ ≤ ρ) →
        IsEmbedded next x ∧ x ∈ U ∧ IncidenceFree next fun a => π (x a) := fun x hx => by
      obtain ⟨h₁, h₂⟩ := hb₀ x fun a => (hx a).trans ((min_le_left _ _).trans (min_le_left _ _))
      exact ⟨h₁, hb₁ x fun a => (hx a).trans ((min_le_left _ _).trans (min_le_right _ _)), h₂⟩
    obtain ⟨u, hu⟩ := Finite.injective_iff_surjective.1 hinj m
    obtain ⟨v₂, hv₂ball, hanchor⟩ := exists_pivots hπ hinj hρ
      (fun x hx => ⟨(hball x hx).1, (hball x hx).2.2⟩) hu
    have hr₁ : r 0 v' v₂ :=
      rel_zero_of_ball hball hrefl htrans hstep (fun a => by simp [hρ.le]) hv₂ball
    obtain ⟨he₂, hU₂, hf₂⟩ := hball v₂ hv₂ball
    have hclose₂ : ∀ a, ‖v₂ a - γ 0 a‖ < min δ₁ ε := fun a =>
      calc ‖v₂ a - γ 0 a‖ ≤ ‖v₂ a - v' a‖ + ‖v' a - γ 0 a‖ := norm_sub_le_norm_sub_add_norm_sub ..
        _ < min δ₁ ε := by
          linarith [hv₂ball a, hclose a, min_le_right (min ρ₀ ρ₁) (min δ₁ ε / 4)]
    -- the slide with a target in general position
    obtain ⟨q', hq', hq''⟩ := exists_near_forall_not_onLine hπ
      (finite_targetPoint (hf₂.finite_fixedPoint hinj he₂.next_ne he₂.next_next_ne m)) q hμ
    have hin := hmargin v₂ q' (fun a => (hclose₂ a).trans_le (min_le_right _ _))
      (hq'.trans_le (min_le_right _ _))
    obtain ⟨T, hfree, hevents⟩ := exists_finset_events hinj he₂.next_ne he₂.next_next_ne hf₂ hu
      hanchor fun p p' hp hp' hpp => hq'' p hp p' hp' hpp
    simp only [← map_slideAt_eq_update] at hfree hevents
    have hr₂ : r B v₂ (Function.update v₂ m q') :=
      hmono (card_singleEvents_le π hinj he₂ hfree hevents)
        (hslide v₂ m q' T (fun τ hτ => hin τ hτ) hfree hevents)
    have he₃ : IsEmbedded next (slideAt v₂ m q' 1) ∧ slideAt v₂ m q' 1 ∈ U :=
      hin 1 (right_mem_Icc.2 zero_le_one)
    have hf₃ : IncidenceFree next fun a => π (slideAt v₂ m q' 1 a) :=
      hfree 1 (right_mem_Icc.2 zero_le_one) fun h => lt_irrefl _ (hevents 1 h).1.2
    rw [slideAt_one] at he₃ hf₃
    have hnear : ∀ a, ‖Function.update v₂ m q' a - γ 1 a‖ < δ₁ := fun a => by
      rw [hq]
      rcases eq_or_ne a m with rfl | ha
      · simpa using hq'.trans_le (min_le_left _ _)
      · simpa [ha] using (hclose₂ a).trans_le (min_le_left _ _)
    have hr₃ := ih' _ he₃.1 hf₃ hnear
    refine hmono (le_of_eq ?_)
      (htrans he₂ hU₂ hf₂ hr₁ (htrans he₃.1 he₃.2 hf₃ hr₂ hr₃))
    ring

end LowDimensionalTopology
