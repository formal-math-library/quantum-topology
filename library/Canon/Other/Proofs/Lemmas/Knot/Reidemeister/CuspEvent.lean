import Canon.Other.Proofs.Lemmas.Analysis.CuspUnfolding
import Canon.Other.Proofs.Lemmas.Knot.Reidemeister.Events
import Canon.Other.Proofs.Lemmas.Knot.Reidemeister.Steps

/-!
# A cusp of a moving link

Near the time of a cusp the codes on one side in time have one more crossing, both visits of
which follow each other directly. They are related to the codes on the other side by one first
Reidemeister move.
-/

noncomputable section

open Set Filter Topology

namespace Canon

namespace LinkDiagram

/-- If the visits of one code are those of another and two more of one crossing, which follow each
other directly, then that crossing is a kink whose erasure gives the other code. -/
theorem exists_isKink_of_adjacent {C I I' : Type*} {D D' : LinkDiagram}
    {Q : Option C × Bool → I × ℝ} {P : C × Bool → I' × ℝ} {e : Fin D.numCrossings ≃ Option C}
    {e' : Fin D'.numCrossings ≃ C} (he : D.FollowsOrder (Q ∘ Prod.map e id))
    (he' : D'.FollowsOrder (P ∘ Prod.map e' id))
    (hcomp : ∀ x y, (P x).1 = (P y).1 ↔
      (Q (Prod.map some id x)).1 = (Q (Prod.map some id y)).1)
    (hfloor : ∀ x y, (P x).1 = (P y).1 → x ≠ y → ⌊(P y).2 - (P x).2⌋ =
      ⌊(Q (Prod.map some id y)).2 - (Q (Prod.map some id x)).2⌋)
    (hpos : ∀ c, D'.isPositive c = D.isPositive (e.symm (some (e' c))))
    (hn : D'.numComponents = D.numComponents) {b : Bool}
    (hb : (Q (none, !b)).1 = (Q (none, b)).1)
    (hgap : ∀ y, (Q (Prod.map some id y)).1 = (Q (none, b)).1 →
      circleGap (Q (none, b)).2 (Q (none, !b)).2 <
        circleGap (Q (none, b)).2 (Q (Prod.map some id y)).2) :
    ∃ s, D.IsKink (e.symm none) s ∧ D.IsErasure {e.symm none} D'.toUnorientedDiagram
      fun c => e.symm (some (e' c)) := by
  let ι : Fin D'.numCrossings → Fin D.numCrossings := fun c => e.symm (some (e' c))
  have hι : Function.Injective ι := fun c d hcd =>
    e'.injective (Option.some.inj (e.symm.injective hcd))
  have hιr : ∀ d, d ∈ Set.range ι ↔ d ∉ ({e.symm none} : Finset _) := fun d => by
    rw [Finset.mem_singleton, e.eq_symm_apply]
    refine ⟨fun ⟨c, hc⟩ => by simp [← hc, ι], fun hd => ?_⟩
    obtain ⟨c, hc⟩ := Option.ne_none_iff_exists'.1 hd
    exact ⟨e'.symm c, by simp [ι, ← hc]⟩
  have hkeep : KeepsOrder (P ∘ Prod.map e' id) (Q ∘ Prod.map e id) (Prod.map ι id) := by
    refine keepsOrder_of_floor he' he (hι.prodMap Function.injective_id) (fun x y => ?_)
      fun x y hxy hne => ?_
    · simpa [ι, Prod.map] using hcomp (Prod.map e' id x) (Prod.map e' id y)
    · simpa [ι, Prod.map] using hfloor (Prod.map e' id x) (Prod.map e' id y) hxy
        fun h => hne ((e'.injective.prodMap Function.injective_id) h)
  obtain ⟨s, hs⟩ := D.exists_isKink (he.edge_eq (x := (e.symm none, b))
    (y := (e.symm none, !b)) (by simpa using hb) fun z hz hzy => by
    obtain ⟨z₁, z₂⟩ := z
    simp only [Function.comp_apply, Prod.map_apply, id_eq, Equiv.apply_symm_apply] at hz ⊢
    cases hc : e z₁ with
    | none =>
      obtain rfl : z₁ = e.symm none := (e.eq_symm_apply).2 hc
      obtain rfl : z₂ = b := (Bool.eq_or_eq_not z₂ b).resolve_right fun h => hzy (by rw [h])
      rw [circleGap_self]
      refine circleGap_lt_one fun h => ?_
      simpa using he.1 (e.symm none, z₂) (e.symm none, !z₂) (by simpa using hb.symm)
        (by simpa using h)
    | some c =>
      rw [hc] at hz
      exact hgap (c, z₂) hz)
  exact ⟨s, hs, isErasure_of_keepsOrder he he' hι hιr hpos hkeep hn⟩

end LinkDiagram

namespace MarkedCode

open LinkDiagram

variable {C κ : Type*} {free : κ}

/-- If the crossings of one link are those of another and one more, whose two visits follow each
other directly, then their codes differ by a first Reidemeister move. -/
theorem isMoveOne_of_adjacent {L L' : Link} {X Y : MarkedCode κ}
    {μ : Fin L.numComponents × ℝ → κ} {μ' : Fin L'.numComponents × ℝ → κ}
    (hX : X.IsProjectionOf L μ) (hY : Y.IsProjectionOf L' μ')
    (hμ : ∀ p q, SameParam p q → μ p = μ q) (hμ' : ∀ p q, SameParam p q → μ' p = μ' q)
    (hm : L'.numComponents = L.numComponents)
    {Q : Option C × Bool → Fin L.numComponents × ℝ} {P : C × Bool → Fin L'.numComponents × ℝ}
    (hQ : L.IsCrossingList Q) (hP : L'.IsCrossingList P)
    (hcomp : ∀ x y, (P x).1 = (P y).1 ↔
      (Q (Prod.map some id x)).1 = (Q (Prod.map some id y)).1)
    (hfloor : ∀ x y, (P x).1 = (P y).1 → x ≠ y → ⌊(P y).2 - (P x).2⌋ =
      ⌊(Q (Prod.map some id y)).2 - (Q (Prod.map some id x)).2⌋)
    (hsign : ∀ c, 0 < Link.planeCross (deriv (L'.shadow (P (c, true)).1) (P (c, true)).2)
        (deriv (L'.shadow (P (c, false)).1) (P (c, false)).2) ↔
      0 < Link.planeCross (deriv (L.shadow (Q (some c, true)).1) (Q (some c, true)).2)
        (deriv (L.shadow (Q (some c, false)).1) (Q (some c, false)).2))
    (hmark : ∀ c, μ' (P (c, false)) = μ (Q (some c, false)))
    (hfree : μ (Q (none, false)) = free)
    {b : Bool} (hb : (Q (none, !b)).1 = (Q (none, b)).1)
    (hgap : ∀ y, (Q (Prod.map some id y)).1 = (Q (none, b)).1 →
      circleGap (Q (none, b)).2 (Q (none, !b)).2 <
        circleGap (Q (none, b)).2 (Q (Prod.map some id y)).2) :
    X.IsMoveOne Y free := by
  obtain ⟨D, m⟩ := X
  obtain ⟨D', m'⟩ := Y
  obtain ⟨e, he, -, hes, hem⟩ := hX.exists_equiv hμ hQ
  obtain ⟨e', he', -, hes', hem'⟩ := hY.exists_equiv hμ' hP
  dsimp only at e e' he he' hes hes' hem hem' ⊢
  have hpos : ∀ c, D'.isPositive c = D.isPositive (e.symm (some (e' c))) := fun c => by
    rw [Bool.eq_iff_iff, hes', hes]
    simpa using hsign (e' c)
  obtain ⟨s, hs, herase⟩ := exists_isKink_of_adjacent he he' hcomp hfloor hpos
    (by rw [hX.1.numComponents_eq, hY.1.numComponents_eq, hm]) hb hgap
  refine ⟨_, s, _, hs, herase, hpos, fun c => ?_, ?_⟩
  · dsimp only
    rw [hem', hem, hmark]
    simp
  · dsimp only
    rw [hem, Equiv.apply_symm_apply]
    exact hfree

end MarkedCode

namespace CurveFamily

variable {F : CurveFamily} {τ₀ : ℝ}

/-- Listed crossings and the only self-crossing in a short window that they avoid make a list. -/
theorem exists_isCrossingList_option {C : Type*} {τ : ℝ} (hτ : τ ∈ Icc (0 : ℝ) 1)
    {P : C × Bool → Fin F.numComponents × ℝ}
    (hmeet : ∀ c, F.plane (P (c, true)).1 (τ, (P (c, true)).2) =
      F.plane (P (c, false)).1 (τ, (P (c, false)).2))
    (hlt : ∀ c, F.height (P (c, false)).1 (τ, (P (c, false)).2) <
      F.height (P (c, true)).1 (τ, (P (c, true)).2))
    (hinj : ∀ x y, SameParam (P x) (P y) → x = y) {i : Fin F.numComponents} {l r u v : ℝ}
    (hlu : l ≤ u) (huv : u < v) (hvr : v ≤ r) (hlr : r < l + 1)
    (heq : F.plane i (τ, u) = F.plane i (τ, v))
    (huniq : ∀ a ∈ Icc l r, ∀ a' ∈ Icc l r, a < a' → F.plane i (τ, a) = F.plane i (τ, a') →
      a = u ∧ a' = v)
    (hwin : ∀ y, ∀ t ∈ Icc l r, ¬ SameParam (i, t) (P y))
    (hcov : ∀ p q, F.IsMeeting τ p q → F.height q.1 (τ, q.2) < F.height p.1 (τ, p.2) →
      (∃ c, SameParam (P (c, true)) p ∧ SameParam (P (c, false)) q) ∨
        ∃ a ∈ Icc l r, ∃ a' ∈ Icc l r, SameParam (i, a) p ∧ SameParam (i, a') q) :
    ∃ (Q : Option C × Bool → Fin F.numComponents × ℝ) (b : Bool),
      (∀ c β, Q (some c, β) = P (c, β)) ∧ (F.link hτ).IsCrossingList Q ∧
      Q (none, b) = (i, u) ∧ Q (none, !b) = (i, v) := by
  have hmuv : F.IsMeeting τ (i, u) (i, v) := ⟨heq, fun h => huv.ne
    (eq_of_sameParam_of_mem_window ⟨hlu, huv.le.trans hvr⟩ ⟨hlu.trans huv.le, hvr⟩ hlr h)⟩
  obtain ⟨b, hb⟩ : ∃ b : Bool, cond b (F.height i (τ, v) < F.height i (τ, u))
      (F.height i (τ, u) < F.height i (τ, v)) :=
    (lt_or_gt_of_ne (height_ne_of_isMeeting hτ hmuv)).elim (⟨false, ·⟩) (⟨true, ·⟩)
  refine ⟨fun y => y.1.elim (cond (y.2 == b) (i, u) (i, v)) fun c => P (c, y.2), b,
    fun c β => rfl, isCrossingList hτ ?_ ?_ ?_ (fun p q hm hz => ?_), by simp, by cases b <;> rfl⟩
  · rintro (_ | c)
    · cases b
      exacts [hmuv.1.symm, hmuv.1]
    · exact hmeet c
  · rintro (_ | c)
    · cases b <;> exact hb
    · exact hlt c
  · have hu : u ∈ Icc l r := ⟨hlu, huv.le.trans hvr⟩
    have hv : v ∈ Icc l r := ⟨hlu.trans huv.le, hvr⟩
    rintro ⟨_ | c, β⟩ ⟨_ | d, β'⟩ hs
    · cases b <;> cases β <;> cases β' <;>
        first
          | rfl
          | exact absurd hs hmuv.2
          | exact absurd hs.symm hmuv.2
    · cases b <;> cases β <;>
        first
          | exact absurd hs (hwin _ u hu)
          | exact absurd hs (hwin _ v hv)
    · cases b <;> cases β' <;>
        first
          | exact absurd hs.symm (hwin _ u hu)
          | exact absurd hs.symm (hwin _ v hv)
    · obtain ⟨rfl, rfl⟩ := Prod.ext_iff.1 (hinj (c, β) (d, β') hs)
      rfl
  · rcases hcov p q hm hz with ⟨c, h₁, h₂⟩ | ⟨a, ha, a', ha', hap, haq⟩
    · exact ⟨some c, h₁, h₂⟩
    refine ⟨none, ?_⟩
    have hm' := hm.congr hap.symm haq.symm
    have hz' : F.height i (τ, a') < F.height i (τ, a) := by
      rwa [height_eq_of_sameParam hap τ, height_eq_of_sameParam haq τ] at hz
    rcases lt_trichotomy a a' with hlt' | rfl | hlt'
    · obtain ⟨rfl, rfl⟩ := huniq a ha a' ha' hlt' hm'.1
      cases b
      exacts [absurd hb hz'.not_gt, ⟨hap, haq⟩]
    · exact absurd hz' (lt_irrefl _)
    · obtain ⟨rfl, rfl⟩ := huniq a' ha' a ha hlt' hm'.1.symm
      cases b
      exacts [⟨hap, haq⟩, absurd hb hz'.not_gt]

/-- The unfolding of a cusp of a moving link. -/
theorem IsCuspAt.exists_unfolding {x : Fin F.numComponents × ℝ} (h : F.IsCuspAt τ₀ x) :
    ∀ ε > 0, ∃ l r κ : ℝ, x.2 - ε ≤ l ∧ l < x.2 ∧ x.2 < r ∧ r ≤ x.2 + ε ∧ κ ≠ 0 ∧
      ∀ᶠ τ in 𝓝 τ₀,
      (0 ≤ κ * (τ - τ₀) → InjOn (fun t => F.plane x.1 (τ, t)) (Icc l r)) ∧
      (τ ≠ τ₀ → ∀ t ∈ Icc l r, partialParam (F.plane x.1) (τ, t) ≠ 0) ∧
      (κ * (τ - τ₀) < 0 → ∃ u v, l ≤ u ∧ u < v ∧ v ≤ r ∧
        F.plane x.1 (τ, u) = F.plane x.1 (τ, v) ∧ F.cross τ (x.1, u) (x.1, v) ≠ 0 ∧
        ∀ s ∈ Icc l r, ∀ t ∈ Icc l r, s < t → F.plane x.1 (τ, s) = F.plane x.1 (τ, t) →
          s = u ∧ t = v) :=
  exists_cusp_unfolding (F.contDiff_plane x.1) rfl h.eq_zero h.third_ne h.speed_ne

/-- Near a parameter of the cusp the projection does not meet itself at the time of the cusp. -/
lemma IsCuspAt.eventually_not_isMeeting {x : Fin F.numComponents × ℝ} (h : F.IsCuspAt τ₀ x)
    {i j : Fin F.numComponents} {s t : ℝ} (hst : SameParam (i, s) (j, t))
    (hp : partialParam (F.plane i) (τ₀, s) = 0) :
    ∀ᶠ w : ℝ × ℝ in 𝓝 (s, t), ¬ F.IsMeeting τ₀ (i, w.1) (j, w.2) := by
  have hunf := h.exists_unfolding
  obtain ⟨i₀, t₀⟩ := x
  obtain ⟨rfl, k, hk⟩ := h.sameParam (i, s) hp
  obtain ⟨rfl, m, hm⟩ := SameParam.trans (p := (i₀, t₀)) (q := (i₀, s)) ⟨rfl, k, hk⟩ hst
  simp only at hk hm
  obtain ⟨l, r, κ, -, hlt₀, hrt₀, -, -, hev⟩ := hunf 1 one_pos
  have hinj := hev.self_of_nhds.1 (by simp)
  filter_upwards [prod_mem_nhds
    (Ioo_mem_nhds (by linarith : l + k < s) (by linarith : s < r + k))
    (Ioo_mem_nhds (by linarith : l + m < t) (by linarith : t < r + m))] with w hw hmw
  refine hmw.2 (⟨rfl, m - k, ?_⟩ : SameParam (i₀, w.1) (i₀, w.2))
  have : w.1 - (k : ℝ) = w.2 - (m : ℝ) := hinj
    ⟨by linarith [hw.1.1], by linarith [hw.1.2]⟩
    ⟨by linarith [hw.2.1], by linarith [hw.2.2]⟩ (by
      show F.plane i₀ (τ₀, w.1 - k) = F.plane i₀ (τ₀, w.2 - m)
      rw [← F.plane_add_int i₀ τ₀ (w.1 - k) k, ← F.plane_add_int i₀ τ₀ (w.2 - m) m,
        sub_add_cancel, sub_add_cancel]
      exact hmw.1)
  show w.2 = w.1 + ((m - k : ℤ) : ℝ)
  push_cast
  linarith

/-- Near the time of a cusp the crossings away from its place can be followed. They are all the
crossings on one side in time, and on the other side all but one, which comes from two parameters
as close to the cusp as wished. -/
theorem IsCuspAt.exists_lists (hτ₀ : τ₀ ∈ Ioo (0 : ℝ) 1) {x : Fin F.numComponents × ℝ}
    (h : F.IsCuspAt τ₀ x) {ρ : ℝ} (hρ : 0 < ρ) :
    ∃ (C : Type) (_ : Fintype C) (P : ℝ → C × Bool → Fin F.numComponents × ℝ) (κ : ℝ),
      F.IsTracking τ₀ P ∧ κ ≠ 0 ∧ (∀ a b, SameParam (P τ₀ a) (P τ₀ b) → a = b) ∧
      (∀ y, F.plane (P τ₀ y).1 (τ₀, (P τ₀ y).2) ≠ F.plane x.1 (τ₀, x.2)) ∧
      ∀ᶠ τ in 𝓝 τ₀, ∀ hτ : τ ∈ Icc (0 : ℝ) 1, (τ ≠ τ₀ → (F.link hτ).IsGeneric) ∧
        (0 ≤ κ * (τ - τ₀) → (F.link hτ).IsCrossingList (P τ)) ∧
        (κ * (τ - τ₀) < 0 → ∃ (Q : Option C × Bool → Fin F.numComponents × ℝ) (b : Bool)
          (u v : ℝ), (∀ c β, Q (some c, β) = P τ (c, β)) ∧ (F.link hτ).IsCrossingList Q ∧
          Q (none, b) = (x.1, u) ∧ Q (none, !b) = (x.1, v) ∧ x.2 - ρ ≤ u ∧ u < v ∧ v ≤ x.2 + ρ ∧
          ∀ y, (P τ y).1 = x.1 → circleGap u v < circleGap u (P τ y).2) := by
  have hunf := h.exists_unfolding
  obtain ⟨i₀, t₀⟩ := x
  have hI₀ : τ₀ ∈ Icc (0 : ℝ) 1 := Ioo_subset_Icc_self hτ₀
  have hzero : ∀ i t, partialParam (F.plane i) (τ₀, t) = 0 → SameParam (i₀, t₀) (i, t) :=
    fun i t => h.sameParam (i, t)
  -- close to the cusp the projection does not meet itself at the time of the cusp
  obtain ⟨C, _, P₀, hmem, hmeet, hlt, hcross, hlist, hpair⟩ :=
    exists_transversal_list hI₀ fun i j s _ t _ heq => by
      by_cases hst : SameParam (i, s) (j, t)
      · by_cases hp : partialParam (F.plane i) (τ₀, s) = 0
        · exact Or.inr (Or.inr ((h.eventually_not_isMeeting hst hp).mono
            fun w hw hmw => absurd hmw hw))
        · exact Or.inl ⟨hst, hp⟩
      · exact Or.inr (Or.inl (h.cross_ne _ _ ⟨heq, hst⟩))
  have hinj₀ := eq_of_sameParam_of_hasNoTriple h.noTriple hmeet hlt hmem hpair
  obtain ⟨P, hP, htrack⟩ := F.exists_isTracking τ₀ P₀ hmeet hlt hcross
  have hne : ∀ y, ¬ SameParam (i₀, t₀) (P₀ y) := by
    rintro ⟨c, b⟩ hs
    have h₀ : F.IsMeeting τ₀ (P₀ (c, true)) (P₀ (c, false)) :=
      ⟨hmeet c, fun h => (hlt c).ne (height_eq_of_sameParam h τ₀)⟩
    cases b
    · exact h.not_isMeeting _ (h₀.symm.congr hs.symm ⟨rfl, 0, by simp⟩)
    · exact h.not_isMeeting _ (h₀.congr hs.symm ⟨rfl, 0, by simp⟩)
  -- a window round the cusp that the followed crossings do not enter
  have hδ : ∀ y, ∃ δ > 0, ∀ ε ≤ δ, ∀ᶠ τ in 𝓝 τ₀,
      (P τ₀ y).1 = i₀ → ∀ k : ℤ, (P τ y).2 + k ∉ Icc (t₀ - ε) (t₀ + ε) := by
    intro y
    by_cases hy : (P τ₀ y).1 = i₀
    · obtain ⟨δ, hδ, hev⟩ := exists_forall_notMem_window (t := t₀) (a := (P τ₀ y).2)
        fun ⟨k, hk⟩ => hne y (hP ▸ ⟨hy.symm, k, hk⟩)
      exact ⟨δ, hδ, fun ε hε =>
        ((htrack.differentiableAt y).continuousAt.eventually (hev ε hε)).mono fun τ h _ => h⟩
    · exact ⟨1, one_pos, fun ε _ => Eventually.of_forall fun τ e => absurd e hy⟩
  choose δ hδpos hδev using hδ
  obtain ⟨ε, hε, hε', hεr, hεev⟩ : ∃ ε > 0, ε < 1 / 4 ∧ ε < ρ ∧ ∀ᶠ τ in 𝓝 τ₀, ∀ y,
      (P τ₀ y).1 = i₀ → ∀ k : ℤ, (P τ y).2 + k ∉ Icc (t₀ - ε) (t₀ + ε) := by
    have hev : ∀ᶠ ε in 𝓝[>] (0 : ℝ), (ε ∈ Ioo 0 (1 / 4) ∧ ε < ρ) ∧ ∀ y, ε ≤ δ y :=
      ((eventually_mem_set.2 (Ioo_mem_nhdsGT (by norm_num))).and
        (eventually_nhdsWithin_of_eventually_nhds (eventually_lt_nhds hρ))).and
          (eventually_all.2 fun y =>
            eventually_nhdsWithin_of_eventually_nhds (eventually_le_nhds (hδpos y)))
    obtain ⟨ε, hε, hy⟩ := hev.exists
    exact ⟨ε, hε.1.1, hε.1.2, hε.2, eventually_all.2 fun y => hδev y ε (hy y)⟩
  obtain ⟨l, r, κ, hle, hlt₀, hrt₀, hre, hκ, hev⟩ := hunf ε hε
  simp only at hle hlt₀ hrt₀ hre
  have hwin : r < l + 1 := by linarith
  let E : ℝ → Fin F.numComponents × ℝ → Fin F.numComponents × ℝ → Prop := fun _ p q =>
    ∃ a ∈ Icc l r, ∃ b ∈ Icc l r, SameParam (i₀, a) p ∧ SameParam (i₀, b) q
  have hcov := htrack.eventually_covered E
    (fun _ _ _ _ _ hp hq ⟨a, ha, b, hb, h₁, h₂⟩ => ⟨a, ha, b, hb, h₁.trans hp, h₂.trans hq⟩)
    fun i j s _ t _ heq => by
      by_cases hst : SameParam (i, s) (j, t)
      · by_cases hp : partialParam (F.plane i) (τ₀, s) = 0
        · refine Or.inr (Or.inr ?_)
          obtain ⟨rfl, k, hk⟩ := hzero i s hp
          obtain ⟨rfl, m, hm⟩ := SameParam.trans (p := (i₀, t₀)) (q := (i₀, s)) ⟨rfl, k, hk⟩ hst
          simp only at hk hm
          filter_upwards [prod_mem_nhds univ_mem (prod_mem_nhds
            (Ioo_mem_nhds (by linarith : l + k < s) (by linarith : s < r + k))
            (Ioo_mem_nhds (by linarith : l + m < t) (by linarith : t < r + m)))] with z hz _
          exact ⟨z.2.1 - k, ⟨by linarith [hz.2.1.1], by linarith [hz.2.1.2]⟩,
            z.2.2 - m, ⟨by linarith [hz.2.2.1], by linarith [hz.2.2.2]⟩,
            ⟨rfl, k, by simp⟩, ⟨rfl, m, by simp⟩⟩
        · exact Or.inl ⟨hst, hp⟩
      · obtain ⟨c, b, h₁, h₂⟩ := hlist _ _ ⟨heq, hst⟩ (h.cross_ne _ _ ⟨heq, hst⟩)
        exact Or.inr (Or.inl ⟨c, b, hP ▸ h₁, hP ▸ h₂⟩)
  have himm := eventually_immersed (F := F) (τ₀ := τ₀) (Q := fun τ => τ ≠ τ₀) fun i t _ => by
    by_cases hp : partialParam (F.plane i) (τ₀, t) = 0
    · obtain ⟨rfl, k, hk⟩ := hzero i t hp
      simp only at hk
      filter_upwards [prod_mem_nhds hev
        (Ioo_mem_nhds (by linarith : l + k < t) (by linarith : t < r + k))] with z hz hzτ
      rw [show z = (z.1, z.2 - k + k) by simp, F.partialParam_add_int]
      exact hz.1.2.1 hzτ _ ⟨by linarith [hz.2.1], by linarith [hz.2.2]⟩
    · exact ((contDiff_partialParam (F.contDiff_plane i)).continuous.continuousAt.eventually_ne
        hp).mono fun z hz _ => hz
  have hgood := htrack.eventually_crossing.and (htrack.eventually_floor_eq.and
    (hcov.and (himm.and (hεev.and hev))))
  have hinjP := hP.symm ▸ hinj₀
  refine ⟨C, inferInstance, P, κ, htrack, hκ, hinjP, fun y heq => ?_,
    hgood.mono fun τ ⟨hcr, hfl, hco, himmτ, hεw, hu⟩ hτ => ?_⟩
  · refine h.not_isMeeting (P τ₀ y) ⟨heq.symm, fun hs => hne y ?_⟩
    exact hP ▸ hs
  -- the side without a loop
  have hempty : 0 ≤ κ * (τ - τ₀) → (F.link hτ).IsCrossingList (P τ) := fun hside => by
    refine isCrossingList hτ (fun c => (hcr c).1) (fun c => (hcr c).2.1)
      (htrack.eq_of_sameParam hinjP hfl)
      fun p q hm hz => (hco p q hm hz).resolve_right ?_
    rintro ⟨a, ha, b, hb, hap, hbq⟩
    have hm' := hm.congr hap.symm hbq.symm
    exact hm'.2 ((hu.1 hside ha hb hm'.1) ▸ ⟨rfl, 0, by simp⟩)
  -- the side with a loop
  have hloop : κ * (τ - τ₀) < 0 → ∃ (Q : Option C × Bool → Fin F.numComponents × ℝ) (b : Bool)
      (u v : ℝ), (∀ c β, Q (some c, β) = P τ (c, β)) ∧ (F.link hτ).IsCrossingList Q ∧
      Q (none, b) = (i₀, u) ∧ Q (none, !b) = (i₀, v) ∧ (l ≤ u ∧ u < v ∧ v ≤ r) ∧
      F.cross τ (i₀, u) (i₀, v) ≠ 0 := fun hside => by
    obtain ⟨u, v, hlu, huv, hvr, huv', hcr', huniq⟩ := hu.2.2 hside
    obtain ⟨Q, b, hQ, hQl, hb, hb'⟩ := exists_isCrossingList_option hτ (fun c => (hcr c).1)
      (fun c => (hcr c).2.1) (htrack.eq_of_sameParam hinjP hfl) hlu huv hvr hwin huv' huniq
      (fun y t ht ⟨h₁, k, hk⟩ => hεw y ((htrack.comp τ y).symm.trans h₁.symm) (-k) (by
        simp only at hk
        rw [hk]
        push_cast
        constructor <;> linarith [ht.1, ht.2])) hco
    exact ⟨Q, b, u, v, hQ, hQl, hb, hb', ⟨hlu, huv, hvr⟩, hcr'⟩
  refine ⟨fun hne' => ?_, hempty, fun hside => ?_⟩
  · rcases lt_or_ge (κ * (τ - τ₀)) 0 with hside | hside
    · obtain ⟨Q, b, u, v, hQ, hQl, hb, hb', -, hcr'⟩ := hloop hside
      refine isGeneric_link hτ hQl (himmτ hne') fun c => ?_
      cases c
      · cases b <;> simp only [Bool.not_true, Bool.not_false] at hb'
        · rw [hb, hb', cross_swap]
          exact neg_ne_zero.2 hcr'
        · rw [hb, hb']
          exact hcr'
      · rw [hQ, hQ]
        exact left_ne_zero_of_mul (hcr _).2.2.ne'
    · exact isGeneric_link hτ (hempty hside) (himmτ hne')
        fun c => left_ne_zero_of_mul (hcr c).2.2.ne'
  · obtain ⟨Q, b, u, v, hQ, hQl, hb, hb', ⟨hlu, huv, hvr⟩, -⟩ := hloop hside
    refine ⟨Q, b, u, v, hQ, hQl, hb, hb', by linarith, huv, by linarith, fun y hy =>
      circleGap_lt_of_window hlu huv hvr hwin fun k hk => ?_⟩
    exact hεw y ((htrack.comp τ y).symm.trans hy) k ⟨by linarith [hk.1], by linarith [hk.2]⟩

/-- Near the time of a cusp the links at other times are in general position, those on one side
have the same crossings, and those on the other side one more; the new crossing has the mark of
the parameters near the cusp. -/
theorem IsCuspAt.exists_loopStep {K : Type*} {μ : Fin F.numComponents × ℝ → K} {free : K}
    (hτ₀ : τ₀ ∈ Ioo (0 : ℝ) 1) {x : Fin F.numComponents × ℝ} (h : F.IsCuspAt τ₀ x)
    (hμ : F.IsMarking μ) (hfree : ∀ᶠ t in 𝓝 x.2, μ (x.1, t) = free) :
    ∃ (η : ℝ) (κ σ : ℝ) (hσ : σ ∈ Icc (0 : ℝ) 1), 0 < η ∧
      Metric.ball τ₀ η ⊆ Icc (0 : ℝ) 1 ∧ σ ∈ Metric.ball τ₀ η ∧ 0 < κ * (σ - τ₀) ∧
      (F.link hσ).IsGeneric ∧
      (∀ τ ∈ Metric.ball τ₀ η, ∀ hτ : τ ∈ Icc (0 : ℝ) 1, τ ≠ τ₀ → (F.link hτ).IsGeneric) ∧
      ∀ τ ∈ Metric.ball τ₀ η, ∀ hτ : τ ∈ Icc (0 : ℝ) 1,
        (0 ≤ κ * (τ - τ₀) → F.IsSameStep μ hτ hσ) ∧
          (κ * (τ - τ₀) < 0 → F.IsLoopStep μ free hτ hσ) := by
  obtain ⟨r₀, hr₀, hr₀f⟩ := Metric.eventually_nhds_iff.1 hfree
  obtain ⟨C, _, P, κ, htrack, hκ, hinjP, -, hlists⟩ := h.exists_lists hτ₀ (half_pos hr₀)
  have hI₀ : τ₀ ∈ Icc (0 : ℝ) 1 := Ioo_subset_Icc_self hτ₀
  obtain ⟨η, hη, hG⟩ := Metric.eventually_nhds_iff_ball.1 (htrack.eventually_crossing.and
    (htrack.eventually_floor_eq.and (hlists.and
      ((isOpen_Ioo.eventually_mem hτ₀ : ∀ᶠ τ in 𝓝 τ₀, τ ∈ Ioo (0 : ℝ) 1).and
        (htrack.eventually_mark_eq hμ hI₀)))))
  set G := Metric.ball τ₀ η
  have hGnhds : G ∈ 𝓝 τ₀ := Metric.ball_mem_nhds τ₀ hη
  -- a time without loop for comparison
  obtain ⟨σ, hσG, hσside⟩ : ∃ σ ∈ G, 0 < κ * (σ - τ₀) := by
    have ht : Tendsto (fun d : ℝ => τ₀ + d * κ) (𝓝[>] 0) (𝓝 τ₀) := by
      have : Tendsto (fun d : ℝ => τ₀ + d * κ) (𝓝 0) (𝓝 (τ₀ + 0 * κ)) :=
        (continuous_const.add (continuous_id.mul continuous_const)).tendsto 0
      simpa using this.mono_left nhdsWithin_le_nhds
    obtain ⟨d, hd, hd0⟩ := ((ht.eventually hGnhds).and
      (eventually_mem_nhdsWithin : ∀ᶠ d in 𝓝[>] (0 : ℝ), d ∈ Ioi 0)).exists
    refine ⟨_, hd, ?_⟩
    have : 0 < κ * κ := mul_self_pos.2 hκ
    have hd0' : 0 < d := hd0
    nlinarith [mul_pos hd0' this]
  have hσ := hG σ hσG
  have hσI : σ ∈ Icc (0 : ℝ) 1 := Ioo_subset_Icc_self hσ.2.2.2.1
  obtain ⟨hgenσ, hemptyσ, -⟩ := hσ.2.2.1 hσI
  have hσne : σ ≠ τ₀ := fun e => by simp [e] at hσside
  have hsign : ∀ τ ∈ G, ∀ τ' ∈ G, ∀ c, 0 < F.cross τ (P τ (c, true)) (P τ (c, false)) ↔
      0 < F.cross τ' (P τ' (c, true)) (P τ' (c, false)) := fun τ hτG τ' hτG' c =>
    pos_iff_pos_of_mul_pos ((hG τ hτG).1 c).2.2 ((hG τ' hτG').1 c).2.2
  refine ⟨η, κ, σ, hσI, hη, fun τ hτG => Ioo_subset_Icc_self (hG τ hτG).2.2.2.1, hσG, hσside,
    hgenσ hσne, fun τ hτG hτ => ((hG τ hτG).2.2.1 hτ).1, fun τ hτG hτ => ?_⟩
  obtain ⟨-, hfl, hl, -, hmk⟩ := hG τ hτG
  obtain ⟨-, hempty, hloop⟩ := hl hτ
  have hfloor : ∀ a b, (P τ a).1 = (P τ b).1 → a ≠ b →
      ⌊(P τ b).2 - (P τ a).2⌋ = ⌊(P σ b).2 - (P σ a).2⌋ := fun a b =>
    htrack.floor_eq hinjP hfl hσ.2.1
  have hcomp : ∀ a b, (P σ a).1 = (P σ b).1 ↔ (P τ a).1 = (P τ b).1 := fun a b => by
    simp only [htrack.comp τ, htrack.comp σ]
  have hmk' : ∀ c, μ (P τ (c, false)) = μ (P σ (c, false)) := fun c =>
    (hmk c).trans (hσ.2.2.2.2 c).symm
  refine ⟨fun hside => ⟨C, P τ, P σ, hempty hside, hemptyσ hσside.le,
    ⟨fun a => by simp only [id_eq, htrack.comp τ, htrack.comp σ],
      fun c => hsign τ hτG σ hσG c, fun c => (hmk' c).symm, hfloor⟩⟩, fun hside => ?_⟩
  obtain ⟨Q, b, u, v, hQ, hQl, hb, hb', hlu, huv, hvr, hgap⟩ := hloop hside
  have hfree' : μ (Q (none, false)) = free := by
    have hmem : ∀ t ∈ Icc u v, μ (x.1, t) = free := fun t ht => hr₀f (y := t) (by
      rw [Real.dist_eq, abs_lt]
      constructor <;> linarith [ht.1, ht.2])
    cases b <;> simp only [Bool.not_true, Bool.not_false] at hb'
    · exact hb ▸ hmem u ⟨le_rfl, huv.le⟩
    · exact hb' ▸ hmem v ⟨huv.le, le_rfl⟩
  refine ⟨C, Q, P σ, b, hQl, hemptyσ hσside.le,
    ⟨fun x => by simp only [Prod.map, id_eq, hQ, htrack.comp τ, htrack.comp σ],
      fun c => by simpa [hQ] using hsign σ hσG τ hτG c,
      fun c => by rw [hQ]; exact hmk' c,
      fun x y hxy hne' => by
        simpa [hQ, Prod.map] using (hfloor x y ((hcomp x y).1 hxy) hne').symm⟩,
    hfree', by rw [hb, hb'], fun y hy => ?_⟩
  simp only [Prod.map, id_eq, hQ, hb, hb'] at hy ⊢
  exact hgap y hy

/-- The time of a cusp is joined to the times near it, the crossing that appears having the mark
of the parameters near the cusp. -/
theorem IsCuspAt.isJoinedAt {K : Type*} {μ : Fin F.numComponents × ℝ → K} {free : K}
    (hτ₀ : τ₀ ∈ Ioo (0 : ℝ) 1) {x : Fin F.numComponents × ℝ} (h : F.IsCuspAt τ₀ x)
    (hμ : F.IsMarking μ) (hfree : ∀ᶠ t in 𝓝 x.2, μ (x.1, t) = free) :
    F.IsJoinedAt μ free τ₀ := by
  obtain ⟨η, κ, σ, hσ, hη, -, -, -, hgσ, hgen, hside⟩ := h.exists_loopStep hτ₀ hμ hfree
  refine ⟨Metric.ball τ₀ η, Metric.ball_mem_nhds τ₀ hη, hgen,
    fun τ hτb τ' hτb' hτ hτ' hg hg' => ?_⟩
  have key : ∀ t ∈ Metric.ball τ₀ η, ∀ (ht : t ∈ Icc (0 : ℝ) 1), (F.link ht).IsGeneric →
      F.Step μ free t σ := fun t htb ht hgt =>
    ⟨ht, hσ, hgt, hgσ, (lt_or_ge (κ * (t - τ₀)) 0).elim
      (fun hs => Or.inr (Or.inl ((hside t htb ht).2 hs)))
      fun hs => Or.inl ((hside t htb ht).1 hs)⟩
  exact .trans _ σ _ (.rel _ _ (key τ hτb hτ hg)) (.symm _ _ (.rel _ _ (key τ' hτb' hτ' hg')))

end CurveFamily

end Canon
