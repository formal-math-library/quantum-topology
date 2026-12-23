/-
The gap between the pages of a plug and the outside is empty for limit currents.
-/
import Canon.Lemmas.SeibergWitten.HeegaardPlug.FlatShells
import Canon.Lemmas.SeibergWitten.HeegaardPlug.GapCurrent
import Canon.Lemmas.SeibergWitten.HeegaardPlug.PagesOfCurrent

/-!
# Limit currents in the gap

Let the solutions have no zeros outside the plug and near the short orbit. Then the limit of their
currents vanishes in the gap between the pages and the outside.

## Main result

* `SeibergWitten.HeegaardPlug.IsFieldSequence.vanishesOn_gap`
-/

open Complex Filter Manifold Set Topology
open SeibergWitten.LargeField SeibergWitten.MovingPath SeibergWitten.VortexSurface
open FurtherProofs.MonopoleKnot
open scoped ContDiff Manifold Matrix Real

noncomputable section

namespace SeibergWitten.HeegaardPlug

variable {M S : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  [IsManifold (𝓡 3) ∞ M] [TopologicalSpace S] [ChartedSpace ℂ S] {g : ℕ}
  {o : Manifold.Orientation (𝓡 3) M} {ι : S → M} {a b : Fin g → Circle → S}
  {c : OpenPartialHomeomorph S ℂ} {T L : ℝ} {thin : Set (S × ℝ)}
  {F : PlugField o ι a b c thin T L}

/-- The points with times outside the plug. -/
theorem PlugField.mem_image_back (F : PlugField o ι a b c thin T L) (hT : 6 < T) {x : M} {h t : ℝ}
    (ht : t ∈ Ioo (5 / 2) (T + 1 / 2)) (hx : F.winding x = exp (2 * π / T * (h + t * I))) :
    x ∈ F.back '' {q | q.2 ∈ Ioo (5 / 2) (T + 1 / 2)} := by
  have h1 := F.mem_back x (h + t * I) (by simpa using ht) hx
  refine ⟨_, ?_, F.back.right_inv h1⟩
  have h2 := F.winding_back _ (F.back.map_target h1)
  rw [F.back.right_inv h1, hx] at h2
  have h3 := (F.back_source ▸ F.back.map_target h1).1
  rw [mem_ofPred_eq, ← eq_of_exp_eq (by linarith)
    (abs_lt.2 ⟨by linarith [h3.2, ht.1], by linarith [h3.1, ht.2]⟩) h2]
  exact ht

variable [T2Space M] [CompactSpace M] [MeasurableSpace M] [BorelSpace M] {A A' : Set M} {ε D : ℝ}
  {R : PathSequence o}

/-- **The gap is empty**: a limit current vanishes between the pages and the outside of the plug, if
the solutions have no zeros there outside the plug and near the short orbit. -/
theorem IsFieldSequence.vanishesOn_gap (hD : IsPlugDiagram a b c T)
    (h : IsFieldSequence F A' ε D R) (hA : IsClosed A) (hFA : F.handles ⊆ A)
    {e : Fin 3 → (x : M) → TangentSpace (𝓡 3) x}
    (he : IsLocalFrameOn (𝓡 3) (EuclideanSpace ℝ (Fin 3)) ∞ e univ) {w : ℝ → M → Fin 3 → ℝ}
    (hew : ∀ x ∉ A, (∀ k, e k x = F.frame k x) ∧ ∀ t, w t x = F.field x) {l : Filter ℕ} [l.NeBot]
    {τ : ℕ → ℝ × M → (ℝ × EuclideanSpace ℝ (Fin 3)) [⋀^Fin 2]→L[ℝ] ℝ} {Λ : PathForm M →ₗ[ℝ] ℝ}
    (hτ : ∀ᶠ i in l, ∀ p : ℝ × M, p.2 ∉ A → τ i p = R.form i p) (hl : l ≤ atTop)
    (hΛ : TendsToCurrent e w l τ Λ) (hΛ' : IsPositiveCurrent e w Λ) {s r : ℝ}
    (hs : s ∈ Ioo 0 (1 / 4)) (hr : 0 < r) (hgA : Disjoint A (F.gap s))
    (hno : ∀ p : ℝ × M, p.2 ∈ F.gap s →
      p.2 ∈ F.short.image r ∪ F.back '' {q | q.2 ∈ Ioo (5 / 2) (T + 1 / 2)} →
        ∀ᶠ q in atTop ×ˢ 𝓝 p, q.2 ∉ R.smallSet q.1) :
    VanishesOn w Λ (univ ×ˢ F.gap s) := by
  have hT := hD.lt
  have hT0 : 0 < T := by linarith
  -- the points near the short orbit
  obtain ⟨ρ, hρ, hρF⟩ : ∃ ρ > 0, ∀ x, ‖F.winding x‖ < ρ → x ∈ F.short.image r := by
    have h1 : IsCompact (F.short.image (min r F.short.radius))ᶜ :=
      (F.short.isOpen_image F.isFrame (min_le_right _ _)).isClosed_compl.isCompact
    obtain ⟨ρ, hρ, h2⟩ := h1.exists_forall_le' F.contMDiff_winding.continuous.norm.continuousOn
      (a := 0) fun x hx => norm_pos_iff.2 fun h0 => by
        obtain ⟨t, rfl⟩ := (F.winding_eq_zero_iff x).1 h0
        exact hx ⟨(t, 0), by simpa using ⟨hr, F.short.radius_pos⟩, rfl⟩
    refine ⟨ρ, hρ, fun x hx => ?_⟩
    obtain ⟨p, hp : ‖p.2‖ < _, rfl⟩ := not_not.1 fun h3 => (h2 x h3).not_gt hx
    exact ⟨p, hp.trans_le (min_le_left _ _), rfl⟩
  have h1 {V : Set M} (hV : V ⊆ F.gap s)
      (hV' : V ⊆ F.short.image r ∪ F.back '' {q | q.2 ∈ Ioo (5 / 2) (T + 1 / 2)}) :
      VanishesOn w Λ (univ ×ˢ V) :=
    h.vanishesOn hA hFA hτ hl hΛ fun p hp =>
      ⟨fun h2 => disjoint_left.1 hgA h2 (hV hp.2), hno p (hV hp.2) (hV' hp.2)⟩
  let Q (J : Set ℝ) : Set M :=
    {x | ∃ h : ℝ, ∃ t ∈ J, F.winding x = exp (2 * π / T * (h + t * I))}
  have key {α β γ : ℝ} (hαβ : β < α + T) (hγ : γ ∈ Ioo α β) (hJ : Q (Ioo α β) ⊆ F.gap s)
      (h2 : Q (Ioo γ β) ⊆ F.back '' {q | q.2 ∈ Ioo (5 / 2) (T + 1 / 2)} ∨
        Q (Ioo α γ) ⊆ F.back '' {q | q.2 ∈ Ioo (5 / 2) (T + 1 / 2)}) :
      VanishesOn w Λ (univ ×ˢ Q (Ioo α β)) := by
    have hQ {J : Set ℝ} (h3 : J ⊆ Ioo α β) : Q J ⊆ F.gap s :=
      fun x ⟨h, t, ht, hx⟩ => hJ ⟨h, t, h3 ht, hx⟩
    refine F.vanishesOn_sector hT0 he hΛ' hαβ hγ hρ (fun x hx => ?_) (h2.imp (fun h3 => ?_)
      fun h3 => ?_) (h1 (inter_subset_left.trans hJ) fun x hx => .inl (hρF x hx.2))
    · have h3 := fun h => disjoint_left.1 hgA h (hJ hx)
      exact ⟨fun h4 => h3 (hFA h4), eventually_of_mem (hA.isOpen_compl.mem_nhds h3) hew⟩
    · exact h1 (hQ (Ioo_subset_Ioo_left hγ.1.le)) fun x hx => .inr (h3 hx)
    · exact h1 (hQ (Ioo_subset_Ioo_right hγ.2.le)) fun x hx => .inr (h3 hx)
  have h2 : VanishesOn w Λ (univ ×ˢ Q (Ioo (1 / 4) (1 - s))) := by
    refine key (γ := 1 / 2) (by linarith [hs.1]) ⟨by norm_num, by linarith [hs.2]⟩
      (fun x ⟨h, t, ht, hx⟩ => ⟨h, t, .inl ht, hx⟩) (.inr fun x ⟨h, t, ht, hx⟩ =>
        F.mem_image_back hT (h := h) (t := t + T) ⟨by linarith [ht.1], by linarith [ht.2]⟩ ?_)
    rw [hx, ← Complex.exp_periodic]
    have hT' : (T : ℂ) ≠ 0 := ofReal_ne_zero.2 hT0.ne'
    push_cast
    congr 1
    field_simp
    ring
  have h3 : VanishesOn w Λ (univ ×ˢ Q (Ioo (2 + s) (11 / 4))) :=
    key (γ := 5 / 2) (by linarith [hs.1]) ⟨by linarith [hs.2], by norm_num⟩
      (fun x ⟨h, t, ht, hx⟩ => ⟨h, t, .inr ht, hx⟩) (.inl fun x ⟨h, t, ht, hx⟩ =>
        F.mem_image_back hT (h := h) (t := t) ⟨ht.1, by linarith [ht.2]⟩ hx)
  refine vanishesOn_of_forall fun p ⟨_, h, t, ht, hx⟩ => ?_
  obtain ht | ht := ht
  · exact ⟨_, prod_mem_nhds univ_mem ((F.isOpen_setOf_time hT0 isOpen_Ioo).mem_nhds ⟨h, t, ht, hx⟩),
      h2.mono inter_subset_right⟩
  · exact ⟨_, prod_mem_nhds univ_mem ((F.isOpen_setOf_time hT0 isOpen_Ioo).mem_nhds ⟨h, t, ht, hx⟩),
      h3.mono inter_subset_right⟩

end SeibergWitten.HeegaardPlug
