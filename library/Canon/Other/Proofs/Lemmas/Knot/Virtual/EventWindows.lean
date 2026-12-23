import Canon.Other.Proofs.Lemmas.Knot.Virtual.SurfaceFamilies

/-!
# Windows round the event of a moving link

The parameters near those of an event fill periodic windows. The crossings followed off the
windows and a list of the crossings inside them together list all crossings, and visits in a
window shorter than a period are neighbours when the other visits avoid it.
-/

noncomputable section

open Set

namespace Canon

/-- The parameters of component `i₀` that differ by integers from points of `(l, r)`. -/
def periodicWindow {n : ℕ} (i₀ : Fin n) (l r : ℝ) (i : Fin n) : Set ℝ :=
  {t | i = i₀ ∧ ∃ k : ℤ, t + k ∈ Ioo l r}

/-- A periodic window is open. -/
theorem isOpen_periodicWindow {n : ℕ} (i₀ : Fin n) (l r : ℝ) (i : Fin n) :
    IsOpen (periodicWindow i₀ l r i) := by
  by_cases h : i = i₀
  · have he : periodicWindow i₀ l r i = ⋃ k : ℤ, (fun t : ℝ => t + k) ⁻¹' Ioo l r := by
      ext t
      simp only [periodicWindow, h, true_and, mem_ofPred_eq, mem_iUnion, mem_preimage]
    rw [he]
    exact isOpen_iUnion fun k => isOpen_Ioo.preimage (by fun_prop)
  · simp [periodicWindow, h]

/-- A periodic window is periodic. -/
theorem add_int_mem_periodicWindow {n : ℕ} {i₀ i : Fin n} {l r t : ℝ}
    (h : t ∈ periodicWindow i₀ l r i) (m : ℤ) : t + m ∈ periodicWindow i₀ l r i := by
  obtain ⟨hi, k, hk⟩ := h
  exact ⟨hi, k - m, by push_cast; rwa [add_add_sub_cancel]⟩

/-- The closure of a periodic window lies in every longer one. -/
theorem mem_periodicWindow_of_mem_closure {n : ℕ} {i₀ i : Fin n} {l r l' r' t : ℝ}
    (hl : l' < l) (hr : r < r') (h : t ∈ closure (periodicWindow i₀ l r i)) :
    t ∈ periodicWindow i₀ l' r' i := by
  obtain ⟨s, ⟨hi, k, hk⟩, hst⟩ :=
    Metric.mem_closure_iff.1 h _ (lt_min (sub_pos.2 hl) (sub_pos.2 hr))
  rw [Real.dist_eq, lt_min_iff, abs_lt, abs_lt] at hst
  exact ⟨hi, k, by linarith [hk.1, hst.1.1, hst.1.2], by linarith [hk.2, hst.2.1, hst.2.2]⟩

/-- A place off a periodic window misses every translate of a closed interval inside it. -/
theorem notMem_Icc_of_notMem_periodicWindow {n : ℕ} {i₀ : Fin n} {l r a b : ℝ}
    {p : Fin n × ℝ} (hp : p.2 ∉ periodicWindow i₀ l r p.1) (hc : p.1 = i₀) (hl : l < a)
    (hr : b < r) (k : ℤ) : p.2 + k ∉ Icc a b :=
  fun h => hp ⟨hc, k, hl.trans_le h.1, h.2.trans_lt hr⟩

namespace SurfaceFamily

variable {S : ClosedOrientedManifold 2} {A : SurfaceAtlas S} {G : SurfaceFamily A} {τ : ℝ}

/-- The two branches at a meeting can be named upper and lower. -/
theorem exists_ordered (hτ : τ ∈ Icc (0 : ℝ) 1) {a b : Fin G.numComponents × ℝ}
    (hm : G.IsMeeting τ a b) :
    ∃ (R : Bool → Fin G.numComponents × ℝ) (β : Bool), R β = a ∧ R (!β) = b ∧
      G.IsMeeting τ (R true) (R false) ∧
      G.level (R false).1 (τ, (R false).2) < G.level (R true).1 (τ, (R true).2) := by
  rcases lt_or_gt_of_ne (level_ne hτ hm) with h | h
  · exact ⟨fun β => if β then b else a, false, rfl, rfl, hm.symm, h⟩
  · exact ⟨fun β => if β then a else b, true, rfl, rfl, hm, h⟩

open Classical in
/-- Crossings followed off windows and a list of those inside the windows list all crossings. -/
theorem isListing_sum {C C' : Type*} {W : Fin G.numComponents → Set ℝ}
    (hWper : ∀ i, ∀ t ∈ W i, ∀ k : ℤ, t + k ∈ W i)
    {P : C × Bool → Fin G.numComponents × ℝ} {s : C → Bool}
    {R : C' × Bool → Fin G.numComponents × ℝ}
    (hP : ∀ c, G.IsMeeting τ (P (c, true)) (P (c, false)))
    (hPlt : ∀ c, G.level (P (c, false)).1 (τ, (P (c, false)).2) <
      G.level (P (c, true)).1 (τ, (P (c, true)).2))
    (hs : ∀ c, s c = true ↔ G.IsMarkedAt τ (P (c, true)) (P (c, false)))
    (hPinj : ∀ x y, SameParam (P x) (P y) → x = y)
    (hPW : ∀ x, (P x).2 ∉ W (P x).1)
    (hcover : ∀ u v, G.IsMeeting τ u v →
      (∃ c β, SameParam (P (c, β)) u ∧ SameParam (P (c, !β)) v) ∨ u.2 ∈ W u.1 ∧ v.2 ∈ W v.1)
    (hR : ∀ c, G.IsMeeting τ (R (c, true)) (R (c, false)))
    (hRlt : ∀ c, G.level (R (c, false)).1 (τ, (R (c, false)).2) <
      G.level (R (c, true)).1 (τ, (R (c, true)).2))
    (hRinj : ∀ x y, SameParam (R x) (R y) → x = y)
    (hRW : ∀ x, (R x).2 ∈ W (R x).1)
    (hRcover : ∀ u v, G.IsMeeting τ u v → u.2 ∈ W u.1 → v.2 ∈ W v.1 →
      ∃ c β, SameParam (R (c, β)) u ∧ SameParam (R (c, !β)) v) :
    G.IsListing τ (fun x : (C ⊕ C') × Bool => x.1.elim (fun c => P (c, x.2)) fun c => R (c, x.2))
      (Sum.elim s fun c => decide (G.IsMarkedAt τ (R (c, true)) (R (c, false)))) := by
  have hsep : ∀ x y, ¬SameParam (P x) (R y) := fun x y ⟨h₁, k, hk⟩ =>
    hPW x (by simpa [h₁, hk] using hWper _ _ (hRW y) (-k))
  refine ⟨?_, ?_, ?_, fun u v hm => ?_, ?_⟩
  · rintro (c | c)
    exacts [hP c, hR c]
  · rintro (c | c)
    exacts [hPlt c, hRlt c]
  · rintro ⟨c | c, β⟩ ⟨d | d, γ⟩ h
    · obtain ⟨rfl, rfl⟩ := Prod.ext_iff.1 (hPinj (c, β) (d, γ) h)
      rfl
    · exact absurd h (hsep _ _)
    · exact absurd h.symm (hsep _ _)
    · obtain ⟨rfl, rfl⟩ := Prod.ext_iff.1 (hRinj (c, β) (d, γ) h)
      rfl
  · rcases hcover u v hm with ⟨c, β, h₁, h₂⟩ | ⟨hu, hv⟩
    · exact ⟨.inl c, β, h₁, h₂⟩
    · obtain ⟨c, β, h₁, h₂⟩ := hRcover u v hm hu hv
      exact ⟨.inr c, β, h₁, h₂⟩
  · rintro (c | c)
    exacts [hs c, decide_eq_true_iff]

/-- Crossings followed off windows list all crossings when no meeting lies inside the windows. -/
theorem isListing_of_not_inside {C : Type*} {W : Fin G.numComponents → Set ℝ}
    {P : C × Bool → Fin G.numComponents × ℝ} {s : C → Bool}
    (hP : ∀ c, G.IsMeeting τ (P (c, true)) (P (c, false)))
    (hPlt : ∀ c, G.level (P (c, false)).1 (τ, (P (c, false)).2) <
      G.level (P (c, true)).1 (τ, (P (c, true)).2))
    (hs : ∀ c, s c = true ↔ G.IsMarkedAt τ (P (c, true)) (P (c, false)))
    (hPinj : ∀ x y, SameParam (P x) (P y) → x = y)
    (hcover : ∀ u v, G.IsMeeting τ u v →
      (∃ c β, SameParam (P (c, β)) u ∧ SameParam (P (c, !β)) v) ∨ u.2 ∈ W u.1 ∧ v.2 ∈ W v.1)
    (hnone : ∀ u v, G.IsMeeting τ u v → u.2 ∈ W u.1 → v.2 ∈ W v.1 → False) :
    G.IsListing τ P s :=
  ⟨hP, hPlt, hPinj, fun u v hm => (hcover u v hm).resolve_right fun h => hnone u v hm h.1 h.2, hs⟩

end SurfaceFamily

end Canon
