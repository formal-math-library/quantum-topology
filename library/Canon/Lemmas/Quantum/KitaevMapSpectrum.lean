import Canon.Lemmas.Quantum.KitaevMap
import Canon.Lemmas.Quantum.ReducedState

/-!
# The entanglement spectrum of quantum double ground states

A vector that is constant on the pure gauge labellings and vanishes elsewhere has, by the lemmas on
a cut through pure gauge labellings, a flat entanglement spectrum across any split of the edges
into two connected parts.  On the sphere every ground vector is of this kind.

## Main results

* `CombinatorialMapB.isConnected_of_paths`: connectivity by edge paths gives connectivity in the
  sense of gauge cuts.
* `CombinatorialMapB.spectrum_of_isPureGauge`: the spectrum and entropy of the reduced state of a
  vector that is constant on the pure gauge labellings and vanishes elsewhere, on every surface.
* `CombinatorialMapB.quantumDouble_spectrum`: the same for the ground vectors of the sphere.
-/

namespace CombinatorialMapB

open Quantum Quantum.GaugeCut

variable {D V E F : Type*} [Finite D] (M : CombinatorialMapB D V E F)
  (o : {dir : E → D // ∀ e, M.edge (dir e) = e})

/-- A property of the vertices that agrees at the two ends of each edge of a path is the same at
the two ends of the path. -/
theorem IsPath.iff_of_forall {P : V → Prop} :
    ∀ {γ : List D} {u w : V}, M.IsPath γ u w →
      (∀ d ∈ γ, P (M.vert d) ↔ P (M.vert (M.flip d))) → (P u ↔ P w)
  | [], u, w, h, _ => by
    have huw : u = w := h
    rw [huw]
  | d :: γ, u, w, h, hP => by
    rw [← h.1, hP d List.mem_cons_self]
    exact IsPath.iff_of_forall h.2 fun d' hd' => hP d' (List.mem_cons_of_mem _ hd')

/-- The ends of the oriented edges in a set of edges are the vertices with a dart in it. -/
theorem mem_ends_iff (p : E → Prop) (v : V) :
    v ∈ ends (fun e : {e // p e} => M.vert (o.1 e)) (fun e => M.vert (M.flip (o.1 e))) ↔
      ∃ d, M.vert d = v ∧ p (M.edge d) := by
  constructor
  · rintro ⟨⟨e, he⟩, h | h⟩
    · exact ⟨_, h, by rwa [o.2]⟩
    · exact ⟨_, h, by rwa [edge_flip_eq, o.2]⟩
  · rintro ⟨d, rfl, hd⟩
    rcases (M.edge_eq_iff d (o.1 (M.edge d))).1 (o.2 _).symm with h | h
    · exact ⟨⟨_, hd⟩, Or.inl (congrArg M.vert h)⟩
    · exact ⟨⟨_, hd⟩, Or.inr (by simp [h, M.flip_flip])⟩

/-- Edge paths inside a set of edges between all its darts make it connected. -/
theorem isConnected_of_paths (p : E → Prop)
    (h : ∀ d d', p (M.edge d) → p (M.edge d') →
      ∃ γ, M.IsPath γ (M.vert d) (M.vert d') ∧ ∀ x ∈ γ, p (M.edge x)) :
    IsConnected (fun e : {e // p e} => M.vert (o.1 e)) fun e => M.vert (M.flip (o.1 e)) := by
  intro P hP u hu w hw
  obtain ⟨d, rfl, hd⟩ := (M.mem_ends_iff o p u).1 hu
  obtain ⟨d', rfl, hd'⟩ := (M.mem_ends_iff o p w).1 hw
  obtain ⟨γ, hγ, hin⟩ := h d d' hd hd'
  refine (IsPath.iff_of_forall M hγ fun x hx => ?_).1
  have hx' := hP ⟨_, hin x hx⟩
  rcases (M.edge_eq_iff x (o.1 (M.edge x))).1 (o.2 _).symm with h | h
  · simpa [h] using hx'
  · simpa [h, M.flip_flip] using hx'.symm

/-- The graph of a connected map is connected. -/
theorem isConnected_of_hasGenus {g : ℕ} (hM : M.HasGenus g) :
    IsConnected (fun e => M.vert (o.1 e)) fun e => M.vert (M.flip (o.1 e)) := by
  intro P hP u _ w _
  obtain ⟨d, rfl⟩ := M.vert_surjective u
  obtain ⟨d', rfl⟩ := M.vert_surjective w
  refine Eq.mp (eq_of_invariant M hM.2.1 (fun e => P (M.vert e))
    (fun e => by rw [vert_rot_eq]) (fun e => propext ?_) d d')
  have he := hP (M.edge e)
  rcases (M.edge_eq_iff e (o.1 (M.edge e))).1 (o.2 _).symm with h | h
  · simpa [h] using he.symm
  · simpa [h, M.flip_flip] using he

variable {G : Type*} [Group G] [Fintype G] [DecidableEq G] [Fintype V] [Fintype E]
  [DecidableEq E]

/-- On every surface, the reduced state of a unit vector that is constant on the pure gauge
labellings and vanishes elsewhere, on one side of a split into two connected parts, has
`|G| ^ (n - 1)` nonzero eigenvalues, all equal, and entropy `n log |G| - log |G|`, for `n` the
number of common vertices. -/
theorem spectrum_of_isPureGauge {g : ℕ} (hM : M.HasGenus g) {ψ : EuclideanSpace ℂ (E → G)}
    (hψ : ∀ x, IsPureGauge (fun e => M.vert (o.1 e)) (fun e => M.vert (M.flip (o.1 e))) x →
      ψ.ofLp x = ψ.ofLp 1)
    (hψ₀ : ∀ x, ¬IsPureGauge (fun e => M.vert (o.1 e)) (fun e => M.vert (M.flip (o.1 e))) x →
      ψ.ofLp x = 0)
    (hnorm : ‖ψ‖ = 1) (A : Finset E) (hA : A.Nonempty) (hB : ∃ e, e ∉ A)
    (hcA : ∀ d d', M.edge d ∈ A → M.edge d' ∈ A →
      ∃ γ, M.IsPath γ (M.vert d) (M.vert d') ∧ ∀ x ∈ γ, M.edge x ∈ A)
    (hcB : ∀ d d', M.edge d ∉ A → M.edge d' ∉ A →
      ∃ γ, M.IsPath γ (M.vert d) (M.vert d') ∧ ∀ x ∈ γ, M.edge x ∉ A)
    (n : ℕ) (hn : n = {v | (∃ d, M.vert d = v ∧ M.edge d ∈ A) ∧
      ∃ d, M.vert d = v ∧ M.edge d ∉ A}.ncard) :
    (∃ h : (Quantum.reducedState A ψ).IsHermitian,
      (Finset.univ.filter fun i => h.eigenvalues i ≠ 0).card = Fintype.card G ^ (n - 1) ∧
      ∀ i j, h.eigenvalues i ≠ 0 → h.eigenvalues j ≠ 0 → h.eigenvalues i = h.eigenvalues j) ∧
    Quantum.vonNeumannEntropy (Quantum.reducedState A ψ) =
      n * Real.log (Fintype.card G) - Real.log (Fintype.card G) := by
  classical
  set bd : Finset V := Finset.univ.filter fun v => (∃ d, M.vert d = v ∧ M.edge d ∈ A) ∧
    ∃ d, M.vert d = v ∧ M.edge d ∉ A with hbddef
  have hcard : n = bd.card := by
    rw [hn, ← Set.ncard_coe_finset]
    congr 1
    ext v
    simp [hbddef]
  have hbd : IsBoundary (fun e => M.vert (o.1 e)) (fun e => M.vert (M.flip (o.1 e))) A bd := by
    intro v
    simp only [hbddef, Finset.mem_filter, Finset.mem_univ, true_and]
    exact and_congr (M.mem_ends_iff o (· ∈ A) v).symm (M.mem_ends_iff o (· ∉ A) v).symm
  have hne : bd.Nonempty :=
    hbd.nonempty _ _ _ (M.isConnected_of_hasGenus o hM) hA hB
  have hh := Quantum.reducedState_isHermitian A ψ
  have hsum : ∑ x, ψ.ofLp x * (starRingEnd ℂ) (ψ.ofLp x) = 1 := by
    simp only [Complex.mul_conj']
    have h := EuclideanSpace.norm_sq_eq ψ
    rw [hnorm, one_pow] at h
    exact_mod_cast h.symm
  obtain ⟨hS, hN, hV⟩ := GaugeCut.spectrum _ _ A ⟨_, hne.choose_spec⟩ hbd
    (M.isConnected_of_paths o (· ∈ A) hcA) (M.isConnected_of_paths o (· ∉ A) hcB) ψ.ofLp
    (ψ.ofLp 1) hψ hψ₀ _ hh (Quantum.reducedState_eq_sum A ψ) hsum
  refine ⟨⟨hh, ?_, fun i j hi hj => by rw [hV i hi, hV j hj]⟩, ?_⟩
  · rw [hcard, ← hN, Nat.card_eq_fintype_card, Fintype.card_subtype]
  · rw [Quantum.vonNeumannEntropy_reducedState_eq_sum, hS,
      log_pow_card_sub_one hne, hcard]

/-- On the sphere, the reduced state of a unit ground vector on one side of a split into two
connected parts has `|G| ^ (n - 1)` nonzero eigenvalues, all equal, and entropy
`n log |G| - log |G|`, for `n` the number of common vertices. -/
theorem quantumDouble_spectrum [DecidableEq D] [DecidableEq V] [Fintype F] (hM : M.HasGenus 0)
    {ψ : EuclideanSpace ℂ (E → G)}
    (hψ : ψ ∈ Quantum.groundSpace (M.quantumDoubleHamiltonian o G)) (hnorm : ‖ψ‖ = 1)
    (A : Finset E) (hA : A.Nonempty) (hB : ∃ e, e ∉ A)
    (hcA : ∀ d d', M.edge d ∈ A → M.edge d' ∈ A →
      ∃ γ, M.IsPath γ (M.vert d) (M.vert d') ∧ ∀ x ∈ γ, M.edge x ∈ A)
    (hcB : ∀ d d', M.edge d ∉ A → M.edge d' ∉ A →
      ∃ γ, M.IsPath γ (M.vert d) (M.vert d') ∧ ∀ x ∈ γ, M.edge x ∉ A)
    (n : ℕ) (hn : n = {v | (∃ d, M.vert d = v ∧ M.edge d ∈ A) ∧
      ∃ d, M.vert d = v ∧ M.edge d ∉ A}.ncard) :
    (∃ h : (Quantum.reducedState A ψ).IsHermitian,
      (Finset.univ.filter fun i => h.eigenvalues i ≠ 0).card = Fintype.card G ^ (n - 1) ∧
      ∀ i j, h.eigenvalues i ≠ 0 → h.eigenvalues j ≠ 0 → h.eigenvalues i = h.eigenvalues j) ∧
    Quantum.vonNeumannEntropy (Quantum.reducedState A ψ) =
      n * Real.log (Fintype.card G) - Real.log (Fintype.card G) :=
  M.spectrum_of_isPureGauge o hM (fun _ hx => M.groundSpace_apply_of_isPureGauge o hM hψ hx)
    (fun _ hx => M.groundSpace_apply_of_not_isPureGauge o hM hψ hx) hnorm A hA hB hcA hcB n hn

end CombinatorialMapB
