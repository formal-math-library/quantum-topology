import Canon.Other.Proofs.Lemmas.Knot.BridgeSphere.Base
import Canon.Other.Proofs.Lemmas.Knot.BridgeSphere.Clean
import Canon.Other.Proofs.Lemmas.Knot.BridgeSphere.Exchange
import Canon.Other.Proofs.Lemmas.Knot.BridgeSphere.Flat
import Canon.Other.Proofs.Lemmas.Knot.BridgeSphere.Generic
import Canon.Other.Proofs.Lemmas.Knot.BridgeSphere.LeafExists
import Canon.Other.Proofs.Lemmas.Knot.BridgeSphere.Outer
import Canon.Other.Proofs.Lemmas.Knot.BridgeSphere.Push
import Canon.Other.Proofs.Lemmas.Knot.BridgeSphere.Slide
import Canon.Other.Proofs.Lemmas.Knot.BridgeSphere.ZigzagExists
import Canon.Other.Proofs.Lemmas.Knot.BridgeSum.Subadditive

/-!
# The bridge numbers of the summands are bounded by that of the sum

From a position of a sphere sum with bridge number maxima the number of critical points on the
sphere is lowered, without more maxima and with summands of the same two types, until two are left.

## Main results

* `Canon.Knot.IsConnectedSum.add_le_bridgeNumber_add_one`.
-/

noncomputable section

open Set Function

namespace Canon.BridgeSphere

variable {A B M : Knot} {φ : AmbientIsotopy} {down : Bool} {σ m : EuclideanSpace ℝ (Fin 3)}
  {D : Set (EuclideanSpace ℝ (Fin 3))}

/-- An outer leaf into which the knot descends gives a position with fewer critical points. -/
theorem exists_fewer_of_descends (hM : IsSphereSum A B M) (h : IsPosition M φ)
    (hl : IsLeaf (directedHeight down φ) σ m D) (ho : IsOuter down φ σ D)
    (hd : DescendsInside down M φ σ D) (hp : (range M.curve ∩ closure D).Subsingleton) :
    ∃ φ', IsPosition M φ' ∧
      (sphereCritical (radialHeight φ')).ncard < (sphereCritical (radialHeight φ)).ncard ∧
      maxima φ' M ≤ maxima φ M := by
  obtain ⟨φ₁, Ω, C, P, d, lo', lo, hi, ε, he, hf, -⟩ := exists_isFlatLeaf h hl ho hd hp
    (fun t ht => hM.inner_deriv_ne_zero ht) (c := directedHeight down φ σ - 1) (by linarith)
  have h₁ := (h.of_radialHeight_eq he).toIsPrePosition
  obtain ⟨φ₂, h₂, hc₂, hm₂, -⟩ :=
    hf.exists_push h₁ (h₁.morse.finite_sphereCritical (contDiff_radialHeight φ₁))
  obtain ⟨φ₃, h₃, hc₃, hm₃⟩ := exists_isPosition_of_pre hM h₂
  refine ⟨φ₃, h₃, ?_, ?_⟩
  · rw [he] at hc₂; omega
  · simp only [maxima, he] at hm₂ ⊢
    simp only [maxima] at hm₃
    omega

/-- A leaf without puncture gives a position of the same sum with fewer critical points. -/
theorem exists_fewer_of_free (hM : IsSphereSum A B M) (h : IsPosition M φ)
    (hl : IsLeaf (directedHeight down φ) σ m D) (hp : ∀ t, M.curve t ∉ closure D) :
    ∃ A' B' M' φ', IsSphereSum A' B' M' ∧
      A'.bridgeNumber + B'.bridgeNumber = A.bridgeNumber + B.bridgeNumber ∧ IsPosition M' φ' ∧
      (sphereCritical (radialHeight φ')).ncard < (sphereCritical (radialHeight φ)).ncard ∧
      maxima φ' M' ≤ maxima φ M := by
  obtain ⟨A', B', M', φ₁, σ₁, m₁, D₁, hM', hb, h₁, hc₁, hm₁, hl₁, ho₁, -, hp₁'⟩ :=
    exists_outer hM h hl fun x hx => by
      obtain ⟨⟨t, rfl⟩, ht⟩ := hx
      exact absurd ht (hp t)
  have hp₁ := hp₁' hp
  obtain ⟨φ₂, h₂, hc₂, hm₂⟩ := exists_fewer_of_descends hM' h₁ hl₁ ho₁
    (fun t ht => absurd ht (hp₁ t)) fun x hx => by
      obtain ⟨⟨t, rfl⟩, ht⟩ := hx
      exact absurd ht (hp₁ t)
  exact ⟨A', B', M', φ₂, hM', hb, h₂, by omega, by omega⟩

/-- A position with more than two critical points gives one with fewer. -/
theorem exists_fewer (hM : IsSphereSum A B M) (h : IsPosition M φ)
    (hc : 2 < (sphereCritical (radialHeight φ)).ncard) :
    ∃ A' B' M' φ', IsSphereSum A' B' M' ∧
      A'.bridgeNumber + B'.bridgeNumber = A.bridgeNumber + B.bridgeNumber ∧ IsPosition M' φ' ∧
      (sphereCritical (radialHeight φ')).ncard < (sphereCritical (radialHeight φ)).ncard ∧
      maxima φ' M' ≤ maxima φ M := by
  obtain ⟨down, σ, m, D, hl, hp⟩ := exists_leaf h (encard_punctures_le hM) hc
  by_cases hfree : ∀ t, M.curve t ∉ closure D
  · exact exists_fewer_of_free hM h hl hfree
  obtain ⟨A', B', M', φ₁, σ₁, m₁, D₁, hM', hb, h₁, hc₁, hm₁, hl₁, ho₁, hp₁, -⟩ :=
    exists_outer hM h hl hp
  suffices ∃ A'' B'' M'' φ', IsSphereSum A'' B'' M'' ∧
      A''.bridgeNumber + B''.bridgeNumber = A'.bridgeNumber + B'.bridgeNumber ∧
      IsPosition M'' φ' ∧
      (sphereCritical (radialHeight φ')).ncard < (sphereCritical (radialHeight φ)).ncard ∧
      maxima φ' M'' ≤ maxima φ M by
    obtain ⟨A'', B'', M'', φ', hs, hb', h', hc', hm'⟩ := this
    exact ⟨A'', B'', M'', φ', hs, hb'.trans hb, h', hc', hm'⟩
  rcases Nat.lt_or_ge 2 (sphereCritical (radialHeight φ₁)).ncard with hc2 | hc2
  swap
  · exact ⟨A', B', M', φ₁, hM', rfl, h₁, by omega, hm₁⟩
  rcases exists_leaf_or_isZigzag h₁ (encard_punctures_le hM') hc2 with
    ⟨_, σ₂, m₂, D₂, hl₂, hp₂⟩ | hz
  · obtain ⟨A'', B'', M'', φ', hs, hb', h', hc', hm'⟩ := exists_fewer_of_free hM' h₁ hl₂ hp₂
    exact ⟨A'', B'', M'', φ', hs, hb', h', by omega, by omega⟩
  by_cases hcol : ∀ σ τ A, IsEdge (radialHeight φ₁) σ τ A →
      ¬(RisesOutward φ₁ σ ↔ RisesOutward φ₁ τ)
  · have hcl := hz.isCleanInside h₁ hcol hl₁ ho₁
    obtain ⟨t, ht⟩ := hz.punctured true σ₁ m₁ D₁ hl₁
    obtain ⟨φ₂, σ₂, m₂, D₂, h₂, hc₂, hm₂, hl₂, ho₂, hd₂, hp₂⟩ :=
      exists_slide hM' h₁ hl₁ ho₁ hcl ⟨_, mem_range_self t, ht⟩ hp₁
    obtain ⟨φ₃, h₃, hc₃, hm₃⟩ := exists_fewer_of_descends hM' h₂ hl₂ ho₂ hd₂ hp₂
    exact ⟨A', B', M', φ₃, hM', rfl, h₃, by omega, by omega⟩
  · push Not at hcol
    obtain ⟨σ₂, τ, Ae, he, hrise⟩ := hcol
    obtain ⟨φ₂, σ₃, m₃, D₃, h₂, hc₂, hm₂, hl₂, hp₂⟩ :=
      hz.exists_exchange h₁ ((Set.finite_of_encard_le_coe (encard_punctures_le hM')).subset
        fun x hx => ⟨hx.1, mem_sphere_zero_iff_norm.mpr hx.2⟩) he hrise
    have hl₂' : IsLeaf (directedHeight false φ₂) σ₃ m₃ D₃ := by
      rw [show directedHeight false φ₂ = radialHeight φ₂ from funext fun x => by
        simp [directedHeight, sign]]
      exact hl₂
    obtain ⟨A'', B'', M'', φ', hs, hb', h', hc', hm'⟩ := exists_fewer_of_free hM' h₂ hl₂' hp₂
    exact ⟨A'', B'', M'', φ', hs, hb', h', by omega, by omega⟩

/-- A position of a sphere sum bounds the bridge numbers of the summands. -/
theorem IsPosition.add_le (hM : IsSphereSum A B M) (h : IsPosition M φ) :
    A.bridgeNumber + B.bridgeNumber ≤ maxima φ M + 1 := by
  induction hn : (sphereCritical (radialHeight φ)).ncard using Nat.strong_induction_on
    generalizing A B M φ with
  | h n ih =>
    rcases le_or_gt n 2 with h2 | h2
    · exact bridgeNumber_add_le_of_ncard_le_two hM h (hn ▸ h2)
    obtain ⟨A', B', M', φ', hM', hb, h', hc, hm⟩ := exists_fewer hM h (hn ▸ h2)
    have := ih _ (hn ▸ hc) hM' h' rfl
    omega

end Canon.BridgeSphere

namespace Canon

/-- The bridge numbers of the summands add up to at most one more than that of the sum. -/
theorem Knot.IsConnectedSum.add_le_bridgeNumber_add_one {K₁ K₂ K : Knot}
    (h : Knot.IsConnectedSum K₁ K₂ K) :
    K₁.bridgeNumber + K₂.bridgeNumber ≤ K.bridgeNumber + 1 := by
  obtain ⟨M₁, M₂, M, h₁, h₂, hM, hs⟩ := BridgeSphere.exists_isSphereSum h
  obtain ⟨φ, hφ, hle⟩ := BridgeSphere.exists_isPosition hs
  rw [Knot.bridgeNumber_eq_of_isIsotopic h₁, Knot.bridgeNumber_eq_of_isIsotopic h₂,
    Knot.bridgeNumber_eq_of_isIsotopic hM]
  exact (hφ.add_le hs).trans (by omega)

end Canon
