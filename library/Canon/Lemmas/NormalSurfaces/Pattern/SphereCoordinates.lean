/-
Spherical states as surfaces: vertex links and octagonal spheres.
-/
import Canon.Lemmas.NormalSurface.Gluing.CellDictionary
import Canon.Lemmas.NormalSurfaces.Pattern.Coordinates
import Canon.Lemmas.NormalSurfaces.Pattern.PartSum

/-!
# Spherical states

The cells of a spherical state without returns are spheres, one for each component
(`NormalSurfaces.State.HasArcs.exists_eq_sum_spheres`).  So when the normal spheres are the link
of one vertex, a closed open spherical state is that many parallel links: every edge has twice as
many switches as there are components
(`NormalSurfaces.State.switchCount_eq_two_mul_numComponents`).  With one octagon a component is
an octagonal almost normal sphere
(`NormalSurfaces.State.HasArcs.exists_octagonal_sphere`).
-/

open NormalSurface TetrahedralGluing Metric

namespace NormalSurfaces.State

variable {τ : Type} [Fintype τ] {g : TetrahedralGluing τ} {N : ℕ} {Q : State g N}
  {x : τ × Fin 10 → ℕ}

/-- **The cells of a spherical state are connected coordinates of Euler characteristic two, one
for each component.** -/
theorem HasArcs.exists_eq_sum_spheres (hx : Q.HasArcs x) (hn : Q.HasNoReturn) (hc : IsCompatible x)
    (hoct : ∀ t k, 7 ≤ k.val → x (t, k) ≤ 1) (hrev : g.HasNoReversedEdge) (hs : Q.IsSpherical) :
    ∃ L : Multiset (τ × Fin 10 → ℕ), L.sum = x ∧ L.card = Q.numComponents ∧
      ∀ c ∈ L, (∀ f b, arcSum c f b = arcSum c (g.partner f) (g.vertexMap f b)) ∧
        g.IsConnectedCoordinates c ∧ c ≤ x ∧ g.HasEulerCharacteristic c 2 := by
  have hC : Q.numComponents = numFlagComponents g hx.matching :=
    HasArcs.numComponents_eq hx hn
  have hχ := hx.hasEulerCharacteristic hn hc hoct hrev
  rw [hs, hC] at hχ
  rw [hC]
  exact NormalSurfaces.exists_eq_sum_two hc hoct hx.matching hrev hχ

variable {n : ℕ} {g : TetrahedralGluing (Fin n)} {Q : State g N}

/-- **A closed open spherical state is parallel vertex links**: with one vertex, when every normal
sphere is a vertex link, each corner of each face has as many arcs, and each edge twice as many
switches, as the state has components. -/
theorem arcCount_eq_numComponents (hc : Q.IsClosed) (ho : Q.IsOpen)
    (hrev : g.HasNoReversedEdge) (hs : Q.IsSpherical)
    (hN : ∀ S : Set g.space, g.IsNormalSurface S →
      Nonempty (S ≃ₜ sphere (0 : EuclideanSpace ℝ (Fin 3)) 1) → ∃ v, g.IsVertexLink v S)
    {v : g.space} (hv : ∀ t a, g.vertex t a = v) {t : Fin n} {a b : Fin 4} (hab : a ≠ b) :
    Q.arcCount t a b = Q.numComponents := by
  classical
  obtain ⟨x, hx, hxc, hx0⟩ := exists_hasArcs hc ho
  obtain ⟨L, hL, hcard, hL'⟩ := hx.exists_eq_sum_spheres (hasNoReturn_of_isClosed_of_isOpen hc ho)
    hxc (fun t k hk => (hx0 t k hk).trans_le zero_le_one) hrev hs
  have hlink : ∀ c ∈ L, c = g.linkCoordinates v := by
    intro c hm
    obtain ⟨hcs, hcon, hle, hχ⟩ := hL' c hm
    have hoct : octagonCount c = 0 := Finset.sum_eq_zero fun s _ => by
      have h : ∀ k : Fin 10, 7 ≤ k.val → c (s, k) = 0 := fun k hk =>
        Nat.le_zero.1 ((hle (s, k)).trans_eq (hx0 s k hk))
      simp [h 7 (by decide), h 8 (by decide), h 9 (by decide)]
    obtain ⟨w, rfl⟩ := (g.isCellDictionary hrev).exists_eq_linkCoordinates hN
      ((g.solvesAll_matchingEquations_iff c).2 hcs) (hxc.mono hle) hoct hcon hχ
    obtain ⟨⟨⟨s, k⟩, hp⟩, -⟩ := hcon
    simp only [linkCoordinates] at hp
    split_ifs at hp with h₄ hw
    · rw [← hw, hv]
    all_goals omega
  rw [Multiset.eq_replicate_card.2 hlink, Multiset.sum_replicate, hcard] at hL
  rw [← hx (t, a) b, ← hL]
  have h := g.arcSum_linkCoordinates_eq v t a b
  rw [if_pos ⟨hab, hv t b⟩] at h
  calc arcSum (Q.numComponents • g.linkCoordinates v) (t, a) b
      = Q.numComponents * arcSum (g.linkCoordinates v) (t, a) b := by
        simp [arcSum, Finset.mul_sum, mul_left_comm]
    _ = Q.numComponents := by rw [h, mul_one]

/-- **Every edge has twice as many switches as there are components.** -/
theorem switchCount_eq_two_mul_numComponents (hc : Q.IsClosed) (ho : Q.IsOpen)
    (hrev : g.HasNoReversedEdge) (hs : Q.IsSpherical)
    (hN : ∀ S : Set g.space, g.IsNormalSurface S →
      Nonempty (S ≃ₜ sphere (0 : EuclideanSpace ℝ (Fin 3)) 1) → ∃ v, g.IsVertexLink v S)
    {v : g.space} (hv : ∀ t a, g.vertex t a = v) {t : Fin n} {p q : Fin 4} (hpq : p ≠ q) :
    Q.switchCount t p q = 2 * Q.numComponents := by
  obtain ⟨h₁, h₂⟩ := thirdCorner_ne p q
  rw [(hasNoReturn_of_isClosed_of_isOpen hc ho).switchCount_eq hpq h₁ h₂,
    arcCount_eq_numComponents hc ho hrev hs hN hv h₁,
    arcCount_eq_numComponents hc ho hrev hs hN hv h₂]
  omega

/-- **A spherical state with one octagon has an octagonal almost normal sphere.** -/
theorem HasArcs.exists_octagonal_sphere {x : Fin n × Fin 10 → ℕ} (hx : Q.HasArcs x)
    (hn : Q.HasNoReturn) (hc : IsCompatible x) (hoct : octagonCount x = 1)
    (hrev : g.HasNoReversedEdge) (hs : Q.IsSpherical) :
    ∃ S : Set g.space, g.IsOctagonalAlmostNormalSurface S ∧
      Nonempty (S ≃ₜ sphere (0 : EuclideanSpace ℝ (Fin 3)) 1) := by
  obtain ⟨L, rfl, -, hL⟩ := hx.exists_eq_sum_spheres hn hc (fun t k hk => by
    obtain ⟨o, rfl⟩ : ∃ o : Fin 3, o.natAdd 7 = k :=
      ⟨⟨k.val - 7, by omega⟩, Fin.ext (by simp; omega)⟩
    exact (Finset.single_le_sum (f := fun o : Fin 3 => x (t, o.natAdd 7))
      (fun _ _ => Nat.zero_le _) (Finset.mem_univ o)).trans (octagons_le_one hoct.le t)) hrev hs
  obtain ⟨c, hm, hco⟩ : ∃ c ∈ L, octagonCount c = 1 := by
    clear hx hc hL
    induction L using Multiset.induction with
    | empty => simp [octagonCount] at hoct
    | cons d L ih =>
      rw [Multiset.sum_cons, octagonCount_add] at hoct
      by_cases hd : octagonCount d = 1
      · exact ⟨d, Multiset.mem_cons_self _ _, hd⟩
      · obtain ⟨c, hm, hc⟩ := ih (by omega)
        exact ⟨c, Multiset.mem_cons_of_mem hm, hc⟩
  obtain ⟨hcs, hcon, hle, hχ⟩ := hL c hm
  have hne : c ≠ 0 := fun e => by simp [e, octagonCount] at hco
  have D := g.isCellDictionary hrev
  obtain ⟨S, hS⟩ := D.exists_surface c ((g.solvesAll_matchingEquations_iff c).2 hcs) (hc.mono hle)
    hco.le
  exact ⟨S, D.isOctagonal c S hco hS, (D.sphere_iff c S hco.le hne hS).2 ⟨hcon, hχ⟩⟩

end NormalSurfaces.State
