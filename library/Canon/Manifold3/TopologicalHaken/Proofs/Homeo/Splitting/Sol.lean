/-
Sol groups have no rigid splittings with an edge.
-/
import Canon.Lemmas.LowDimensionalTopology.Fibred.Sol.Subgroups
import Canon.Manifold3.TopologicalHaken.Proofs.Homeo.Splitting.Basic

/-!
# Sol groups and rigid splittings

Powers of a pair fixing an edge lie in the lattice, so conjugation keeps a subgroup of finite
index of what they generate: the star of a rigid vertex would then share an independent pair.

## Main results

* `LowDimensionalTopology.Sol.not_adj_of_isRigidSplitting`: the tree has no edge.
-/

open MulAction Multiplicative

namespace LowDimensionalTopology.Sol

open Splitting

universe u

variable {O : Type u} [Group O] {Q : Type*} [Group Q] {ι : Multiplicative Vec →* O} {π : O →* Q}
  {act : Q →* Matrix (Fin 2) (Fin 2) ℤ} {V : Type} [MulAction O V] {T : SimpleGraph V}
  {P : Subgroup O} {small : Set V} {fibre : V → O}

/-- **A Sol group has no rigid splitting with an edge.** -/
theorem not_adj_of_isRigidSplitting (he : IsSolExtension ι π act) (hQ : HasCyclicCentralizers Q)
    (h : IsRigidSplitting P T small fibre) (a b : V) : ¬ T.Adj a b := by
  intro hab
  obtain ⟨v, c, hv, hvc⟩ : ∃ v c, v ∉ small ∧ T.Adj v c := by
    by_cases ha : a ∈ small
    · exact ⟨b, a, h.notMem_of_adj ha hab, hab.symm⟩
    · exact ⟨a, b, ha, hab⟩
  obtain ⟨⟨g₁, g₂, hne⟩, -⟩ := h.rigid v hv
  obtain ⟨g, hgv, hgc⟩ : ∃ g : O, g • v = v ∧ g • c ≠ c := by
    by_contra! hall
    have h1 := mem_stabilizer_iff.1 g₁.2.1
    have h2 := mem_stabilizer_iff.1 g₂.2.1
    have hc : Commute ((g₁ * g₁ : ↥(stabilizer O v ⊓ P)) : O)
        ((g₂ * g₂ : ↥(stabilizer O v ⊓ P)) : O) := by
      have e := h.commute hvc (g₁ : O) g₁.2.2 (g₂ : O) g₂.2.2 h1 (hall _ h1) h2 (hall _ h2)
      exact (e.mul_left e).mul_right (e.mul_left e)
    exact hne (Subtype.ext hc.eq)
  obtain ⟨x, hx, y, hy, hxv, hxc, hyv, hyc, hind⟩ := h.noncyclic hvc
  have hxy : Commute x y := h.commute hvc x hx y hy hxv hxc hyv hyc
  obtain ⟨ux, hux⟩ := (he.exact _).1 (he.sq_mem_of_independent hQ hxy hind)
  obtain ⟨uy, huy⟩ := (he.exact _).1 (he.sq_mem_of_independent hQ hxy.symm
    fun m n e => (hind n m e.symm).symm)
  have hd : ux 0 * uy 1 - ux 1 * uy 0 ≠ 0 := fun hd => by
    have hsq : ∀ (z : O) (k : ℤ), (z * z) ^ k = z ^ (2 * k) := fun z k => by
      rw [zpow_mul, zpow_two]
    have hrel : ∀ m n : ℤ, m • ux = n • uy → m = 0 ∧ n = 0 := fun m n e => by
      have e' : x ^ (2 * m) = y ^ (2 * n) := by
        rw [← hsq, ← hsq, ← hux, ← huy, lattice_zpow, lattice_zpow, e]
      obtain ⟨e1, e2⟩ := hind _ _ e'
      omega
    have z0 : ux 0 = 0 := by
      refine (hrel (uy 0) (ux 0) ?_).2
      funext i; fin_cases i <;> simp <;> linarith
    have z1 : ux 1 = 0 := by
      refine (hrel (uy 1) (ux 1) ?_).2
      funext i; fin_cases i <;> simp <;> linarith
    exact one_ne_zero (hrel 1 0 (by funext i; fin_cases i <;> simp [z0, z1])).1
  -- one element fixing both edges whose image spans with the pair
  have key : ∀ z : O, z • v = v → z • c = c → ∀ k : ℤ, z ^ k • v = v ∧ z ^ k • c = c :=
    fun z h1 h2 k => ⟨mem_stabilizer_iff.1 (Subgroup.zpow_mem _ (mem_stabilizer_iff.2 h1) k),
      mem_stabilizer_iff.1 (Subgroup.zpow_mem _ (mem_stabilizer_iff.2 h2) k)⟩
  have hxx : (x * x) • v = v ∧ (x * x) • c = c := by simp [mul_smul, hxv, hxc]
  have hyy : (y * y) • v = v ∧ (y * y) • c = c := by simp [mul_smul, hyv, hyc]
  have hfix : ∀ w : O, w = x * x ∨ w = y * y → ∃ N : ℤ, N ≠ 0 ∧
      (w ^ N) • v = v ∧ (w ^ N) • c = c ∧ (w ^ N) • (g • c) = g • c := by
    have main : ∀ (u u' : Vec) (w w' : O), u 0 * u' 1 - u 1 * u' 0 ≠ 0 → ι (ofAdd u) = w →
        ι (ofAdd u') = w' → (w • v = v ∧ w • c = c) → (w' • v = v ∧ w' • c = c) →
        ∃ N : ℤ, N ≠ 0 ∧ (w ^ N) • v = v ∧ (w ^ N) • c = c ∧ (w ^ N) • (g • c) = g • c := by
      intro u u' w w' hdet ew ew' hw hw'
      obtain ⟨p, q, hpq⟩ := he.exists_power_mem hdet g⁻¹
      rw [ew, ew', conj_zpow, inv_inv] at hpq
      refine ⟨_, hdet, (key w hw.1 hw.2 _).1, (key w hw.1 hw.2 _).2, ?_⟩
      have : w ^ (u 0 * u' 1 - u 1 * u' 0) = g * (w ^ p * w' ^ q) * g⁻¹ := by
        rw [← hpq]; group
      rw [this, mul_smul, mul_smul, inv_smul_smul, mul_smul, (key w' hw'.1 hw'.2 q).2,
        (key w hw.1 hw.2 p).2]
    intro w hw
    rcases hw with rfl | rfl
    · exact main ux uy _ _ hd hux huy hxx hyy
    · exact main uy ux _ _ (fun e => hd (by linarith)) huy hux hyy hxx
  have hadj : T.Adj v (g • c) := hgv ▸ h.preservesAdj g hvc
  have hstar : ∀ w z : O, z ∈ P → w = z * z → (w = x * x ∨ w = y * y) →
      ∃ N : ℕ, 0 < N ∧ ∃ j : ℤ, z ^ N = fibre v ^ j := by
    intro w z hz hw hor
    obtain ⟨N, hN, h1, h2, h3⟩ := hfix w hor
    obtain ⟨n, hn, j, e⟩ := h.star v hv hvc hadj (Ne.symm hgc) (w ^ N)
      (zpow_mem (hw ▸ mul_mem hz hz) N) h2 h1 h3
    have e' : z ^ (2 * N * n) = fibre v ^ j := by
      rw [← e, hw, ← zpow_natCast ((z * z) ^ N), zpow_mul, zpow_mul, zpow_two]
    refine ⟨(2 * N * n).natAbs, Int.natAbs_pos.2 (by positivity), ?_⟩
    rcases Int.natAbs_eq (2 * N * n) with e1 | e1
    · exact ⟨j, by rw [← zpow_natCast, ← e1, e']⟩
    · refine ⟨-j, ?_⟩
      rw [← zpow_natCast, show ((2 * N * n).natAbs : ℤ) = -(2 * N * n) by omega, zpow_neg, e',
        zpow_neg]
  obtain ⟨N, hN, j, ej⟩ := hstar _ x hx rfl (Or.inl rfl)
  obtain ⟨M, hM, k, ek⟩ := hstar _ y hy rfl (Or.inr rfl)
  exact h.not_independent hy hN hM ej ek hind

end LowDimensionalTopology.Sol
