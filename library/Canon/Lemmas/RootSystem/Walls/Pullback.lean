/-
Walls of the linkage relation: the pull-back of a wall along a map of the linkage relation.
-/
import Canon.Lemmas.RootSystem.Walls.Defs
import Canon.Lemmas.RootSystem.AffineWeylNormalForm
import Canon.Lemmas.RootSystem.CorootMarks
import Canon.Lemmas.RootSystem.PositiveRoots
import Canon.Lemmas.RootSystem.WeylDenominatorNeZero

/-!
# Pull-back of walls

Let `C` be a Cartan datum and `ℓ` a natural number.  The maps of the linkage relation at `ℓ`
are the maps `v ↦ w v + ∑ i, c i • α_i` of the weight lattice with `w` in the Weyl group and
`ℓ ∣ c i * d i`.

* `QuantumGroup.CartanDatum.exists_mem_roots_corootPairing_apply`: an element of the Weyl
  group carries the coroot of a root back to the coroot of a root.
* `QuantumGroup.CartanDatum.IsWallAt.exists_pullback`: in finite type, the pull-back of a wall
  `(β, n)` along a map of the linkage relation is a wall `(β', n')`; the sign `ε` tells
  whether the map exchanges the two sides, and `w` sends `β'` to `ε β`.
-/

namespace QuantumGroup.CartanDatum

variable {I : Type*} [Fintype I] {C : CartanDatum I} [DecidableEq I]

/-- An element `w` of the Weyl group carries the coroot of a root `β` back to the coroot of a
root `β'` of the same length: `w β' = β` and `⟨w v, β^∨⟩ = ⟨v, β'^∨⟩`. -/
theorem exists_mem_roots_corootPairing_apply {w : (I → ℤ) ≃ₗ[ℤ] (I → ℤ)}
    (hw : w ∈ C.weylGroup) {β : I → ℤ} (hβ : β ∈ C.roots) :
    ∃ β' ∈ C.roots, w (C.toWeight β') = C.toWeight β ∧ C.rootNorm β' = C.rootNorm β ∧
      ∀ v, C.corootPairing β (w v) = C.corootPairing β' v := by
  revert β
  refine C.weylGroup_induction (p := fun w => ∀ {β : I → ℤ}, β ∈ C.roots →
    ∃ β' ∈ C.roots, w (C.toWeight β') = C.toWeight β ∧ C.rootNorm β' = C.rootNorm β ∧
      ∀ v, C.corootPairing β (w v) = C.corootPairing β' v) ?_ ?_ hw
  · exact fun {β} hβ => ⟨β, hβ, rfl, rfl, fun v => rfl⟩
  · intro i w _ ih β hβ
    obtain ⟨β', hβ', h1, h2, h3⟩ := ih (C.rootReflection_mem_roots i hβ)
    refine ⟨β', hβ', ?_, ?_, fun v => ?_⟩
    · rw [LinearEquiv.mul_apply, h1, toWeight_rootReflection, simpleReflectionEquiv_apply,
        simpleReflection_simpleReflection_apply]
    · rw [h2, rootNorm_rootReflection]
    · rw [LinearEquiv.mul_apply, ← h3, corootPairing_rootReflection_left,
        simpleReflectionEquiv_apply]

/-- **The pull-back of a wall.**  For a datum of finite type, the pull-back of a wall `(β, n)`
along the map `v ↦ w v + ∑ i, c i • α_i` of the linkage relation is a wall `(β', n')`: the
affine function `⟨·, β^∨⟩ - n` composed with the map is `ε (⟨·, β'^∨⟩ - n')` for a sign `ε`,
which tells whether the map exchanges the two sides, and `w` sends `β'` to `ε β`. -/
theorem IsWallAt.exists_pullback (hC : C.IsFiniteType) {ℓ : ℕ} {β : I → ℤ} {n : ℤ}
    (h : C.IsWallAt ℓ β n) {w : (I → ℤ) ≃ₗ[ℤ] (I → ℤ)} (hw : w ∈ C.weylGroup) {c : I → ℤ}
    (hc : ∀ i, (ℓ : ℤ) ∣ c i * (C.d i : ℤ)) :
    ∃ (β' : I → ℤ) (n' ε : ℤ), C.IsWallAt ℓ β' n' ∧ (ε = 1 ∨ ε = -1) ∧
      w (C.toWeight β') = ε • C.toWeight β ∧
      ∀ v, C.corootPairing β (w v + C.toWeight c) - n = ε * (C.corootPairing β' v - n') := by
  obtain ⟨γ, hγ, hwγ, hnorm, hpair⟩ := exists_mem_roots_corootPairing_apply hw h.1.1
  -- the level of the pull-back
  have hlevel : 2 * (ℓ : ℤ) ∣ (n - C.corootPairing β (C.toWeight c)) * C.rootNorm γ := by
    rw [hnorm, sub_mul, C.corootPairing_mul_rootNorm h.1.1]
    refine dvd_sub h.2 (mul_dvd_mul_left 2 ?_)
    rw [form_toWeight_comm, form]
    refine Finset.dvd_sum fun i _ => ?_
    rw [← mul_assoc]
    exact Dvd.dvd.mul_right (hc i) _
  have heq : ∀ v, C.corootPairing β (w v + C.toWeight c) - n =
      C.corootPairing γ v - (n - C.corootPairing β (C.toWeight c)) := fun v => by
    rw [C.corootPairing_add_of_mem_roots h.1.1, hpair]
    ring
  rcases hC.nonneg_or_nonpos_of_mem_roots hγ with hpos | hneg
  · exact ⟨γ, n - C.corootPairing β (C.toWeight c), 1, ⟨⟨hγ, hpos⟩, hlevel⟩, Or.inl rfl,
      by rw [hwγ, one_smul], fun v => by rw [heq, one_mul]⟩
  · refine ⟨-γ, -(n - C.corootPairing β (C.toWeight c)), -1,
      ⟨⟨neg_mem_roots hγ, neg_nonneg.mpr hneg⟩, ?_⟩, Or.inr rfl, ?_, fun v => ?_⟩
    · rw [rootNorm_neg, neg_mul]
      exact (dvd_neg).2 hlevel
    · rw [toWeight_neg, map_neg, hwγ, neg_smul, one_smul]
    · rw [heq, corootPairing_neg_left hγ]
      ring

end QuantumGroup.CartanDatum
