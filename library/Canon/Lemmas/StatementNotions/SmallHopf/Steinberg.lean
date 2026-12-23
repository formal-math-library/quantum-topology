/-
The Steinberg object of the small quantum group, its highest weight and its idempotent.
-/
import Canon.Lemmas.StatementNotions.SmallHopf.Block
import Canon.Lemmas.StatementNotions.SmallHopf.HighestWeight
import Canon.Lemmas.StatementNotions.SmallHopf.TopElements

/-!
# The Steinberg object

An object of finite rank that a highest weight vector `v` generates over the small quantum group
`u`, with an idempotent `e` that fixes `v` and has `e u e = ℂ e`.  Its highest weight is `-1` on the
coroots, modulo the order of `q`.

* `StatementNotions.SmallHopf.exists_steinberg`
-/

open QuantumGroup

namespace StatementNotions.SmallHopf

/-- A representation is irreducible if every endomorphism is the action of an element. -/
theorem isIrreducibleRep_of_surjective {k A V : Type*} [Field k] [Ring A] [Algebra k A]
    [AddCommGroup V] [Module k V] [Nontrivial V] {ρ : A →ₐ[k] Module.End k V}
    (hρ : Function.Surjective ρ) : Hopf.IsIrreducibleRep ρ := by
  refine ⟨inferInstance, fun W hW => or_iff_not_imp_left.2 fun h => ?_⟩
  obtain ⟨w, hw, hw0⟩ := (Submodule.ne_bot_iff W).1 h
  obtain ⟨ψ, hψ⟩ : ∃ ψ : Module.Dual k V, ψ w ≠ 0 := by
    by_contra! h
    exact hw0 ((Module.forall_dual_apply_eq_zero_iff k w).1 h)
  refine eq_top_iff.2 fun u _ => ?_
  obtain ⟨a, ha⟩ := hρ ((ψ w)⁻¹ • ψ.smulRight u)
  have h1 := hW a w hw
  rwa [ha, LinearMap.smul_apply, LinearMap.smulRight_apply, smul_smul, inv_mul_cancel₀ hψ,
    one_smul] at h1

variable {I : Type*} [Fintype I] {Λ : Type*} [AddCommGroup Λ] [Module.Free ℤ Λ]
  [Module.Finite ℤ Λ] {G : ReductiveDatum I Λ} {q : ℂˣ} [hq : Fact (G.IsFrobeniusOrder q)]

/-- **The Steinberg object** with its highest weight and its idempotent. -/
theorem exists_steinberg : ∃ (L : FreeLusztigRep G ℂ q) (x : Λ) (v : L.obj.V) (e : SmallHopf G q),
    v ≠ 0 ∧ v ∈ L.obj.weight x ∧ (∀ i, (orderOf q : ℤ) ∣ G.coroot i x + 1) ∧
      (∀ i, rep L (E G q i) v = 0) ∧ rep L e v = v ∧ (∀ w, ∃ h, rep L h v = w) ∧
      (∀ h, ∃ c : ℂ, e * h * e = c • e) ∧
      HopfAlgebra.antipode ℂ (HopfAlgebra.antipode ℂ e) = e := by
  obtain ⟨L, x, v, E', F', hv0, hvx, hgen, hEF, hE, hF, hK⟩ := exists_top (G := G) (q := q)
  obtain ⟨e, hev, -, hee, hS⟩ := exists_idempotent hv0 hvx hEF hE hF hK
  have hvE (i : I) : rep L (E G q i) v = 0 := by
    rw [← hEF, ← Module.End.mul_apply, ← map_mul, ← mul_assoc, hE, zero_mul, map_zero,
      LinearMap.zero_apply]
  obtain ⟨t, ht, hl⟩ := Hopf.exists_isLeftIntegral_ne_zero ℂ (SmallHopf G q)
  have hr := (isUnimodular t).1 hl
  obtain ⟨f, hf⟩ := (exists_conjMap_eq_one ht hl hr hee hS (rep L) hv0 hev hgen).2
  have := nontrivial_of_ne v 0 hv0
  have hi : Hopf.IsIrreducibleRep (rep L) :=
    isIrreducibleRep_of_surjective (exists_block ht hl hr hee hS (rep L) hv0 hev hgen).1
  exact ⟨L, x, v, e, hv0, hvx, fun i => dvd_coroot_add_one hi hr hf hv0 hvE
    (fun μ => rep_K_apply L μ hvx) i, hvE, hev, hgen, hee, hS⟩

end StatementNotions.SmallHopf
