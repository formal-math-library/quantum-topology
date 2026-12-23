import Canon.Lemmas.Subfactor.BasicConstructionFactor
import Canon.Lemmas.Subfactor.JonesTowerStructure

/-!
# The steps of a Jones tower are subfactors of type II₁

The levels of a Jones tower (`Subfactor.IsJonesTower`) are star-subalgebras of one ambient
algebra, and the definition asks the first two to be a copy of a finite-index inclusion `N ⊆ M`
of factors of type II₁. This file proves that the next inclusion `T 1 ⊆ T 2` is again of this
kind (Banica, *Principles of operator algebras*, Theorem 13.8 (3), (4)), and hence every one:

* `Subfactor.IsJonesTower.exists_isIIOneFactor_level_two`: the level `T 2` is star-isomorphic to
  a von Neumann algebra `P` on a Hilbert space, a factor of type II₁ whose trace is the trace of
  the tower, and the isomorphism carries `T 1` onto a von Neumann subalgebra `Q` of `P`, a
  factor of type II₁ with `[P : Q] = [M : N]`.
* `Subfactor.IsJonesTower.exists_isJonesTower_succ`: the levels `T 1 ⊆ T 2 ⊆ …` with the Jones
  projections `e 2, e 3, …` form the Jones tower of `Q ⊆ P`.
* `Subfactor.IsJonesTower.exists_isIIOneFactor_level`: the same description of every inclusion
  `T (k + 1) ⊆ T (k + 2)`, by induction on `k`.

The Hilbert space is `L²(M)`, on which `T 2` acts faithfully with image the algebra generated
by `M` and the Jones projection (`Subfactor.IsJonesTower.exists_starAlgHom_level_two`); that
algebra is the basic construction, which is treated in
`Canon/Lemmas/Subfactor/BasicConstructionFactor.lean`.
-/

open scoped InnerProductSpace

namespace Subfactor

open VonNeumannAlgebra

universe u v

variable {H : Type u} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
  {N M : VonNeumannAlgebra H} {B : Type v} [Ring B] [StarRing B] [Algebra ℂ B] [StarModule ℂ B]
  {T : ℕ → StarSubalgebra ℂ B} {e : ℕ → B} {tr : B →ₗ[ℂ] ℂ}

/-- **The second level of a Jones tower is a factor of type II₁, of the same index over the
first.** Let `T, e, tr` be a Jones tower of `N ⊆ M`. Then there are a Hilbert space `K`, von
Neumann algebras `Q ⊆ P` on `K`, both factors of type II₁, and a star-isomorphism `Φ` of `T 2`
onto `P` such that `Φ` carries `T 1` onto `Q`, the Jones index of `Q` in `P` is the index of
`N` in `M`, and the trace of `P` corresponds to `tr`. -/
theorem IsJonesTower.exists_isIIOneFactor_level_two (h : IsJonesTower N M T e tr) :
    ∃ (K : Type u) (_ : NormedAddCommGroup K) (_ : InnerProductSpace ℂ K) (_ : CompleteSpace K)
      (Q P : VonNeumannAlgebra K) (Φ : T 2 ≃⋆ₐ[ℂ] P.toStarSubalgebra),
      Q ≤ P ∧ Q.IsIIOneFactor ∧ P.IsIIOneFactor ∧
      (∀ x : T 2, (Φ x : K →L[ℂ] K) ∈ Q ↔ (x : B) ∈ T 1) ∧
      jonesIndex Q P = jonesIndex N M ∧ ∀ σ, P.IsTrace σ → ∀ x : T 2, σ (Φ x) = tr x := by
  obtain ⟨τ, hτ⟩ := h.isIIOneFactor_snd.2.2
  have hNM := h.le
  have hN := h.isIIOneFactor_fst.1
  have hM := h.isIIOneFactor_snd.1
  have hA := h.isAlgebraic
  have hE := hτ.isExpectation_traceExpectation hNM
  have hEτ : ∀ x ∈ M, τ (traceExpectation N τ x) = τ x := fun x hx =>
    hτ.traceExpectation_trace hNM hx
  obtain ⟨n, b, hb⟩ := exists_isQuasiBasis_of_jonesIndex_ne_top hM hNM hτ h.index_ne_top
  have hH : Nontrivial H := nontrivial_of_isTrace hτ
  obtain ⟨r, hr⟩ := hb.exists_sum_eq_smul_one hM hE
  have hr' : ∑ i, b i * star (b i) = (((r : ℝ) : ℂ)) • (1 : H →L[ℂ] H) := hr
  obtain ⟨K, i1, i2, i3, π, Ω, p, Q, P, hΩ, hcyc, hp1, hp2, hQ, hQII, hPII, hPadj, hindex,
      hPσ⟩ :=
    hτ.exists_isIIOneFactor_basicConstruction hN hM h.isIIOneFactor_snd.2.1 hE hEτ hb hr'
  obtain ⟨ι, Ψ, hι0, hιtr, hΨinj, hΨι, hΨe, hΨrange⟩ :=
    h.exists_starAlgHom_level_two hτ π Ω hΩ hcyc p hp1 hp2
  have hmem : ∀ x, Ψ x ∈ P.toStarSubalgebra := fun x => by
    rw [hPadj, ← hΨrange]
    exact ⟨x, rfl⟩
  have h12 : T 1 ≤ T 2 := hA.mono 1
  -- the scalar of the basis is the inverse of the Markov constant
  have hr1 : ((r : ℝ) : ℂ) * tr (e 1) = 1 := by
    obtain ⟨s, hs, hs'⟩ := hA.exists_tau_pos
    have h1 := jonesIndex_eq_of_isQuasiBasis_of_isFactor hN hE hτ hEτ hb hr'
    have h2 := h.jonesIndex_eq
    rw [h1, hs', Complex.ofReal_re] at h2
    have h3 : (r : ℝ) = s⁻¹ := by
      have h4 := congrArg ENNReal.toReal h2
      rwa [ENNReal.toReal_ofReal r.coe_nonneg, ENNReal.toReal_ofReal (inv_pos.mpr hs).le] at h4
    rw [hs', h3, ← Complex.ofReal_mul, inv_mul_cancel₀ hs.ne', Complex.ofReal_one]
  let Ψ' : T 2 →⋆ₐ[ℂ] P.toStarSubalgebra := Ψ.codRestrict P.toStarSubalgebra hmem
  have hΨ'inj : Function.Injective Ψ' := (StarAlgHom.injective_codRestrict Ψ _ hmem).mpr hΨinj
  have hΨ'surj : Function.Surjective Ψ' := by
    rintro ⟨y, hy⟩
    have hy' : y ∈ Ψ.range := by
      rw [hΨrange, ← hPadj]
      exact hy
    obtain ⟨x, rfl⟩ := hy'
    exact ⟨x, rfl⟩
  have hπP : ∀ m, π m ∈ P := fun m => by
    rw [← hΨι m (h12 (ι m).2)]
    exact hmem _
  have hpP : p ∈ P := by
    rw [← hΨe (hA.e_mem 0)]
    exact hmem _
  refine ⟨K, i1, i2, i3, Q, P, StarAlgEquiv.ofBijective Ψ' ⟨hΨ'inj, hΨ'surj⟩, fun S hS => ?_,
    hQII, hPII, fun x => ?_, hindex, fun σ hσ x => ?_⟩
  · rw [← SetLike.mem_coe, hQ] at hS
    obtain ⟨m, rfl⟩ := hS
    exact hπP m
  · show Ψ x ∈ Q ↔ _
    rw [← SetLike.mem_coe, hQ]
    constructor
    · rintro ⟨m, hm⟩
      have hx : (⟨ι m, h12 (ι m).2⟩ : T 2) = x := hΨinj ((hΨι m _).trans hm)
      rw [← hx]
      exact (ι m).2
    · intro hx
      obtain ⟨m, hm⟩ := ι.surjective ⟨x, hx⟩
      refine ⟨m, ?_⟩
      rw [← hΨι m (h12 (ι m).2)]
      congr 1
      exact Subtype.ext (show (ι m : B) = x from congrArg Subtype.val hm)
  · show σ (Ψ x) = tr x
    have key : ∀ z (_ : z ∈ Submodule.span ℂ
        {z : B | ∃ x ∈ T (0 + 1), ∃ y ∈ T (0 + 1), z = x * e (0 + 1) * y})
        (hz : z ∈ T 2), σ (Ψ ⟨z, hz⟩) = tr z := by
      intro z hz
      refine Submodule.span_induction (p := fun z _ => ∀ hz : z ∈ T 2, σ (Ψ ⟨z, hz⟩) = tr z)
        ?_ ?_ ?_ ?_ hz
      · rintro _ ⟨x, hx, y, hy, rfl⟩ hz
        obtain ⟨a, ha⟩ := ι.surjective ⟨x, hx⟩
        obtain ⟨c, hc⟩ := ι.surjective ⟨y, hy⟩
        obtain rfl : x = (ι a : B) := (congrArg Subtype.val ha).symm
        obtain rfl : y = (ι c : B) := (congrArg Subtype.val hc).symm
        have he : e 1 ∈ T 2 := hA.e_mem 0
        have h1 : Ψ ⟨(ι a : B) * e (0 + 1) * (ι c : B), hz⟩ = π a * p * π c := by
          rw [← hΨι a (h12 hx), ← hΨι c (h12 hy), ← hΨe he, ← map_mul, ← map_mul]
          rfl
        have h2 : tr ((ι a : B) * e (0 + 1) * (ι c : B)) =
            tr (e 1) * τ ((c * a : M.toStarSubalgebra) : H →L[ℂ] H) := by
          have h4 : (ι c : B) * (ι a : B) = ((ι (c * a) : T 1) : B) := by
            rw [map_mul]
            rfl
          rw [hA.tr_mul_comm 2 _ (mul_mem (h12 hx) he) _ (h12 hy), ← mul_assoc,
            hA.markov 0 _ (mul_mem hy hx), h4, hιtr]
        have h3 := (hPσ σ hσ (c * a)).2
        rw [h1, h2, hσ.mul_comm (mul_mem (hπP a) hpP) (hπP c), ← mul_assoc, ← map_mul,
          ← h3, ← mul_assoc, mul_comm (tr (e 1)), hr1, one_mul]
      · intro hz
        have h0 : (⟨0, hz⟩ : T 2) = 0 := rfl
        rw [h0, map_zero, map_zero, hσ.map_zero]
      · intro z₁ z₂ hz₁ hz₂ ih₁ ih₂ hz
        have hz₁' : z₁ ∈ T 2 := by
          have := hA.span_eq 0 ▸ hz₁
          exact this
        have hz₂' : z₂ ∈ T 2 := by
          have := hA.span_eq 0 ▸ hz₂
          exact this
        have h0 : (⟨z₁ + z₂, hz⟩ : T 2) = ⟨z₁, hz₁'⟩ + ⟨z₂, hz₂'⟩ := rfl
        rw [h0, map_add, map_add, hσ.map_add (hmem _) (hmem _), ih₁ hz₁', ih₂ hz₂']
      · intro c z hz' ih hz
        have hz'' : z ∈ T 2 := by
          have := hA.span_eq 0 ▸ hz'
          exact this
        have h0 : (⟨c • z, hz⟩ : T 2) = c • ⟨z, hz''⟩ := rfl
        rw [h0, map_smul, map_smul, hσ.map_smul c (hmem _), ih hz'', smul_eq_mul]
    exact key x (by rw [hA.span_eq 0]; exact x.2) x.2

/-- **The Jones tower restarted one level up.** Let `T, e, tr` be a Jones tower of `N ⊆ M`. Then
the levels `T 1 ⊆ T 2 ⊆ …` with the Jones projections `e 2, e 3, …` and the same trace form a
Jones tower of an inclusion `Q ⊆ P` of factors of type II₁ with the index of `N ⊆ M`: the tower
is the iterated basic construction. -/
theorem IsJonesTower.exists_isJonesTower_succ (h : IsJonesTower N M T e tr) :
    ∃ (K : Type u) (_ : NormedAddCommGroup K) (_ : InnerProductSpace ℂ K) (_ : CompleteSpace K)
      (Q P : VonNeumannAlgebra K),
      jonesIndex Q P = jonesIndex N M ∧
        IsJonesTower Q P (fun k => T (k + 1)) (fun k => if k = 0 then 0 else e (k + 1)) tr := by
  obtain ⟨K, i1, i2, i3, Q, P, Φ, hQP, hQ, hP, hΦ, hindex, hσ⟩ :=
    h.exists_isIIOneFactor_level_two
  refine ⟨K, i1, i2, i3, Q, P, hindex, hQ, hP, hQP, hindex ▸ h.index_ne_top,
    fun k => h.level_le_succ (k + 1), fun k x hx y hy => h.tr_mul_comm_of_mem hx hy, if_pos rfl,
    fun k => ?_, fun k => ?_, Φ.symm, fun y => ?_, fun σ hσ' y => ?_⟩
  · show IsJonesProjection (T (k + 1)) (T (k + 1 + 1)) (if k + 1 = 0 then 0 else e (k + 1 + 1)) tr
    rw [if_neg (Nat.succ_ne_zero k)]
    exact h.isJonesProjection (k + 1)
  · show StarAlgebra.adjoin ℂ ((T (k + 1 + 1) : Set B) ∪ {if k + 1 = 0 then 0 else e (k + 1 + 1)})
      = T (k + 1 + 1 + 1)
    rw [if_neg (Nat.succ_ne_zero k)]
    exact h.adjoin_level_eq (k + 1)
  · rw [← hΦ (Φ.symm y), Φ.apply_symm_apply]
  · rw [← hσ σ hσ' (Φ.symm y), Φ.apply_symm_apply]

/-- **Every step of a Jones tower is a subfactor of type II₁ of the same index.** Let
`T, e, tr` be a Jones tower of `N ⊆ M`. Then for every `k` there are a Hilbert space `K`, von
Neumann algebras `Q ⊆ P` on `K`, both factors of type II₁, and a star-isomorphism `Φ` of
`T (k + 2)` onto `P` such that `Φ` carries `T (k + 1)` onto `Q`, the Jones index of `Q` in `P`
is the index of `N` in `M`, and the trace of `P` corresponds to `tr`. -/
theorem IsJonesTower.exists_isIIOneFactor_level (h : IsJonesTower N M T e tr) (k : ℕ) :
    ∃ (K : Type u) (_ : NormedAddCommGroup K) (_ : InnerProductSpace ℂ K) (_ : CompleteSpace K)
      (Q P : VonNeumannAlgebra K) (Φ : T (k + 2) ≃⋆ₐ[ℂ] P.toStarSubalgebra),
      Q ≤ P ∧ Q.IsIIOneFactor ∧ P.IsIIOneFactor ∧
      (∀ x : T (k + 2), (Φ x : K →L[ℂ] K) ∈ Q ↔ (x : B) ∈ T (k + 1)) ∧
      jonesIndex Q P = jonesIndex N M ∧ ∀ σ, P.IsTrace σ → ∀ x : T (k + 2), σ (Φ x) = tr x := by
  induction k generalizing H T e with
  | zero => exact h.exists_isIIOneFactor_level_two
  | succ k ih =>
    obtain ⟨K, i1, i2, i3, Q, P, hindex, h'⟩ := h.exists_isJonesTower_succ
    obtain ⟨K', j1, j2, j3, Q', P', Φ, hQP, hQ, hP, hΦ, hindex', hσ⟩ := ih h'
    exact ⟨K', j1, j2, j3, Q', P', Φ, hQP, hQ, hP, hΦ, hindex'.trans hindex, hσ⟩

end Subfactor
