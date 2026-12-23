import Canon.Lemmas.Quantum.OperatorSpreading
import Canon.Lemmas.Quantum.ProtectedGate.Encoded
import Canon.Lemmas.Quantum.ProtectedGate.TorusColouring
import Canon.Lemmas.Quantum.Stabilizer.Correctable

/-!
# Iterated commutators of a unitary with a small light cone on a local stabilizer code

Let `U` preserve the code space of a stabilizer code and spread supports by at most `ρ`. Colour
the qubits by `D + 1` regions whose `2 ^ D ρ`-neighbourhoods are correctable. Cleaning logical
Pauli operators off these neighbourhoods, the `D`-fold iterated commutators of `U` with them are
supported on the last region, so they are scalars on the code space. For qubits placed on the
torus `(ZMod L) ^ D` and generators of bounded diameter such regions exist as soon as the distance
exceeds a bound that does not depend on `L`.

## Main results

* `Quantum.encodeHom_mem_level_of_regions`: the induction on iterated commutators.
* `Quantum.encodeHom_mem_level_of_torus`: the bound for local codes on the torus.
-/

namespace Quantum

variable {ι κ : Type*} [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]
  {S : Subgroup (unitary (QubitSpace ι →L[ℂ] QubitSpace ι))}

/-- A unitary that preserves the code space and is supported on a correctable set encodes to a
scalar. -/
theorem encodeHom_scalar_of_supportedOn (hS : IsStabilizerGroup S) {M : Finset ι}
    (hM : ∀ P, IsNontrivialLogical S P → ¬ SupportedOn M (P : QubitSpace ι →L[ℂ] QubitSpace ι))
    (V : QubitSpace κ →ₗᵢ[ℂ] QubitSpace ι) (hV : V.toLinearMap.range = stabilizerCodeSpace S)
    (K : preserverSubgroup (stabilizerCodeSpace S))
    (hK : SupportedOn M (K.1 : QubitSpace ι →L[ℂ] QubitSpace ι)) :
    ∃ z : ℂ, (encodeHom V hV K : QubitSpace κ →L[ℂ] QubitSpace κ) = z • 1 := by
  obtain ⟨z, hz⟩ := exists_apply_eq_smul_of_supportedOn hS.le_pauliGroup hM hK K.2
  refine ⟨z, encodeHom_eq_of_apply V hV fun x => ?_⟩
  simp [hz _ (hV ▸ LinearMap.mem_range_self _ x : V x ∈ stabilizerCodeSpace S)]

/-- The induction on iterated commutators: if `K` preserves the code space, spreads supports by
`2 ^ j * ρ` and is supported away from the first `j` regions, then its encoded operator is in
level `m` when `j + m` regions besides the last one are left in all. -/
theorem encodeHom_mem_level_of_regions (hS : IsStabilizerGroup S)
    (V : QubitSpace κ →ₗᵢ[ℂ] QubitSpace ι) (hV : V.toLinearMap.range = stabilizerCodeSpace S)
    (henc : ∀ P ∈ pauliGroup κ, ∃ Q ∈ pauliGroup ι, ∀ x,
      (Q : QubitSpace ι →L[ℂ] QubitSpace ι) (V x) =
        V ((P : QubitSpace κ →L[ℂ] QubitSpace κ) x))
    {dist : ι → ι → ℕ} (hself : ∀ a, dist a a = 0) (hsymm : ∀ a b, dist a b = dist b a)
    (htri : ∀ a b c, dist a c ≤ dist a b + dist b c)
    {D R ρ : ℕ} (hR : 2 ^ D * ρ ≤ R) (region : ι → Fin (D + 1))
    (hcorr : ∀ j, ∀ P, IsNontrivialLogical S P →
      ¬ SupportedOn (ballOf dist R (Finset.univ.filter fun a => region a = j))
        (P : QubitSpace ι →L[ℂ] QubitSpace ι))
    (level : ℕ → Set (unitary (QubitSpace κ →L[ℂ] QubitSpace κ)))
    (hzero : ∀ k : unitary (QubitSpace κ →L[ℂ] QubitSpace κ),
      (∃ z : ℂ, (k : QubitSpace κ →L[ℂ] QubitSpace κ) = z • 1) → k ∈ level 0)
    (hsucc : ∀ m, ∀ k : unitary (QubitSpace κ →L[ℂ] QubitSpace κ),
      (∀ P ∈ pauliGroup κ, P⁻¹ * k * P * k⁻¹ ∈ level m) → k ∈ level (m + 1)) :
    ∀ m j, j + m = D → ∀ (K : preserverSubgroup (stabilizerCodeSpace S)) (A : Finset ι),
      Spreads dist (2 ^ j * ρ) (K.1 : QubitSpace ι →L[ℂ] QubitSpace ι) →
      SupportedOn A (K.1 : QubitSpace ι →L[ℂ] QubitSpace ι) →
      (∀ a ∈ A, j ≤ (region a : ℕ)) → encodeHom V hV K ∈ level m := by
  intro m
  induction m with
  | zero =>
    intro j hj K A _ hKA hA
    refine hzero _ (encodeHom_scalar_of_supportedOn hS (hcorr (Fin.last D)) V hV K
      (hKA.mono fun a ha => subset_ballOf hself R _ ?_))
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    exact Fin.ext (le_antisymm (Nat.le_of_lt_succ (region a).2) (by simpa [← hj] using hA a ha))
  | succ m ih =>
    intro j hj K A hKs hKA hA
    refine hsucc m _ fun P hP => ?_
    set jf : Fin (D + 1) := ⟨j, by omega⟩
    set M := ballOf dist R (Finset.univ.filter fun a => region a = jf)
    obtain ⟨Q, hQ, hQV⟩ := henc P hP
    have hQC : ∀ ψ ∈ stabilizerCodeSpace S,
        (Q : QubitSpace ι →L[ℂ] QubitSpace ι) ψ ∈ stabilizerCodeSpace S := by
      intro ψ hψ
      obtain ⟨x, rfl⟩ := hV.symm ▸ hψ
      change (Q : QubitSpace ι →L[ℂ] QubitSpace ι) (V x) ∈ _
      rw [hQV, ← hV]
      exact LinearMap.mem_range_self _ _
    have hne : stabilizerCodeSpace S ≠ ⊥ := by
      intro h0
      have h1 : V (EuclideanSpace.single 0 1) ∈ stabilizerCodeSpace S :=
        hV ▸ LinearMap.mem_range_self _ _
      rw [h0, Submodule.mem_bot] at h1
      simpa using congrArg norm h1
    obtain ⟨s, hs, hQs⟩ := exists_mul_supportedOn_compl hS.le_pauliGroup (hcorr jf) hQ
      (commute_of_mapsTo hS.le_pauliGroup hne hQ hQC)
    have hQsV : ∀ x, ((Q * s : unitary (QubitSpace ι →L[ℂ] QubitSpace ι)) :
        QubitSpace ι →L[ℂ] QubitSpace ι) (V x) =
          V ((P : QubitSpace κ →L[ℂ] QubitSpace κ) x) := fun x => by
      rw [Submonoid.coe_mul, mul_apply_eq_comp,
        (mem_stabilizerCodeSpace_iff _).mp (hV ▸ LinearMap.mem_range_self _ x : V x ∈ _) s hs, hQV]
    have hQ'mem : Q * s ∈ pauliGroup ι := mul_mem hQ (hS.le_pauliGroup hs)
    let Q' : preserverSubgroup (stabilizerCodeSpace S) :=
      ⟨Q * s, mul_mem hQC fun ψ hψ => by
        rw [(mem_stabilizerCodeSpace_iff _).mp hψ s hs]; exact hψ⟩
    have hQ'P : encodeHom V hV Q' = P := Subtype.ext (encodeHom_eq_of_apply V hV hQsV)
    set K' := Q'⁻¹ * K * Q' * K⁻¹
    have hcoe : (K'.1 : QubitSpace ι →L[ℂ] QubitSpace ι) =
        star (Q'.1 : QubitSpace ι →L[ℂ] QubitSpace ι) * K.1 * Q'.1 *
          star (K.1 : QubitSpace ι →L[ℂ] QubitSpace ι) := by
      simp only [K', Subgroup.coe_mul, Subgroup.coe_inv, ← Unitary.star_eq_inv, Submonoid.coe_mul,
        Unitary.coe_star]
    obtain ⟨a₀, x₀, z₀, hQ'str⟩ := hQ'mem
    have hspread : Spreads dist (2 ^ (j + 1) * ρ) (K'.1 : QubitSpace ι →L[ℂ] QubitSpace ι) := by
      rw [hcoe, show 2 ^ (j + 1) * ρ = 2 * (2 ^ j * ρ) by ring]
      refine Spreads.commutator htri ?_ hKs
      rw [show (Q'.1 : QubitSpace ι →L[ℂ] QubitSpace ι) = _ from hQ'str]
      exact spreads_pauli hself htri _ _ _
    have hsupp : SupportedOn (A ∩ ballOf dist (2 ^ j * ρ) Mᶜ)
        (K'.1 : QubitSpace ι →L[ℂ] QubitSpace ι) := by
      rw [hcoe]
      refine hKs.supportedOn_commutator hself (fun B O hO => ?_) hKA hQs
      rw [show (Q'.1 : QubitSpace ι →L[ℂ] QubitSpace ι) = _ from hQ'str]
      exact supportedOn_pauli_conj hO _ _ _
    have key := ih (j + 1) (by omega) K' _ hspread hsupp fun a ha => by
      obtain ⟨ha, hb⟩ := Finset.mem_inter.mp ha
      refine Nat.lt_of_le_of_ne (hA a ha) fun heq => ?_
      obtain ⟨b, hb, hba⟩ := mem_ballOf.mp hb
      rw [Finset.mem_compl, mem_ballOf] at hb
      refine hb ⟨a, by simpa [jf, Fin.ext_iff] using heq.symm, ?_⟩
      rw [hsymm]
      exact hba.trans ((Nat.mul_le_mul_right ρ
        (Nat.pow_le_pow_right two_pos (by omega))).trans hR)
    rw [MonoidHom.map_mul, MonoidHom.map_mul, MonoidHom.map_mul, MonoidHom.map_inv,
      MonoidHom.map_inv, hQ'P] at key
    exact key


open scoped Classical in
/-- For a local stabilizer code on the torus with large enough distance, a unitary with a light
cone of radius `t * w` that preserves the code space encodes to an element of level `D`, for every
sequence of levels containing the scalars at `0` and closed under the descent by commutators. -/
theorem encodeHom_mem_level_of_torus (D r t w c : ℕ) :
    ∃ d₀ : ℕ, ∀ (L : ℕ) [NeZero L] {ι κ : Type} [Fintype ι] [DecidableEq ι] [Fintype κ]
      [DecidableEq κ] (pos : ι → Fin D → ZMod L),
      (∀ x, (Finset.univ.filter fun a => pos a = x).card ≤ c) →
      ∀ {S : Subgroup (unitary (QubitSpace ι →L[ℂ] QubitSpace ι))}, IsStabilizerGroup S →
      ∀ (G : Set (unitary (QubitSpace ι →L[ℂ] QubitSpace ι))), Subgroup.closure G = S →
      (∀ g ∈ G, ∀ a ∈ support (g : QubitSpace ι →L[ℂ] QubitSpace ι),
        ∀ b ∈ support (g : QubitSpace ι →L[ℂ] QubitSpace ι), ∀ i,
          (pos b i - pos a i).valMinAbs.natAbs ≤ r) →
      (∀ P, IsNontrivialLogical S P → d₀ ≤ weight (P : QubitSpace ι →L[ℂ] QubitSpace ι)) →
      ∀ (V : QubitSpace κ →ₗᵢ[ℂ] QubitSpace ι) (hV : V.toLinearMap.range = stabilizerCodeSpace S),
      (∀ P ∈ pauliGroup κ, ∃ Q ∈ pauliGroup ι, ∀ x,
        (Q : QubitSpace ι →L[ℂ] QubitSpace ι) (V x) =
          V ((P : QubitSpace κ →L[ℂ] QubitSpace κ) x)) →
      ∀ (U : preserverSubgroup (stabilizerCodeSpace S)),
      Spreads (fun a b => Finset.univ.sup fun i => (pos b i - pos a i).valMinAbs.natAbs) (t * w)
        (U.1 : QubitSpace ι →L[ℂ] QubitSpace ι) →
      ∀ (level : ℕ → Set (unitary (QubitSpace κ →L[ℂ] QubitSpace κ))),
      (∀ k : unitary (QubitSpace κ →L[ℂ] QubitSpace κ),
        (∃ z : ℂ, (k : QubitSpace κ →L[ℂ] QubitSpace κ) = z • 1) → k ∈ level 0) →
      (∀ m, ∀ k : unitary (QubitSpace κ →L[ℂ] QubitSpace κ),
        (∀ P ∈ pauliGroup κ, P⁻¹ * k * P * k⁻¹ ∈ level m) → k ∈ level (m + 1)) →
      encodeHom V hV U ∈ level D := by
  obtain ⟨B, hB⟩ := ProtectedGate.exists_colouring D (2 ^ D * (t * w)) r
  refine ⟨c * B + 1, fun L _ ι κ _ _ _ _ pos hfib S hS G hG hdiam hdist V hV henc U hU level hzero
    hsucc => ?_⟩
  obtain ⟨colour, cell, hcard, hcell⟩ := hB L
  set dist : ι → ι → ℕ := fun a b => Finset.univ.sup fun i => (pos b i - pos a i).valMinAbs.natAbs
  have hself : ∀ a, dist a a = 0 := fun a => Nat.le_zero.mp <| Finset.sup_le fun i _ => by simp
  have hsymm : ∀ a b, dist a b = dist b a := fun a b => Finset.sup_congr rfl fun i _ => by
    rw [← ZMod.natAbs_valMinAbs_neg, neg_sub]
  have htri : ∀ a b d, dist a d ≤ dist a b + dist b d := fun a b d => Finset.sup_le fun i _ => by
    rw [show pos d i - pos a i = (pos b i - pos a i) + (pos d i - pos b i) by ring]
    refine (ZMod.natAbs_valMinAbs_add_le _ _).trans (le_trans (Int.natAbs_add_le _ _) ?_)
    exact Nat.add_le_add (Finset.le_sup (f := fun i => (pos b i - pos a i).valMinAbs.natAbs)
      (Finset.mem_univ i)) (Finset.le_sup (f := fun i => (pos d i - pos b i).valMinAbs.natAbs)
      (Finset.mem_univ i))
  refine encodeHom_mem_level_of_regions hS V hV henc hself hsymm htri le_rfl (colour ∘ pos)
    (fun j => ?_) level hzero hsucc D 0 (zero_add D) U Finset.univ (by simpa using hU)
    (supportedOn_univ _) fun a _ => Nat.zero_le _
  subst hG
  intro P hP
  refine not_supportedOn_of_separated hS.le_pauliGroup (cell j ∘ pos) (fun g hg => ?_)
    (fun v P hP hsupp => ?_) hP
  · refine ⟨(support (g : QubitSpace ι →L[ℂ] QubitSpace ι)).toFinset,
      (supportedOn_iff_support_subset _ _).mpr (Set.coe_toFinset _).ge, fun a hga ha b hgb hb => ?_⟩
    simp only [Set.mem_toFinset, mem_ballOf, Finset.mem_filter,
      Finset.mem_univ, true_and] at hga hgb ha hb
    obtain ⟨x, hx, hxa⟩ := ha
    obtain ⟨x', hx', hxb⟩ := hb
    exact hcell j (pos x) (pos x') (pos a) (pos b) hx hx'
      (fun i => (Finset.le_sup (f := fun i => (pos a i - pos x i).valMinAbs.natAbs)
        (Finset.mem_univ i)).trans hxa)
      (fun i => (Finset.le_sup (f := fun i => (pos b i - pos x' i).valMinAbs.natAbs)
        (Finset.mem_univ i)).trans hxb)
      (hdiam g hg a hga b hgb)
  · refine absurd (hdist P hP) (Nat.not_le.mpr (Nat.lt_succ_of_le ?_))
    refine hsupp.ncard_support_le.trans ?_
    refine (Finset.card_le_card (t := Finset.univ.filter fun a => cell j (pos a) = v)
      fun a ha => ?_).trans ?_
    · exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp ha).2⟩
    · rw [Finset.card_eq_sum_card_fiberwise
        (t := Finset.univ.filter fun x => cell j x = v) (f := pos) fun a ha => by simpa using ha]
      refine (Finset.sum_le_card_nsmul _ _ c fun x _ => ?_).trans ?_
      · exact (Finset.card_le_card fun a ha => by simpa using (Finset.mem_filter.mp ha).2).trans
          (hfib x)
      · rw [smul_eq_mul, mul_comm]
        exact Nat.mul_le_mul_left c (hcard j v)

end Quantum
