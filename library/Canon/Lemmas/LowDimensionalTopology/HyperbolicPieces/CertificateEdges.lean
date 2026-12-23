/-
The edges at a lattice vertex and the cusps of a certificate.
-/
import Canon.Lemmas.LowDimensionalTopology.HyperbolicPieces.LatticeEnds
import Mathlib.GroupTheory.Index

/-!
# Edges and cusps of a certificate

Let a certified group act on a set of edges such that even elements fixing one edge commute, an
even element other than the identity fixes at most one edge, each pair of independent commuting
even elements fixes an edge and every edge is fixed by an even translation.  Then the stabilisers
of the cusps of the certificate are the stabilisers of edges,
one for each orbit of edges.  So the marks of the edges serve for every certificate.

## Main results

* `LowDimensionalTopology.LatticeData.IsCertificate.exists_fixed_edge`: each cusp gives an edge.
* `LowDimensionalTopology.LatticeData.IsCertificate.exists_edges`: the cusps are the orbits of edges.
-/

open Real MulAction Hyperbolic Hyperbolic.HalfSpaceModel Hyperbolic.HyperboloidCoord

noncomputable section

namespace LowDimensionalTopology

namespace LatticeData.IsCertificate

variable {G J : Type*} [Group G] {D : LatticeData G J}
    {σ : G →* (HalfSpaceModel 2 ≃ᵢ HalfSpaceModel 2)} {K : Subgroup G}
  {V : Type*} [MulAction G V] {N : Set V}

/-- What commutes with the first translation of a cusp is in its stabiliser. -/
theorem mem_stab_of_commute_fst (h : D.IsCertificate σ K) {j : J} {q : G}
    (hq : Commute q (D.fstGen j)) : q ∈ D.stab j := by
  refine (h.eq_of_orthogonal (i := j) (g := q) ?_).2
  rw [lorentzProd_comm]
  refine (h.isTranslation_fst j).lorentzProd_eq_zero_of_fix (h.fstVec_perp j)
    (h.fstVec_self_neg j) ?_
  have hfst : linearRep (σ (D.fstGen j)) (D.null j) = D.null j :=
    h.linearRep_null_of_mem (Subgroup.subset_closure (.inl (.inl rfl)))
  rw [nullAt, ← mul_apply_eq_comp, ← map_mul, ← map_mul σ, ← hq.eq, map_mul, map_mul,
    mul_apply_eq_comp, hfst]

/-- **Each cusp gives an edge with the same stabiliser.** -/
theorem exists_fixed_edge [K.Normal] [K.FiniteIndex] (h : D.IsCertificate σ K)
    (hN : ∀ g : G, ∀ w ∈ N, g • w ∈ N)
    (hcomm : ∀ w ∈ N, ∀ x ∈ K, ∀ y ∈ K, x • w = w → y • w = w → Commute x y)
    (htwo : ∀ w ∈ N, ∀ w' ∈ N, ∀ x ∈ K, x • w = w → x • w' = w' → x = 1 ∨ w = w')
    (hfix : ∀ L : Subgroup G, L ≤ K → Nonempty (L ≃* Multiplicative (ℤ × ℤ)) →
      ∃ w ∈ N, ∀ g ∈ L, g • w = w) (j : J) : ∃ w ∈ N, stabilizer G w = D.stab j := by
  classical
  set f := D.fstGen j
  set s := D.sndGen j
  have hc : Commute f s := h.commute_gen j
  obtain ⟨m, hm, -, hsm⟩ := Subgroup.exists_pow_mem_of_index_ne_zero
    (H := K) Subgroup.FiniteIndex.index_ne_zero s
  have hfK : f ∈ K := h.fstGen_mem j
  let Φ : Multiplicative (ℤ × ℤ) →* G := MonoidHom.mk'
    (fun z => f ^ z.toAdd.1 * (s ^ m) ^ z.toAdd.2) fun x y => by
      simp only [toAdd_mul, Prod.fst_add, Prod.snd_add, zpow_add]
      exact Commute.mul_mul_mul_comm ((hc.pow_right m).zpow_zpow _ _) _ _
  have hind : ∀ {a b : ℤ}, f ^ a * (s ^ m) ^ b = 1 → a = 0 ∧ b = 0 := fun {a b} e => by
    rw [← zpow_natCast s m, ← zpow_mul] at e
    obtain ⟨ha, hb⟩ := h.eq_zero_of_zpow_mul_eq_one e
    exact ⟨ha, (mul_eq_zero.1 hb).resolve_left (by exact_mod_cast hm.ne')⟩
  have hΦ : Function.Injective Φ := (injective_iff_map_eq_one Φ).2 fun z hz => by
    obtain ⟨h1, h2⟩ := hind (a := z.toAdd.1) (b := z.toAdd.2) hz
    exact Multiplicative.toAdd.injective (Prod.ext h1 h2)
  have hΦK : Φ.range ≤ K := by
    rintro _ ⟨z, rfl⟩
    exact K.mul_mem (K.zpow_mem hfK _) (K.zpow_mem hsm _)
  obtain ⟨w, hw, hLw⟩ := hfix Φ.range hΦK ⟨(MonoidHom.ofInjective hΦ).symm⟩
  have hf1 : f ≠ 1 := fun e =>
    one_ne_zero (hind (a := 1) (b := 0) (by rw [e, one_zpow, zpow_zero, mul_one])).1
  have hfw : f • w = w := hLw f ⟨Multiplicative.ofAdd (1, 0), by simp [Φ]⟩
  refine ⟨w, hw, le_antisymm (fun g hg => ?_) fun p hp => ?_⟩
  · have hg : g • w = w := hg
    set q := g⁻¹ * f * g
    have hqw : q • w = w := by
      simp only [q, mul_smul, hg, hfw]
      exact inv_smul_eq_iff.2 hg.symm
    have hqK : q ∈ K := by simpa [q] using ‹K.Normal›.conj_mem f hfK g⁻¹
    exact (h.eq_of_conj_fst (h.mem_stab_of_commute_fst (hcomm w hw q hqK f hfK hqw hfw))).2
  · set q := p * f * p⁻¹ with hq
    have hpw : p • w ∈ N := hN p w hw
    have hqp : q • p • w = p • w := by simp only [hq, mul_smul, inv_smul_smul, hfw]
    have hqstab : q ∈ D.stab j :=
      (D.stab j).mul_mem ((D.stab j).mul_mem hp (Subgroup.subset_closure (.inl (.inl rfl))))
        ((D.stab j).inv_mem hp)
    have hqK : q ∈ K := ‹K.Normal›.conj_mem f hfK p
    -- a power of the conjugate lies in the lattice of translations
    choose k l t ht hkl using fun n : ℕ => h.stab_eq j (q ^ n) ((D.stab j).pow_mem hqstab n)
    have : NeZero m := ⟨hm.ne'⟩
    obtain ⟨n, n', hne, he⟩ := Finite.exists_ne_map_eq_of_infinite
      fun n : ℕ => ((⟨t n, ht n⟩ : D.stabList j), (l n : ZMod m))
    wlog hlt : n < n' generalizing n n'
    · exact this n' n hne.symm he.symm (lt_of_le_of_ne (not_lt.1 hlt) hne.symm)
    obtain ⟨ht', hl'⟩ := Prod.ext_iff.1 he
    obtain ⟨u, hu⟩ := (ZMod.intCast_eq_intCast_iff_dvd_sub _ _ m).1 hl'
    have hpow : q ^ (n' - n) = Φ (Multiplicative.ofAdd (k n' - k n, u)) := by
      have ht'' : t n' = t n := (congrArg Subtype.val ht').symm
      rw [pow_sub q hlt.le, hkl n', hkl n, ht'']
      show _ = f ^ (k n' - k n) * (s ^ m) ^ u
      rw [← zpow_natCast s m, ← zpow_mul, ← hu, zpow_sub, zpow_sub,
        mul_inv_rev, mul_inv_rev]
      calc f ^ k n' * s ^ l n' * t n * ((t n)⁻¹ * ((s ^ l n)⁻¹ * (f ^ k n)⁻¹))
          = f ^ k n' * (s ^ l n' * (s ^ l n)⁻¹ * (f ^ k n)⁻¹) := by group
        _ = f ^ k n' * ((f ^ k n)⁻¹ * (s ^ l n' * (s ^ l n)⁻¹)) := by
            rw [(((hc.zpow_zpow (k n) (l n')).inv_left).symm.mul_left
              ((hc.zpow_zpow (k n) (l n)).inv_inv).symm).eq]
        _ = _ := by group
    have hqw : q ^ (n' - n) • w = w := hLw _ ⟨_, hpow.symm⟩
    have hqne : q ^ (n' - n) ≠ 1 := fun e => hf1 <| by
      have e' : f ^ (n' - n) = 1 := by
        rw [hq, conj_pow, mul_inv_eq_one] at e
        exact mul_left_cancel (e.trans (mul_one p).symm)
      have := (hind (a := ((n' - n : ℕ) : ℤ)) (b := 0)
        (by rw [zpow_natCast, e', zpow_zero, mul_one])).1
      omega
    have hqpw : q ^ (n' - n) • p • w = p • w := by
      rw [← congrFun (smul_iterate q (n' - n)) (p • w)]
      exact Function.iterate_fixed hqp _
    exact ((htwo _ hw _ hpw _ (K.pow_mem hqK _) hqw hqpw).resolve_left hqne).symm

/-- **The cusps of a certificate are the orbits of edges.** -/
theorem exists_edges [Finite J] [K.Normal] [K.FiniteIndex] (h : D.IsCertificate σ K)
    (htf : ∀ g ∈ K, IsOfFinOrder g → g = 1) (hN : ∀ g : G, ∀ w ∈ N, g • w ∈ N)
    (hcomm : ∀ w ∈ N, ∀ x ∈ K, ∀ y ∈ K, x • w = w → y • w = w → Commute x y)
    (htwo : ∀ w ∈ N, ∀ w' ∈ N, ∀ x ∈ K, x • w = w → x • w' = w' → x = 1 ∨ w = w')
    (hfix : ∀ L : Subgroup G, L ≤ K → Nonempty (L ≃* Multiplicative (ℤ × ℤ)) →
      ∃ w ∈ N, ∀ g ∈ L, g • w = w)
    (htr : ∀ w ∈ N, ∃ x ∈ K, x ≠ 1 ∧ x • w = w ∧
      ∃ n b, IsFutureNull n ∧ lorentzProd b n = 0 ∧ IsTranslation n b (σ x)) :
    ∃ e : J → V, (∀ j, e j ∈ N ∧ stabilizer G (e j) = D.stab j) ∧
      (∀ w ∈ N, ∃ j, ∃ g : G, g • e j = w) ∧ ∀ (i j : J) (g : G), g • e i = e j → i = j := by
  have hex : ∀ j, ∃ w ∈ N, stabilizer G w = D.stab j := h.exists_fixed_edge hN hcomm htwo hfix
  choose e he using hex
  refine ⟨e, he, fun w hw => ?_, fun i j g hg => ?_⟩
  · obtain ⟨x, hxK, hx1, hxw, n, b, hn, hbn, hxt⟩ := htr w hw
    obtain ⟨j, γ, horth⟩ := h.exists_nullAt_orthogonal htf hxK hx1 hn hxt
    -- the translation keeps the ray of the translated cusp
    obtain ⟨a, -, ha⟩ := (hn.exists_smul_eq (h.nullAt_isFutureNull j γ)
      ((lorentzProd_comm _ _).trans horth))
    have hkeep : linearRep (σ x) (D.nullAt σ j γ) = D.nullAt σ j γ := by
      rw [ha, map_smul, hxt]
      simp [translate, hn.1, lorentzProd_comm n b, hbn]
    have hmem : γ⁻¹ * x * γ ∈ D.stab j := by
      rw [h.mem_stab_iff, nullAt, mul_assoc, map_mul, map_mul, mul_apply_eq_comp, map_mul,
        map_mul, mul_apply_eq_comp]
      rw [nullAt] at hkeep
      rw [hkeep, ← mul_apply_eq_comp, ← map_mul, ← map_mul σ, inv_mul_cancel, map_one, map_one,
        one_apply_eq_self]
    have hfix' : x • γ • e j = γ • e j := by
      have : (γ⁻¹ * x * γ) • e j = e j := by
        rw [← (he j).2] at hmem
        exact hmem
      rwa [mul_smul, mul_smul, inv_smul_eq_iff] at this
    exact ⟨j, γ, (((htwo w hw _ (hN γ _ (he j).1) x hxK hxw hfix').resolve_left hx1)).symm⟩
  · refine (h.eq_of_conj_stab (i := i) (j := j) (x := g⁻¹) fun z hz => ?_).1
    rw [inv_inv, ← (he j).2, mem_stabilizer_iff, ← hg, mul_smul, mul_smul, inv_smul_smul]
    have hz' : z • e i = e i := by rwa [← mem_stabilizer_iff, (he i).2]
    rw [hz']

end LatticeData.IsCertificate

end LowDimensionalTopology
