/-
Every isomorphism of vertical groups that keeps the ends is marked.
-/
import Canon.Lemmas.LowDimensionalTopology.Fibred.Vertical.Circles

/-!
# Reading the data of an isomorphism of vertical groups

Let an isomorphism of vertical groups carry the tori to tori by unimodular matrices and the pairs
of the chains to pairs by signs.  Then its isomorphism of the bordered groups is marked, over a
bijection of the circles that keeps kinds and lengths, and the matrices, the images of the pairs
and the signs are those of the marking and of one shift along each chain.  Mirrors go to mirrors.

## Main definitions

* `LowDimensionalTopology.Fibred.KeepsEnds`: the data of an isomorphism at the ends.
* `LowDimensionalTopology.Fibred.HasMarking`: data of a marked isomorphism with shifts fit those at the ends.

## Main results

* `LowDimensionalTopology.Fibred.KeepsEnds.exists_marking`: the marking.

This file contains lemmas and auxiliary definitions only.
-/

open NormalSurfaces.SeifertClass LowDimensionalTopology.SeifertBordered LowDimensionalTopology.GraphSystems

namespace LowDimensionalTopology.Fibred

variable {ε ε' : Bool} {g g' r r' n n' : ℕ} {α : Fin r → ℕ} {α' : Fin r' → ℕ} {β : Fin r → ℤ}
  {β' : Fin r' → ℤ} {full : Fin n → Bool} {full' : Fin n' → Bool} {len : Fin n → ℕ}
  {len' : Fin n' → ℕ}

/-- The data of an isomorphism of vertical groups at the tori and at the pairs. -/
structure KeepsEnds (Ψ : VerticalGroup ε g α β full len ≃* VerticalGroup ε' g' α' β' full' len')
    (sT : Fin n → Fin n') (MT : Fin n → Matrix (Fin 2) (Fin 2) ℤ)
    (TC : (Σ j, Fin (len j)) → Σ j, Fin (len' j)) (sC dC : (Σ j, Fin (len j)) → ℤˣ) : Prop where
  /-- Circles without chains go to such circles by unimodular matrices at their tori. -/
  torus : ∀ j, ¬ Chained full len j → ¬ Chained full' len' (sT j) ∧ IsUnit (MT j).det ∧
    GraphSystems.ActsBy torusMap Ψ.toMonoidHom (verticalTorusEnd j) (verticalTorusEnd (sT j)) (MT j)
  /-- Pairs go to pairs by signs. -/
  pair : ∀ p : Σ j, Fin (len j), full p.1 = false → full' (TC p).1 = false ∧
    GraphSystems.ActsBy annulusMatrixMap Ψ.toMonoidHom
      (verticalAnnulusEnd p.2.pos (p.2 : ℕ)) (verticalAnnulusEnd (TC p).2.pos ((TC p).2 : ℕ))
      (signMatrix (sC p) (dC p))

/-- The data of a marked isomorphism with shifts fit those at the ends. -/
structure HasMarking (σ : Fin n ≃ Fin n') (a : Fin n → ℤˣ) (k : Fin n → ℤ)
    (y : Fin n → BorderedGroup ε' g' n' α' β') (s : ℤˣ) (t : Fin n → ℤ)
    (sT : Fin n → Fin n') (MT : Fin n → Matrix (Fin 2) (Fin 2) ℤ)
    (TC : (Σ j, Fin (len j)) → Σ j, Fin (len' j)) (sC dC : (Σ j, Fin (len j)) → ℤˣ)
    (full : Fin n → Bool) (full' : Fin n' → Bool) : Prop where
  /-- Kinds are kept. -/
  full_eq : ∀ j, full' (σ j) = full j
  /-- Lengths are kept. -/
  len_eq : ∀ j, len' (σ j) = len j
  /-- The tori at the circles without chains and their matrices. -/
  torus : ∀ j, ¬ Chained full len j →
    sT j = σ j ∧ MT j = !![(a j : ℤ), 0; k j, ((s * sign (y j) : ℤˣ) : ℤ)]
  /-- The pairs and their signs. -/
  pair : ∀ p : Σ j, Fin (len j), full p.1 = false → ∃ h : 0 < len' (σ p.1),
    TC p = ⟨σ p.1, chainIndex h (endShift (a p.1) (t p.1) (p.2 : ℕ))⟩ ∧
      sC p = s * sign (y p.1) ∧ dC p = a p.1

variable {Ψ : VerticalGroup ε g α β full len ≃* VerticalGroup ε' g' α' β' full' len'}
  {sT : Fin n → Fin n'} {MT : Fin n → Matrix (Fin 2) (Fin 2) ℤ}
  {TC : (Σ j, Fin (len j)) → Σ j, Fin (len' j)} {sC dC : (Σ j, Fin (len j)) → ℤˣ}
  {e : (Σ j, Fin (len j)) ≃ Σ j, Fin (len' j)}
  {d : (Σ j, Fin (len j)) → VerticalGroup ε' g' α' β' full' len'}

/-- A circle is a torus, a mirror, or carries a chain. -/
theorem IsVerticalShape.full_or_len_eq_zero (hX : IsVerticalShape ε g α β full len) (j : Fin n) :
    (len j = 0 ∧ full j = false) ∨ (len j = 1 ∧ full j = true) ∨ Chained full len j := by
  rcases Bool.eq_false_or_eq_true (full j) with h | h
  · exact Or.inr (Or.inl ⟨hX.full_len j h, h⟩)
  · rcases Nat.eq_zero_or_pos (len j) with h0 | h0
    · exact Or.inl ⟨h0, h⟩
    · exact Or.inr (Or.inr ⟨h, h0⟩)

/-- Conjugates of different circles without chains, up to twist, are different. -/
theorem IsVerticalShape.circle_eq_of_conj (hX : IsVerticalShape ε g α β full len) {j l : Fin n}
    (hj : ¬ Chained full len j) (hl : ¬ Chained full len l) {u : ℤˣ} {k a c : ℤ}
    {y z : BorderedGroup ε g n α β}
    (h : y * (periph j ^ (u : ℤ) * fibre ^ k) * y⁻¹ =
      z * (periph l ^ a * fibre ^ c) * z⁻¹) : j = l := by
  set w := y⁻¹ * z
  refine hX.circle_eq hj hl (w := w) (a := a * u)
    (k := c * u - ((sign w⁻¹ : ℤˣ) : ℤ) * (k * u)) ?_
  have e : periph j ^ (u : ℤ) * fibre ^ k = w * (periph l ^ a * fibre ^ c) * w⁻¹ := by
    calc _ = y⁻¹ * (y * (periph j ^ (u : ℤ) * fibre ^ k) * y⁻¹) * y := by group
      _ = _ := by rw [h]; simp only [w]; group
  have e' := congrArg (· ^ (u : ℤ)) e
  simp only [conj_zpow, ((commute_periph_fibre _).zpow_zpow _ _).mul_zpow, ← zpow_mul,
    ← Units.val_mul, Int.units_mul_self, Units.val_one, zpow_one] at e'
  rw [zpow_sub, zpow_mul (fibre : BorderedGroup ε g n α β) ((sign w⁻¹ : ℤˣ) : ℤ),
    ← conj_fibre_bordered, conj_zpow]
  calc periph j = periph j * fibre ^ (k * (u : ℤ)) * (fibre ^ (k * (u : ℤ)))⁻¹ := by group
    _ = _ := by rw [e']; group

/-- **The bijection of the chains.** -/
theorem KeepsEnds.exists_chains (hK : KeepsEnds Ψ sT MT TC sC dC)
    (hX : IsVerticalShape ε g α β full len)
    (hd : ∀ p, Ψ (vMirror p) = d p * vMirror (e p) * (d p)⁻¹)
    (hkind : ∀ p, full' (e p).1 = full p.1) :
    ∃ σ : {j // Chained full len j} ≃ {j // Chained full' len' j},
      (∀ p hp, (TC p).1 = (σ ⟨p.1, hp⟩).1) ∧ ∀ j, len' (σ j).1 = len j.1 := by
  classical
  let eC : {p : Σ j, Fin (len j) // Chained full len p.1} ≃
      {p : Σ j, Fin (len' j) // Chained full' len' p.1} :=
    e.subtypeEquiv fun p => by
      simp [Chained, hkind, p.2.pos, (e p).2.pos]
  let T : {p : Σ j, Fin (len j) // Chained full len p.1} →
      {p : Σ j, Fin (len' j) // Chained full' len' p.1} := fun p =>
    ⟨TC p.1, (hK.pair p.1 p.2.1).1, (TC p.1).2.pos⟩
  have hinj : Function.Injective T := fun p p' h => by
    have h1 : TC p.1 = TC p'.1 := congrArg Subtype.val h
    obtain ⟨-, hA⟩ := hK.pair p.1 p.2.1
    obtain ⟨-, hA'⟩ := hK.pair p'.1 p'.2.1
    revert hA'
    rw [← h1]
    exact fun hA' => Subtype.ext (pair_inj hX p.2.1 hA hA')
  have hbij : Function.Bijective T :=
    (Fintype.bijective_iff_injective_and_card T).2 ⟨hinj, Fintype.card_congr eC⟩
  have hpair : ∀ p : {p : Σ j, Fin (len j) // Chained full len p.1}, ∃ q : ℤ,
      endShift (dC p.1) q 0 = ((TC p.1).2 : ℕ) ∧
      e p.1 = ⟨(TC p.1).1, chainIndex (TC p.1).2.pos q⟩ ∧
      e ⟨p.1.1, chainIndex p.1.2.pos ((p.1.2 : ℕ) + 1 : ℤ)⟩ =
        ⟨(TC p.1).1, chainIndex (TC p.1).2.pos (q + dC p.1)⟩ := fun p => by
    obtain ⟨x, q, hq, h₀, h₁, -⟩ := exists_pair_images (hK.pair p.1 p.2.1).2
    simp only [MulEquiv.coe_toMonoidHom] at h₀ h₁
    refine ⟨q, hq, ?_, equiv_chainIndex hd _ _ h₁⟩
    have := equiv_chainIndex hd _ _ h₀
    rwa [chainIndex_natCast] at this
  obtain ⟨σ, hσ, hlen⟩ := exists_chainEquiv (C := Chained full len) (C' := Chained full' len')
    (fun j h => h.2) (fun j h => h.2) eC (fun j hj i => by
      obtain ⟨q, -, h₀, h₁⟩ := hpair ⟨⟨j, chainIndex hj.2 i⟩, hj⟩
      have hi : chainIndex hj.2 (((chainIndex hj.2 i : Fin (len j)) : ℕ) + 1 : ℤ) =
          chainIndex hj.2 (i + 1) := chainIndex_eq_of_dvd _ (by
        rw [coe_chainIndex, add_sub_add_right_eq_sub]
        exact Int.dvd_self_sub_emod)
      rw [hi] at h₁
      exact (congrArg Sigma.fst h₀).trans (congrArg Sigma.fst h₁).symm) fun j hj i => by
      obtain ⟨p, hp⟩ := hbij.2 ⟨⟨j, chainIndex hj.2 i⟩, hj⟩
      obtain ⟨q, hq, h₀, h₁⟩ := hpair p
      have hp' : TC p.1 = ⟨j, chainIndex hj.2 i⟩ := congrArg Subtype.val hp
      have key : ∀ (b : ℤ) (l : Fin (len p.1.1)),
          e ⟨p.1.1, l⟩ = ⟨(TC p.1).1, chainIndex (TC p.1).2.pos b⟩ →
          ∀ c : ℤ, (len' j : ℤ) ∣ c - b →
          (eC.symm ⟨⟨j, chainIndex hj.2 c⟩, hj⟩).1.1 = p.1.1 := fun b l hb c hc => by
        have h : e.symm ⟨j, chainIndex hj.2 c⟩ = ⟨p.1.1, l⟩ := by
          rw [e.symm_apply_eq, hb]
          generalize (TC p.1).2.pos = hpos
          revert hpos
          rw [hp']
          exact fun hpos => congrArg (Sigma.mk j) (chainIndex_eq_of_dvd _ hc).symm
        simpa [eC] using congrArg Sigma.fst h
      obtain ⟨w, hw⟩ : (len' j : ℤ) ∣ i - ((TC p.1).2 : ℕ) := by
        rw [hp', coe_chainIndex]
        exact Int.dvd_self_sub_emod
      rcases Int.units_eq_one_or (dC p.1) with hd1 | hd1 <;>
        simp only [hd1, endShift, if_true, zero_add, if_neg (show (-1 : ℤˣ) ≠ 1 by decide),
          sub_zero, Units.val_one, Units.val_neg] at hq h₁
      · exact (key q _ h₀ i ⟨w, by linarith⟩).trans (key _ _ h₁ (i + 1) ⟨w, by linarith⟩).symm
      · exact (key _ _ h₁ i ⟨w, by linarith⟩).trans (key q _ h₀ (i + 1) ⟨w, by linarith⟩).symm
  refine ⟨σ, fun p hp => ?_, hlen⟩
  obtain ⟨q, -, h₀, -⟩ := hpair ⟨p, hp⟩
  rw [← hσ ⟨p, hp⟩]
  exact (congrArg Sigma.fst h₀).symm

/-- **Every isomorphism that keeps the ends is marked**, with shifts along the chains. -/
theorem KeepsEnds.exists_marking (hK : KeepsEnds Ψ sT MT TC sC dC)
    (hX : IsVerticalShape ε g α β full len) (hX' : IsVerticalShape ε' g' α' β' full' len') :
    ∃ (φ : BorderedGroup ε g n α β ≃* BorderedGroup ε' g' n' α' β') (σ : Fin n ≃ Fin n')
      (a : Fin n → ℤˣ) (k : Fin n → ℤ) (y : Fin n → BorderedGroup ε' g' n' α' β') (s : ℤˣ)
      (t : Fin n → ℤ), IsMarked φ σ a k y s ∧
        HasMarking σ a k y s t sT MT TC sC dC full full' ∧
        ∀ p : Σ j, Fin (len j), full p.1 = true → ∃ q : Σ j, Fin (len' j),
          q.1 = σ p.1 ∧ IsConj (Ψ (vMirror p)) (vMirror q) := by
  obtain ⟨φ, e, d, hφ, hd, hH⟩ := MirrorGroup.exists_mulEquiv_base hX.torsionFree hX'.torsionFree Ψ
  have hkind : ∀ p, full' (e p).1 = full p.1 := fun p => full_eq_of_iff hX hX' φ (hH p)
  obtain ⟨σC, hσC, hlenC⟩ := hK.exists_chains hX hd hkind
  -- the circles without a chain
  have hcirc : ∀ j, ¬ Chained full len j → ∃ (z : BorderedGroup ε' g' n' α' β'),
      ActsOnCircle φ.toMonoidHom j (sT j) z (MT j) ∧ ¬ Chained full' len' (sT j) := fun j hj => by
    obtain ⟨hj', hdet, hA⟩ := hK.torus j hj
    obtain ⟨z, hz⟩ := actsOnCircle_of_actsBy hφ hdet hA
    exact ⟨z, hz, hj'⟩
  -- the fibre
  obtain ⟨s, hs⟩ : ∃ s : ℤˣ, φ fibre = fibre ^ (s : ℤ) := by
    by_cases hch : ∃ j, Chained full len j
    · obtain ⟨j, hf, hl⟩ := hch
      set p : Σ j, Fin (len j) := ⟨j, ⟨0, hl⟩⟩
      have hp := hH p
      simp only [reflectionSubgroup, show full p.1 = false from hf, hkind, Bool.false_eq_true,
        if_false] at hp
      have hn := normal_zpowers_fibre_bordered (ε := ε') (g := g') (n := n') (α := α') (β := β')
      set z := MirrorGroup.toBase _ (d p)
      obtain ⟨m, hm⟩ := Subgroup.mem_zpowers_iff.1
        (hn.conj_mem _ ((hp fibre).1 (Subgroup.mem_zpowers _)) z)
      replace hm : φ fibre = fibre ^ m := by rw [hm]; group
      obtain ⟨m', hm'⟩ := Subgroup.mem_zpowers_iff.1 ((hp (φ.symm fibre)).2 (by
        rw [φ.apply_symm_apply]
        simpa using hn.conj_mem _ (Subgroup.mem_zpowers _) z⁻¹))
      have h1 : (fibre : BorderedGroup ε g n α β) ^ (m' * m) = fibre := by
        rw [zpow_mul, hm', ← map_zpow, ← hm, φ.symm_apply_apply]
      have := hX.fibre_inf (m := m' * m - 1) (by rw [zpow_sub_one, h1, mul_inv_cancel])
      obtain ⟨s, rfl⟩ : IsUnit m :=
        IsUnit.of_mul_eq_one m' ((mul_comm m m').trans (by omega))
      exact ⟨s, hm⟩
    · have hL' : IsLarge ε' g' n' α' := by
        refine hX'.large_or_chained.resolve_right fun ⟨l, hf, hl⟩ => hch ?_
        set q : Σ j, Fin (len' j) := ⟨l, ⟨0, hl⟩⟩
        exact ⟨(e.symm q).1, by rw [← hkind, e.apply_symm_apply]; exact hf, (e.symm q).2.pos⟩
      obtain ⟨z, hM, hj'⟩ := hcirc ⟨0, hX.bordered⟩ fun h => hch ⟨_, h⟩
      have hnorm : (Subgroup.zpowers (φ (fibre : BorderedGroup ε g n α β))).Normal := by
        have := (normal_zpowers_fibre_bordered (ε := ε) (g := g) (n := n) (α := α) (β := β)).map
          φ.toMonoidHom φ.surjective
        rwa [MonoidHom.map_zpowers] at this
      have h01 := hL'.exponent_eq_zero hM.2.2 hnorm
      have hm : φ fibre = fibre ^ (((sign z : ℤˣ) : ℤ) * MT ⟨0, hX.bordered⟩ 1 1) := by
        rw [← MulEquiv.coe_toMonoidHom, hM.2.2, h01, zpow_zero, one_mul, ← conj_zpow,
          conj_fibre_bordered, ← zpow_mul]
      obtain ⟨-, ⟨s, hs⟩, -, -⟩ := hM.exists_units hX' hj' hm
      exact ⟨s, by rw [hm, hs]⟩
  have hmir : ∀ p : Σ j, Fin (len j), full p.1 = true → (e p).1 = sT p.1 := fun p hp => by
    have hj := not_chained_of_full (len := len) hp
    obtain ⟨z, hM, hj'⟩ := hcirc p.1 hj
    obtain ⟨-, -, -, u, hu⟩ := hM.exists_units hX' hj' hs
    have hq : full' (e p).1 = true := (hkind p).trans hp
    have hp' := hH p
    simp only [reflectionSubgroup, hp, hq, if_true] at hp'
    obtain ⟨c, q, hcq⟩ :=
      mem_peripheralSubgroup.1 ((hp' _).1 (periph_mem_peripheralSubgroup p.1))
    refine (hX'.circle_eq_of_conj hj' (not_chained_of_full hq) (u := u) (k := MT p.1 1 0)
      (a := c) (c := q) (y := z) (z := MirrorGroup.toBase _ (d p)) ?_).symm
    rw [hu, ← hM.2.1, hcq]
    simp only [MulEquiv.coe_toMonoidHom]
    group
  have hinjT : ∀ j l, ¬ Chained full len j → ¬ Chained full len l → sT j = sT l → j = l := by
    intro j l hj hl h
    obtain ⟨z, hM, hj'⟩ := hcirc j hj
    obtain ⟨z', hM', -⟩ := hcirc l hl
    obtain ⟨-, -, -, u, hu⟩ := hM.exists_units hX' hj' hs
    obtain ⟨-, -, -, u', hu'⟩ := hM'.exists_units hX' (h ▸ hj') hs
    have hfib : ∀ m : ℤ, φ (fibre ^ ((s : ℤ) * m)) = fibre ^ m := fun m => by
      rw [map_zpow, hs, ← zpow_mul, ← mul_assoc, ← Units.val_mul, Int.units_mul_self,
        Units.val_one, one_mul]
    have ha : ((u' : ℤ) * u') = 1 := by rw [← Units.val_mul, Int.units_mul_self, Units.val_one]
    have hy : φ (periph j) = z * (periph (sT j) ^ (u : ℤ) * fibre ^ MT j 1 0) * z⁻¹ := by
      rw [hu]; exact hM.2.1
    have hy' : φ (periph l) = z' * (periph (sT l) ^ (u' : ℤ) * fibre ^ MT l 1 0) * z'⁻¹ := by
      rw [hu']; exact hM'.2.1
    set K := MT j 1 0 - MT l 1 0 * (u' * u)
    refine hX.circle_eq hj hl (w := φ.symm (z * z'⁻¹)) (a := (u' : ℤ) * u)
      (k := (s : ℤ) * (((sign z' : ℤˣ) : ℤ) * K)) (φ.injective ?_)
    rw [map_mul φ, map_mul φ, map_inv φ, map_mul φ, φ.apply_symm_apply, hfib, map_zpow, hy, hy',
      ← h, conj_zpow, ((commute_periph_fibre _).zpow_zpow _ _).mul_zpow, ← zpow_mul, ← zpow_mul,
      zpow_mul (fibre : BorderedGroup ε' g' n' α' β') ((sign z' : ℤˣ) : ℤ),
      ← conj_fibre_bordered, conj_zpow,
      show (u' : ℤ) * ((u' : ℤ) * u) = u by rw [← mul_assoc, ha, one_mul]]
    simp only [mul_inv_rev, inv_inv, K, zpow_sub]
    group
  have hkindT : ∀ j, ¬ Chained full len j → full' (sT j) = full j ∧ len' (sT j) = len j := by
    intro j hj
    have hf : full' (sT j) = full j := by
      rcases hX.full_or_len_eq_zero j with ⟨-, hf⟩ | ⟨h1, hf⟩ | hc
      · rw [hf]
        by_contra hne
        rw [Bool.not_eq_false] at hne
        set q : Σ j, Fin (len' j) := ⟨sT j, ⟨0, by rw [hX'.full_len _ hne]; omega⟩⟩
        have hp : full (e.symm q).1 = true := by
          rw [← hkind, e.apply_symm_apply]; exact hne
        have h2 := hmir _ hp
        rw [e.apply_symm_apply] at h2
        rw [hinjT j _ hj (not_chained_of_full hp) h2, hp] at hf
        exact Bool.noConfusion hf
      · rw [← hmir ⟨j, ⟨0, by omega⟩⟩ hf, hkind]
      · exact absurd hc hj
    refine ⟨hf, ?_⟩
    obtain ⟨-, -, hj'⟩ := hcirc j hj
    rcases hX'.full_or_len_eq_zero (sT j) with ⟨h0, hf'⟩ | ⟨h1, hf'⟩ | hc
    · rcases hX.full_or_len_eq_zero j with ⟨h0', -⟩ | ⟨-, hf''⟩ | hc'
      · rw [h0, h0']
      · rw [hf, hf''] at hf'; exact Bool.noConfusion hf'
      · exact absurd hc' hj
    · rw [h1, hX.full_len j (by rw [← hf, hf'])]
    · exact absurd hc hj'
  -- the data at each circle
  have key : ∀ j, ∃ (j' : Fin n') (a : ℤˣ) (k t : ℤ) (y : BorderedGroup ε' g' n' α' β'),
      φ (periph j) = y * (periph j' ^ (a : ℤ) * fibre ^ k) * y⁻¹ ∧
      full' j' = full j ∧ len' j' = len j ∧
      (¬ Chained full len j →
        sT j = j' ∧ MT j = !![(a : ℤ), 0; k, ((s * sign y : ℤˣ) : ℤ)]) ∧
      (∀ i : Fin (len j), full j = false → ∃ h : 0 < len' j',
        TC ⟨j, i⟩ = ⟨j', chainIndex h (endShift a t (i : ℕ))⟩ ∧ sC ⟨j, i⟩ = s * sign y ∧
          dC ⟨j, i⟩ = a) ∧
      ∀ h : Chained full len j, j' = (σC ⟨j, h⟩).1 := by
    intro j
    by_cases hj : Chained full len j
    · set j' := (σC ⟨j, hj⟩).1 with hj'def
      obtain ⟨hf', hl'⟩ := (σC ⟨j, hj⟩).2
      have hTi : ∀ i : Fin (len j), ∃ i' : Fin (len' j'), TC ⟨j, i⟩ = ⟨j', i'⟩ := fun i => by
        have h : (TC ⟨j, i⟩).1 = j' := hσC ⟨j, i⟩ hj
        revert h
        generalize TC ⟨j, i⟩ = q
        obtain ⟨J, I⟩ := q
        intro h
        clear_value j'
        obtain rfl : J = j' := h
        exact ⟨I, rfl⟩
      choose T hT using hTi
      have hA : ∀ i : Fin (len j), GraphSystems.ActsBy annulusMatrixMap Ψ.toMonoidHom
          (verticalAnnulusEnd hj.2 (i : ℕ)) (verticalAnnulusEnd hl' (T i : ℕ))
          (signMatrix (sC ⟨j, i⟩) (dC ⟨j, i⟩)) := fun i => by
        have h := (hK.pair ⟨j, i⟩ hj.1).2
        revert h
        rw [hT i]
        exact id
      have hTinj : Function.Injective T := fun i l h => by
        have h1 := hA l
        rw [← h] at h1
        exact eq_of_heq (Sigma.mk.inj
          (pair_inj (Ψ := Ψ) (p := ⟨j, i⟩) (p' := ⟨j, l⟩) (q := ⟨j', T i⟩) hX hj.1 (hA i) h1)).2
      obtain ⟨a, k, t, y, hy, hi⟩ := exists_chain_data (φ := φ.toMonoidHom) (s := s) hφ hs
        (fun m => hX'.fibre_inf) hj.2 hl' hf' (hlenC ⟨j, hj⟩) T hTinj _ _ hA
      exact ⟨j', a, k, t, y, hy, hf'.trans hj.1.symm, hlenC ⟨j, hj⟩, fun h => absurd hj h,
        fun i _ => ⟨hl', by rw [hT i, (hi i).1], (hi i).2.1, (hi i).2.2⟩, fun h => rfl⟩
    · obtain ⟨z, hM, hj'⟩ := hcirc j hj
      obtain ⟨h01, -, h11, a, ha⟩ := hM.exists_units hX' hj' hs
      obtain ⟨hf', hl'⟩ := hkindT j hj
      refine ⟨sT j, a, MT j 1 0, 0, z, ?_, hf', hl', fun h => ⟨rfl, ?_⟩,
        fun i hf => absurd ⟨hf, i.pos⟩ hj, fun h => absurd h hj⟩
      · rw [ha]
        exact hM.2.1
      · ext x y
        fin_cases x <;> fin_cases y <;> simp [ha, h01, h11, mul_comm]
  choose σ a k t y hy hfull hlen hTor hPair hCh using key
  have hinj : Function.Injective σ := fun j l h => by
    by_cases hc : Chained full len j
    · have hc' : Chained full len l :=
        ⟨by rw [← hfull l, ← h, hfull j, hc.1], by rw [← hlen l, ← h, hlen j]; exact hc.2⟩
      have h' : σC ⟨j, hc⟩ = σC ⟨l, hc'⟩ := Subtype.ext (by rw [← hCh, ← hCh, h])
      exact congrArg Subtype.val (σC.injective h')
    · have hc' : ¬ Chained full len l := fun hc' => hc
        ⟨by rw [← hfull j, h, hfull l, hc'.1], by rw [← hlen j, h, hlen l]; exact hc'.2⟩
      exact hinjT j l hc hc' (((hTor j hc).1.trans h).trans (hTor l hc').1.symm)
  have hsurj := surjective_of_map_periph hX.ne_zero hX.bordered φ.toMonoidHom ⟨_, hs⟩ hinj
    fun j => ⟨y j, a j, k j, hy j⟩
  refine ⟨φ, Equiv.ofBijective σ ⟨hinj, hsurj⟩, a, k, y, s, t, ⟨hs, hy⟩,
    ⟨hfull, hlen, hTor, fun p hp => hPair p.1 p.2 hp⟩, fun p hp => ⟨e p,
      (hmir p hp).trans (hTor p.1 (not_chained_of_full hp)).1, ?_⟩⟩
  rw [hd]
  exact (isConj_iff.2 ⟨d p, rfl⟩).symm

end LowDimensionalTopology.Fibred
