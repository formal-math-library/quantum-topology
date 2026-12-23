/-
An unlinked family has boundedly many orbits of chords.
-/
import Canon.Lemmas.LowDimensionalTopology.Lerf.ScottSwarup.Chords.Parity
import Mathlib.GroupTheory.Finiteness
import Mathlib.GroupTheory.ResiduallyFinite
import Mathlib.GroupTheory.Schreier

/-!
# The number of orbits of an unlinked family of chords

For a residually finite torsion-free group an unlinked family has at most `6 r + 4 F` orbits of
arrows, `r` being the rank of the group and `F` the number of orbits of points.  In a normal
subgroup `H` of finite index for which no side is a translate of one of its two successors, the
parities of separation send a function on the orbits of unoriented chords to a homomorphism on
`H` and a function on the regions, without kernel, and every region has at least three sides.

## Main results

* `LowDimensionalTopology.Lerf.Chords.card_orbits_subgroup`: orbits of a finite-index subgroup.
* `LowDimensionalTopology.Lerf.Chords.Family.numArrows_le`: the bound.
-/

open Set MulAction

namespace LowDimensionalTopology.Lerf.Chords

/-- A subgroup of index `n` acting freely has `n` times as many orbits as the group. -/
theorem card_orbits_subgroup {G X : Type*} [Group G] [MulAction G X] (H : Subgroup G)
    (hfree : ∀ (g : G) (x : X), g • x = x → g = 1) :
    Nat.card (orbitRel.Quotient H X) = H.index * Nat.card (orbitRel.Quotient G X) := by
  let f : (G ⧸ H) × orbitRel.Quotient G X → orbitRel.Quotient H X :=
    fun x => Quotient.mk _ (x.1.out⁻¹ • x.2.out)
  rw [Subgroup.index, ← Nat.card_prod, Nat.card_eq_of_bijective f ⟨?_, ?_⟩]
  · rintro ⟨a, q⟩ ⟨b, q'⟩ hxy
    obtain ⟨h, hh⟩ := Quotient.exact hxy
    change (h : G) • b.out⁻¹ • q'.out = a.out⁻¹ • q.out at hh
    have hq : q = q' := by
      rw [← Quotient.out_eq q, ← Quotient.out_eq q']
      refine Quotient.sound ⟨a.out * h * b.out⁻¹, ?_⟩
      change (a.out * h * b.out⁻¹) • q'.out = q.out
      rw [mul_smul, mul_smul, hh, smul_inv_smul]
    subst hq
    have e : a.out * h * b.out⁻¹ = 1 := hfree _ q.out (by
      rw [mul_smul, mul_smul, hh, smul_inv_smul])
    have hab : (a.out : G)⁻¹ * b.out = h := by
      rw [mul_inv_eq_one] at e
      rw [← e, inv_mul_cancel_left]
    refine Prod.ext ?_ rfl
    change a = b
    rw [← QuotientGroup.out_eq' a, ← QuotientGroup.out_eq' b, QuotientGroup.eq, hab]
    exact h.2
  · refine Quotient.ind fun x => ?_
    obtain ⟨g, hg⟩ := Quotient.mk_out (s := orbitRel G X) x
    change g • x = (Quotient.mk _ x : orbitRel.Quotient G X).out at hg
    obtain ⟨h, hh⟩ := QuotientGroup.mk_out_eq_mul H g
    refine ⟨((g : G ⧸ H), Quotient.mk _ x), Quotient.sound ⟨h⁻¹, ?_⟩⟩
    change ((h⁻¹ : H) : G) • x = (QuotientGroup.mk g : G ⧸ H).out⁻¹ •
      (Quotient.mk _ x : orbitRel.Quotient G X).out
    rw [← hg, hh, mul_inv_rev, mul_smul, inv_smul_smul, Subgroup.coe_inv]

variable {G V : Type*} [Group G] [MulAction G V] {K : Circle G V}

namespace Family

variable (M : Family K)

/-- The bound in a subgroup which moves no side to one of its successors. -/
theorem card_arrowOrbits_le [Infinite V] (H : Subgroup G) [H.FiniteIndex] [Group.FG H]
    (htor : ∀ g : G, g ^ 2 = 1 → g = 1)
    (hH : ∀ (d : M.Dart), ∀ h ∈ H, M.next d ≠ h • d ∧ M.next (M.next d) ≠ h • d) :
    Nat.card (orbitRel.Quotient H M.Arrow) ≤
      6 * Group.rank H + 4 * Nat.card (orbitRel.Quotient H V) := by
  classical
  have hAfin : Finite (orbitRel.Quotient H M.Arrow) := by
    refine Nat.finite_of_card_ne_zero ?_
    rw [card_orbits_subgroup H M.arrow_free]
    refine Nat.mul_ne_zero Subgroup.FiniteIndex.index_ne_zero
        (Nat.card_ne_zero.2 ⟨?_, inferInstance⟩)
    obtain ⟨a⟩ : Nonempty V := inferInstance
    exact ⟨Quotient.mk _ ⟨(a, K.next a), M.adj_next a⟩⟩
  have := Fintype.ofFinite (orbitRel.Quotient H M.Arrow)
  have hnext2 : ∀ a, K.next (K.next a) ≠ a := by
    intro a h
    obtain ⟨z, hz⟩ := ({a, K.next a} : Set V).toFinite.infinite_compl.nonempty
    simp only [Set.mem_compl_iff, Set.mem_insert_iff, Set.mem_singleton_iff, not_or] at hz
    rcases K.total (Ne.symm hz.1) hz.2 (K.next_ne a).symm with h1 | h1
    · exact K.not_cyc_next a z h1
    · refine K.not_cyc_next (K.next a) z ?_
      rw [h]
      exact h1
  -- reversal and the orbits of arrows to a neighbour
  let freeArrow : V → M.Arrow := fun a => ⟨(a, K.next a), M.adj_next a⟩
  let swap : M.Arrow → M.Arrow := fun d => ⟨d.1.swap, M.symm d.2⟩
  let cls : M.Arrow → orbitRel.Quotient H M.Arrow := fun d => Quotient.mk _ d
  have hcls : ∀ {d e : M.Arrow}, cls d = cls e ↔ ∃ g : G, g ∈ H ∧ g • e.1 = d.1 := by
    intro d e
    refine Quotient.eq.trans ⟨?_, ?_⟩
    · rintro ⟨g, rfl⟩
      exact ⟨g, g.2, rfl⟩
    · rintro ⟨g, hg, h⟩
      exact ⟨⟨g, hg⟩, Subtype.ext h⟩
  let rev : orbitRel.Quotient H M.Arrow → orbitRel.Quotient H M.Arrow :=
    Quotient.map (sa := orbitRel H M.Arrow) (sb := orbitRel H M.Arrow) swap (by
      rintro _ y ⟨g, rfl⟩
      exact ⟨g, rfl⟩)
  have hrev_rev : ∀ x, rev (rev x) = x := Quotient.ind fun d => rfl
  have hrev_ne : ∀ x, rev x ≠ x := by
    refine Quotient.ind fun d h => ?_
    obtain ⟨g, -, hg⟩ := (hcls (d := swap d) (e := d)).1 h
    have h1 : g • d.1.1 = d.1.2 := congrArg Prod.fst hg
    have h2 : g • d.1.2 = d.1.1 := congrArg Prod.snd hg
    have : g ^ 2 = 1 := K.free _ d.1.1 (by rw [pow_two, mul_smul, h1, h2])
    rw [htor g this, one_smul] at h1
    exact M.ne d.2 h1
  let free : orbitRel.Quotient H V → orbitRel.Quotient H M.Arrow :=
    Quotient.map (sa := orbitRel H V) (sb := orbitRel H M.Arrow) freeArrow (by
      rintro _ y ⟨g, rfl⟩
      refine ⟨g, Subtype.ext ?_⟩
      exact Prod.ext rfl (K.next_smul (g : G) y).symm)
  have hfree_inj : Function.Injective free := by
    refine fun x y => Quotient.inductionOn₂ x y fun a b h => ?_
    obtain ⟨g, hg, h⟩ := (hcls (d := freeArrow a) (e := freeArrow b)).1 h
    exact Quotient.sound ⟨⟨g, hg⟩, congrArg Prod.fst h⟩
  set S : Set (orbitRel.Quotient H M.Arrow) := Set.range free with hS
  have hmemS : ∀ d : M.Arrow, cls d ∈ S → d.1.2 = K.next d.1.1 := by
    rintro d ⟨x, hx⟩
    induction x using Quotient.inductionOn with
    | h a =>
      obtain ⟨g, -, h⟩ := (hcls (d := d) (e := freeArrow a)).1 hx.symm
      rw [← h]
      exact (K.next_smul g a).symm
  have hS' : ∀ d : M.Arrow, d.1.2 = K.next d.1.1 → cls d ∈ S := fun d h =>
    ⟨Quotient.mk _ d.1.1, congrArg cls (Subtype.ext (Prod.ext rfl h.symm) : freeArrow d.1.1 = d)⟩
  have hdisj : Disjoint S (rev '' S) := by
    rw [Set.disjoint_left]
    rintro _ hx ⟨y, hy, rfl⟩
    induction y using Quotient.inductionOn with
    | h d =>
      have h1 := hmemS d hy
      have h2 : d.1.1 = K.next d.1.2 := hmemS (swap d) hx
      exact hnext2 d.1.1 (by rw [← h1, ← h2])
  have hScard : S.ncard = Nat.card (orbitRel.Quotient H V) := by
    rw [hS, ← Nat.card_coe_set_eq, Nat.card_range_of_injective hfree_inj]
  set N : Finset (orbitRel.Quotient H M.Arrow) :=
    Finset.univ.filter fun x => x ∉ S ∧ rev x ∉ S with hN
  have hNcard : N.card + 2 * S.ncard = Nat.card (orbitRel.Quotient H M.Arrow) := by
    have e : (N : Set _) = (S ∪ rev '' S)ᶜ := by
      ext x
      simp only [hN, Finset.coe_filter, Finset.mem_univ, true_and, Set.mem_ofPred_eq,
        Set.mem_compl_iff, Set.mem_union, not_or, and_congr_right_iff]
      intro
      refine not_congr ⟨fun h => ⟨rev x, h, hrev_rev x⟩, ?_⟩
      rintro ⟨y, hy, rfl⟩
      rwa [hrev_rev]
    have h1 := Set.ncard_add_ncard_compl (S ∪ rev '' S)
    rw [Set.ncard_union_eq hdisj, Set.ncard_image_of_injective S
      (Function.LeftInverse.injective hrev_rev), ← e, Set.ncard_coe_finset] at h1
    omega
  -- one orientation of each class
  let ord := Fintype.equivFin (orbitRel.Quotient H M.Arrow)
  set R := N.filter fun x => ord x < ord (rev x) with hR
  have hRcard : N.card = 2 * R.card := by
    have hmap : (N.filter fun x => ¬ ord x < ord (rev x)).card = R.card := by
      refine Finset.card_bij' (fun x _ => rev x) (fun x _ => rev x) ?_ ?_ ?_ ?_
      · intro x hx
        simp only [hR, hN, Finset.mem_filter, Finset.mem_univ, true_and, hrev_rev] at hx ⊢
        exact ⟨⟨hx.1.2, hx.1.1⟩, lt_of_le_of_ne (not_lt.1 hx.2)
            fun e => hrev_ne x (ord.injective e)⟩
      · intro x hx
        simp only [hR, hN, Finset.mem_filter, Finset.mem_univ, true_and, hrev_rev] at hx ⊢
        exact ⟨⟨hx.1.2, hx.1.1⟩, hx.2.asymm⟩
      · exact fun x _ => hrev_rev x
      · exact fun x _ => hrev_rev x
    rw [← Finset.card_filter_add_card_filter_not (s := N) (fun x => ord x < ord (rev x)), hmap,
      ← hR, two_mul]
  -- regions
  let rel : M.Dart → M.Dart → Prop := fun d e => e = M.next d ∨ ∃ h ∈ H, h • d = e
  let dcls : M.Dart → orbitRel.Quotient H M.Arrow := fun d => cls ⟨d.1, d.2.1⟩
  have hdcls : ∀ d, dcls d ∉ S := fun d h => d.2.2 (hmemS _ h)
  let toDart : ↥Sᶜ → M.Dart := fun x => ⟨x.1.out.1, x.1.out.2, fun h =>
    x.2 (by simpa only [cls, Quotient.out_eq] using hS' x.1.out h)⟩
  have hQsurj : Function.Surjective fun x : ↥Sᶜ => Quot.mk rel (toDart x) := by
    refine Quot.ind fun d => ⟨⟨dcls d, hdcls d⟩, ?_⟩
    obtain ⟨g, hg, h⟩ := (hcls (d := (dcls d).out) (e := ⟨d.1, d.2.1⟩)).1 (Quotient.out_eq _)
    exact (Quot.sound (r := rel) (a := d) (Or.inr ⟨g, hg, Subtype.ext h⟩)).symm
  have := Finite.of_surjective _ hQsurj
  have hcard3 : 3 * Nat.card (Quot rel) ≤ Sᶜ.ncard := by
    let e : Quot rel × Fin 3 → ↥Sᶜ := fun x => ⟨dcls (M.next^[x.2] x.1.out), hdcls _⟩
    have hiter : ∀ (k : ℕ) (d : M.Dart), Quot.mk rel (M.next^[k] d) = Quot.mk rel d := by
      intro k
      induction k with
      | zero => exact fun d => rfl
      | succ k ih =>
        intro d
        rw [Function.iterate_succ_apply', ← ih d]
        exact (Quot.sound (r := rel) (a := M.next^[k] d) (Or.inl rfl)).symm
    have hinj : Function.Injective e := by
      rintro ⟨q, i⟩ ⟨q', j⟩ hxy
      obtain ⟨g, hg, h⟩ := hcls.1 (congrArg Subtype.val hxy)
      have hgd : g • M.next^[j] q'.out = M.next^[i] q.out := Subtype.ext h
      obtain rfl : q' = q := by
        rw [← Quot.out_eq q', ← hiter j q'.out, Quot.sound (r := rel) (Or.inr ⟨g, hg, hgd⟩),
          hiter, Quot.out_eq]
      refine Prod.ext rfl ?_
      generalize q'.out = d at hgd
      fin_cases i <;> fin_cases j <;>
        simp only [Function.iterate_succ, Function.iterate_zero, Function.comp_apply, id_eq,
          Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk, Fin.isValue] at hgd ⊢ <;>
        exfalso
      · exact (hH d g⁻¹ (H.inv_mem hg)).1 (eq_inv_smul_iff.2 hgd)
      · exact (hH d g⁻¹ (H.inv_mem hg)).2 (eq_inv_smul_iff.2 hgd)
      · exact (hH d g hg).1 hgd.symm
      · exact (hH (M.next d) g⁻¹ (H.inv_mem hg)).1 (eq_inv_smul_iff.2 hgd)
      · exact (hH d g hg).2 hgd.symm
      · exact (hH (M.next d) g hg).1 hgd.symm
    have h := Nat.card_le_card_of_injective e hinj
    rw [Nat.card_prod, Nat.card_fin, Nat.card_coe_set_eq] at h
    omega
  -- parities have no kernel
  obtain ⟨gens, hgens, hclosure⟩ := Group.rank_spec H
  obtain ⟨a₀⟩ : Nonempty V := inferInstance
  let d₀ : M.Dart := ⟨(K.next a₀, a₀), M.symm (M.adj_next a₀), fun h => hnext2 a₀ h.symm⟩
  let U : ({x // x ∈ R} → ZMod 2) → M.Dart → M.Dart → ZMod 2 :=
    fun f d e => ∑ x, f x * M.separation H x.1.out.1 d e
  have hUadd : ∀ f d e k, U f d k = U f d e + U f e k := by
    intro f d e k
    simp only [U, ← Finset.sum_add_distrib, ← mul_add]
    exact Finset.sum_congr rfl fun x _ => by rw [← M.separation_add H x.1.out.2]
  let Φ : ({x // x ∈ R} → ZMod 2) →+ ({s // s ∈ gens} → ZMod 2) × (Quot rel → ZMod 2) :=
    AddMonoidHom.mk' (fun f => (fun s => U f ((s.1 : G) • d₀) d₀, fun q => U f q.out d₀))
      fun f f' => by
        ext <;> simp only [U, Pi.add_apply, add_mul, Finset.sum_add_distrib, Prod.fst_add,
          Prod.snd_add]
  have hΦ : Function.Injective Φ := by
    rw [injective_iff_map_eq_zero]
    intro f hf
    have hgen : ∀ s ∈ gens, U f ((s : G) • d₀) d₀ = 0 := fun s hs =>
      congrFun (congrArg Prod.fst hf) ⟨s, hs⟩
    have hreg : ∀ q : Quot rel, U f q.out d₀ = 0 := congrFun (congrArg Prod.snd hf)
    have hsmul : ∀ (h : H) d e, U f ((h : G) • d) ((h : G) • e) = U f d e := fun h d e => by
      simp only [U, M.separation_smul H h]
    have hself : ∀ d, U f d d = 0 := fun d => by
      simp only [U, M.separation_self, mul_zero, Finset.sum_const_zero]
    have hhom : ∀ h : H, U f ((h : G) • d₀) d₀ = 0 := by
      intro h
      have hmem : h ∈ Subgroup.closure (gens : Set H) := hclosure ▸ Subgroup.mem_top h
      induction hmem using Subgroup.closure_induction with
      | mem x hx => exact hgen x hx
      | one => rw [Subgroup.coe_one, one_smul, hself]
      | mul x y _ _ hx hy =>
        rw [Subgroup.coe_mul, mul_smul, hUadd f _ ((x : G) • d₀), hsmul, hx, hy, add_zero]
      | inv x _ hx =>
        have h1 := hUadd f d₀ ((x⁻¹ : H) • d₀ : M.Dart) d₀
        have h2 : U f d₀ (((x⁻¹ : H) : G) • d₀) = 0 := by
          rw [← hsmul x, Subgroup.coe_inv, smul_inv_smul, hx]
        rw [hself] at h1
        change 0 = U f d₀ (((x⁻¹ : H) : G) • d₀) + _ at h1
        rw [h2, zero_add] at h1
        exact h1.symm
    have hzero : ∀ d, U f d d₀ = 0 := by
      have hwd : ∀ d e, rel d e → U f d d₀ = U f e d₀ := by
        rintro d _ (rfl | ⟨g, hg, rfl⟩)
        · have h1 : U f (M.next d) d = 0 := by
            simp only [U]
            exact Finset.sum_eq_zero fun x _ => by
              rw [M.separation_next H x.1.out.2, mul_zero]
          rw [hUadd f (M.next d) d, h1, zero_add]
        · rw [hUadd f (g • d) (g • d₀)]
          change _ = U f (((⟨g, hg⟩ : H) : G) • d) (((⟨g, hg⟩ : H) : G) • d₀) + _
          rw [hsmul, show U f (g • d₀) d₀ = 0 from hhom ⟨g, hg⟩, add_zero]
      intro d
      have h1 := hreg (Quot.mk rel d)
      have h2 : Quot.lift (fun d => U f d d₀) hwd (Quot.mk rel (Quot.mk rel d).out) =
          Quot.lift (fun d => U f d d₀) hwd (Quot.mk rel d) := by rw [Quot.out_eq]
      exact h2.symm.trans h1
    funext c
    obtain ⟨⟨hc1, hc2⟩, hc3⟩ : (c.1 ∉ S ∧ rev c.1 ∉ S) ∧ ord c.1 < ord (rev c.1) := by
      simpa only [hR, hN, Finset.mem_filter, Finset.mem_univ, true_and] using c.2
    have hrevc : rev c.1 = cls (swap c.1.out) := by
      conv_lhs => rw [← Quotient.out_eq c.1]
      rfl
    let m : M.Dart := toDart ⟨c.1, hc1⟩
    let m' : M.Dart := ⟨c.1.out.1.swap, M.symm c.1.out.2,
      fun h => hc2 (hrevc ▸ hS' (swap c.1.out) h)⟩
    have hUm : U f m m' = f c := by
      simp only [U]
      rw [Finset.sum_eq_single c]
      · rw [M.separation_rev H (d := m) (d' := m') rfl, finsum_eq_single _ (1 : H)]
        · rw [if_pos (Or.inl (by rw [Subgroup.coe_one, one_smul])), mul_one]
        · intro g hg
          rw [if_neg]
          rintro (h | h)
          · exact hg (Subtype.ext (K.free _ _ (congrArg Prod.fst h)))
          · exact hrev_ne c.1 ((hrevc.trans ((hcls (d := swap c.1.out) (e := c.1.out)).2
              ⟨g, g.2, h⟩)).trans (Quotient.out_eq c.1))
      · intro x _ hxc
        rw [M.separation_rev H (d := m) (d' := m') rfl, finsum_eq_zero_of_forall_eq_zero,
          mul_zero]
        intro g
        rw [if_neg]
        rintro (h | h)
        · refine hxc (Subtype.ext ?_)
          rw [← Quotient.out_eq x.1, ← Quotient.out_eq c.1]
          exact ((hcls (d := c.1.out) (e := x.1.out)).2 ⟨g, g.2, h⟩).symm
        · have e : x.1 = rev c.1 := by
            rw [hrevc, ← Quotient.out_eq x.1]
            exact ((hcls (d := swap c.1.out) (e := x.1.out)).2 ⟨g, g.2, h⟩).symm
          have hx : ord x.1 < ord (rev x.1) := (Finset.mem_filter.1 x.2).2
          rw [e, hrev_rev] at hx
          exact hx.asymm hc3
      · simp
    rw [← hUm, hUadd f m d₀ m', hzero, zero_add, Pi.zero_apply]
    have h3 := hUadd f m' d₀ m'
    rw [hself, hzero, zero_add] at h3
    exact h3.symm
  have := Fintype.ofFinite (Quot rel)
  have hle : R.card ≤ Group.rank H + Nat.card (Quot rel) := by
    have h := Fintype.card_le_of_injective Φ hΦ
    simp only [Fintype.card_prod, Fintype.card_fun, ZMod.card, Fintype.card_coe, ← pow_add,
      hgens, ← Nat.card_eq_fintype_card (α := Quot rel)] at h
    exact (Nat.pow_le_pow_iff_right one_lt_two).1 h
  have hD := Set.ncard_add_ncard_compl S
  omega

/-- There is a normal subgroup of finite index moving no side to one of its successors. -/
theorem exists_subgroup_avoiding [Group.ResiduallyFinite G] :
    ∃ H : Subgroup G, H.Normal ∧ H.FiniteIndex ∧
      ∀ (d : M.Dart), ∀ h ∈ H, M.next d ≠ h • d ∧ M.next (M.next d) ≠ h • d := by
  let bad : Set G := {g | ∃ x : orbitRel.Quotient G M.Arrow, ∃ d : M.Dart, d.1 = x.out.1 ∧
    (M.next d = g • d ∨ M.next (M.next d) = g • d)}
  have hbad1 : (1 : G) ∉ bad := by
    rintro ⟨x, d, -, h | h⟩ <;> rw [one_smul] at h
    · exact M.next_ne d h
    · exact M.next_next_ne d h
  have hbad : bad.Finite := by
    have hsub : bad ⊆ ⋃ x : orbitRel.Quotient G M.Arrow, {g | ∃ d : M.Dart, d.1 = x.out.1 ∧
        M.next d = g • d} ∪ {g | ∃ d : M.Dart, d.1 = x.out.1 ∧ M.next (M.next d) = g • d} := by
      rintro g ⟨x, d, hd, h | h⟩
      · exact Set.mem_iUnion.2 ⟨x, Or.inl ⟨d, hd, h⟩⟩
      · exact Set.mem_iUnion.2 ⟨x, Or.inr ⟨d, hd, h⟩⟩
    refine (Set.finite_iUnion fun x => ?_).subset hsub
    have key : ∀ (φ : M.Dart → M.Dart) (p : V × V),
        {g : G | ∃ d : M.Dart, d.1 = p ∧ φ d = g • d}.Subsingleton := by
      rintro φ p g ⟨d, hd, hg⟩ k ⟨e, he, hk⟩
      obtain rfl : d = e := Subtype.ext (hd.trans he.symm)
      have : (k⁻¹ * g) • d.1.1 = d.1.1 := by
        rw [mul_smul, inv_smul_eq_iff]
        exact congrArg (fun z : M.Dart => z.1.1) (hg.symm.trans hk)
      exact (inv_mul_eq_one.1 (K.free _ _ this)).symm
    exact (key _ _).finite.union (key _ _).finite
  have havoid : ∀ s : Set G, s.Finite → (1 : G) ∉ s →
      ∃ H : Subgroup G, H.Normal ∧ H.FiniteIndex ∧ ∀ g ∈ s, g ∉ H := by
    intro s hs
    induction s, hs using Set.Finite.induction_on with
    | empty => exact fun _ => ⟨⊤, inferInstance, inferInstance, fun g hg => hg.elim⟩
    | @insert a t ha _ ih =>
      intro h1
      obtain ⟨H, hn, hf, hH⟩ := ih fun h => h1 (Set.mem_insert_of_mem _ h)
      obtain ⟨J, hJ⟩ := Group.exists_finiteIndexNormalSubgroup_notMem a
        fun h => h1 (h ▸ Set.mem_insert a t)
      have := J.isFiniteIndex'
      have := J.isNormal'
      refine ⟨H ⊓ J.toSubgroup, inferInstance, inferInstance, ?_⟩
      rintro g (rfl | hg) h
      · exact hJ h.2
      · exact hH g hg h.1
  obtain ⟨H, hn, hf, hH⟩ := havoid bad hbad hbad1
  refine ⟨H, hn, hf, fun d h hh => ?_⟩
  obtain ⟨k, hk⟩ := Quotient.mk_out (s := orbitRel G M.Arrow) ⟨d.1, d.2.1⟩
  have hk' : (k • d : M.Dart).1 =
      (Quotient.mk _ (⟨d.1, d.2.1⟩ : M.Arrow) : orbitRel.Quotient G M.Arrow).out.1 :=
    congrArg (fun z : M.Arrow => z.1) hk
  have hmem : k * h * k⁻¹ ∈ H := hn.conj_mem h hh k
  refine ⟨fun e => hH _ ⟨_, k • d, hk', Or.inl ?_⟩ hmem,
    fun e => hH _ ⟨_, k • d, hk', Or.inr ?_⟩ hmem⟩
  · rw [M.next_smul, e, mul_smul, mul_smul, inv_smul_smul]
  · rw [M.next_smul, M.next_smul, e, mul_smul, mul_smul, inv_smul_smul]

/-- An unlinked family has at most `6 r + 4 F` orbits of arrows. -/
theorem numArrows_le [Infinite V] [Group.FG G] [Group.ResiduallyFinite G]
    (htor : ∀ g : G, g ^ 2 = 1 → g = 1) :
    M.numArrows ≤ 6 * Group.rank G + 4 * Nat.card (orbitRel.Quotient G V) := by
  obtain ⟨H, hn, hf, hH⟩ := M.exists_subgroup_avoiding
  have h := M.card_arrowOrbits_le H htor hH
  rw [card_orbits_subgroup H M.arrow_free, card_orbits_subgroup H K.free] at h
  have hr := Subgroup.rank_le_index_mul_rank H
  refine Nat.le_of_mul_le_mul_left ?_
    (Nat.pos_of_ne_zero (Subgroup.FiniteIndex.index_ne_zero (H := H)))
  calc H.index * M.numArrows ≤ 6 * Group.rank H + 4 * (H.index *
      Nat.card (orbitRel.Quotient G V)) := h
    _ ≤ 6 * (H.index * Group.rank G) + 4 * (H.index * Nat.card (orbitRel.Quotient G V)) := by
      omega
    _ = _ := by ring

end Family

end LowDimensionalTopology.Lerf.Chords
