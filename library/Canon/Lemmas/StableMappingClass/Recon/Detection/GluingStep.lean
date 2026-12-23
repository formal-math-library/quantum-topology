/-
One join of a gluing pattern, contracted.
-/
import Canon.Lemmas.StableMappingClass.Recon.Detection.GluingCompose
import Mathlib.Logic.Equiv.Fintype

/-!
# Contracting one join of a gluing pattern

Curves glued along a pattern are glued along one of the joins first and along the others after
it.  So the pattern is the composite of patterns with at most one join and one with fewer joins.

## Main results

* `StableMappingClass.Recon.sum_eq_add_two_mul_ncard`: the marked points of at most one join.
* `StableMappingClass.Recon.two_lt_of_isGluingPattern`: one join of stable curves gives a stable
  curve.
* `StableMappingClass.Recon.exists_contraction`: a join contracted.
-/

open Function Set StableMappingClass.Moduli

noncomputable section

namespace StableMappingClass.Recon

variable {g n : ℕ} {ι : Type} [Fintype ι] {gs ns : ι → ℕ}
  {joins : Set (Sym2 (Σ v, Fin (ns v)))} {leg : Fin n → Σ v, Fin (ns v)}

/-- A pattern with at most one join: the marked points are the legs and two for the join. -/
theorem sum_eq_add_two_mul_ncard (h : IsGluingPattern gs ns g n joins leg)
    (h1 : joins.ncard ≤ 1) : ∑ v, ns v = n + 2 * joins.ncard := by
  classical
  rcases Nat.eq_zero_or_pos joins.ncard with h0 | h0
  · have hJ : joins = ∅ := (ncard_eq_zero (toFinite _)).1 h0
    have := Fintype.card_of_bijective (f := leg)
      ⟨h.injective_leg, fun p => (h.covers p).resolve_right (by simp [hJ])⟩
    simpa [h0] using this.symm
  · obtain ⟨z, hJ⟩ := ncard_eq_one.1 (le_antisymm h1 h0)
    induction z using Sym2.ind with | _ p q => ?_
    have hne : p ≠ q := fun e => h.not_isDiag _ (hJ ▸ mem_singleton _) (Sym2.mk_isDiag_iff.2 e)
    have hp : ∀ j b, leg j ≠ cond b q p := fun j b e =>
      h.leg_notMem j _ (hJ ▸ mem_singleton _) (by cases b <;> simp [e])
    have hb : Bijective (Sum.elim leg fun b => cond b q p) := by
      refine ⟨h.injective_leg.sumElim (fun b c e => ?_) hp, fun x => ?_⟩
      · cases b <;> cases c <;> simp_all [Ne.symm hne]
      · rcases h.covers x with ⟨j, rfl⟩ | ⟨z, hz, hx⟩
        · exact ⟨.inl j, rfl⟩
        · rw [hJ, mem_singleton_iff] at hz
          subst hz
          rcases Sym2.mem_iff.1 hx with rfl | rfl
          exacts [⟨.inr false, rfl⟩, ⟨.inr true, rfl⟩]
    have := Fintype.card_of_bijective hb
    simp only [Fintype.card_sum, Fintype.card_fin, Fintype.card_bool, Fintype.card_sigma] at this
    omega

/-- Stable curves glued along at most one join give a stable curve. -/
theorem two_lt_of_isGluingPattern (h : IsGluingPattern gs ns g n joins leg)
    (h1 : joins.ncard ≤ 1) (hs : ∀ v, 2 < 2 * gs v + ns v) : 2 < 2 * g + n := by
  have := h.nonempty
  have h3 : Fintype.card ι * 3 ≤ ∑ v, (2 * gs v + ns v) :=
    Finset.card_nsmul_le_sum Finset.univ (fun v => 2 * gs v + ns v) 3 fun v _ => hs v
  rw [Finset.sum_add_distrib, ← Finset.mul_sum] at h3
  have := sum_eq_add_two_mul_ncard h h1
  have := h.genus_eq
  have : 0 < Fintype.card ι := Fintype.card_pos
  omega

open scoped Classical in
/-- **The groups of a contraction**: where only the ends of one join share a group, each group
is glued along that join alone. -/
theorem isGluingPattern_fibre (h : IsGluingPattern gs ns g n joins leg)
    {P Q : Σ v, Fin (ns v)} (hz : s(P, Q) ∈ joins) {κ : Type} [DecidableEq κ] (φ : ι → κ)
    (hsurj : Surjective φ)
    (hφ : ∀ v w, φ v = φ w → v ≠ w → v = P.1 ∧ w = Q.1 ∨ v = Q.1 ∧ w = P.1)
    (hPQ : φ P.1 = φ Q.1) (k : κ) :
    IsGluingPattern (fun i : {v // φ v = k} => gs (Equiv.sigmaFiberEquiv φ ⟨k, i⟩))
      (fun i => ns (Equiv.sigmaFiberEquiv φ ⟨k, i⟩))
      ((∑ i : {v // φ v = k}, gs (Equiv.sigmaFiberEquiv φ ⟨k, i⟩)) +
        (Sym2.map (liftLabel ns (Equiv.sigmaFiberEquiv φ) k) ⁻¹' {s(P, Q)}).ncard + 1 -
          Fintype.card {v // φ v = k}) _
      (Sym2.map (liftLabel ns (Equiv.sigmaFiberEquiv φ) k) ⁻¹' {s(P, Q)})
      (fun a => ((Fintype.equivFin {x // ∀ y ∈ Sym2.map
        (liftLabel ns (Equiv.sigmaFiberEquiv φ) k) ⁻¹' {s(P, Q)}, x ∉ y}).symm a).1) := by
  let β : (Σ k, {v // φ v = k}) ≃ ι := Equiv.sigmaFiberEquiv φ
  let J := fun k => Sym2.map (liftLabel ns β k) ⁻¹' {s(P, Q)}
  have hlift : ∀ k, Injective (liftLabel ns β k) := fun k => by
    rintro ⟨⟨v, hv⟩, a⟩ ⟨⟨w, hw⟩, b⟩ e
    obtain ⟨rfl, e'⟩ := Sigma.mk.inj_iff.1 (show (⟨v, a⟩ : Σ v, Fin (ns v)) = ⟨w, b⟩ from e)
    rw [eq_of_heq e']
  have hμ : Nonempty {v // φ v = k} := by
    obtain ⟨v, hv⟩ := hsurj k
    exact ⟨⟨v, hv⟩⟩
  refine ⟨hμ, fun a b e => (Fintype.equivFin _).symm.injective (Subtype.ext e),
    fun y hy hd => h.not_isDiag _ hz ((mem_singleton_iff.1 hy) ▸ ?_),
    fun y hy y' hy' _ _ _ => Sym2.map.injective (hlift k) (Eq.trans hy hy'.symm),
    fun j y hy => ((Fintype.equivFin {x // ∀ y ∈ J k, x ∉ y}).symm j).2 y hy,
    fun p => ?_, fun v w => ?_, ?_⟩
  · exact (Sym2.isDiag_map (hlift k)).2 hd
  · by_cases hp : ∀ y ∈ J k, p ∉ y
    · exact Or.inl ⟨Fintype.equivFin _ ⟨p, hp⟩, by simp⟩
    · push Not at hp
      exact Or.inr hp
  · by_cases hvw : v = w
    · exact hvw ▸ .refl _
    · obtain ⟨v, hv⟩ := v
      obtain ⟨w, hw⟩ := w
      rcases hφ v w (hv.trans hw.symm) fun e => hvw (Subtype.ext e) with
        ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · exact .rel _ _ ⟨s(⟨⟨P.1, hv⟩, P.2⟩, ⟨⟨Q.1, hw⟩, Q.2⟩), rfl, _, Sym2.mem_mk_left _ _, _,
          Sym2.mem_mk_right _ _, rfl, rfl⟩
      · exact .rel _ _ ⟨s(⟨⟨P.1, hw⟩, P.2⟩, ⟨⟨Q.1, hv⟩, Q.2⟩), rfl, _, Sym2.mem_mk_right _ _, _,
          Sym2.mem_mk_left _ _, rfl, rfl⟩
  · refine Nat.sub_add_cancel ?_ |>.symm
    by_cases hs : Subsingleton {v // φ v = k}
    · have := Fintype.card_le_one_iff_subsingleton.2 hs
      omega
    · obtain ⟨⟨v, hv⟩, ⟨w, hw⟩, hvw⟩ := not_subsingleton_iff_nontrivial.1 hs
      have hk : φ P.1 = k := by
        rcases hφ v w (hv.trans hw.symm) fun e => hvw (Subtype.ext e) with
          ⟨rfl, -⟩ | ⟨-, rfl⟩ <;> assumption
      have : 0 < (Sym2.map (liftLabel ns (Equiv.sigmaFiberEquiv φ) k) ⁻¹' {s(P, Q)}).ncard :=
        (ncard_pos (toFinite _)).2
          ⟨s(⟨⟨P.1, hk⟩, P.2⟩, ⟨⟨Q.1, hPQ.symm.trans hk⟩, Q.2⟩), rfl⟩
      have h2 : Fintype.card {v // φ v = k} ≤ 2 := (Fintype.card_le_of_injective
        (fun u : {v // φ v = k} => decide (u.1 = P.1)) fun u u' e => ?_).trans_eq Fintype.card_bool
      · omega
      · simp only [decide_eq_decide] at e
        by_contra hu
        have := hφ u.1 u'.1 (u.2.trans u'.2.symm) fun e => hu (Subtype.ext e)
        grind

/-- **A join is contracted**: the pattern is the composite of patterns with at most one join and
one with a join less. -/
theorem exists_contraction (h : IsGluingPattern gs ns g n joins leg) (hne : joins.Nonempty) :
    ∃ (κ : Type) (_ : Fintype κ) (μ : κ → Type) (_ : ∀ k, Fintype (μ k)) (β : (Σ k, μ k) ≃ ι)
      (ls ms : κ → ℕ) (J' : Set (Sym2 (Σ k, Fin (ms k)))) (L' : Fin n → Σ k, Fin (ms k))
      (J : ∀ k, Set (Sym2 (Σ i : μ k, Fin (ns (β ⟨k, i⟩)))))
      (L : ∀ k, Fin (ms k) → Σ i : μ k, Fin (ns (β ⟨k, i⟩))),
      IsGluingPattern ls ms g n J' L' ∧
      (∀ k, IsGluingPattern (fun i => gs (β ⟨k, i⟩)) (fun i => ns (β ⟨k, i⟩)) (ls k) (ms k)
        (J k) (L k) ∧ (J k).ncard ≤ 1) ∧
      J'.ncard < joins.ncard ∧
      (⋃ k, Sym2.map (liftLabel ns β k) '' J k) ∪ Sym2.map (stageLabel β L) '' J' = joins ∧
      stageLabel β L ∘ L' = leg := by
  classical
  obtain ⟨z, hz⟩ := hne
  induction z using Sym2.ind with | _ P Q => ?_
  let φ : ι → range fun v => if v = Q.1 then P.1 else v := rangeFactorization _
  let μ := fun k => {v // φ v = k}
  let β : (Σ k, μ k) ≃ ι := Equiv.sigmaFiberEquiv φ
  have hφ : ∀ v w, φ v = φ w → v ≠ w → v = P.1 ∧ w = Q.1 ∨ v = Q.1 ∧ w = P.1 := by
    intro v w e hvw
    replace e := congrArg Subtype.val e
    simp only [φ, rangeFactorization_coe] at e
    split_ifs at e with hv hw hw <;> simp_all
  have hPQ : φ P.1 = φ Q.1 := Subtype.ext (by simp [φ, rangeFactorization_coe])
  have hlift : ∀ k, Injective (liftLabel ns β k) := fun k => by
    rintro ⟨⟨v, hv⟩, a⟩ ⟨⟨w, hw⟩, b⟩ e
    obtain ⟨rfl, e'⟩ := Sigma.mk.inj_iff.1 (show (⟨v, a⟩ : Σ v, Fin (ns v)) = ⟨w, b⟩ from e)
    rw [eq_of_heq e']
  -- the groups
  let J := fun k => Sym2.map (liftLabel ns β k) ⁻¹' {s(P, Q)}
  let L := fun k => fun a => ((Fintype.equivFin {x // ∀ y ∈ J k, x ∉ y}).symm a).1
  let ls := fun k => (∑ i : μ k, gs (β ⟨k, i⟩)) + (J k).ncard + 1 - Fintype.card (μ k)
  have hJ1 : ∀ k, (J k).ncard ≤ 1 := fun k => (ncard_le_one (toFinite _)).2 fun a ha b hb =>
    Sym2.map.injective (hlift k) (Eq.trans ha hb.symm)
  have hJk : ∀ k, φ P.1 = k → (J k).Nonempty := fun k hk =>
    ⟨s(⟨⟨P.1, hk⟩, P.2⟩, ⟨⟨Q.1, hPQ.symm.trans hk⟩, Q.2⟩), rfl⟩
  have hin : ∀ k, IsGluingPattern (fun i : μ k => gs (β ⟨k, i⟩))
      (fun i => ns (β ⟨k, i⟩)) (ls k) _ (J k) (L k) :=
    isGluingPattern_fibre h hz φ rangeFactorization_surjective hφ hPQ
  let T := stageLabel (μ := μ) β L
  have hT : Injective T := by
    rintro ⟨k, a⟩ ⟨l, b⟩ e
    have hk : ((L k a).1.1 : ι) = (L l b).1.1 := congrArg Sigma.fst e
    obtain rfl : k = l := (L k a).1.2.symm.trans ((congrArg φ hk).trans (L l b).1.2)
    exact congrArg (Sigma.mk k) ((hin k).injective_leg (hlift k e))
  have hrange : ∀ x, x ∈ range T ↔ x ∉ s(P, Q) := by
    intro x
    constructor
    · rintro ⟨⟨k, a⟩, rfl⟩ hx
      obtain ⟨y, hy⟩ := hJk k (by
        have hv : φ (T ⟨k, a⟩).1 = k := (L k a).1.2
        rcases Sym2.mem_iff.1 hx with e | e <;> rw [e] at hv
        exacts [hv, hPQ.trans hv])
      refine (hin k).leg_notMem a y hy ?_
      obtain ⟨b, hb, e⟩ := Sym2.mem_map.1 ((mem_singleton_iff.1 hy).symm ▸ hx)
      exact hlift k e ▸ hb
    · intro hx
      rcases (hin (φ x.1)).covers ⟨⟨x.1, rfl⟩, x.2⟩ with ⟨a, ha⟩ | ⟨y, hy, hm⟩
      · exact ⟨⟨φ x.1, a⟩, congrArg (liftLabel ns β (φ x.1)) ha⟩
      · exact absurd ((mem_singleton_iff.1 hy) ▸ Sym2.mem_map.2 ⟨_, hm, rfl⟩) hx
  have hjoin : ∀ y ∈ joins, y ≠ s(P, Q) → ∃ y', Sym2.map T y' = y := by
    intro y hy hne
    induction y using Sym2.ind with | _ A B => ?_
    obtain ⟨a, rfl⟩ := (hrange A).2 fun hA => hne (h.disjoint _ hy _ hz A (by simp) hA)
    obtain ⟨b, rfl⟩ := (hrange B).2 fun hB => hne (h.disjoint _ hy _ hz B (by simp) hB)
    exact ⟨s(a, b), rfl⟩
  choose L' hL' using fun j => (hrange (leg j)).2 (h.leg_notMem j _ hz)
  let J' := Sym2.map T ⁻¹' joins
  have hJ' : Sym2.map T '' J' = joins \ {s(P, Q)} := by
    refine Subset.antisymm ?_ fun y hy => ?_
    · rintro _ ⟨y, hy, rfl⟩
      refine ⟨hy, fun e => ?_⟩
      obtain ⟨a, -, ha⟩ := Sym2.mem_map.1 (show P ∈ Sym2.map T y by
        rw [mem_singleton_iff.1 e]; exact Sym2.mem_mk_left _ _)
      exact (hrange P).1 ⟨a, ha⟩ (Sym2.mem_mk_left _ _)
    · obtain ⟨y', rfl⟩ := hjoin y hy.1 hy.2
      exact ⟨y', hy.1, rfl⟩
  have hcard : J'.ncard + 1 = joins.ncard := by
    rw [← ncard_image_of_injective _ (Sym2.map.injective hT), hJ', ncard_sdiff_singleton_add_one hz]
  have hsum : ∑ k, (J k).ncard = 1 := by
    rw [Finset.sum_eq_single (φ P.1) (fun k _ hk => ?_) (by simp)]
    · exact le_antisymm (hJ1 _) ((ncard_pos (toFinite _)).2 (hJk _ rfl))
    · refine (ncard_eq_zero (toFinite _)).2 (eq_empty_of_forall_notMem fun y hy => hk ?_)
      obtain ⟨a, -, ha⟩ := Sym2.mem_map.1 (show P ∈ Sym2.map (liftLabel ns β k) y by
        rw [mem_singleton_iff.1 hy]; exact Sym2.mem_mk_left _ _)
      exact a.1.2.symm.trans (congrArg (fun p => φ p.1) ha)
  refine ⟨_, inferInstance, μ, inferInstance, β, ls, _, J', L', J, L, ?_,
    fun k => ⟨hin k, hJ1 k⟩, by omega, ?_, funext hL'⟩
  · refine ⟨⟨φ P.1⟩, fun a b e => h.injective_leg (by rw [← hL', ← hL', e]),
      fun y hy hd => h.not_isDiag _ hy ((Sym2.isDiag_map hT).2 hd),
      fun y hy y' hy' p hp hp' => Sym2.map.injective hT (h.disjoint _ hy _ hy' (T p)
        (Sym2.mem_map.2 ⟨p, hp, rfl⟩) (Sym2.mem_map.2 ⟨p, hp', rfl⟩)),
      fun j y hy hm => h.leg_notMem j _ hy (Sym2.mem_map.2 ⟨_, hm, hL' j⟩),
      fun p => ?_, fun k l => ?_, ?_⟩
    · rcases h.covers (T p) with ⟨j, hj⟩ | ⟨y, hy, hp⟩
      · exact Or.inl ⟨j, hT ((hL' j).trans hj)⟩
      · obtain ⟨y', rfl⟩ := hjoin y hy fun e => (hrange (T p)).1 ⟨p, rfl⟩ (e ▸ hp)
        obtain ⟨p', hp', e⟩ := Sym2.mem_map.1 hp
        exact Or.inr ⟨y', hy, hT e ▸ hp'⟩
    · obtain ⟨v, rfl⟩ := rangeFactorization_surjective k
      obtain ⟨w, rfl⟩ := rangeFactorization_surjective l
      show Relation.EqvGen _ (φ v) (φ w)
      induction h.connected v w with
      | rel a b hab =>
        obtain ⟨y, hy, p, hp, q, hq, rfl, rfl⟩ := hab
        by_cases hyz : y = s(P, Q)
        · subst hyz
          rcases Sym2.mem_iff.1 hp with rfl | rfl <;> rcases Sym2.mem_iff.1 hq with rfl | rfl
          exacts [.refl _, hPQ ▸ .refl _, hPQ ▸ .refl _, .refl _]
        · obtain ⟨y', rfl⟩ := hjoin y hy hyz
          obtain ⟨p', hp', rfl⟩ := Sym2.mem_map.1 hp
          obtain ⟨q', hq', rfl⟩ := Sym2.mem_map.1 hq
          exact .rel _ _ ⟨y', hy, p', hp', q', hq', (L p'.1 p'.2).1.2.symm,
            (L q'.1 q'.2).1.2.symm⟩
      | refl a => exact .refl _
      | symm _ _ _ ih => exact ih.symm
      | trans _ _ _ _ _ ih ih' => exact ih.trans _ _ _ ih'
    · have hall := Finset.sum_congr (rfl : (Finset.univ : Finset _) = _) fun k _ => (hin k).genus_eq
      simp only [Finset.sum_add_distrib, hsum, Finset.sum_const, Finset.card_univ, smul_eq_mul,
        mul_one] at hall
      rw [← Fintype.sum_sigma' (fun k (i : μ k) => gs (β ⟨k, i⟩)), ← Fintype.card_sigma,
        Fintype.card_congr β, Equiv.sum_comp β gs] at hall
      have := h.genus_eq
      omega
  · rw [hJ']
    refine Subset.antisymm ?_ fun y hy => ?_
    · rintro _ (hy | ⟨hy, -⟩)
      · obtain ⟨k, y', hy', rfl⟩ := mem_iUnion.1 hy
        rw [mem_singleton_iff.1 hy']
        exact hz
      · exact hy
    · by_cases hyz : y = s(P, Q)
      · obtain ⟨y', hy'⟩ := hJk _ rfl
        exact Or.inl (mem_iUnion.2 ⟨φ P.1, y', hy', (mem_singleton_iff.1 hy').trans hyz.symm⟩)
      · exact Or.inr ⟨hy, hyz⟩

end StableMappingClass.Recon
