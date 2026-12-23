import Canon.Lemmas.QuantumGroup.Positivity.Configuration.DividedDifference
import Canon.Lemmas.QuantumGroup.Positivity.Configuration.Expressions
import Mathlib.Algebra.BigOperators.Field
import Mathlib.Algebra.BigOperators.Pi
import Mathlib.RingTheory.Adjoin.Polynomial.Basic

/-!
# Summing over the nodes and over the groups

The sum over the choices at the nodes of an expression divided by the node weights is an
expression in the classes of the groups, by the divided difference at one node after another from
the last, and the sum over the lines of the groups of such an expression divided by the group
weights is a polynomial in the parameters.

## Main results

* `HodgeRiemann.Configuration.IsValid.exists_sum_pick_eq`
* `HodgeRiemann.Configuration.exists_sum_group_eq`
-/

open Finset Polynomial

namespace HodgeRiemann.Configuration

variable {X V : Type} [Fintype X] [DecidableEq X] [DecidableEq V] {c : Configuration X V} {k : ℕ}

/-- The weights of a node at a choice. -/
noncomputable def nodeWeight (r : Fin c.numNodes) (pick : Fin c.numNodes → X) :
    MvPolynomial (c.Param k) ℝ :=
  ∏ a ∈ c.kernel pick r \ c.lowSet pick (c.low r), (c.coord k (pick r) - c.coord k a)

/-- The weights of a group at a line. -/
noncomputable def groupWeight (g : Fin c.numGroups) (x : X) : MvPolynomial (c.Param k) ℝ :=
  ∏ s ∈ (c.span g).erase x,
    if c.isDual g then c.coord k x - c.coord k s else c.coord k s - c.coord k x

/-- Parameters of different coordinates are different in any ring the parameters embed in. -/
theorem injective_coord {L : Type*} [CommRing L] {ι : MvPolynomial (c.Param k) ℝ →+* L}
    (hι : Function.Injective ι) : Function.Injective fun x : X => ι (c.coord k x) :=
  hι.comp (MvPolynomial.X_injective.comp Sum.inl_injective)

section Pick

variable {L : Type*} [Field L] {ι : MvPolynomial (c.Param k) ℝ →+* L} (hι : Function.Injective ι)
  (hc : c.IsValid) {p₀ : Fin c.numNodes → X}
  (hp₀ : ∀ r, p₀ r ∈ c.upSet p₀ (c.nodeBlock r) (c.up r) \ c.lowSet p₀ (c.low r))

include hι hc hp₀

/-- One node: the weighted sum over the coordinates left for it is an expression of its stage. -/
theorem exists_sum_update_eq (r : Fin c.numNodes) {F : c.Choice → MvPolynomial (c.Param k) ℝ}
    (hF : F ∈ c.exprs k ((r : ℕ) + 1)) :
    ∃ G ∈ c.exprs k r, ∀ d : c.Choice, c.IsPickBelow r d.2 →
      ∑ a ∈ c.upSet d.2 (c.nodeBlock r) (c.up r) \ c.lowSet d.2 (c.low r),
          ι (F (d.1, Function.update d.2 r a)) / ι (nodeWeight r (Function.update d.2 r a)) =
        ι (G d) := by
  classical
  obtain ⟨P, hP⟩ := hc.exists_eq_eval_of_mem_exprs r hF
  obtain ⟨T, hT, hTd⟩ := hc.exists_stepPoly hp₀ (k := k) r
  refine ⟨((P %ₘ T).coeff (T.natDegree - 1) : c.exprs k r), Subtype.coe_prop _, fun d hd => ?_⟩
  set s := c.upSet d.2 (c.nodeBlock r) (c.up r) \ c.lowSet d.2 (c.low r) with hs
  have hdeg : T.natDegree = s.card := by
    rw [← hT.natDegree_map (c.evalAt k _ d).toRingHom, hTd d hd, Lagrange.natDegree_nodal]
  have hv : Set.InjOn (fun x => ι (c.coord k x)) s := (injective_coord hι).injOn
  have hN : T.map (ι.comp (c.evalAt k _ d).toRingHom) =
      Lagrange.nodal s fun x => ι (c.coord k x) := by
    rw [← Polynomial.map_map, hTd d hd]
    simp [Lagrange.nodal, Polynomial.map_prod, hs]
  have key := QuantumGroup.Positivity.sum_eval_map_div_prod_sub
    (ι.comp (c.evalAt k _ d).toRingHom) hv hT hN P
  rw [hdeg]
  refine Eq.trans ?_ key
  refine sum_congr rfl fun a ha => ?_
  have hagree : ∀ t : Fin c.numNodes, (t : ℕ) < r → Function.update d.2 r a t = d.2 t :=
    fun t ht => Function.update_of_ne (fun e => by simp [e] at ht) _ _
  have hlow : c.lowSet (Function.update d.2 r a) (c.low r) = c.lowSet d.2 (c.low r) :=
    c.lowSet_congr fun u hu t ht => hagree t (lt_of_le_of_lt ht (c.low_lt r u hu))
  have hup : c.upSet (Function.update d.2 r a) (c.nodeBlock r) (c.up r) =
      c.upSet d.2 (c.nodeBlock r) (c.up r) :=
    c.upSet_congr _ fun u hu t ht => hagree t (lt_of_le_of_lt ht (c.up_lt r u hu))
  have hd' : c.IsPickBelow ((r : ℕ) + 1) (Function.update d.2 r a) := fun t ht => by
    rcases (Nat.lt_succ_iff.1 ht).lt_or_eq with htr | htr
    · exact hd.congr (fun u hu => (hagree u hu).symm) t htr
    · obtain rfl : t = r := Fin.ext htr
      rw [Function.update_self, hup, hlow]
      exact ha
  have hev : c.evalAt k r (d.1, Function.update d.2 r a) = c.evalAt k r d :=
    AlgHom.ext fun G => apply_eq_of_mem_exprs G.2 rfl hagree
  congr 1
  · rw [hP _ hd', hev]
    simp only [Function.update_self]
    rw [← Polynomial.map_map, Polynomial.eval_map_apply]
  · rw [nodeWeight, kernel_eq, hup, hlow, Function.update_self, ← erase_sdiff_comm, map_prod]
    exact prod_congr rfl fun b _ => map_sub _ _ _

/-- **The sum over the nodes.** The weighted sum over all choices at the nodes of an expression
is an expression in the classes of the groups alone. -/
theorem IsValid.exists_sum_pick_eq {F : c.Choice → MvPolynomial (c.Param k) ℝ}
    (hF : F ∈ c.exprs k c.numNodes) [DecidablePred fun q : Fin c.numNodes → X =>
      ∀ r, q r ∈ c.upSet q (c.nodeBlock r) (c.up r) \ c.lowSet q (c.low r)] :
    ∃ G ∈ c.exprs k 0, ∀ f : Fin c.numGroups → X,
      ∑ q ∈ univ.filter (fun q : Fin c.numNodes → X =>
          ∀ r, q r ∈ c.upSet q (c.nodeBlock r) (c.up r) \ c.lowSet q (c.low r)),
        ι (F (f, q)) / ι (∏ r, nodeWeight r q) = ι (G (f, p₀)) := by
  classical
  let V' : ℕ → Finset (Fin c.numNodes → X) := fun n => univ.filter fun q =>
    c.IsPickBelow n q ∧ ∀ r : Fin c.numNodes, n ≤ r → q r = p₀ r
  let W : ℕ → (Fin c.numNodes → X) → MvPolynomial (c.Param k) ℝ := fun n q =>
    ∏ r ∈ univ.filter (fun r : Fin c.numNodes => (r : ℕ) < n), nodeWeight r q
  have key : ∀ n ≤ c.numNodes, ∀ F ∈ c.exprs k n, ∃ G ∈ c.exprs k 0, ∀ f : Fin c.numGroups → X,
      ∑ q ∈ V' n, ι (F (f, q)) / ι (W n q) = ι (G (f, p₀)) := by
    intro n
    induction n with
    | zero =>
      refine fun _ F hF => ⟨F, hF, fun f => ?_⟩
      have hV : V' 0 = {p₀} := by
        ext q
        simp only [V', mem_filter, mem_univ, true_and, mem_singleton]
        exact ⟨fun h => funext fun r => h.2 r (Nat.zero_le _),
          fun h => ⟨fun r hr => absurd hr (Nat.not_lt_zero _), fun r _ => by rw [h]⟩⟩
      rw [hV, sum_singleton]
      simp [W]
    | succ n ih =>
      intro hn F hF
      let r : Fin c.numNodes := ⟨n, hn⟩
      obtain ⟨F', hF', hFd⟩ := exists_sum_update_eq hι hc hp₀ r hF
      obtain ⟨G, hG, hGd⟩ := ih (Nat.le_of_succ_le hn) F' hF'
      refine ⟨G, hG, fun f => ?_⟩
      rw [← hGd f]
      have hmaps : ∀ q ∈ V' (n + 1), Function.update q r (p₀ r) ∈ V' n := by
        intro q hq
        simp only [V', mem_filter, mem_univ, true_and] at hq ⊢
        refine ⟨(hq.1.mono (Nat.le_succ n)).congr fun s hs =>
          (Function.update_of_ne (fun e => by simp [e, r] at hs) _ _).symm, fun s hs => ?_⟩
        rcases eq_or_ne s r with rfl | hsr
        · exact Function.update_self ..
        · rw [Function.update_of_ne hsr]
          exact hq.2 s (Nat.lt_of_le_of_ne hs fun e => hsr (Fin.ext e.symm))
      rw [← sum_fiberwise_of_maps_to hmaps]
      refine sum_congr rfl fun q hq => ?_
      obtain ⟨hqv, hqe⟩ : c.IsPickBelow n q ∧ ∀ s : Fin c.numNodes, n ≤ s → q s = p₀ s := by
        simpa [V'] using hq
      have hagree : ∀ a, ∀ s : Fin c.numNodes, (s : ℕ) < n → Function.update q r a s = q s :=
        fun a s hs => Function.update_of_ne (fun e => by simp [e, r] at hs) _ _
      have hfib : (V' (n + 1)).filter (fun q' => Function.update q' r (p₀ r) = q) =
          (c.upSet q (c.nodeBlock r) (c.up r) \ c.lowSet q (c.low r)).image
            fun a => Function.update q r a := by
        ext q'
        simp only [mem_filter, mem_image, V', mem_univ, true_and]
        constructor
        · rintro ⟨⟨hv, -⟩, rfl⟩
          refine ⟨q' r, ?_, by simp [Function.update_idem, Function.update_eq_self]⟩
          rw [c.upSet_congr (pick' := q') _ fun u hu t ht => Function.update_of_ne
              (fun e => absurd (c.up_lt r u hu) (not_lt.2 (by rw [← e]; exact ht))) _ _,
            c.lowSet_congr (pick' := q') fun u hu t ht => Function.update_of_ne
              (fun e => absurd (c.low_lt r u hu) (not_lt.2 (by rw [← e]; exact ht))) _ _]
          exact hv r (Nat.lt_succ_self n)
        · rintro ⟨a, ha, rfl⟩
          refine ⟨⟨fun s hs => ?_, fun s hs => ?_⟩, ?_⟩
          · rcases (Nat.lt_succ_iff.1 hs).lt_or_eq with hsn | hsn
            · exact hqv.congr (fun u hu => (hagree a u hu).symm) s hsn
            · obtain rfl : s = r := Fin.ext hsn
              rw [Function.update_self,
                c.upSet_congr (pick' := q) _ fun u hu t ht =>
                  hagree a t (lt_of_le_of_lt ht (c.up_lt r u hu)),
                c.lowSet_congr (pick' := q) fun u hu t ht =>
                  hagree a t (lt_of_le_of_lt ht (c.low_lt r u hu))]
              exact ha
          · rw [Function.update_of_ne fun e => by simp [e, r] at hs]
            exact hqe s (Nat.le_of_succ_le hs)
          · rw [Function.update_idem, ← hqe r le_rfl, Function.update_eq_self]
      rw [hfib, sum_image fun a _ b _ h => by simpa using congrFun h r, ← hFd (f, q) hqv, sum_div]
      refine sum_congr rfl fun a _ => ?_
      have hW : W (n + 1) (Function.update q r a) =
          nodeWeight r (Function.update q r a) * W n q := by
        simp only [W]
        rw [show univ.filter (fun s : Fin c.numNodes => (s : ℕ) < n + 1) =
            insert r (univ.filter fun s : Fin c.numNodes => (s : ℕ) < n) by
          ext s; simp [r, Fin.ext_iff, le_iff_lt_or_eq, or_comm],
          prod_insert (by simp [r])]
        congr 1
        refine prod_congr rfl fun s hs => ?_
        replace hs : (s : ℕ) < n := (mem_filter.1 hs).2
        rw [nodeWeight, nodeWeight, hagree a s hs, c.kernel_congr s fun t ht =>
            hagree a t (lt_of_le_of_lt ht hs), c.lowSet_congr fun u hu t ht =>
              hagree a t (lt_of_le_of_lt ht ((c.low_lt s u hu).trans (show s < r from hs)))]
      rw [hW, map_mul, div_div]
  obtain ⟨G, hG, hGd⟩ := key _ le_rfl F hF
  refine ⟨G, hG, fun f => ?_⟩
  rw [← hGd f]
  refine sum_congr ?_ fun q _ => by simp [W]
  ext q
  simp only [V', mem_filter, mem_univ, true_and]
  exact ⟨fun h => ⟨fun r _ => h r, fun r hr => absurd r.isLt (not_lt.2 hr)⟩,
    fun h r => h.1 r r.isLt⟩

end Pick

/-- **The sum over the groups.** The weighted sum over the lines of the groups of an expression
in their classes is a polynomial in the parameters. -/
theorem exists_sum_group_eq {L : Type*} [Field L] {ι : MvPolynomial (c.Param k) ℝ →+* L}
    (hι : Function.Injective ι) {G : c.Choice → MvPolynomial (c.Param k) ℝ}
    (hG : G ∈ c.exprs k 0) (p₀ : Fin c.numNodes → X) :
    ∃ φ, ∑ f ∈ Fintype.piFinset c.span, ι (G (f, p₀)) / ι (∏ g, groupWeight g (f g)) = ι φ := by
  classical
  obtain ⟨P, rfl⟩ : G ∈ (MvPolynomial.aeval (R := MvPolynomial (c.Param k) ℝ)
      fun g (d : c.Choice) => c.coord k (d.1 g)).range := by
    refine Algebra.adjoin_le ?_ hG
    rintro _ (⟨s, hs, rfl⟩ | ⟨g, rfl⟩)
    · exact absurd hs (Nat.not_lt_zero _)
    · exact ⟨MvPolynomial.X g, MvPolynomial.aeval_X _ g⟩
  clear hG
  induction P using MvPolynomial.induction_on' with
  | monomial e a =>
    have hone : ∀ g, ∃ φ, ∑ x ∈ c.span g, ι (c.coord k x ^ e g) / ι (groupWeight g x) = ι φ :=
      fun g => by
      have hv : Set.InjOn (fun x => ι (c.coord k x)) (c.span g) := (injective_coord hι).injOn
      have hN : (Lagrange.nodal (c.span g) (c.coord k)).map ι =
          Lagrange.nodal (c.span g) fun x => ι (c.coord k x) := by
        simp [Lagrange.nodal, Polynomial.map_prod]
      have key := QuantumGroup.Positivity.sum_eval_map_div_prod_sub ι hv Lagrange.nodal_monic hN
        (Polynomial.X ^ e g)
      simp only [Polynomial.map_pow, Polynomial.map_X, eval_pow, eval_X] at key
      cases hd : c.isDual g
      · refine ⟨(-1) ^ ((c.span g).card - 1) *
          ((Polynomial.X ^ e g %ₘ Lagrange.nodal (c.span g) (c.coord k)).coeff
            ((c.span g).card - 1)), ?_⟩
        rw [map_mul, ← key, mul_sum]
        refine sum_congr rfl fun x hx => ?_
        have h : ι (groupWeight g x) = (-1) ^ ((c.span g).card - 1) *
            ∏ j ∈ (c.span g).erase x, (ι (c.coord k x) - ι (c.coord k j)) := by
          rw [groupWeight, map_prod, ← card_erase_of_mem hx, ← prod_const, ← prod_mul_distrib]
          exact prod_congr rfl fun j _ => by simp [hd]
        rw [h, map_pow ι (c.coord k x), div_mul_eq_div_div, map_pow, map_neg, map_one,
          div_eq_mul_inv (ι (c.coord k x) ^ e g), ← inv_pow, inv_neg, inv_one]
        ring
      · refine ⟨_, Eq.trans (sum_congr rfl fun x _ => ?_) key⟩
        simp [groupWeight, hd]
    choose φ hφ using hone
    refine ⟨a * ∏ g, φ g, ?_⟩
    rw [map_mul, map_prod]
    simp only [← hφ]
    rw [prod_univ_sum, mul_sum]
    refine sum_congr rfl fun f _ => ?_
    rw [prod_div_distrib, map_prod, ← mul_div_assoc]
    congr 1
    simp [MvPolynomial.aeval_monomial, Finsupp.prod_fintype]
  | add P Q hP hQ =>
    obtain ⟨φ, hφ⟩ := hP
    obtain ⟨ψ, hψ⟩ := hQ
    exact ⟨φ + ψ, by simp only [map_add, Pi.add_apply, add_div, sum_add_distrib, hφ, hψ]⟩

end HodgeRiemann.Configuration
