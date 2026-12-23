import Canon.Lemmas.InvariantTheory.AlternatingTrace
import Canon.Lemmas.Skein.GraphResolution.Cycles
import Canon.Lemmas.Skein.GraphThetaCoupon

/-!
# Relations between loops in the skein algebra of graphs

A graph with one source and one sink at the base point, joined by `n` edges, is an alternating sum
of trace monomials in the loops. Two such graphs can also be resolved at the sink of the first and
the source of the second, so the alternating sums multiply by multiplying the elements along the
permutations. It follows that the loops satisfy the relations of traces of `n`-by-`n` matrices of
determinant one.

## Main results

* `Skein.GraphSkeinAlgebra.of_thetaPerm`: a source and a sink joined by `n` edges.
* `Skein.GraphSkeinAlgebra.altTrace_loop_mul`: the product of two alternating sums.
* `Skein.GraphSkeinAlgebra.altTrace_loop_const`: the relation of the determinant.
* `Skein.GraphSkeinAlgebra.altTrace_loop_eq_zero`: the vanishing on `n + 1` points.
-/

universe u v

open unitInterval FundamentalGroup InvariantTheory

open scoped Nat

noncomputable section

namespace Skein

open SikoraGraph CellMap SLnWeb

variable {n : ℕ}

/-- The two vertices of a graph with `n` numbered edges from the first vertex to the second are
an `n`-valent source and an `n`-valent sink. -/
theorem SikoraGraph.isSource_thetaPerm (τ : Equiv.Perm (Fin n)) :
    (thetaPerm τ).IsSource n false ∧ (thetaPerm τ).IsSink n true :=
  ⟨⟨by simp [thetaPerm, Set.ncard_univ], fun _ h ↦ Bool.noConfusion h⟩,
    ⟨by simp [thetaPerm, Set.ncard_univ], fun _ h ↦ Bool.noConfusion h⟩⟩

/-- A graph with `n` numbered edges from a vertex to another has only `n`-valent sources and
sinks. -/
theorem SikoraGraph.isGn_thetaPerm (τ : Equiv.Perm (Fin n)) : (thetaPerm τ).IsGn n := fun v ↦ by
  cases v
  exacts [Or.inl (isSource_thetaPerm τ).1, Or.inr (isSource_thetaPerm τ).2]

/-- The square of a sign in a ring is one. -/
theorem intCast_units_mul_self {A : Type*} [CommRing A] (a : ℤˣ) :
    ((a : ℤ) : A) * ((a : ℤ) : A) = 1 := by
  rw [← Int.cast_mul, Int.units_coe_mul_self, Int.cast_one]

/-- A sign in a ring is cancelled by a second factor equal to it. -/
theorem intCast_units_mul_cancel {A : Type*} [CommRing A] (a b : ℤˣ) :
    ((b : ℤ) : A) * (((a * b : ℤˣ) : ℤ) : A) = ((a : ℤ) : A) := by
  rw [Units.val_mul, Int.cast_mul, mul_left_comm, intCast_units_mul_self, mul_one]

namespace GraphSkeinAlgebra

variable {X : Type u} [TopologicalSpace X] {x₀ : X} [PathConnectedSpace X]
  (R : Type v) [CommRing R]

/-- **A source and a sink at the base point joined by `n` edges** is the alternating sum of trace
monomials of their elements, up to the sign of the numbering. -/
theorem of_thetaPerm (ρ : Equiv.Perm (Fin n)) (hD : (thetaPerm ρ).IsGn n)
    (p : Fin n → Path x₀ x₀) :
    of X R n (Quot.mk _ (GraphRep.atBase (thetaPerm ρ) hD p Empty.elim)) =
      ((Equiv.Perm.sign ρ : ℤ) : GraphSkeinAlgebra X R n) *
        altTrace (fun g : Concat X x₀ ↦ of X R n (loopGraph n g)) (loopGraph_mul_comm R)
          fun i ↦ Concat.mk (p i) := by
  classical
  let f := GraphRep.atBase (thetaPerm ρ) hD p Empty.elim
  have : IsEmpty (thetaPerm ρ).L := inferInstanceAs (IsEmpty Empty)
  let _ : Fintype (thetaPerm ρ).E := inferInstanceAs (Fintype (Fin n))
  have key : ∀ τ : Equiv.Perm (Fin n), ∃ g : GraphRep X n,
      (ofMap f.graph f.map).IsRegluing {false, true}
        ((ofMap f.graph f.map).couponJoins n τ false true) g.graph g.map ∧
      of X R n (Quot.mk _ g) = permTrace (fun g : Concat X x₀ ↦ of X R n (loopGraph n g))
        (loopGraph_mul_comm R) (τ * ρ) fun i ↦ Concat.mk (p i) := by
    intro τ
    obtain ⟨h1, h2, h3, h4⟩ := couponJoins_spec (ofMap f.graph f.map) τ
      (isSource_thetaPerm ρ).1 (isSource_thetaPerm ρ).2 Bool.false_ne_true
    obtain ⟨D, ⟨S⟩, hGn⟩ := Regluing.exists_of_join f.graph {false, true}
      ((ofMap f.graph f.map).couponJoins n τ false true) h1 h2
      (fun x y h ↦ ⟨Set.mem_insert_of_mem _ h.1, h.2.1 ▸ Set.mem_insert _ _⟩) h3 h4
    obtain ⟨m, hV, hE, hL⟩ := S.exists_map f.map x₀ fun _ _ ↦ rfl
    refine ⟨⟨D, hGn n hD, m⟩, S.isRegluing f.map m hV hE hL, ?_⟩
    refine of_regluing_perm R S (fun u ↦ by cases u; exacts [Or.inl rfl, Or.inr rfl])
      (τ * ρ) (fun e e' ↦ ?_) p (hGn n hD) m
      fun e t ↦ hE e t
    constructor
    · rintro ⟨-, -, i, hi, hi'⟩
      obtain rfl : ρ e = i := Fin.ext (Nat.add_right_cancel hi)
      exact Fin.ext (Nat.add_right_cancel hi')
    · rintro rfl
      exact ⟨rfl, rfl, ρ e, rfl, rfl⟩
  choose g hg hv using key
  refine (of_base_eq_sum R (⟨f, false, true, Bool.false_ne_true, (isSource_thetaPerm ρ).1,
    (isSource_thetaPerm ρ).2, rfl, g, hg⟩ : SkeinFamily X n)).trans ?_
  simp only [hv, altTrace, Finset.mul_sum]
  refine Fintype.sum_equiv (Equiv.mulRight ρ) _ _ fun τ ↦ ?_
  rw [Equiv.coe_mulRight, map_mul, ← mul_assoc]
  congr 1
  exact (intCast_units_mul_cancel (A := GraphSkeinAlgebra X R n) _ _).symm

/-- A source and a sink at the base point joined by `n` edges with the same number at both ends. -/
theorem of_theta (hD : (theta n).IsGn n) (p : Fin n → Path x₀ x₀) :
    of X R n (Quot.mk _ (GraphRep.atBase (theta n) hD p Empty.elim)) =
      altTrace (fun g : Concat X x₀ ↦ of X R n (loopGraph n g)) (loopGraph_mul_comm R)
        fun i ↦ Concat.mk (p i) := by
  let ψ : SikoraGraph.Iso (thetaPerm (1 : Equiv.Perm (Fin n))) (theta n) :=
    ⟨Equiv.refl _, Equiv.refl _, Equiv.refl _, fun _ ↦ rfl, fun _ ↦ rfl, fun h ↦ by
      rcases h with ⟨e, b⟩
      cases b <;> rfl⟩
  have h := of_thetaPerm R 1 (isGn_thetaPerm 1) p
  rw [map_one, Units.val_one, Int.cast_one, one_mul] at h
  exact (congrArg (of X R n) (GraphRep.mk_atBase_eq (hD := hD) (hD' := isGn_thetaPerm 1)
    (q := Empty.elim) (q' := Empty.elim) ψ (fun _ ↦ 1) (fun _ ↦ 1)
    (fun e ↦ by rw [one_mul, inv_one, mul_one]; rfl) fun l ↦ l.elim).symm).trans h

/-- **Two sources and sinks joined through a coupon**: the product of two alternating sums. -/
theorem altTrace_loop_mul (g g' : Fin n → Concat X x₀) :
    altTrace (fun g : Concat X x₀ ↦ of X R n (loopGraph n g)) (loopGraph_mul_comm R) g *
        altTrace (fun g : Concat X x₀ ↦ of X R n (loopGraph n g)) (loopGraph_mul_comm R) g' =
      ∑ τ : Equiv.Perm (Fin n),
        altTrace (fun g : Concat X x₀ ↦ of X R n (loopGraph n g)) (loopGraph_mul_comm R)
          fun i ↦ g i * g' (τ i) := by
  obtain ⟨c, hloop⟩ := exists_curveClass_eq x₀
  have hT : (theta n).IsGn n := (GraphRep.theta n x₀).isGn
  let p : Fin n ⊕ Fin n → Path x₀ x₀ := Sum.elim (fun i ↦ loopRep (g i)) fun i ↦ loopRep (g' i)
  let f := GraphRep.atBase ((theta n).sum (theta n)) (hT.sum hT) p
    (Sum.elim Empty.elim Empty.elim)
  have hprod : of X R n (Quot.mk _ f) =
      altTrace (fun g : Concat X x₀ ↦ of X R n (loopGraph n g)) (loopGraph_mul_comm R) g *
        altTrace (fun g : Concat X x₀ ↦ of X R n (loopGraph n g)) (loopGraph_mul_comm R) g' := by
    refine (congrArg (fun r ↦ of X R n (Quot.mk _ r)) (GraphRep.union_atBase hT hT
      (fun i ↦ loopRep (g i)) Empty.elim (fun i ↦ loopRep (g' i)) Empty.elim)).symm.trans ?_
    refine ((of_union R _ _).trans
      (congrArg₂ (· * ·) (of_theta R hT _) (of_theta R hT _))).trans ?_
    simp only [concatMk_loopRep]
  have hw : f.graph.IsSource n (Sum.inr false) := isSource_sum_inr
    ⟨by simp [theta, Set.ncard_univ], fun _ h ↦ Bool.noConfusion h⟩
  have hv : f.graph.IsSink n (Sum.inl true) := isSink_sum_inl
    ⟨by simp [theta, Set.ncard_univ], fun _ h ↦ Bool.noConfusion h⟩
  have key : ∀ τ : Equiv.Perm (Fin n), ∃ r : GraphRep X n,
      (ofMap f.graph f.map).IsRegluing {Sum.inr false, Sum.inl true}
        ((ofMap f.graph f.map).couponJoins n τ (Sum.inr false) (Sum.inl true)) r.graph r.map ∧
      of X R n (Quot.mk _ r) = ((Equiv.Perm.sign τ : ℤ) : GraphSkeinAlgebra X R n) *
        altTrace (fun g : Concat X x₀ ↦ of X R n (loopGraph n g)) (loopGraph_mul_comm R)
          fun i ↦ g i * g' (τ i) := by
    intro τ
    obtain ⟨vert, strand, param, loop, hpar, hloop', hne, hcov, hinj, heqv, hjoin, hsrc, htgt⟩ :=
      exists_regluing_theta_sum τ
    let S : Regluing f.graph (thetaPerm τ) {Sum.inr false, Sum.inl true}
        (fun e e' ↦ ∃ i, e = .inl i ∧ e' = .inr (τ i)) :=
      ⟨vert, strand, param, loop, fun e ↦ (hpar e).1, fun e ↦ (hpar e).2, hloop', hne, hcov, hinj,
        heqv, hjoin, hsrc, htgt, fun e h ↦ ?_, fun e h ↦ ?_⟩
    rotate_left
    · rcases e with i | j
      · rcases h with h | h
        · exact absurd h Sum.inl_ne_inr
        · exact Bool.noConfusion (Sum.inl_injective h)
      · exact ⟨.inl (τ.symm j), _, rfl, congrArg Sum.inr (τ.apply_symm_apply j).symm⟩
    · rcases e with i | j
      · exact ⟨.inr (τ i), i, rfl, rfl⟩
      · rcases h with h | h
        · exact Bool.noConfusion (Sum.inr_injective h)
        · exact absurd h Sum.inr_ne_inl
    obtain ⟨m, hV, hE, hL⟩ := S.exists_map f.map x₀ fun u _ ↦ by rcases u with _ | _ <;> rfl
    have hV' : ∀ v, m ((thetaPerm τ).vertex v) = x₀ := fun v ↦ (hV v).trans (by
      rcases (S.vert v).1 with _ | _ <;> rfl)
    let q : Fin n → Path x₀ x₀ := fun a ↦
      { toFun := fun t ↦ m ((thetaPerm τ).cellPoint (.inl a) t)
        continuous_toFun := m.continuous.comp (continuous_cellPoint _)
        source' := (congrArg m (Quot.sound (Glue.src (D := thetaPerm τ) a))).trans (hV' _)
        target' := (congrArg m (Quot.sound (Glue.tgt (D := thetaPerm τ) a))).trans (hV' _) }
    have hq : ∀ i, Concat.mk (q i) = g i * g' (τ i) := by
      intro i
      obtain ⟨a, ha, h0, -, hi⟩ := hsrc (.inl i)
        fun h ↦ h.elim Sum.inl_ne_inr fun h' ↦ Bool.noConfusion (Sum.inl_injective h')
      obtain rfl : a = i := Fin.ext (Nat.add_right_cancel hi)
      obtain ⟨hs, hmid⟩ := hjoin _ _ ⟨a, rfl, rfl⟩
      have ha' : strand (.inr (τ a)) = .inl a := hs.symm.trans ha
      obtain ⟨-, -, h1, -⟩ := htgt (.inr (τ a))
        fun h ↦ h.elim (fun h' ↦ Bool.noConfusion (Sum.inr_injective h')) Sum.inr_ne_inl
      replace hmid : param (.inl a) 1 = param (.inr (τ a)) 0 := by
        rcases hmid with h | ⟨h, -⟩
        · exact h
        · rw [ha] at h
          exact absurd h (by simp)
      have hpiece : ∀ e, strand e = .inl a →
          potential c (q a).toContinuousMap (param e 0) * Concat.mk (p e) =
            potential c (q a).toContinuousMap (param e 1) := fun e he ↦ by
        have h : (q a).toContinuousMap.comp ⟨param e, (hpar e).2⟩ = (p e).toContinuousMap :=
          ContinuousMap.ext fun t ↦
            show m ((thetaPerm τ).cellPoint (.inl a) (param e t)) = p e t from
              he ▸ hE e t
        rw [← hloop, ← h]
        exact potential_mul_curveClass_comp c (q a).toContinuousMap ⟨param e, (hpar e).2⟩
      have h := hpiece (.inr (τ a)) ha'
      rw [← hmid, ← hpiece (.inl a) ha, h0, potential_zero, one_mul, h1, potential_one,
        hloop] at h
      exact h.symm.trans (congrArg₂ (· * ·) (concatMk_loopRep _) (concatMk_loopRep _))
    refine ⟨⟨thetaPerm τ, isGn_thetaPerm τ, m⟩, ?_, ?_⟩
    · have hJ : (ofMap f.graph f.map).couponJoins n τ (Sum.inr false) (Sum.inl true) =
          fun e e' ↦ ∃ i, e = .inl i ∧ e' = .inr (τ i) := by
        funext e e'
        refine propext ⟨?_, ?_⟩
        · rintro ⟨he, he', i, hi, hi'⟩
          rcases e with a | a
          · rcases e' with b | b
            · exact absurd he' Sum.inl_ne_inr
            · obtain rfl : a = i := Fin.ext (Nat.add_right_cancel hi)
              exact ⟨a, rfl, congrArg Sum.inr (Fin.ext (Nat.add_right_cancel hi'))⟩
          · exact absurd he Sum.inr_ne_inl
        · rintro ⟨i, rfl, rfl⟩
          exact ⟨rfl, rfl, i, rfl, rfl⟩
      rw [hJ]
      exact S.isRegluing f.map m hV hE hL
    · have hm : GraphRep.mk (thetaPerm τ) (isGn_thetaPerm τ) m =
          GraphRep.atBase (thetaPerm τ) (isGn_thetaPerm (n := n) τ) q Empty.elim := by
        refine congrArg (GraphRep.mk _ _) (ContinuousMap.ext fun x ↦ ?_)
        induction x using Quot.ind with
        | mk a =>
          rcases a with v | ⟨e, t⟩ | ⟨l, t⟩
          · exact hV' v
          · rfl
          · exact l.elim
      rw [hm, of_thetaPerm]
      simp only [hq]
  choose r hr hval using key
  rw [← hprod]
  refine (of_base_eq_sum R (⟨f, Sum.inr false, Sum.inl true, Sum.inr_ne_inl, hw, hv, rfl, r, hr⟩ :
    SkeinFamily X n)).trans (Finset.sum_congr rfl fun τ _ ↦ ?_)
  rw [hval, ← mul_assoc]
  rw [show ((Equiv.Perm.sign τ : ℤ) : GraphSkeinAlgebra X R n) * (Equiv.Perm.sign τ : ℤ) = 1 from
    intCast_units_mul_self (A := GraphSkeinAlgebra X R n) _, one_mul]

/-- **The relation of the determinant**: the alternating sum at equal elements is `n!`. -/
theorem altTrace_loop_const (g : Concat X x₀) :
    altTrace (fun g : Concat X x₀ ↦ of X R n (loopGraph n g)) (loopGraph_mul_comm R)
      (fun _ : Fin n ↦ g) = (n ! : GraphSkeinAlgebra X R n) := by
  have hT : (theta n).IsGn n := (GraphRep.theta n x₀).isGn
  have h : (Quot.mk _ (GraphRep.atBase (theta n) hT (fun _ ↦ loopRep g) Empty.elim) : GraphIn X n) =
      Quot.mk _ (GraphRep.atBase (theta n) hT (fun _ ↦ loopRep 1) Empty.elim) :=
    GraphRep.mk_atBase_eq (SikoraGraph.Iso.refl _) (fun v ↦ bif v then 1 else g) (fun _ ↦ 1)
      (fun _ ↦ by
        rw [concatMk_loopRep, concatMk_loopRep]
        show g = g * 1 * 1⁻¹
        rw [inv_one, mul_one, mul_one])
      fun l ↦ l.elim
  have h' := congrArg (of X R n) h
  replace h' := (of_theta R hT _).symm.trans (h'.trans (of_theta R hT _))
  simp only [concatMk_loopRep] at h'
  rw [h', altTrace_one _ _ (N := n) (of_loopGraph_one R x₀) n le_rfl, Nat.descFactorial_self]

/-- **The fundamental trace relation**: the alternating sum of trace monomials on `n + 1` points
vanishes. -/
theorem altTrace_loop_eq_zero (hn : 0 < n) (hunit : IsUnit ((n - 1)! : R))
    (s : Fin (n + 1) → Concat X x₀) :
    altTrace (fun g : Concat X x₀ ↦ of X R n (loopGraph n g)) (loopGraph_mul_comm R) s = 0 := by
  rw [altTrace_relabel _ _ (finSuccEquiv n).symm]
  refine altTrace_eq_zero_of_mul _ _ hn (of_loopGraph_one R x₀) ?_ (altTrace_loop_mul R) _
  rw [← map_natCast (algebraMap R (GraphSkeinAlgebra X R n))]
  exact hunit.map _

/-- The fundamental trace relation over a field of characteristic zero, written out. -/
theorem sum_sign_permTrace_loop_eq_zero (K : Type v) [Field K] [CharZero K] (hn : 0 < n)
    (s : Fin (n + 1) → Concat X x₀) :
    ∑ π : Equiv.Perm (Fin (n + 1)), ((Equiv.Perm.sign π : ℤ) : GraphSkeinAlgebra X K n) *
      permTrace (fun g : Concat X x₀ ↦ of X K n (loopGraph n g)) (loopGraph_mul_comm K) π s = 0 :=
  altTrace_loop_eq_zero K hn (IsUnit.mk0 _ (Nat.cast_ne_zero.2 (Nat.factorial_ne_zero _))) s

end GraphSkeinAlgebra

end Skein
