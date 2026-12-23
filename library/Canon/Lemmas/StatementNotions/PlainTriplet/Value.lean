/-
The contraction of trisection data with functions and the algebra of a finite group.
-/
import Canon.Lemmas.HandleCalculus.CCC.BracketBasis
import Canon.Lemmas.StatementNotions.PlainTriplet.Bicharacter

/-!
# The contraction as a sum over the group

The first two colours carry the functions on a finite group `G`, paired by a bicharacter of a
commutative subgroup, and the third the group algebra, paired with either by evaluation.  The
contraction of a datum is the average over an element of `G` for each curve of the third colour
of a sum over an element of the subgroup for each crossing of the first two colours.

## Main results

* `StatementNotions.PlainTriplet.contraction_eq_sum`.
-/

open Coalgebra WithConv HopfAlgebra Trisection Module

noncomputable section

namespace StatementNotions.PlainTriplet

open HandleCalculus HandleCalculus.PlainPairings
open Trisection.Code (signMap)

variable {G K : Type} [Group G] [Fintype G] [DecidableEq G] [CommGroup K] [Fintype K]
  [DecidableEq K] {χ : K → K → ℂ}

variable (G) in
/-- The indicators of the group elements form a basis of the functions. -/
def funBasis : Basis G ℂ (FunAlg G) :=
  (MonoidAlgebra.basis G ℂ).dualBasis.map (Hopf.Dual.linearEquiv ℂ (GroupAlg G)).symm

omit [Group G] in
theorem funBasis_single (x g : G) :
    funBasis G x (MonoidAlgebra.single g 1) = if g = x then 1 else 0 := by
  rw [funBasis, Basis.map_apply, Hopf.Dual.linearEquiv_symm_apply, Basis.dualBasis_apply,
    ← MonoidAlgebra.basis_apply, Basis.repr_self, Finsupp.single_apply]

omit [Group G] in
theorem coord_funBasis (x : G) :
    (funBasis G).coord x = Hopf.Dual.eval ℂ (GroupAlg G) (MonoidAlgebra.single x 1) := by
  refine (funBasis G).ext fun y => ?_
  rw [Basis.coord_apply, Basis.repr_self, Finsupp.single_apply, Hopf.Dual.eval_apply,
    funBasis_single]
  simp [eq_comm]

omit [DecidableEq G] in
/-- A convolution product of evaluations is the evaluation at the product. -/
theorem prod_eval {X : Type*} (l : List X) (w : X → GroupAlg G) :
    (l.map fun x => toConv (Hopf.Dual.eval ℂ (GroupAlg G) (w x))).prod =
      toConv (Hopf.Dual.eval ℂ (GroupAlg G) (l.map w).prod) := by
  induction l with
  | nil => exact (Hopf.Dual.toConv_eval_one ℂ (GroupAlg G)).symm
  | cons x l ih => rw [List.map_cons, List.prod_cons, ih, Hopf.Dual.toConv_eval_mul, List.map_cons,
      List.prod_cons]

omit [DecidableEq G] in
/-- The values of forms along curves at the average. -/
theorem curvesValue_average {g : ℕ} {X : Type*} [Fintype X] {L : Fin g → List X}
    (hL : (List.ofFn L).flatten.Nodup ∧ ∀ x, x ∈ (List.ofFn L).flatten) (o : X → Fin g)
    (ho : ∀ i, ∀ x ∈ L i, o x = i) (h : X → WithConv (GroupAlg G →ₗ[ℂ] ℂ)) :
    ∏ i, ((L i).map h).prod (average G) = ((Fintype.card G : ℂ)⁻¹) ^ g *
      ∑ s : Fin g → G, ∏ x, h x (MonoidAlgebra.single (s (o x)) 1) := by
  classical
  have hs : ∀ (l : List (WithConv (GroupAlg G →ₗ[ℂ] ℂ))) (g : G),
      l.prod (MonoidAlgebra.single g 1) =
        (l.map fun f => f (MonoidAlgebra.single g 1)).prod := fun l g => by
    induction l with
    | nil => simp [LinearMap.convOne_def]
    | cons f l ih => simp [List.prod_cons, ← ih, LinearMap.convMul_apply]
  simp only [average, map_smul, map_sum, hs, List.map_map, smul_eq_mul,
    Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ, Fintype.card_fin]
  rw [Fintype.prod_sum]
  refine congrArg _ (Finset.sum_congr rfl fun s _ => ?_)
  have e : (Finset.univ : Finset X) = (List.ofFn L).flatten.toFinset :=
    (Finset.eq_univ_of_forall fun x => List.mem_toFinset.2 (hL.2 x)).symm
  rw [e, List.prod_toFinset _ hL.1, List.map_flatten, List.prod_flatten, List.map_map,
    List.map_ofFn, List.prod_ofFn]
  refine Finset.prod_congr rfl fun i _ => congrArg List.prod (List.map_congr_left fun x hx => ?_)
  rw [ho i x hx]
  rfl

omit [Fintype G] [DecidableEq G] in
theorem signMap_single (σ : ℤˣ) (g : G) : signMap ℂ σ (MonoidAlgebra.single g (1 : ℂ)) =
    MonoidAlgebra.single (g ^ (σ : ℤ)) 1 := by
  rcases Int.units_eq_one_or σ with rfl | rfl <;> simp [signMap]

omit [DecidableEq G] in
theorem signMap_apply (σ : ℤˣ) (f : FunAlg G) (g : G) :
    signMap ℂ σ f (MonoidAlgebra.single g 1) = f (MonoidAlgebra.single (g ^ (σ : ℤ)) 1) := by
  rcases Int.units_eq_one_or σ with rfl | rfl
  · simp [signMap]
  · have h : signMap ℂ (-1) f = antipode ℂ f := by simp [signMap]
    rw [h]
    exact (Hopf.Dual.antipode_apply ℂ (GroupAlg G) f _).trans (by simp)

omit [DecidableEq K] in
/-- **The contraction as a sum over the group.** -/
theorem contraction_eq_sum {g : ℕ} (D : Code g) (ι : K →* G)
    (o : Fin D.numBC ⊕ Fin D.numCA → Fin g) (ho : ∀ i, ∀ x ∈ D.curveC i, o x = i) :
    D.stateSum (pairing ι χ) (evalLast G) (evalFirst G) (delta G) (delta G) (average G) =
      ((Fintype.card G : ℂ)⁻¹) ^ g * ∑ s : Fin g → G, ∑ v : Fin D.numAB → K,
        (if ∀ i, ((D.curveA i).map (Sum.elim (fun x => ι (v x) ^ (D.signAB x : ℤ))
            fun z => s (o (Sum.inr z)) ^ (D.signCA z : ℤ))).prod = 1 then 1 else 0) *
          ∏ i, delta G ((D.curveB i).map (Sum.elim (fun x => idem ι χ (v x))
            fun y => MonoidAlgebra.single (s (o (Sum.inl y)) ^ (D.signBC y : ℤ)) 1)).prod := by
  rw [contraction_eq_sum_basis (pairing ι χ) (evalLast G) (evalFirst G) (delta G) (delta G)
    (average G) D (funBasis G) (funBasis G) (MonoidAlgebra.basis G ℂ)]
  let ev : GroupAlg G → Dual ℂ (FunAlg G) := Hopf.Dual.eval ℂ (GroupAlg G)
  -- the first colour
  have hA : ∀ (a : Fin D.numAB → G) (c : Fin D.numCA → G),
      ∏ i, ((D.curveA i).map (Sum.elim (fun x => toConv ((funBasis G).coord (a x)))
        fun z => toConv (evalFirst G (signMap ℂ (D.signCA z)
          (MonoidAlgebra.basis G ℂ (c z)))))).prod (delta G) =
        if ∀ i, ((D.curveA i).map (Sum.elim a fun z => c z ^ (D.signCA z : ℤ))).prod = 1
          then 1 else 0 := by
    intro a c
    have e : ∀ x, Sum.elim (fun x => toConv ((funBasis G).coord (a x)))
        (fun z => toConv (evalFirst G (signMap ℂ (D.signCA z) (MonoidAlgebra.basis G ℂ (c z)))))
          x = toConv (ev (MonoidAlgebra.single
            (Sum.elim a (fun z => c z ^ (D.signCA z : ℤ)) x) 1)) := by
      rintro (x | z)
      · simp [coord_funBasis, ev]
      · simp only [Sum.elim_inr, MonoidAlgebra.basis_apply, signMap_single]
        rfl
    have hw : ∀ l : List G, (l.map fun x => MonoidAlgebra.single x (1 : ℂ)).prod =
        MonoidAlgebra.single l.prod 1 := fun l => by
      induction l with
      | nil => rfl
      | cons x l ih => simp [ih, MonoidAlgebra.single_mul_single]
    have e' : ∀ i, ((D.curveA i).map (Sum.elim (fun x => toConv ((funBasis G).coord (a x)))
        fun z => toConv (evalFirst G (signMap ℂ (D.signCA z)
          (MonoidAlgebra.basis G ℂ (c z)))))).prod (delta G) =
        if ((D.curveA i).map (Sum.elim a fun z => c z ^ (D.signCA z : ℤ))).prod = 1
          then 1 else 0 := fun i => by
      rw [List.map_congr_left fun x _ => e x, prod_eval]
      refine Eq.trans (congrArg (delta G) ?_) (delta_single _)
      rw [← hw, List.map_map]
      rfl
    rw [Finset.prod_congr rfl fun i _ => e' i, Fintype.prod_boole]
    congr
  -- the third colour
  have hC : ∀ (b : Fin D.numBC → G) (c : Fin D.numCA → G),
      ∏ i, ((D.curveC i).map (Sum.elim (fun y => toConv (evalLast G (signMap ℂ (D.signBC y)
        (funBasis G (b y))))) fun z => toConv ((MonoidAlgebra.basis G ℂ).coord (c z)))).prod
          (average G) = ((Fintype.card G : ℂ)⁻¹) ^ g * ∑ s : Fin g → G,
            if (fun y => s (o (Sum.inl y)) ^ (D.signBC y : ℤ)) = b ∧
              (fun z => s (o (Sum.inr z))) = c then 1 else 0 := by
    intro b c
    rw [curvesValue_average D.curveC_once o ho]
    refine congrArg _ (Finset.sum_congr rfl fun s _ => ?_)
    have e1 : ∀ y, evalLast G (signMap ℂ (D.signBC y) (funBasis G (b y)))
        (MonoidAlgebra.single (s (o (Sum.inl y))) 1) =
          if s (o (Sum.inl y)) ^ (D.signBC y : ℤ) = b y then 1 else 0 := fun y => by
      rw [evalLast_apply, signMap_apply, funBasis_single]
    have e2 : ∀ z, (MonoidAlgebra.basis G ℂ).coord (c z)
        (MonoidAlgebra.single (s (o (Sum.inr z))) 1) =
          if s (o (Sum.inr z)) = c z then 1 else 0 := fun z => by
      rw [← MonoidAlgebra.basis_apply, Basis.coord_apply, Basis.repr_self, Finsupp.single_apply]
    rw [Fintype.prod_sum_type]
    simp only [Sum.elim_inl, Sum.elim_inr, e1, e2, Fintype.prod_boole, funext_iff, ite_and]
    split_ifs <;> simp
  -- the second colour
  have hB : ∀ (a : Fin D.numAB → G) (b : Fin D.numBC → G),
      ∏ i, ((D.curveB i).map (Sum.elim (fun x => toConv (pairing ι χ (signMap ℂ (D.signAB x)
        (funBasis G (a x))))) fun y => toConv ((funBasis G).coord (b y)))).prod (delta G) =
        ∑ v : Fin D.numAB → K, (if (fun x => ι (v x) ^ (D.signAB x : ℤ)) = a then 1 else 0) *
          ∏ i, delta G ((D.curveB i).map (Sum.elim (fun x => idem ι χ (v x))
            fun y => MonoidAlgebra.single (b y) 1)).prod := by
    intro a b
    let F := ((curvesForm D.curveB D.curveB_once (delta G)).domDomCongr
      (Equiv.sumComm _ _)).currySum fun y => ev (MonoidAlgebra.single (b y) 1)
    have hF : ∀ u : Fin D.numAB → Dual ℂ (FunAlg G), F u = ∏ i, ((D.curveB i).map (Sum.elim
        (fun x => toConv (u x)) fun y => toConv ((funBasis G).coord (b y)))).prod (delta G) := by
      intro u
      simp only [F, MultilinearMap.currySum_apply', MultilinearMap.domDomCongr_apply,
        Equiv.sumComm_apply]
      rw [curvesForm_apply]
      refine Finset.prod_congr rfl fun i _ => congrArg
        (fun l : List (WithConv (FunAlg G →ₗ[ℂ] ℂ)) => l.prod.ofConv (delta G))
        (List.map_congr_left fun x _ => ?_)
      rcases x with x | y
      · rfl
      · simp [coord_funBasis, ev]
    have hP : ∀ x, pairing ι χ (signMap ℂ (D.signAB x) (funBasis G (a x))) =
        ∑ v, (if ι v ^ (D.signAB x : ℤ) = a x then (1 : ℂ) else 0) • ev (idem ι χ v) := fun x => by
      refine LinearMap.ext fun f => ?_
      rw [pairing_apply, LinearMap.sum_apply]
      refine Finset.sum_congr rfl fun v _ => ?_
      rw [signMap_apply, funBasis_single]
      rfl
    rw [← hF, funext hP, MultilinearMap.map_sum]
    refine Finset.sum_congr rfl fun v _ => ?_
    rw [MultilinearMap.map_smul_univ, Fintype.prod_boole, hF, smul_eq_mul]
    refine congrArg₂ (· * ·) ?_ (Finset.prod_congr rfl fun i _ => ?_)
    · simp only [funext_iff]
      congr
    · refine Eq.trans (congrArg (fun l : List (WithConv (FunAlg G →ₗ[ℂ] ℂ)) =>
        l.prod.ofConv (delta G)) (List.map_congr_left fun x _ => ?_))
        (congrArg (fun h : WithConv (FunAlg G →ₗ[ℂ] ℂ) => h.ofConv (delta G)) (prod_eval _
          (Sum.elim (fun x => idem ι χ (v x)) fun y => MonoidAlgebra.single (b y) 1)))
      rcases x with x | y
      · rfl
      · simp [coord_funBasis]
  -- the indices of the third colour are those of the group elements
  simp only [hA, hB, hC]
  let bs : (Fin g → G) → Fin D.numBC → G := fun s y => s (o (Sum.inl y)) ^ (D.signBC y : ℤ)
  let cs : (Fin g → G) → Fin D.numCA → G := fun s z => s (o (Sum.inr z))
  have hsum : ∀ f : (Fin D.numBC → G) → (Fin D.numCA → G) → ℂ,
      ∑ b, ∑ c, f b c * (((Fintype.card G : ℂ)⁻¹) ^ g * ∑ s : Fin g → G,
        if bs s = b ∧ cs s = c then 1 else 0) =
          ((Fintype.card G : ℂ)⁻¹) ^ g * ∑ s, f (bs s) (cs s) := fun f => by
    simp only [mul_left_comm _ (((Fintype.card G : ℂ)⁻¹) ^ g), ← Finset.mul_sum]
    refine congrArg _ ?_
    simp only [Finset.mul_sum]
    rw [Finset.sum_congr rfl fun b _ => Finset.sum_comm, Finset.sum_comm]
    exact Finset.sum_congr rfl fun s _ => by simp [ite_and]
  refine Eq.trans (Finset.sum_congr rfl fun a _ => hsum fun b c => _) ?_
  rw [← Finset.mul_sum, Finset.sum_comm]
  refine congrArg _ (Finset.sum_congr rfl fun s _ => ?_)
  simp only [Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun v _ => ?_
  rw [Finset.sum_eq_single fun x => ι (v x) ^ (D.signAB x : ℤ)]
  · rw [if_pos rfl, one_mul]
  · intro a _ ha
    rw [if_neg ha.symm, zero_mul, mul_zero]
  · exact fun h => absurd (Finset.mem_univ _) h

end StatementNotions.PlainTriplet

end
