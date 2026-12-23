/-
The derivation of a state on given fields, from the master equation.
-/
import Canon.Lemmas.QuantisationTheory.BVBFV.ResidualCoboundary
import Canon.Lemmas.QuantisationTheory.BVBFV.SingleClosedState
import Canon.Lemmas.QuantisationTheory.BVBFV.Plugging.Plugging

/-!
# The derivation of the fields on a solution of the master equation

A residual variable never collapses, so a collapse past one is, up to a sign, the collapse of the
functional with this variable inserted.  If the image of `f` under `ħ² Δ + Ω` is zero, an order of
the derivation of the fields of `f` is then a finite combination of the Laplacian and of collapses
of orders of `f`; so it is regular as soon as the orders of `f` are.

## Main results

* `QuantisationTheory.BVBFV.collapseTerm_cons_residualVariable`
* `QuantisationTheory.BVBFV.isLogSum_collapseTerm_residual`
* `QuantisationTheory.BVBFV.isLogSum_orderCoefficient_fieldDerivation`
* `QuantisationTheory.BVBFV.isLogSum_orderCoefficient_fieldDerivation_state`
-/

open Function
open scoped Manifold ContDiff

set_option maxSynthPendingDepth 3

noncomputable section

namespace QuantisationTheory.BVBFV

open _root_.BVBFV FieldTheoryResults.BVBFV

attribute [local instance] emptyChartedSpace emptyIsManifold

section General

variable {n : ℕ} {M : Type} [TopologicalSpace M] [ChartedSpace (EuclideanHalfSpace (n + 1)) M]
  [IsManifold (𝓡∂ (n + 1)) ∞ M]
  {N : Type} [TopologicalSpace N] [ChartedSpace (EuclideanSpace ℝ (Fin n)) N]
  [IsManifold (𝓡 n) ∞ N] {ι : Type} {G : GaugeData n M N}

omit [IsManifold (𝓡∂ (n + 1)) ∞ M] in
/-- The derivation of the fields of a formal functional vanishes next to a form above the
dimension. -/
theorem fieldDerivationAux_eq_zero_of_degree_gt
    {f : List (G.variables ι).Point → LaurentSeries ℂ}
    (hf : f ∈ formalFunctionals (G.variables ι) (LaurentSeries ℂ)) {b : Bool}
    {I : {J : List ι // J ≠ []}} {q : ℕ} {α : sideForms n N (bif b then G.aPart else G.aPartᶜ) q}
    (hq : n < q) : ∀ pre l : List (G.variables ι).Point,
      (⟨Sum.inr (b, I, q), α⟩ : (G.variables ι).Point) ∈ pre ++ l →
      fieldDerivationAux (aPart := G.aPart) (deg := G.deg) f pre l = 0
  | _, [], _ => rfl
  | pre, x :: l, hx => by
    rw [fieldDerivationAux, fieldDerivationAux_eq_zero_of_degree_gt hf hq (pre ++ [x]) l
      (by simpa using hx), add_zero]
    refine mul_eq_zero_of_right _ (List.sum_eq_zero fun z hz => ?_)
    obtain ⟨y, hy, rfl⟩ := List.mem_map.1 hz
    by_cases hne : x = (⟨Sum.inr (b, I, q), α⟩ : (G.variables ι).Point)
    · subst hne
      obtain rfl := List.mem_singleton.1 hy
      exact apply_eq_zero_of_degree_gt hf (List.mem_append_right _ List.mem_cons_self) (by omega)
    · refine apply_eq_zero_of_degree_gt hf (b := b) (I := I) (q := q) (α := α) ?_ hq
      simp only [List.mem_append, List.mem_cons] at hx ⊢
      rcases hx with h | h | h
      exacts [Or.inl h, absurd h.symm hne, Or.inr (Or.inr h)]

variable [T2Space N] [CompactSpace N]

/-- **A regular functional vanishes on forms above the dimension.** -/
theorem eq_zero_of_isLogSum_of_degree_gt {aPart : Set N} {k : ℕ} {c : Fin k → WordKind ι}
    {oN : Manifold.Orientation (𝓡 n) N} {Φ : FieldFunction n N aPart c}
    (hΦ : IsLogSum oN c Φ) (q : Fin k → ℕ)
    (β : ∀ a, KindForms n N aPart ((c a).inDegree (q a))) {a : Fin k} (ha : n < q a) :
    Φ q β = 0 := by
  obtain ⟨ts, -, hv⟩ := hΦ
  rw [hv]
  refine List.sum_eq_zero fun z hz => ?_
  obtain ⟨t, -, rfl⟩ := List.mem_map.1 hz
  have hβ : β a = 0 := Subtype.ext (funext fun y =>
    ContinuousAlternatingMap.eq_zero_of_finrank_lt (E := EuclideanSpace ℝ (Fin n))
      (by rw [finrank_euclideanSpace_fin]; omega) _)
  have h0 : t.integrand (fun a => (c a).inDegree (q a)) β = 0 := by
    funext x y w
    show ((_ : ℝ) : ℂ) = 0
    rw [Complex.ofReal_eq_zero]
    refine wedgeValue_eq_zero_of_mem (q := q a) (List.mem_cons_of_mem _ (List.mem_ofFn.2 ⟨a, ?_⟩)) _
    refine congrArg (Sigma.mk _) ?_
    rw [hβ]
    ext u
    rfl
  rw [CornerTerm.value, h0]
  simp [configurationIntegral, configurationIntegrand]

variable (V : Interaction n M ι) (oN : Manifold.Orientation (𝓡 n) N)

omit [IsManifold (𝓡∂ (n + 1)) ∞ M] in
open Classical in
/-- **A collapse past a residual variable** is, up to the sign of this variable, the collapse of
the functional with the variable inserted. -/
theorem collapseTerm_cons_residualVariable (hn : n ≠ 0) (k' : ℕ)
    {F : List (G.variables ι).Point → StateRing}
    (hF : F ∈ formalFunctionals (G.variables ι) StateRing) (x : (Bool × ι × G.Res) × ℝ)
    (l : List (G.variables ι).Point) :
    collapseTerm V G oN k' F (residualVariable x :: l) =
      koszulSign StateRing ((G.variables ι).degree (Sum.inl x.1)) 1 *
        collapseTerm V G oN k' (insertion (residualVariable x) F) l := by
  set y : (G.variables ι).Point := residualVariable x
  rw [collapseTerm_eq_splitSum V G hn, collapseTerm_eq_splitSum V G hn, splitSum_cons,
    ← splitSum_const_mul, ← splitSum_add]
  refine splitSum_congr fun S T _ => ?_
  have hfirst : ∀ inA, ¬IsOnPart G inA (y :: S) := fun inA h => by
    obtain ⟨J, hJ⟩ := h y List.mem_cons_self
    simp [y, residualVariable, CompositeIndex.block?] at hJ
  simp only [if_neg (hfirst _), Finset.sum_const_zero, zero_add, Finset.mul_sum]
  refine Finset.sum_congr rfl fun inA _ => ?_
  split_ifs with hS
  swap
  · simp
  simp only [Finset.mul_sum]
  refine Finset.sum_congr rfl fun τ _ => Finset.sum_congr rfl fun Q hQ => ?_
  simp only [mul_left_comm _ (collapseScalar V G inA τ S Q)]
  refine congrArg (collapseScalar V G inA τ S Q * ·) ?_
  rw [← listKernelValue_const_mul, ← listKernelValue_const_mul]
  refine listKernelValue_congr fun c hc => ?_
  obtain ⟨hlen, hdeg⟩ := isOddKernel_operatorKernel V G hn oN (k' + 1) hF S
    (PowerSeries.X ^ (k' + 1) * (collapseScalar V G inA τ S Q * c.1), c.2) (by
      simp only [operatorKernel, List.mem_flatMap]
      refine ⟨inA, by cases inA <;> simp, ?_⟩
      rw [if_pos hS]
      simp only [List.mem_flatMap, Finset.mem_toList, Finset.mem_univ, true_and]
      exact ⟨k', List.mem_range.2 k'.lt_succ_self, τ, Q, hQ, List.mem_map.2 ⟨c, hc, rfl⟩⟩)
  rcases hdeg with hdeg | hdeg
  swap
  · have h1 := hdeg [] (y :: T)
    have h2 := hdeg [y] T
    simp only [List.nil_append, List.cons_append] at h1 h2
    simp [insertion, h1, h2]
  simp only at hlen hdeg
  have hswap : F (c.2 ++ y :: T) =
      koszulSign StateRing ((G.variables ι).degree y.1) ((G.variables ι).listDegree c.2) *
        F (y :: (c.2 ++ T)) := by
    obtain ⟨c₁, _ | ⟨z, _ | ⟨w, L⟩⟩⟩ := c
    · simp [GradedSpace.listDegree, koszulSign]
    · have h1 := hF.2.2 [] T z y
      simp only [List.nil_append] at h1
      simp only [List.cons_append, List.nil_append, h1, GradedSpace.listDegree, List.map_cons,
        List.map_nil, List.sum_cons, List.sum_nil, add_zero, koszulSign, mul_comm]
    · simp at hlen
  show koszulSign StateRing _ _ * F (c.2 ++ y :: T) = koszulSign StateRing _ _ * F (y :: (c.2 ++ T))
  rw [hswap, hdeg, ← mul_assoc]
  refine congrArg (· * _) ?_
  simp only [koszulSign, ← Int.cast_mul, ← Units.val_mul, ← Int.negOnePow_add]
  refine congrArg (fun u : ℤˣ => ((u : ℤ) : StateRing)) ((Int.negOnePow_eq_iff _ _).2 ?_)
  exact ⟨(G.variables ι).degree y.1 * ((G.variables ι).listDegree S - 1), by
    simp only [y, residualVariable]; ring⟩

end General

section Collapse

variable {n : ℕ} {P : PolarisedManifold n} {G : GaugeData n P.M P.N} {ι : Type} [Fintype ι]
  {V : Interaction n P.M ι} {oN : Manifold.Orientation (𝓡 n) P.N}
  (hn : n ≠ 0) (hincl : G.incl = P.incl) (heta : IsSmoothOnTwoPoints P G.eta)
  (hpart : IsClopen G.aPart)

include hn hincl heta hpart

/-- **Collapses keep regular functionals regular in the presence of residual variables.** -/
theorem isLogSum_collapseTerm_residual
    {F : List (G.variables ι).Point → LaurentSeries ℂ}
    (hF : F ∈ formalFunctionals (G.variables ι) (LaurentSeries ℂ))
    (hreg : ∀ (r : List ((Bool × ι × G.Res) × ℝ)) (k : ℕ) (c : Fin k → WordKind ι) (e : ℤ),
      IsLogSum oN c (orderCoefficient F r c e))
    (k' : ℕ) (p e : ℤ) (j : ℕ) (r : List ((Bool × ι × G.Res) × ℝ)) {k : ℕ}
    (c : Fin k → WordKind ι) :
    IsLogSum oN c fun q β => (PowerSeries.coeff j (collapseTerm V G oN k' (orderPart F p)
      (variableList r (fun i => (c i).inDegree (q i)) β))).coeff e := by
  induction r generalizing F with
  | nil =>
    exact isLogSum_collapseTerm hn hincl heta hpart hF (hreg []) k' p e j c
  | cons x r ih =>
    have h := (ih (F := insertion (residualVariable x) F) (insertion_mem hF _)
      fun r k c e => hreg (x :: r) k c e).const_mul
        (((((G.variables ι).degree (Sum.inl x.1) * 1).negOnePow : ℤˣ) : ℤ) : ℂ)
    convert h using 3 with q β
    have hsplit : variableList (deg := G.deg) (x :: r) (fun i => (c i).inDegree (q i)) β =
        residualVariable x :: variableList r (fun i => (c i).inDegree (q i)) β := rfl
    rw [hsplit, collapseTerm_cons_residualVariable V oN hn k'
        (ResidualStates.orderPart_mem hF p) x, koszulSign, ← zsmul_eq_mul, map_zsmul,
      AddMonoidAlgebra.coeff_smul, Finsupp.smul_apply, zsmul_eq_mul]
    rfl

/-- **The derivation of the fields keeps the orders of a solution of the master equation
regular**: the equation expresses it by the Laplacian and the collapses. -/
theorem isLogSum_orderCoefficient_fieldDerivation (h3 : ∀ t, 3 ≤ V.arity t)
    (hwords : HasBoundedWords V G) {f : List (G.variables ι).Point → LaurentSeries ℂ}
    (hf : f ∈ formalFunctionals (G.variables ι) (LaurentSeries ℂ)) (hlow : HasLowerOrders f)
    (hzero : IsFormalImage (masterOperator V G oN) f 0)
    (hreg : ∀ (r : List ((Bool × ι × G.Res) × ℝ)) (k : ℕ) (c : Fin k → WordKind ι) (e : ℤ),
      IsLogSum oN c (orderCoefficient f r c e))
    (r : List ((Bool × ι × G.Res) × ℝ)) {k : ℕ} (c : Fin k → WordKind ι) (e : ℤ) :
    IsLogSum oN c
      (orderCoefficient (fieldDerivation (aPart := G.aPart) (deg := G.deg) f) r c e) := by
  set s : List (Option (Bool × List ι)) :=
    List.replicate r.length none ++ List.ofFn fun a => some ((c a).1, (c a).2.1)
  set D : ℕ := ((r.map (residualVariable (n := n) (N := P.N) (aPart := G.aPart)
      (deg := G.deg))).map fun x => ((G.variables ι).degree x.1).natAbs).sum +
    ∑ a, ((compositeDegree n (c a).1 (c a).2.1.length).natAbs + n)
  obtain ⟨Ws, hfin, hWs⟩ := exists_shapes_boundaryOperator_of_wordShape oN hn h3 hwords s D
  choose low hlow using hlow
  obtain ⟨e₀, he₀⟩ := (hfin.image low).bddBelow
  set B : Finset (ℤ × ℕ) := insert (e, 0) (insert (e - 1, 0)
    (Finset.Icc e₀ (e + 1 + shapeLetters s) ×ˢ
      Finset.range ((2 * (e + 1 - e₀) + shapeLetters s).toNat + 1)))
  set L : ℤ × ℕ → FieldFunction n P.N G.aPart c := fun x q β =>
    (PowerSeries.coeff x.2 (constantCoefficient 1 2 * residualLaplacian G (orderPart f x.1)
      (variableList r (fun i => (c i).inDegree (q i)) β))).coeff (e + 1)
  set C : ℤ × ℕ → FieldFunction n P.N G.aPart c := fun x q β =>
    ∑ k' ∈ Finset.range x.2, (PowerSeries.coeff (x.2 - (k' + 1)) (collapseTerm V G oN k'
      (orderPart f x.1) (variableList r (fun i => (c i).inDegree (q i)) β))).coeff (e + 1)
  have hL : ∀ x, IsLogSum oN c (L x) := fun x => by
    have h := (isLogSum_finsetSum (oN := oN) (c := c) Finset.univ fun i _ =>
      isLogSum_finsetSum (oN := oN) (c := c) Finset.univ fun s _ =>
        (hreg (((false, i, s), 1) :: ((true, i, s), 1) :: r) k c x.1).const_mul
          ((((1 * (1 + (n : ℤ) * (1 - (G.deg s : ℤ)))).negOnePow : ℤˣ) : ℤ) : ℂ)).const_mul
      (if x.2 = 0 ∧ e + 1 = 2 + x.1 then 1 else 0)
    convert h using 3 with q β
    simp only [L, residualLaplacian, Finset.mul_sum, map_sum, AddMonoidAlgebra.coeff_sum,
      Finset.sum_apply', koszulSign, orderPart, unit_mul_constantCoefficient,
      constantCoefficient_mul, coeff_coeff_constantCoefficient, one_mul]
    refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun s _ => ?_
    split_ifs
    · rw [one_mul]
      rfl
    · rw [zero_mul]
  have hC : ∀ x, IsLogSum oN c (C x) := fun x => isLogSum_finsetSum _
    fun k' _ => isLogSum_collapseTerm_residual hn hincl heta hpart hf hreg k'
      x.1 (e + 1) (x.2 - (k' + 1)) r c
  set a : ℂ := (-1) ^ (n + 1) * Complex.I
  have hsum := (isLogSum_finsetSum B fun x _ => (hL x).add (hC x))
  suffices heq : ∀ q β, orderCoefficient (fieldDerivation (aPart := G.aPart) (deg := G.deg) f)
      r c e q β = -a⁻¹ * ∑ x ∈ B, (L x q β + C x q β) by
    rw [show orderCoefficient (fieldDerivation (aPart := G.aPart) (deg := G.deg) f) r c e = _ from
      funext fun q => funext fun β => heq q β]
    exact hsum.const_mul _
  intro q β
  set m : List (G.variables ι).Point := variableList r (fun i => (c i).inDegree (q i)) β
  by_cases hq : ∃ i, n < q i
  · obtain ⟨i, hi⟩ := hq
    rw [show ∑ x ∈ B, (L x q β + C x q β) = 0 from
      eq_zero_of_isLogSum_of_degree_gt hsum q β hi, mul_zero]
    refine congrArg (HahnSeries.coeff · e) (fieldDerivationAux_eq_zero_of_degree_gt hf
      (b := (c i).1) (I := (c i).2) (α := β i) hi [] m ?_)
    exact List.mem_append_right _ (List.mem_append_right _ (List.mem_ofFn.2 ⟨i, rfl⟩))
  push Not at hq
  have hshape : wordShape m = s := by
    simp [m, s, wordShape, variableList, Function.comp_def, residualVariable,
      CompositeIndex.block?, List.map_const']
  have hdeg : (m.map fun x => ((G.variables ι).degree x.1).natAbs).sum ≤ D := by
    simp only [m, variableList, List.map_append, List.sum_append, List.map_ofFn, List.sum_ofFn,
      D]
    refine Nat.add_le_add le_rfl (Finset.sum_le_sum fun i _ => ?_)
    have := hq i
    show (compositeDegree n (c i).1 (c i).2.1.length - (q i : ℤ)).natAbs ≤ _
    omega
  have hval : ∀ x : ℤ × ℕ, (PowerSeries.coeff x.2
      (masterOperator V G oN (orderPart f x.1) m)).coeff (e + 1) =
      (L x q β + C x q β) + if x.2 = 0 ∧ e + 1 = x.1 + 1 then
        a * (fieldDerivation (aPart := G.aPart) (deg := G.deg) f m).coeff x.1 else 0 := fun x => by
    rw [masterOperator, Pi.add_apply, map_add (PowerSeries.coeff x.2), AddMonoidAlgebra.coeff_add,
      Finsupp.add_apply, boundaryOperator, Pi.add_apply, map_add (PowerSeries.coeff x.2),
      AddMonoidAlgebra.coeff_add, Finsupp.add_apply,
      boundaryDeRhamOperator, boundaryDeRhamAux_orderPart, constantCoefficient_mul,
      coeff_coeff_constantCoefficient, perturbativeBoundaryOperator, PowerSeries.coeff_mk,
      AddMonoidAlgebra.coeff_sum, Finsupp.finsetSum_apply, add_comm 1 x.1]
    simp only [L, C, a, m, fieldDerivation]
    ring
  have hsub : (support fun x : ℤ × ℕ => (PowerSeries.coeff x.2
      (masterOperator V G oN (orderPart f x.1) m)).coeff (e + 1)) ⊆ B := fun x hx => by
    rw [mem_support, masterOperator, Pi.add_apply, map_add (PowerSeries.coeff x.2),
      AddMonoidAlgebra.coeff_add, Finsupp.add_apply] at hx
    by_cases h0 : L x q β = 0
    · rw [show (PowerSeries.coeff x.2 (constantCoefficient 1 2 * residualLaplacian G
        (orderPart f x.1) m)).coeff (e + 1) = 0 from h0, zero_add] at hx
      obtain ⟨⟨m', hm', hne⟩, hK⟩ := hWs m hshape hdeg f hf x.1 x.2 (e + 1) hx
      have h1 := (he₀ ⟨_, hm', rfl⟩).trans (not_lt.1 fun h => hne (hlow _ m' rfl _ h))
      rw [letterCount_eq_shapeLetters, hshape] at hK
      refine Finset.mem_coe.2 (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem ?_))
      simp only [Finset.mem_product, Finset.mem_Icc, Finset.mem_range]
      omega
    · simp only [L, residualLaplacian, Finset.mul_sum, map_sum, AddMonoidAlgebra.coeff_sum,
        Finset.sum_apply', koszulSign, orderPart, unit_mul_constantCoefficient,
        constantCoefficient_mul, coeff_coeff_constantCoefficient] at h0
      obtain ⟨i, -, h0⟩ := Finset.exists_ne_zero_of_sum_ne_zero h0
      obtain ⟨t, -, h0⟩ := Finset.exists_ne_zero_of_sum_ne_zero h0
      obtain ⟨⟨h1, h2⟩, -⟩ := ite_ne_right_iff.1 h0
      exact Finset.mem_coe.2 (Finset.mem_insert_of_mem
        (Finset.mem_insert.2 (Or.inl (Prod.ext (show x.1 = e - 1 by omega) h1))))
  have h0 := (hzero m (e + 1)).2.trans (finsum_eq_sum_of_support_subset _ hsub)
  simp only [hval, Finset.sum_add_distrib (s := B)
    (g := fun x => if x.2 = 0 ∧ e + 1 = x.1 + 1 then _ else _)] at h0
  rw [Finset.sum_eq_single_of_mem (f := fun x : ℤ × ℕ => if x.2 = 0 ∧ e + 1 = x.1 + 1 then
      a * (fieldDerivation (aPart := G.aPart) (deg := G.deg) f m).coeff x.1 else 0)
    (e, 0) (Finset.mem_insert_self ..)
    fun x _ hx => if_neg fun hx' => hx (Prod.ext (by omega) hx'.1), if_pos ⟨rfl, rfl⟩] at h0
  have ha : a ≠ 0 := by simp [a]
  refine mul_left_cancel₀ ha ?_
  rw [neg_mul, mul_neg, mul_inv_cancel_left₀ ha]
  exact eq_neg_of_add_eq_zero_right h0.symm

end Collapse

section Models

variable {n : ℕ} {P : PolarisedManifold n} {ι : Type} [Fintype ι] [DecidableEq ι]
  {Vs : ∀ Q : PolarisedManifold n, Interaction n Q.M ι}
  {S : ∀ Q : PolarisedManifold n, Set (ResidualSpace Q)} {Z : Set (LaurentSeries ℂ)}

/-- **The orders of the derivation of the state of a BF-like model are regular when those of the
state are.** -/
theorem isLogSum_orderCoefficient_fieldDerivation_state
    (h : IsBFOrSplitChernSimons Vs S Z) (W : ResidualSpace P)
    (hhidden : HiddenFacesVanish (Vs P) W.gaugeData)
    {f : List (compositeSpace n P.N ι W.Res P.aPart W.deg).Point → LaurentSeries ℂ}
    (hf : IsValueAtOne (W.state (Vs P)) f)
    (hreg : ∀ (r : List ((Bool × ι × W.Res) × ℝ)) (k : ℕ) (c : Fin k → WordKind ι) (e : ℤ),
      IsLogSum P.boundaryOrientation c (orderCoefficient f r c e))
    (r : List ((Bool × ι × W.Res) × ℝ)) (k : ℕ) (c : Fin k → WordKind ι) (e : ℤ) :
    IsLogSum P.boundaryOrientation c (orderCoefficient (fieldDerivation f) r c e) := by
  have hn := ne_zero_of_isBFOrSplitChernSimons h
  have hw := hasWeightBound_state (Vs P) (three_le_arity h P) W
  have hwords := hasBoundedWords_of_isBFOrSplitChernSimons h P W.gaugeData
  have hmem := state_mem_formalFunctionals (Vs P) W
  refine isLogSum_orderCoefficient_fieldDerivation (G := W.gaugeData) hn rfl
    W.smooth_propagator P.isClopen_aPart (three_le_arity h P) hwords
    (valueAtOne_mem (G := W.gaugeData) hmem hf) (fun s => ?_) ?_ hreg r c e
  · obtain ⟨B, -, -, hlow⟩ := exists_lower_of_hasWeightBound (G := W.gaugeData) hw hf
      (Set.finite_singleton s)
    exact ⟨-B, fun l hl => hlow l hl⟩
  · simpa using isFormalImage_masterOperator_smul_zero (G := W.gaugeData) P.boundaryOrientation hn
      P.isClopen_aPart (three_le_arity h P) hwords hmem hw hf
      (master_state_eq_zero W hn (satisfiesCME_of_isBFOrSplitChernSimons h P)
        (isUnimodular_of_isBFOrSplitChernSimons h P) hhidden) 1

end Models

end QuantisationTheory.BVBFV

end
