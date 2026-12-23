/-
Images of functionals of bounded order under the operator of the master equation.
-/
import Canon.Lemmas.QuantisationTheory.BVBFV.Changes.BoundaryOrders
import Canon.Lemmas.QuantisationTheory.BVBFV.Changes.BoundedSymmetric
import Canon.Lemmas.QuantisationTheory.BVBFV.Changes.StateSums
import Canon.Lemmas.QuantisationTheory.BVBFV.FormalImageClosure
import Canon.Lemmas.QuantisationTheory.BVBFV.GaugeChange.TimeFamily.Lifted
import Canon.Lemmas.QuantisationTheory.BVBFV.NormalisedMaster
import Canon.Lemmas.QuantisationTheory.BVBFV.RegularPrimitive.MasterSymmetry
import Canon.Lemmas.QuantisationTheory.BVBFV.RegularState.Equivalence
import Canon.Lemmas.QuantisationTheory.BVBFV.ResidualFormalPreservation
import Canon.Lemmas.QuantisationTheory.BVBFV.SingleStateSpace
import Canon.Lemmas.QuantisationTheory.BVBFV.StateRegular.Derivation

/-!
# `ħ² Δ + Ω` on functionals of bounded order

With at least three fields at each vertex the operator of the master equation raises the order,
twice the power of `ħ` plus the weight of the list, by two or more, and by more than the vertices.
So on a formal functional of bounded order at each list and power of `ħ` finitely many orders and
vertices contribute, whatever the words.  The image is again formal, symmetric in the letters and
of bounded order, and its image is zero.  On states the operator is, at each order, a multiple of
the derivation of the fields and a regular functional; as the image has image zero its derivation
is regular too, so it is a state.

## Main results

* `QuantisationTheory.BVBFV.RegularPrimitive.bound_of_coeff_masterOperator_ne_zero`
* `QuantisationTheory.BVBFV.RegularPrimitive.isSymmetricFunctional_master`
* `QuantisationTheory.BVBFV.RegularPrimitive.master_master_eq_zero`
* `QuantisationTheory.BVBFV.RegularPrimitive.exists_isFormalImage_master_boundedSymmetric`
* `QuantisationTheory.BVBFV.RegularPrimitive.mem_boundedOrderStates_master`
-/

open scoped Manifold ContDiff
open _root_.BVBFV FieldTheoryResults.BVBFV

set_option maxSynthPendingDepth 3

noncomputable section

namespace QuantisationTheory.BVBFV.RegularPrimitive

section Orders

variable {n : ℕ} {M : Type} [TopologicalSpace M] [ChartedSpace (EuclideanHalfSpace (n + 1)) M]
  [IsManifold (𝓡∂ (n + 1)) ∞ M]
  {N : Type} [TopologicalSpace N] [ChartedSpace (EuclideanSpace ℝ (Fin n)) N]
  [IsManifold (𝓡 n) ∞ N]
  {ι : Type} {G : GaugeData n M N}

omit [IsManifold (𝓡∂ (n + 1)) ∞ M] in
/-- A list has at most as many letters as weight. -/
theorem letterCount_le_listWeight (l : List (G.variables ι).Point) :
    (letterCount l : ℤ) ≤ listWeight l := by
  induction l with
  | nil => simp [letterCount, listWeight]
  | cons x l ih =>
    simp only [letterCount, listWeight, List.map_cons, List.sum_cons, Nat.cast_add] at ih ⊢
    refine add_le_add ?_ ih
    obtain ⟨r | c, α⟩ := x <;> simp [CompositeIndex.block?]

variable [Fintype ι] {V : Interaction n M ι} [T2Space N] [CompactSpace N]
  (oN : Manifold.Orientation (𝓡 n) N)

omit [IsManifold (𝓡∂ (n + 1)) ∞ M] in
/-- **A nonzero contribution raises the order by two and by more than its vertices.**  Where the
order of the value is at most `T`, the vertices and the change of the power of `ħ` are bounded. -/
theorem bound_of_coeff_masterOperator_ne_zero (hn : n ≠ 0) (h3 : ∀ t, 3 ≤ V.arity t)
    {F : List (G.variables ι).Point → LaurentSeries ℂ}
    (hF : F ∈ formalFunctionals (G.variables ι) (LaurentSeries ℂ)) {c : ℤ}
    (hc : HasOrderAtLeast listWeight c F) {l : List (G.variables ι).Point} {a e T : ℤ} {j : ℕ}
    (hT : 2 * e + listWeight l ≤ T)
    (hne : (PowerSeries.coeff j (masterOperator V G oN (orderPart F a) l)).coeff e ≠ 0) :
    (j : ℤ) ≤ T - c ∧
      |e - a| ≤ 3 * (((T - c).toNat * maxArity V : ℕ) : ℤ) + 3 * listWeight l + (T - c) + 2 ∧
      ∃ m, (F m).coeff a ≠ 0 ∧ 2 * a + listWeight m + 2 ≤ 2 * e + listWeight l := by
  have hord : ∀ m, (F m).coeff a ≠ 0 → c ≤ 2 * a + listWeight m := fun m hm =>
    not_lt.1 fun h => hm (hc m a h)
  have hlw := letterCount_le_listWeight l
  rw [masterOperator, Pi.add_apply, map_add, AddMonoidAlgebra.coeff_add,
    Finsupp.add_apply] at hne
  by_cases h0 : (PowerSeries.coeff j (constantCoefficient 1 2 *
      residualLaplacian G (orderPart F a) l)).coeff e = 0
  · rw [h0, zero_add] at hne
    obtain ⟨hmove, m, hm, hle⟩ := exists_order_of_coeff_boundaryOperator_ne_zero V oN hn h3 hF hne
    have hcm := hord m hm
    have hj : j ≤ (T - c).toNat := by omega
    have hmul := Nat.mul_le_mul_right (maxArity V) hj
    refine ⟨by omega, by omega, ?_⟩
    rcases Nat.eq_zero_or_pos j with rfl | hpos
    · rw [boundaryOperator, Pi.add_apply, map_add, AddMonoidAlgebra.coeff_add, Finsupp.add_apply,
        perturbativeBoundaryOperator, PowerSeries.coeff_mk, Finset.range_zero, Finset.sum_empty]
        at hne
      obtain ⟨z, hz, hz0⟩ := exists_boundaryDeRhamAux_orderPart (F := F) a [] l
      rw [boundaryDeRhamOperator, hz, constantCoefficient_mul, coeff_coeff_constantCoefficient,
        AddMonoidAlgebra.coeff_zero, Finsupp.coe_zero, Pi.zero_apply, add_zero] at hne
      obtain ⟨⟨-, he⟩, hcz⟩ := ite_ne_right_iff.1 hne
      by_contra h
      refine hcz (mul_eq_zero_of_right _ (hz0 fun m' hm' => ?_))
      by_contra hm''
      refine h ⟨m', hm'', ?_⟩
      rw [listWeight_eq_of_wordShape m', hm', List.nil_append, ← listWeight_eq_of_wordShape l]
      omega
    · exact ⟨m, hm, by omega⟩
  · simp only [residualLaplacian, Finset.mul_sum, map_sum, AddMonoidAlgebra.coeff_sum,
      Finsupp.finsetSum_apply] at h0
    obtain ⟨i, -, h0⟩ := Finset.exists_ne_zero_of_sum_ne_zero h0
    obtain ⟨r, -, h0⟩ := Finset.exists_ne_zero_of_sum_ne_zero h0
    rw [koszulSign, orderPart, unit_mul_constantCoefficient, constantCoefficient_mul,
      coeff_coeff_constantCoefficient] at h0
    obtain ⟨⟨rfl, he⟩, hz⟩ := ite_ne_right_iff.1 h0
    have hm : (F (residualPoint G false i r :: residualPoint G true i r :: l)).coeff a ≠ 0 :=
      fun hm => hz (by rw [hm]; simp)
    have hw : listWeight (residualPoint G false i r :: residualPoint G true i r :: l) =
        listWeight l + 2 := by
      simp [listWeight, residualPoint]
      ring
    have hcm := hord _ hm
    refine ⟨?_, abs_le.2 ⟨?_, ?_⟩, _, hm, ?_⟩ <;> omega

omit [IsManifold (𝓡∂ (n + 1)) ∞ M] in
/-- **The image raises the order by two.** -/
theorem hasOrderAtLeast_master (hn : n ≠ 0) (h3 : ∀ t, 3 ≤ V.arity t)
    {F F' : List (G.variables ι).Point → LaurentSeries ℂ}
    (hF : F ∈ formalFunctionals (G.variables ι) (LaurentSeries ℂ)) {c : ℤ}
    (hc : HasOrderAtLeast listWeight c F) (h : IsFormalImage (masterOperator V G oN) F F') :
    HasOrderAtLeast listWeight (c + 2) F' := fun l e he => by
  rw [(h l e).2]
  refine finsum_eq_zero_of_forall_eq_zero fun x => ?_
  by_contra hne
  obtain ⟨-, -, m, hm, hle⟩ := bound_of_coeff_masterOperator_ne_zero oN hn h3 hF hc le_rfl hne
  exact hm (hc m x.1 (by omega))

omit [IsManifold (𝓡∂ (n + 1)) ∞ M] in
/-- **The image exists** for a functional of bounded order, whatever the words. -/
theorem exists_isFormalImage_masterOperator (hn : n ≠ 0) (h3 : ∀ t, 3 ≤ V.arity t)
    {F : List (G.variables ι).Point → LaurentSeries ℂ}
    (hF : F ∈ formalFunctionals (G.variables ι) (LaurentSeries ℂ)) {c : ℤ}
    (hc : HasOrderAtLeast listWeight c F) :
    ∃ F', IsFormalImage (masterOperator V G oN) F F' := by
  have hbd := fun l e (x : ℤ × ℕ) hx =>
    bound_of_coeff_masterOperator_ne_zero (a := x.1) (j := x.2) (e := e) (l := l) oN hn h3 hF hc
      le_rfl hx
  have hfin : ∀ l e, {x : ℤ × ℕ | (PowerSeries.coeff x.2
      (masterOperator V G oN (orderPart F x.1) l)).coeff e ≠ 0}.Finite := fun l e => by
    set D : ℤ := 3 * (((2 * e + listWeight l - c).toNat * maxArity V : ℕ) : ℤ) + 3 * listWeight l +
      (2 * e + listWeight l - c) + 2
    refine ((Set.finite_Icc (e - D) (e + D)).prod
      (Set.finite_Iic (2 * e + listWeight l - c).toNat)).subset fun x hx => ?_
    obtain ⟨h1, h2, -⟩ := hbd l e x hx
    obtain ⟨h4, h5⟩ := abs_le.1 h2
    refine ⟨⟨?_, ?_⟩, ?_⟩ <;> simp only [Set.mem_Iic, D] <;> omega
  refine ⟨fun l => HahnSeries.ofSuppBddBelow (fun e => ∑ᶠ x : ℤ × ℕ, (PowerSeries.coeff x.2
      (masterOperator V G oN (orderPart F x.1) l)).coeff e)
      ⟨(c - listWeight l) / 2, fun e he => ?_⟩,
    fun l e => ⟨hfin l e, rfl⟩⟩
  obtain ⟨x, hx⟩ := exists_ne_zero_of_finsum_mem_ne_zero (s := Set.univ)
    (by simpa [finsum_mem_univ] using he)
  obtain ⟨-, -, m, hm, hle⟩ := hbd l e x hx.2
  have hcm : c ≤ 2 * x.1 + listWeight m := not_lt.1 fun h => hm (hc m x.1 h)
  omega

end Orders

variable {n : ℕ} {ι : Type} [Fintype ι] [DecidableEq ι] {P : PolarisedManifold n}
  {V : Interaction n P.M ι} (W : ResidualSpace P) (hn : n ≠ 0) (hcme : V.SatisfiesCME)
  (hV : V.IsUnimodular) (hhidden : HiddenFacesVanish V W.gaugeData)

include hn hcme hV hhidden

/-- **`(ħ² Δ + Ω)² = 0`** on the formal functionals symmetric in the letters. -/
theorem master_master_eq_zero {f : List (W.gaugeData.variables ι).Point → StateRing}
    (hf : IsSymmetricFunctional f) : W.master V (W.master V f) = 0 := by
  funext l
  refine PowerSeries.ext fun j => ?_
  set a := constantCoefficient 1 2
  set oN := P.boundaryOrientation
  set T := truncatedOperator W.gaugeData V P.isClopen_aPart oN j
  have hag : ∀ g m, AgreeUpTo j (boundaryOperator V W.gaugeData oN g m) (T g m) := fun g m =>
    agreeUpTo_boundaryOperator W.gaugeData P.isClopen_aPart V hn oN j g m
  have hm : ∀ g, AgreeUpTo j (W.master V g l) ((a • residualLaplacian W.gaugeData g + T g) l) :=
    fun g i hi => by
    simp only [ResidualSpace.master, masterOperator, Pi.add_apply, Pi.smul_apply, smul_eq_mul,
      map_add]
    exact congrArg (_ + ·) (hag g l i hi)
  have hin : ∀ m, AgreeUpTo j (W.master V f m) ((a • residualLaplacian W.gaugeData f + T f) m) :=
    fun m i hi => by
    simp only [ResidualSpace.master, masterOperator, Pi.add_apply, Pi.smul_apply, smul_eq_mul,
      map_add]
    exact congrArg (_ + ·) (hag f m i hi)
  have hsq : PowerSeries.coeff j (T (T f) l) = 0 := by
    rw [← agreeUpTo_truncatedOperator W.gaugeData V P.isClopen_aPart oN j (hag f) l j le_rfl,
      ← hag (boundaryOperator V W.gaugeData oN f) l j le_rfl]
    exact coeff_boundaryOperator_boundaryOperator_eq_zero V W.gaugeData P.isClopen_aPart oN j hn
      (fun U _ hg hw _ hi =>
        coeff_squareValue_residualSpace_eq_zero W hn hcme hV hhidden U hg hw hi)
      hf.1 hf.2 le_rfl l
  have hΔΔ := congrFun (residualLaplacian_residualLaplacian (G := W.gaugeData) hf.1) l
  have hanti := truncatedOperator_residualLaplacian V P.isClopen_aPart oN j (G := W.gaugeData) hn
    hf.1 l
  have hlin := congrFun (truncatedOperator_smul_add W.gaugeData V P.isClopen_aPart oN j a 1
    (residualLaplacian W.gaugeData f) (T f)) l
  simp only [one_smul, Pi.add_apply, Pi.smul_apply, smul_eq_mul] at hlin
  rw [hm (W.master V f) j le_rfl, Pi.zero_apply, map_zero]
  simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, map_add]
  rw [show PowerSeries.coeff j (a * residualLaplacian W.gaugeData (W.master V f) l) =
      PowerSeries.coeff j (a * residualLaplacian W.gaugeData
        (a • residualLaplacian W.gaugeData f + T f) l) from
      (agreeUpTo_residualLaplacian (G := W.gaugeData) hin l).mul_left a j le_rfl,
    show PowerSeries.coeff j (T (W.master V f) l) =
      PowerSeries.coeff j (T (a • residualLaplacian W.gaugeData f + T f) l) from
      agreeUpTo_truncatedOperator W.gaugeData V P.isClopen_aPart oN j hin l j le_rfl,
    show T (a • residualLaplacian W.gaugeData f + T f) l =
      a * T (residualLaplacian W.gaugeData f) l + T (T f) l
      from hlin,
    residualLaplacian_add, residualLaplacian_smul]
  simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, hΔΔ, Pi.zero_apply, mul_zero, zero_add,
    map_add, hsq, add_zero]
  rw [← map_add, ← mul_add, add_comm, hanti, mul_zero, map_zero]

variable {F F' : List (compositeSpace n P.N ι W.Res P.aPart W.deg).Point → LaurentSeries ℂ}
  (h3 : ∀ t, 3 ≤ V.arity t) (hF : F ∈ boundedSymmetricFunctionals n P.N ι W.Res P.aPart W.deg)

include hF in
/-- The operator gives symmetric functionals on the orders. -/
theorem isSymmetricFunctional_master_orderPart (p : ℤ) :
    IsSymmetricFunctional (G := W.gaugeData) (W.master V (orderPart F p)) :=
  isSymmetricFunctional_master W hn hcme hV hhidden
    (isSymmetricFunctional_orderPart (G := W.gaugeData) hF.1.1 hF.2 p)

include hF h3 in
/-- **Images are bounded and symmetric.** -/
theorem mem_boundedSymmetric_master (h : IsFormalImage (W.master V) F F') :
    F' ∈ boundedSymmetricFunctionals n P.N ι W.Res P.aPart W.deg := by
  obtain ⟨c, hc⟩ := hF.1.2
  exact ⟨⟨mem_formalFunctionals_of_isFormalImage h fun p =>
      (isSymmetricFunctional_master_orderPart W hn hcme hV hhidden hF p).1,
    c + 2, hasOrderAtLeast_master (G := W.gaugeData) P.boundaryOrientation hn h3 hF.1.1 hc h⟩,
    isLetterSymmetric_of_isFormalImage (G := W.gaugeData) h fun p =>
      (isSymmetricFunctional_master_orderPart W hn hcme hV hhidden hF p).2⟩

include hF h3 in
/-- **The image has image zero.** -/
theorem isFormalImage_master_zero (h : IsFormalImage (W.master V) F F') :
    IsFormalImage (W.master V) F' 0 := by
  obtain ⟨c, hc⟩ := hF.1.2
  set oN := P.boundaryOrientation
  have hbd := fun {G₀ : List (W.gaugeData.variables ι).Point → LaurentSeries ℂ}
      (hG : G₀ ∈ formalFunctionals (W.gaugeData.variables ι) (LaurentSeries ℂ))
      (hc' : HasOrderAtLeast listWeight c G₀) {l a e T j} =>
    bound_of_coeff_masterOperator_ne_zero (G := W.gaugeData) (V := V) (l := l) (a := a) (e := e)
      (T := T) (j := j) oN hn h3 hG hc'
  have hord : ∀ p j, HasOrderAtLeast listWeight c
      (seriesPart (W.master V (orderPart F p)) j) := fun p j m a ha => by
    by_contra hne
    obtain ⟨-, -, m', hm', hle⟩ := hbd hF.1.1 hc le_rfl hne
    exact hm' (hc m' p (by omega))
  refine isFormalImage_formalImage_zero
    (hasCombinations_masterOperator (G := W.gaugeData) oN hn P.isClopen_aPart)
    (fun p => master_master_eq_zero W hn hcme hV hhidden
      (isSymmetricFunctional_orderPart (G := W.gaugeData) hF.1.1 hF.2 p)) h
    (fun m => ⟨(c - listWeight m) / 2, fun p K e hne => ?_⟩) fun l e => ?_
  · obtain ⟨-, -, m', hm', hle⟩ := hbd hF.1.1 hc le_rfl hne
    have := not_lt.1 fun h => hm' (hc m' p h)
    omega
  set T := 2 * e + listWeight l
  set D : ℤ := 3 * (((T - c).toNat * maxArity V : ℕ) : ℤ) + 3 * listWeight l + (T - c) + 2
  set D' : ℤ :=
    3 * (((T - c).toNat * maxArity V : ℕ) : ℤ) + 3 * (listWeight l + 2 * D) + (T - c) + 2
  refine ((Set.finite_Icc (e - D - D') (e + D + D')).prod
    (((Set.finite_Icc (e - D) (e + D)).prod (Set.finite_Iic (T - c).toNat)).prod
      (Set.finite_Iic (T - c).toNat))).subset ?_
  rintro ⟨p, ⟨⟨a, i⟩, j⟩⟩ hx
  obtain ⟨hi, ha, m, hm, hle⟩ := hbd
    (seriesPart_mem (isSymmetricFunctional_master_orderPart W hn hcme hV hhidden hF p).1 j)
    (hord p j) (le_refl T) hx
  dsimp only at hi ha hle
  obtain ⟨hj, hp, -⟩ := hbd hF.1.1 hc (show 2 * a + listWeight m ≤ T by omega) hm
  obtain ⟨h1, h2⟩ := abs_le.1 ha
  obtain ⟨h4, h5⟩ := abs_le.1 hp
  refine ⟨⟨?_, ?_⟩, ⟨⟨?_, ?_⟩, ?_⟩, ?_⟩ <;> simp only [Set.mem_Iic, D, D'] <;> omega

include hF h3 in
/-- **Formal functionals of bounded order have such images, whose image is zero.** -/
theorem exists_isFormalImage_master_boundedSymmetric {c : ℤ}
    (hc : HasOrderAtLeast listWeight c F) :
    ∃ F', IsFormalImage (W.master V) F F' ∧
      F' ∈ boundedSymmetricFunctionals n P.N ι W.Res P.aPart W.deg ∧
      HasOrderAtLeast listWeight (c + 2) F' ∧ IsFormalImage (W.master V) F' 0 := by
  obtain ⟨F', h⟩ := exists_isFormalImage_masterOperator (G := W.gaugeData) (V := V)
    P.boundaryOrientation hn h3 hF.1.1 hc
  exact ⟨F', h, mem_boundedSymmetric_master W hn hcme hV hhidden h3 hF h,
    hasOrderAtLeast_master (G := W.gaugeData) P.boundaryOrientation hn h3 hF.1.1 hc h,
    isFormalImage_master_zero W hn hcme hV hhidden h3 hF h⟩

omit hcme hV hhidden [DecidableEq ι] in
include h3 in
/-- **One order of an image on fields of given words**: a constant times the derivation of the
fields, and a regular functional. -/
theorem exists_orderCoefficient_master {c : ℤ}
    (hform : F ∈ formalFunctionals (compositeSpace n P.N ι W.Res P.aPart W.deg) (LaurentSeries ℂ))
    (hc : HasOrderAtLeast listWeight c F)
    (hreg : ∀ (r : List ((Bool × ι × W.Res) × ℝ)) (k : ℕ) (cs : Fin k → WordKind ι) (e : ℤ),
      IsLogSum P.boundaryOrientation cs (orderCoefficient F r cs e))
    (h : IsFormalImage (W.master V) F F') (r : List ((Bool × ι × W.Res) × ℝ)) {k : ℕ}
    (cs : Fin k → WordKind ι) (e : ℤ) :
    ∃ Φ, IsLogSum P.boundaryOrientation cs Φ ∧ ∀ q β,
      orderCoefficient F' r cs e q β = (-1) ^ (n + 1) * Complex.I *
        orderCoefficient (fieldDerivation F) r cs (e - 1) q β + Φ q β := by
  set oN := P.boundaryOrientation
  set w : ℤ := (r.length : ℤ) + ∑ a, ((cs a).2.1.length : ℤ)
  set D : ℤ := 3 * (((2 * e + w - c).toNat * maxArity V : ℕ) : ℤ) + 3 * w + (2 * e + w - c) + 2
  set B : Finset (ℤ × ℕ) := insert (e - 1, 0)
    (Finset.Icc (e - D) (e + D) ×ˢ Finset.range ((2 * e + w - c).toNat + 1))
  set L : ℤ × ℕ → FieldFunction n P.N P.aPart cs := fun x q β =>
    if x.2 = 0 ∧ e = 2 + x.1 then (NormalisedMaster.laplacian W F
      (variableList r (fun i => (cs i).inDegree (q i)) β)).coeff x.1 else 0
  set C : ℤ × ℕ → FieldFunction n P.N P.aPart cs := fun x q β =>
    ∑ k' ∈ Finset.range x.2, (PowerSeries.coeff (x.2 - (k' + 1)) (collapseTerm V W.gaugeData oN k'
      (orderPart F x.1) (variableList r (fun i => (cs i).inDegree (q i)) β))).coeff e
  have hL : ∀ x, IsLogSum oN cs (L x) := fun x => by
    have h := (isLogSum_finsetSum (oN := oN) (c := cs) Finset.univ fun i _ =>
      isLogSum_finsetSum (oN := oN) (c := cs) Finset.univ fun s _ =>
        (hreg (((false, i, s), 1) :: ((true, i, s), 1) :: r) k cs x.1).const_mul
          (koszulSign ℂ 1 (1 + (n : ℤ) * (1 - (W.deg s : ℤ))))).const_mul
      (if x.2 = 0 ∧ e = 2 + x.1 then 1 else 0)
    convert h using 3 with q β
    simp only [L, NormalisedMaster.laplacian, HahnSeries.coeff_sum, coeff_koszulSign_mul, ite_mul,
      one_mul, zero_mul]
    rfl
  refine ⟨fun q β => ∑ x ∈ B, (L x q β + C x q β), isLogSum_finsetSum _ fun x _ =>
    (hL x).add (isLogSum_finsetSum _ fun k' _ =>
      isLogSum_collapseTerm_residual (G := W.gaugeData) hn rfl W.smooth_propagator
        P.isClopen_aPart hform hreg k' x.1 e (x.2 - (k' + 1)) r cs), fun q β => ?_⟩
  set m : List (W.gaugeData.variables ι).Point := variableList r (fun i => (cs i).inDegree (q i)) β
  have hw : listWeight m = w := listWeight_variableList r cs q β
  have hsub : (Function.support fun x : ℤ × ℕ =>
      (PowerSeries.coeff x.2 (W.master V (orderPart F x.1) m)).coeff e) ⊆ B := fun x hx => by
    obtain ⟨h1, h2, -⟩ := bound_of_coeff_masterOperator_ne_zero (G := W.gaugeData) oN hn h3 hform
      hc (le_of_eq (congrArg (2 * e + ·) hw)) hx
    obtain ⟨h4, h5⟩ := abs_le.1 h2
    refine Finset.mem_coe.2 (Finset.mem_insert_of_mem ?_)
    simp only [Finset.mem_product, Finset.mem_Icc, Finset.mem_range, D]
    omega
  set a : ℂ := (-1) ^ (n + 1) * Complex.I
  have hval : ∀ x : ℤ × ℕ, (PowerSeries.coeff x.2 (W.master V (orderPart F x.1) m)).coeff e =
      (L x q β + C x q β) + if x.2 = 0 ∧ e = x.1 + 1 then
        a * (fieldDerivation (aPart := P.aPart) (deg := W.deg) F m).coeff x.1 else 0 := fun x => by
    rw [ResidualSpace.master, masterOperator, Pi.add_apply, map_add (PowerSeries.coeff x.2),
      AddMonoidAlgebra.coeff_add, Finsupp.add_apply, NormalisedMaster.residualLaplacian_orderPart,
      boundaryOperator, Pi.add_apply, map_add (PowerSeries.coeff x.2), AddMonoidAlgebra.coeff_add,
      Finsupp.add_apply, boundaryDeRhamOperator, boundaryDeRhamAux_orderPart,
      constantCoefficient_mul, coeff_coeff_constantCoefficient, perturbativeBoundaryOperator,
      PowerSeries.coeff_mk, AddMonoidAlgebra.coeff_sum, Finsupp.finsetSum_apply, add_comm 1 x.1]
    simp only [NormalisedMaster.orderHom, AddMonoidHom.coe_mk, ZeroHom.coe_mk,
      constantCoefficient_mul, coeff_coeff_constantCoefficient, one_mul, L, C, a, m,
      fieldDerivation]
    ring
  refine ((h m e).2.trans (finsum_eq_sum_of_support_subset _ hsub)).trans ?_
  rw [Finset.sum_congr rfl fun x _ => hval x, Finset.sum_add_distrib,
    Finset.sum_eq_single_of_mem (f := fun x : ℤ × ℕ => if x.2 = 0 ∧ e = x.1 + 1 then
      a * (fieldDerivation (aPart := P.aPart) (deg := W.deg) F m).coeff x.1 else 0)
      (e - 1, 0) (Finset.mem_insert_self ..)
      fun x _ hx => if_neg fun hx' => hx (Prod.ext (by omega) hx'.1),
    if_pos ⟨rfl, by omega⟩]
  exact add_comm _ _

omit hF in
include h3 in
/-- **Images of states of bounded order are states of bounded order.** -/
theorem mem_boundedOrderStates_master
    (hF : F ∈ boundedOrderStates ι W.Res P.aPart W.deg P.boundaryOrientation)
    (h : IsFormalImage (W.master V) F F') :
    F' ∈ boundedOrderStates ι W.Res P.aPart W.deg P.boundaryOrientation := by
  have hF₀ := mem_boundedSymmetric_of_mem_boundedOrderStates hF
  have hzero := isFormalImage_master_zero W hn hcme hV hhidden h3 hF₀ h
  obtain ⟨⟨hform', c, hc⟩, hlet'⟩ := mem_boundedSymmetric_master W hn hcme hV hhidden h3 hF₀ h
  obtain ⟨c₀, hc₀⟩ := hF.2
  have hreg : ∀ (r : List ((Bool × ι × W.Res) × ℝ)) (k : ℕ) (cs : Fin k → WordKind ι) (e : ℤ),
      IsLogSum P.boundaryOrientation cs (orderCoefficient F r cs e) :=
    fun r k cs e => (((isRegularState_iff P.isClopen_aPart).1 hF.1.2.2 r k cs).choose_spec e).2.1
  have hreg' : ∀ (r : List ((Bool × ι × W.Res) × ℝ)) (k : ℕ) (cs : Fin k → WordKind ι) (e : ℤ),
      IsLogSum P.boundaryOrientation cs (orderCoefficient F' r cs e) := by
    intro r k cs e
    obtain ⟨Φ, hΦ, hval⟩ :=
      exists_orderCoefficient_master W hn h3 hF.1.1 hc₀ hreg h r cs e
    rw [funext₂ hval]
    exact ((((isRegularState_iff P.isClopen_aPart).1 hF.1.2.2 r k cs).choose_spec (e - 1)).2.2.const_mul _).add hΦ
  refine ⟨⟨hform', hlet', (isRegularState_iff P.isClopen_aPart).2 fun r k cs => ?_⟩, c, hc⟩
  set w := (r.length : ℤ) + ∑ a, ((cs a).2.1.length : ℤ) with hw
  refine ⟨(c - w) / 2, fun e => ⟨fun he q β => ⟨?_, ?_⟩, hreg' r k cs e, ?_⟩⟩
  · exact hc _ e (by rw [listWeight_variableList r cs q β, ← hw]; omega)
  · exact coeff_fieldDerivationAux_eq_zero [] _ fun m hm => hc m e (by
      rw [listWeight_eq_of_wordShape (G := W.gaugeData) m,
        show wordShape (G := W.gaugeData) m = wordShape (G := W.gaugeData)
          (variableList r (fun a => (cs a).inDegree (q a)) β) from hm,
        ← listWeight_eq_of_wordShape (G := W.gaugeData),
        listWeight_variableList r cs q β, ← hw]
      omega)
  obtain ⟨Φ, hΦ, hval⟩ :=
    exists_orderCoefficient_master W hn h3 hform' hc hreg' hzero r cs (e + 1)
  suffices heq : ∀ q β, orderCoefficient (fieldDerivation F') r cs e q β =
      -((-1) ^ (n + 1) * Complex.I)⁻¹ * Φ q β by
    rw [funext₂ heq]
    exact hΦ.const_mul _
  intro q β
  have h0 := hval q β
  rw [show e + 1 - 1 = e by omega] at h0
  refine mul_left_cancel₀ (show ((-1) ^ (n + 1) * Complex.I : ℂ) ≠ 0 by simp) ?_
  rw [neg_mul, mul_neg, mul_inv_cancel_left₀ (by simp)]
  exact eq_neg_of_add_eq_zero_left (h0.symm.trans rfl)

end QuantisationTheory.BVBFV.RegularPrimitive

end
