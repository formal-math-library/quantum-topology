/-
The boundary operator along substitutions of residual fields.
-/
import Canon.FieldTheoryResults.BVBFV.FibreIntegral
import Canon.Lemmas.FieldTheoryResults.BVBFV.ResidualAnticommute
import Canon.Lemmas.FieldTheory.BVBFV.Interacting.SquareTransport
import Canon.Lemmas.QuantisationTheory.BVBFV.Restriction

/-!
# The boundary operator and changes of residual fields

The boundary operator does not see residual fields: it commutes with derivatives along residual
coordinates of total degree zero and with linear substitutions of residual coordinates.  A
Gaussian average is a combination of these, so it commutes with the boundary operator.

## Main definitions

* `QuantisationTheory.BVBFV.substitutionMap`: the substitution along a matrix.

## Main results

* `QuantisationTheory.BVBFV.comap_derivation`, `QuantisationTheory.BVBFV.comap_splitSum`.
* `QuantisationTheory.BVBFV.boundaryOperator_comap`: substitutions commute with `Ω`.
* `QuantisationTheory.BVBFV.truncatedOperator_prefix`: derivatives along residual fields.

This file contains lemmas and auxiliary definitions only.
-/

open scoped Manifold ContDiff Classical
open BVBFV FieldTheoryResults.BVBFV

set_option maxSynthPendingDepth 3

noncomputable section

namespace QuantisationTheory.BVBFV

section General

variable {W W' : GradedSpace.{0}} {R : Type*} [CommRing R]
  (L : GradedMap W' W 0)

/-- A substitution on marked entries that have one image each. -/
theorem comap_map_append {α : Type*} (i : α → W'.Point) (j : α → W.Point)
    (h : ∀ a, L.apply (i a) = [j a]) (F : List W.Point → R) (m : List α) (T : List W'.Point) :
    comap L F (m.map i ++ T) = comap L (fun T' => F (m.map j ++ T')) T := by
  induction m generalizing F with
  | nil => rfl
  | cons a m ih =>
    rw [List.map_cons, List.cons_append, comap_cons, h, List.map_singleton, List.sum_singleton, ih]
    rfl

/-- A substitution commutes with the values of a combination. -/
theorem comap_listKernelValue (p : List (R × List W.Point))
    (F : List W.Point → List W.Point → R) (T : List W'.Point) :
    comap L (fun T' => listKernelValue p fun m => F m T') T =
      listKernelValue p fun m => comap L (F m) T := by
  refine (Restriction.comap_list_sum L p (fun c T' => c.1 * F c.2 T') T).trans
    (congrArg List.sum (List.map_congr_left fun c _ => ?_))
  exact congrFun (comap_smul L c.1 (F c.2)) T

/-- A substitution moves inside a sum over divisions. -/
theorem comap_splitSum (Φ : List W.Point → List W.Point → R) (l : List W'.Point) :
    comap L (splitSum Φ) l =
      splitSum (fun S T => comap L (fun S' => comap L (Φ S') T) S) l := by
  induction l generalizing Φ with
  | nil => simp
  | cons x l ih =>
    rw [comap_cons, splitSum_cons]
    have hy : ∀ y ∈ L.apply x, comap L (insertion y (splitSum Φ)) l =
        splitSum (fun S T => comap L (fun S' => comap L (Φ (y :: S')) T) S) l +
          splitSum (fun S T => koszulSign R (W'.degree x.1) (W'.listDegree S) *
            comap L (fun S' => comap L (insertion y (Φ S')) T) S) l := by
      intro y hy
      have hins : insertion y (splitSum Φ) = splitSum (fun S T => Φ (y :: S) T) +
          splitSum fun S T => koszulSign R (W'.degree x.1) (W.listDegree S) * Φ S (y :: T) :=
        funext fun m => by
          show splitSum Φ (y :: m) = _
          rw [splitSum_cons, L.degree_of_mem_apply hy, add_zero, Pi.add_apply]
      rw [hins, comap_add, Pi.add_apply, ih, ih]
      refine congrArg (_ + ·) (splitSum_congr fun S T _ => ?_)
      refine Eq.trans ?_ (congrFun (comap_twist L (W'.degree x.1)
        (fun S' => comap L (insertion y (Φ S')) T)) S)
      exact congrArg (comap L · S) (funext fun S' =>
        congrFun (comap_smul L _ (insertion y (Φ S'))) T)
    rw [List.map_congr_left hy, List.sum_map_add, splitSum_list_sum, splitSum_list_sum]
    refine congrArg₂ (· + ·) (splitSum_congr fun S T _ => ?_) (splitSum_congr fun S T _ => ?_)
    · rw [comap_cons]; rfl
    · simp only [comap_cons]
      rw [Restriction.comap_list_sum, List.sum_map_mul_left]

/-- A substitution that carries one linear field into another carries the derivations. -/
theorem comap_derivation {s : ℤ} (D : GradedMap W W s) (D' : GradedMap W' W' s)
    (h : ∀ x, (L.apply x).flatMap D.apply = (D'.apply x).flatMap L.apply)
    (f : List W.Point → R) : comap L (derivation D f) = derivation D' (comap L f) := by
  funext l
  induction l generalizing f with
  | nil => simp
  | cons x l ih =>
    have hy : ∀ y ∈ L.apply x, comap L (insertion y (derivation D f)) l =
        ((D.apply y).map fun z => comap L (insertion z f) l).sum +
          koszulSign R s (W'.degree x.1) * derivation D' (comap L (insertion y f)) l := by
      intro y hy
      rw [show insertion y (derivation D f) =
          (fun m => ((D.apply y).map fun z => insertion z f m).sum) +
            koszulSign R s (W'.degree x.1) • derivation D (insertion y f) from funext fun m => by
          show derivation D f (y :: m) = _
          rw [derivation_cons, L.degree_of_mem_apply hy, add_zero]
          rfl,
        comap_add, Pi.add_apply, Restriction.comap_list_sum, comap_smul, Pi.smul_apply, smul_eq_mul,
        ih]
    rw [comap_cons, derivation_cons, List.map_congr_left hy, List.sum_map_add,
      List.sum_map_mul_left]
    refine congrArg₂ (· + ·) ?_ (congrArg (_ * ·) ?_)
    · have e := congrArg (fun k => (k.map fun z => comap L (insertion z f) l).sum) (h x)
      simp only [List.flatMap_def, List.map_flatten, List.sum_flatten, List.map_map,
        Function.comp_def] at e
      simp only [comap_cons]
      exact e
    · have hlin : ∀ xs : List W.Point,
          derivation D' (fun m => (xs.map fun y => comap L (insertion y f) m).sum) l =
            (xs.map fun y => derivation D' (comap L (insertion y f)) l).sum := by
        intro xs
        induction xs with
        | nil => exact congrFun (derivation_zero_functional D') l
        | cons y xs ihs =>
          simp only [List.map_cons, List.sum_cons, ← ihs]
          exact congrFun (derivation_add D' (comap L (insertion y f))
            fun m => (xs.map fun y => comap L (insertion y f) m).sum) l
      rw [← hlin]
      exact congrArg (derivation D' · l) (funext fun m => (comap_cons L f x m).symm)

end General

variable {n : ℕ} {P : PolarisedManifold n} {ι : Type} [Fintype ι] {W W' : ResidualSpace P}

/-- The substitution of residual coordinates along a matrix; composite fields are unchanged. -/
def substitutionMap (M : Bool × ι × W'.Res → Bool × ι × W.Res → ℝ) :
    GradedMap (W'.gaugeData.variables ι) (W.gaugeData.variables ι) 0 where
  components i := (fibreMap n P.aPart W.deg W'.deg (m := 0) Fin.elim0 Fin.elim0 M).components
    (Sum.inl i)
  degree_eq i c hc := (fibreMap n P.aPart W.deg W'.deg (m := 0) Fin.elim0 Fin.elim0 M).degree_eq
    (Sum.inl i) c hc

variable (M : Bool × ι × W'.Res → Bool × ι × W.Res → ℝ)

/-- Residual coordinates go to residual coordinates. -/
theorem block_of_mem_substitutionMap {x : (W'.gaugeData.variables ι).Point}
    (hx : CompositeIndex.block? x.1 = none) {y : (W.gaugeData.variables ι).Point}
    (hy : y ∈ (substitutionMap M).apply x) : CompositeIndex.block? y.1 = none := by
  obtain ⟨x | a, v⟩ := x
  · obtain ⟨c, hc, rfl⟩ := List.mem_map.1 hy
    obtain ⟨z, -, rfl⟩ := List.mem_map.1 hc
    rfl
  · exact absurd hx (Option.some_ne_none _)

/-- A choice of the images of a list with a residual coordinate has one. -/
theorem exists_block_of_mem_choices {S : List (W'.gaugeData.variables ι).Point}
    (h : ∃ x ∈ S, CompositeIndex.block? x.1 = none) {k : List (W.gaugeData.variables ι).Point}
    (hk : k ∈ (substitutionMap M).choices S) : ∃ y ∈ k, CompositeIndex.block? y.1 = none := by
  induction S generalizing k with
  | nil => simp at h
  | cons a S ih =>
    obtain ⟨y, hy, hk⟩ := List.mem_flatMap.1 hk
    obtain ⟨k, hk', rfl⟩ := List.mem_map.1 hk
    obtain ⟨x, hx, hb⟩ := h
    rcases List.mem_cons.1 hx with rfl | hx
    · exact ⟨y, List.mem_cons_self, block_of_mem_substitutionMap M hb hy⟩
    · obtain ⟨z, hz, hz'⟩ := ih ⟨x, hx, hb⟩ hk'
      exact ⟨z, List.mem_cons_of_mem _ hz, hz'⟩

variable (V : Interaction n P.M ι) (oN : Manifold.Orientation (𝓡 n) P.N)
  (hA : IsClopen P.aPart) (K : ℕ)

/-- **A substitution of residual coordinates commutes with `Ω`** to every order, for each
propagator. -/
theorem truncatedOperator_comap (η : P.PairForm n)
    (F : List (W.gaugeData.variables ι).Point → StateRing) :
    truncatedOperator { W'.gaugeData with eta := η } V hA oN K (comap (substitutionMap M) F) =
      comap (substitutionMap M) (truncatedOperator { W.gaugeData with eta := η } V hA oN K F) := by
  set L := substitutionMap M
  set G : GaugeData n P.M P.N := { W.gaugeData with eta := η }
  set G' : GaugeData n P.M P.N := { W'.gaugeData with eta := η }
  rw [truncatedOperator, truncatedOperator, comap_add, comap_smul]
  refine congrArg₂ (· + ·) (congrArg (_ • ·) (comap_derivation L _ _ ?_ F).symm)
    (funext fun l => ?_)
  · rintro ⟨x | ⟨inA, I, q⟩, v⟩
    · exact List.flatMap_eq_nil_iff.2 fun y hy => by
        obtain ⟨c, hc, rfl⟩ := List.mem_map.1 hy
        obtain ⟨z, -, rfl⟩ := List.mem_map.1 hc
        rfl
    · rfl
  let i₀ : ((G.boundaryData η).variables ι).Point →
      (W'.gaugeData.variables ι).Point := boundaryInclusion G' η
  let j₀ := boundaryInclusion (ι := ι) G η
  have hone : ∀ a, L.apply (i₀ a) = [j₀ a] := by
    rintro ⟨⟨_, _, r⟩ | c, α⟩
    · exact (r : Empty).elim
    · rfl
  refine Eq.trans ?_ (comap_splitSum L _ l).symm
  refine splitSum_congr fun S T _ => ?_
  simp only [comap_listKernelValue]
  by_cases hS : ∃ x ∈ S, CompositeIndex.block? x.1 = none
  · rw [operatorKernel_eq_nil_of_mem V G' oN K hS, listKernelValue_nil]
    refine (List.sum_eq_zero fun v hv => ?_).symm
    obtain ⟨k, hk, rfl⟩ := List.mem_map.1 hv
    rw [operatorKernel_eq_nil_of_mem V G oN K (exists_block_of_mem_choices M hS hk),
      listKernelValue_nil]
  obtain ⟨S₀, rfl⟩ := exists_map_boundaryInclusion G' S fun x hx hb => hS ⟨x, hx, hb⟩
  have happ := comap_map_append (R := StateRing) L i₀ j₀ hone
    (fun S' => listKernelValue (operatorKernel V G oN K S')
      fun m => comap L (fun T' => F (m ++ T')) T) S₀ []
  rw [List.append_nil, comap_nil, List.append_nil] at happ
  refine Eq.trans ?_ happ.symm
  refine (listKernelValue_operatorKernel_inclusion G' S₀ oN K _).trans ?_
  refine Eq.trans ?_ (listKernelValue_operatorKernel_inclusion G S₀ oN K _).symm
  refine listKernelValue_congr fun c _ => ?_
  exact comap_map_append L i₀ j₀ hone F c.2 T

/-- **A substitution of residual coordinates commutes with `Ω`**, for each propagator. -/
theorem boundaryOperator_comap (hn : n ≠ 0) (η : P.PairForm n)
    (F : List (W.gaugeData.variables ι).Point → StateRing) :
    boundaryOperator V { W'.gaugeData with eta := η } oN (comap (substitutionMap M) F) =
      comap (substitutionMap M) (boundaryOperator V { W.gaugeData with eta := η } oN F) :=
  funext fun l => PowerSeries.ext fun K =>
    (agreeUpTo_boundaryOperator { W'.gaugeData with eta := η } P.isClopen_aPart V hn oN K _ l K
      le_rfl).trans ((congrArg (PowerSeries.coeff K) (congrFun
        (truncatedOperator_comap M V oN P.isClopen_aPart K η F) l)).trans
          (AgreeUpTo.list_sum _ (fun k _ => agreeUpTo_boundaryOperator
            { W.gaugeData with eta := η } P.isClopen_aPart V hn oN K F k) K le_rfl).symm)

omit [Fintype ι] in
/-- **Derivatives along residual coordinates anticommute with `Ω`** by their degrees. -/
theorem truncatedOperator_prefix {G : GaugeData n P.M P.N} (hA : IsClopen G.aPart) (K : ℕ)
    (hn : n ≠ 0) (res : List (G.variables ι).Point)
    (hres : ∀ x ∈ res, CompositeIndex.block? x.1 = none)
    {F : List (G.variables ι).Point → StateRing}
    (hF : F ∈ formalFunctionals (G.variables ι) StateRing)
    (k : List (G.variables ι).Point) :
    truncatedOperator G V hA oN K F (res ++ k) =
      koszulSign StateRing (-1) ((G.variables ι).listDegree res) *
        truncatedOperator G V hA oN K (fun k' => F (res ++ k')) k := by
  induction res generalizing F with
  | nil => simp [GradedSpace.listDegree]
  | cons x res ih =>
    have hx := hres x List.mem_cons_self
    have h1 : truncatedOperator G V hA oN K F (x :: (res ++ k)) =
        koszulSign StateRing (-1) ((G.variables ι).degree x.1) *
          truncatedOperator G V hA oN K (insertion x F) (res ++ k) := by
      simp only [truncatedOperator, Pi.add_apply, Pi.smul_apply, smul_eq_mul, derivation_cons,
        mul_add]
      refine congrArg₂ (· + ·) ?_ ?_
      · rw [show (boundaryMap G hA).apply x = [] by
          obtain ⟨x | a, v⟩ := x
          · rfl
          · exact absurd hx (Option.some_ne_none _)]
        simp only [List.map_nil, List.sum_nil, mul_zero, zero_add]
        ring
      · simp only [collapseField, splitSum_cons]
        refine (add_eq_right.2 ?_).trans ?_
        · rw [splitSum_congr (Ψ := fun _ _ => 0) fun S T _ => by
            rw [operatorKernel_eq_nil_of_mem V G oN K ⟨x, List.mem_cons_self, hx⟩,
              listKernelValue_nil]]
          simp [splitSum]
        rw [← splitSum_const_mul]
        refine splitSum_congr fun S T _ => ?_
        rw [← listKernelValue_const_mul, ← listKernelValue_const_mul]
        refine listKernelValue_congr fun c hc => ?_
        obtain ⟨hlen, hdeg⟩ := isOddKernel_operatorKernel V G hn oN K hF S c hc
        have hswap := apply_append_comm hF hlen (m' := [x]) le_rfl [] T
        simp only [List.nil_append, List.singleton_append, GradedSpace.listDegree, List.map_cons,
          List.map_nil, List.sum_cons, List.sum_nil, add_zero] at hswap hdeg
        show _ = _ * F (x :: (c.2 ++ T))
        rcases hdeg with hd | hd
        · rw [hswap, ← mul_assoc]
          refine congrArg (· * _) ?_
          simp only [GradedSpace.listDegree] at hd ⊢
          rw [hd, koszulSign_comm ((G.variables ι).degree x.1), ← koszulSign_add_left,
            koszulSign_comm (-1)]
          simp only [koszulSign]
          congr 2
          rw [Int.negOnePow_eq_iff]
          exact ⟨(((G.variables ι).degree x.1) *
            (S.map fun y => (G.variables ι).degree y.1).sum), by ring⟩
        · have h0 : F (c.2 ++ x :: T) = 0 := by simpa using hd [] (x :: T)
          have h0' : F (x :: (c.2 ++ T)) = 0 := by simpa using hd [x] T
          rw [h0, h0', mul_zero, mul_zero]
    rw [List.cons_append, h1, ih (fun y hy => hres y (List.mem_cons_of_mem _ hy))
      (insertion_mem hF x), listDegree_cons, koszulSign_add_right, mul_assoc]
    rfl

end QuantisationTheory.BVBFV
