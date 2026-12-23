/-
Regular orders of Gaussian averages along identifications of residual fields.
-/
import Canon.Lemmas.QuantisationTheory.BVBFV.GluedGraphs.JoinedAverage
import Canon.Lemmas.QuantisationTheory.BVBFV.Reduction.LeafBound
import Canon.Lemmas.QuantisationTheory.BVBFV.Reduction.Pushforward
import Canon.Lemmas.QuantisationTheory.BVBFV.SingleClosedState
import Canon.Lemmas.QuantisationTheory.BVBFV.StateRegular.Orders

/-!
# Averages of regular series are regular

The average of a series of the variables of two pieces over the lines of an identification is, at
each order of the vertex variable and in front of fields of given words, a finite combination of
derivatives along residual coordinates, restricted to the image.  So with the vertex variable set
to one its orders are regular functionals of the fields when those of the series are, and it keeps
the bound on the vertex number.

## Main results

* `QuantisationTheory.BVBFV.GluedRegular.isLogSum_orderCoefficient_average`
* `QuantisationTheory.BVBFV.GluedRegular.hasWeightBound_average`
-/

open scoped Manifold ContDiff
open _root_.BVBFV FieldTheoryResults.BVBFV

set_option maxSynthPendingDepth 3

noncomputable section

namespace QuantisationTheory.BVBFV.GluedRegular

variable {n : ℕ} {P₁ P₂ P : PolarisedManifold n} (G : BoundaryGluing P₁ P₂ P)
  {gf₁ : GaugeFixing P₁} {gf₂ : GaugeFixing P₂} {gf : GaugeFixing P}
  {c₁ : ResidualBases gf₁} {c₂ : ResidualBases gf₂} {c : ResidualBases gf} {ι : Type}

section Entries

variable {k : ℕ} {w : Fin k → WordKind ι} {oN : Manifold.Orientation (𝓡 n) P.N}

/-- The orders of a series of the variables of both pieces on fields of the words `w` are
regular. -/
def HasRegularOrders (oN : Manifold.Orientation (𝓡 n) P.N) (w : Fin k → WordKind ι)
    (R : List (gluedVariables c₁ c₂ G ι).Point → StateRing) : Prop :=
  ∀ (K : ℕ) (e : ℤ) (r : List ((Bool × ι × (c₁.gaugeData.Res ⊕ c₂.gaugeData.Res)) × ℝ)),
    IsLogSum oN w fun q β => (PowerSeries.coeff K
      (R (variableList r (fun a => (w a).inDegree (q a)) β))).coeff e

variable {G}

/-- A derivative along a residual coordinate keeps regular orders. -/
theorem HasRegularOrders.insertion {R : List (gluedVariables c₁ c₂ G ι).Point → StateRing}
    (hR : HasRegularOrders G oN w R)
    (y : (Bool × ι × (c₁.gaugeData.Res ⊕ c₂.gaugeData.Res)) × ℝ) :
    HasRegularOrders G oN w (insertion (residualEntry G c₁ c₂ y) R) :=
  fun K e r => hR K e (y :: r)

variable [Fintype ι]
  (M : Bool × ι × c.gaugeData.Res → Bool × ι × (c₁.gaugeData.Res ⊕ c₂.gaugeData.Res) → ℝ)

/-- The restriction to the image leaves composite fields alone. -/
theorem comap_imageMap_composite (R : List (gluedVariables c₁ c₂ G ι).Point → StateRing)
    {l : ℕ} (u : Fin l → FieldKind ι) (β : ∀ a, KindForms n P.N P.aPart (u a)) :
    comap (imageMap G c₁ c₂ c M) R
        (List.ofFn fun a => (⟨Sum.inr (u a), β a⟩ : (c.gaugeData.variables ι).Point)) =
      R (List.ofFn fun a => ⟨Sum.inr (u a), β a⟩) := by
  induction l generalizing R with
  | zero => simp
  | succ l ih =>
    rw [List.ofFn_succ, List.ofFn_succ, comap_cons]
    show comap _ (BVBFV.insertion _ R) _ + 0 = _
    rw [add_zero, ih (BVBFV.insertion _ R) (fun a => u a.succ) fun a => β a.succ]
    rfl

/-- The restriction to the image keeps regular orders. -/
theorem isLogSum_comap_imageMap
    {R : List (gluedVariables c₁ c₂ G ι).Point → StateRing} (hR : HasRegularOrders G oN w R)
    (K : ℕ) (e : ℤ) (r : List ((Bool × ι × c.gaugeData.Res) × ℝ)) :
    IsLogSum oN w fun q β => (PowerSeries.coeff K (comap (imageMap G c₁ c₂ c M) R
      (variableList r (fun a => (w a).inDegree (q a)) β))).coeff e := by
  induction r generalizing R with
  | nil =>
    refine (congrArg (IsLogSum oN w) (funext fun q => funext fun β => ?_)).mpr (hR K e [])
    exact congrArg (fun s : StateRing => (PowerSeries.coeff K s).coeff e)
      (comap_imageMap_composite M R _ β)
  | cons x r ih =>
    classical
    have h := isLogSum_finsetSum (oN := oN) (c := w)
      (Finset.univ.filter fun y =>
        coordinateDegree (Sum.elim c₁.gaugeData.deg c₂.gaugeData.deg) y =
          coordinateDegree c.gaugeData.deg x.1)
      fun y _ => ih (hR.insertion (y, M x.1 y • x.2))
    convert h using 3 with q β
    rw [variableList, List.map_cons, List.cons_append, comap_cons]
    simp only [residualVariable, GradedMap.apply, imageMap]
    erw [List.map_map, List.map_map, Finset.sum_map_toList]
    rw [map_sum, AddMonoidAlgebra.coeff_sum, Finsupp.finsetSum_apply]
    rfl

/-- The second derivatives keep regular orders. -/
theorem HasRegularOrders.entryContraction
    {R : List (gluedVariables c₁ c₂ G ι).Point → StateRing} (hR : HasRegularOrders G oN w R)
    (C : Bool × ι × (c₁.gaugeData.Res ⊕ c₂.gaugeData.Res) →
      Bool × ι × (c₁.gaugeData.Res ⊕ c₂.gaugeData.Res) → ℝ) :
    HasRegularOrders G oN w (entryContraction G c₁ c₂ C R) := fun K e r => by
  have h := isLogSum_finsetSum (oN := oN) (c := w) Finset.univ fun y _ =>
    isLogSum_finsetSum (oN := oN) (c := w) Finset.univ fun z _ =>
      (hR K e ((y, 1) :: (z, 1) :: r)).const_mul (C y z : ℂ)
  convert h using 3 with q β
  simp only [BVBFV.entryContraction, map_sum, AddMonoidAlgebra.coeff_sum, Finsupp.finsetSum_apply,
    Algebra.smul_def, PowerSeries.algebraMap_apply, PowerSeries.coeff_C_mul]
  refine Finset.sum_congr rfl fun y _ => Finset.sum_congr rfl fun z _ => ?_
  rw [← Algebra.smul_def, AddMonoidAlgebra.coeff_smul, Finsupp.smul_apply, Complex.real_smul]
  rfl

omit [Fintype ι] in
/-- The iterated second derivatives vanish where the series vanishes behind long lists. -/
theorem coeff_iterate_entryContraction_eq_zero [Fintype ι]
    (C : Bool × ι × (c₁.gaugeData.Res ⊕ c₂.gaugeData.Res) →
      Bool × ι × (c₁.gaugeData.Res ⊕ c₂.gaugeData.Res) → ℝ)
    {R : List (gluedVariables c₁ c₂ G ι).Point → StateRing} (K j : ℕ)
    {l : List (gluedVariables c₁ c₂ G ι).Point}
    (h : ∀ res : List ((Bool × ι × (c₁.gaugeData.Res ⊕ c₂.gaugeData.Res)) × ℝ),
      res.length = 2 * j → PowerSeries.coeff K (R (res.map (residualEntry G c₁ c₂) ++ l)) = 0) :
    PowerSeries.coeff K ((BVBFV.entryContraction G c₁ c₂ C)^[j] R l) = 0 := by
  induction j generalizing l with
  | zero => simpa using h [] rfl
  | succ j ih =>
    rw [Function.iterate_succ_apply']
    simp only [BVBFV.entryContraction, map_sum]
    refine Finset.sum_eq_zero fun y _ => Finset.sum_eq_zero fun z _ => coeff_smul_eq_zero _
      (ih fun res hres => ?_)
    have h' := h (res ++ [(y, 1), (z, 1)]) (by rw [List.length_append, hres]; simp; omega)
    simpa using h'

end Entries

section Average

variable [Fintype ι] {m : ℕ} {de : Fin m → ℤ}
  {e : Fin m → Bool × ι × (c₁.gaugeData.Res ⊕ c₂.gaugeData.Res) → ℝ}
  {q : Matrix (Fin m) (Fin m) ℝ}
  {M : Bool × ι × c.gaugeData.Res → Bool × ι × (c₁.gaugeData.Res ⊕ c₂.gaugeData.Res) → ℝ}
  {R : List (gluedVariables c₁ c₂ G ι).Point → StateRing}
  {Ψ₀ : List (c.gaugeData.variables ι).Point → StateRing}

/-- The restriction to the image adds no weight. -/
theorem weight_le_of_mem_imageMap : ∀ x, ∀ y ∈ (imageMap G c₁ c₂ c M).apply x,
    variableWeight y ≤ variableWeight x := by
  rintro ⟨x | a, v⟩ y hy <;>
    simp only [GradedMap.apply, imageMap, List.map_map, List.map_cons, List.map_nil,
      List.mem_singleton, List.mem_map, Function.comp] at hy
  · obtain ⟨z, -, rfl⟩ := hy; exact le_rfl
  · subst hy; exact le_rfl

variable (he : ∀ r y, coordinateDegree (Sum.elim c₁.gaugeData.deg c₂.gaugeData.deg) y ≠ de r →
    e r y = 0)
  (hR : R ∈ formalFunctionals (gluedVariables c₁ c₂ G ι) StateRing)
  (hΨ : IsSeriesExpectation de q _ (comap (reductionMap G c₁ c₂ c ι de e M) R) Ψ₀)

include hΨ

/-- **An average keeps the bound on the vertex number.** -/
theorem hasWeightBound_average {b : ℤ} (hb : HasWeightBound variableWeight b R) :
    HasWeightBound variableWeight b Ψ₀ := by
  refine HasWeightBound.of_isSeriesExpectation
    (w := fun x : ((c.gaugeData.variables ι).prod (lineSpace de)).Point =>
      x.1.elim (Sum.elim (fun _ => 1) fun a => a.2.1.1.length) fun _ => 1)
    (fun r => le_rfl) (hb.comap _ ?_) hΨ
  rintro ⟨(x | a) | r, v⟩ y hy <;>
    simp only [GradedMap.apply, reductionMap, List.map_map, List.map_cons, List.map_nil,
      List.mem_singleton, List.mem_map, Function.comp] at hy
  · obtain ⟨z, -, rfl⟩ := hy; exact le_rfl
  · subst hy; exact le_rfl
  · obtain ⟨z, -, rfl⟩ := hy; exact le_rfl

include he hR

/-- **The orders at one of an average are regular when those of the series are.** -/
theorem isLogSum_orderCoefficient_average {k : ℕ} {w : Fin k → WordKind ι}
    {oN : Manifold.Orientation (𝓡 n) P.N} {b : ℤ} (hb : HasWeightBound variableWeight b R)
    (hlong : ∀ K C : ℕ, ∃ B : ℕ,
      ∀ (res : List ((Bool × ι × (c₁.gaugeData.Res ⊕ c₂.gaugeData.Res)) × ℝ))
        (l : List (gluedVariables c₁ c₂ G ι).Point),
        (l.map variableWeight).sum ≤ C → B < res.length →
          PowerSeries.coeff K (R (res.map (residualEntry G c₁ c₂) ++ l)) = 0)
    (hreg : HasRegularOrders G oN w R)
    {f : List (c.gaugeData.variables ι).Point → LaurentSeries ℂ} (hf : IsValueAtOne Ψ₀ f)
    (r : List ((Bool × ι × c.gaugeData.Res) × ℝ)) (p : ℤ) :
    IsLogSum oN w (orderCoefficient f r w p) := by
  classical
  set s : List (Option (Bool × List ι)) :=
    List.replicate r.length none ++ List.ofFn fun a => some ((w a).1, (w a).2.1) with hs
  obtain ⟨B₀, -, hK, -⟩ := exists_lower_of_hasWeightBound (G := c.gaugeData)
    (hasWeightBound_average G hΨ hb) hf (Set.finite_singleton s)
  set L := fun (q' : Fin k → ℕ) (β : ∀ a, KindForms n P.N P.aPart ((w a).inDegree (q' a))) =>
    (variableList r (fun a => (w a).inDegree (q' a)) β : List (c.gaugeData.variables ι).Point)
  have hshape : ∀ q' β, wordShape (G := c.gaugeData) (L q' β) = s := by
    intro q' β
    simp [L, hs, wordShape, variableList, Function.comp_def, residualVariable,
      CompositeIndex.block?, List.map_const']
  set C := (s.map fun o => o.elim 1 fun b => b.2.length).sum
  choose B hB using fun K => hlong K C
  have hzero : ∀ K j q' β, B K < 2 * j → PowerSeries.coeff K (comap (imageMap G c₁ c₂ c M)
      ((BVBFV.entryContraction G c₁ c₂ (lineTensor c₁ c₂ e q))^[j] R) (L q' β)) = 0 := by
    intro K j q' β hj
    rw [comap, map_list_sum, List.map_map]
    refine List.sum_eq_zero fun a ha => ?_
    obtain ⟨t, ht, rfl⟩ := List.mem_map.1 ha
    refine coeff_iterate_entryContraction_eq_zero _ K j fun res hres => hB K res t ?_ (by omega)
    exact (sum_map_le_of_mem_choices _ (weight_le_of_mem_imageMap G) ht).trans
      (sum_variableWeight_eq_of_wordShape (hshape q' β)).le
  have heq : orderCoefficient f r w p = fun q' β =>
      ∑ K ∈ Finset.range ((2 * p + B₀).toNat + 1), ∑ j ∈ Finset.range (B K + 1),
        (hbarMonomial ((Complex.I / 2) ^ j / (j.factorial : ℂ)) j *
          PowerSeries.coeff K (comap (imageMap G c₁ c₂ c M)
            ((BVBFV.entryContraction G c₁ c₂ (lineTensor c₁ c₂ e q))^[j] R) (L q' β))).coeff p := by
    funext q' β
    refine ((hf _ p).2.trans (finsum_eq_sum_of_support_subset _ fun K hne => ?_)).trans
      (Finset.sum_congr rfl fun K _ => ?_)
    · have h := hK (L q' β) (hshape q' β) K p hne
      simp only [Finset.coe_range, Set.mem_Iio]
      omega
    · rw [coeff_eq_finsum_entryContraction G c₁ c₂ c M he hR hΨ,
        finsum_eq_sum_of_support_subset (s := Finset.range (B K + 1)) _ fun j hj => ?_,
        AddMonoidAlgebra.coeff_sum, Finsupp.finsetSum_apply]
      · by_contra hc
        simp only [Finset.coe_range, Set.mem_Iio, not_lt] at hc
        exact hj (mul_eq_zero_of_right _ (hzero K j q' β (by omega)))
  rw [heq]
  refine isLogSum_finsetSum _ fun K _ => isLogSum_finsetSum _ fun j _ =>
    isLogSum_coeff_mul _ (fun e' => isLogSum_comap_imageMap M ?_ K e' r) p
  clear * - hreg
  induction j with
  | zero => exact hreg
  | succ j ih =>
    rw [Function.iterate_succ_apply']
    exact ih.entryContraction _

end Average

end QuantisationTheory.BVBFV.GluedRegular

end
