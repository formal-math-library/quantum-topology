/-
The integral of a joined graph is the pairing of the fibre integrals of the pieces.
-/
import Canon.Lemmas.FieldTheory.BVBFV.Stokes.OperatorSide.Weights
import Canon.Lemmas.QuantisationTheory.BVBFV.GluedGraphs.FrameSigns
import Canon.Lemmas.QuantisationTheory.BVBFV.GluedGraphs.JoinedBulk
import Canon.Lemmas.QuantisationTheory.BVBFV.GluedGraphs.JoinedDictionary
import Canon.Lemmas.QuantisationTheory.BVBFV.GluedGraphs.JoinedSign
import Canon.Lemmas.QuantisationTheory.BVBFV.GluedGraphs.KernelPair
import Canon.Lemmas.QuantisationTheory.BVBFV.GluedGraphs.SinglePiece

/-!
# The integral of a joined graph

The integral of a crossed pairing over configurations in both pieces, for forms made from those of
the pieces, is up to an explicit sign the integral over tuples of seam points of the product of the
fibre integrals of the factors of the pieces.

## Main definitions

* `QuantisationTheory.BVBFV.joinedIntegralExponent`: the exponent of the sign.
* `QuantisationTheory.BVBFV.seamPairIntegral`: the integral over the seam.

## Main results

* `QuantisationTheory.BVBFV.isConfigurationIntegrable_and_integral_crossedIntegrand`
* `QuantisationTheory.BVBFV.crossValue_mul_configurationIntegral_crossedIntegrand`

This file contains lemmas and auxiliary definitions only.
-/

open MeasureTheory Function Set
open scoped Manifold ContDiff
open _root_.BVBFV

set_option maxSynthPendingDepth 3

noncomputable section

namespace QuantisationTheory.BVBFV

/-- Units behind a product do not change it. -/
theorem wedgeValue_units_append {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (l : List (HomForm E)) :
    ∀ U : List (HomForm E), (∀ u ∈ U, u = unitForm E) → ∀ {N : ℕ} (w : Fin N → E),
      wedgeValue (l ++ U) w = wedgeValue l w
  | [], _, _, w => by rw [List.append_nil]
  | u :: U, h, _, w => by
    rw [h u List.mem_cons_self, wedgeValue_unitForm_behind]
    exact wedgeValue_units_append l U (fun v hv => h v (List.mem_cons_of_mem _ hv)) w

/-- **The integrand of a crossed pairing is a form of top degree.** -/
theorem isTopForm_crossedIntegrand {n : ℕ} {M : Type} [TopologicalSpace M]
    [ChartedSpace (EuclideanHalfSpace (n + 1)) M] [IsManifold (𝓡∂ (n + 1)) ∞ M]
    {N : Type} [TopologicalSpace N] [ChartedSpace (EuclideanSpace ℝ (Fin n)) N]
    [IsManifold (𝓡 n) ∞ N] {ι : Type} {V : Interaction n M ι} {G : GaugeData n M N} {k : ℕ}
    {τ : Fin k → V.Monomial} {l : List (G.variables ι).Point} (bulk : Bool → Set M)
    (bdry : Bool → Set N) (side : G.Res → Bool)
    (part : Fin k ⊕ Fin (boundaryCount G l) → Bool)
    (p : GraphEnd V G τ l → GraphEnd V G τ l) :
    IsTopForm (crossedIntegrand V G τ l bulk bdry side part p) := fun x y => by
  by_cases h : (∀ v, x v ∈ bulk (part (Sum.inl v))) ∧ ∀ b, y b ∈ bdry (part (Sum.inr b))
  · refine ⟨(((sortingSign (actionOrder V G τ l (HalfEdge.rank (pairingGraph p))) *
        dataSign (k * (n + 1) + boundaryCount G l * n : ℕ) (crossedData V G τ l side p) :
          ℤˣ) : ℤ) : ℂ) • (Complex.ofRealCLM.compContinuousAlternatingMap (wedgeForm
        (k * (n + 1) + boundaryCount G l * n)
          ((graphFactors V G τ l (pairingGraph p) x y).map Prod.fst))).toAlternatingMap,
      fun w => ?_⟩
    rw [crossedIntegrand, if_pos h]
    show _ = _ * ((wedgeForm _ _ w : ℝ) : ℂ)
    rw [wedgeForm_apply]
  · exact ⟨0, fun w => by rw [crossedIntegrand, if_neg h]; rfl⟩

section Seam

variable {n : ℕ} {M : Type} [TopologicalSpace M] [ChartedSpace (EuclideanHalfSpace (n + 1)) M]
  [IsManifold (𝓡∂ (n + 1)) ∞ M]
  {N : Type} [TopologicalSpace N] [ChartedSpace (EuclideanSpace ℝ (Fin n)) N]
  [IsManifold (𝓡 n) ∞ N]
  {ι : Type} {V : Interaction n M ι} {G : GaugeData n M N} {K k : ℕ} {τ : Fin K → V.Monomial}
  {inA : Bool} {i : Fin k → ι} {a : List (G.variables ι).Point}

omit [IsManifold (𝓡∂ (n + 1)) ∞ M] in
/-- Fields that vanish on the seam kill the factors with such a point on it. -/
theorem wedgeForm_frontFactors_eq_zero {S : Type*} (P : HalfEdge V G τ (frontRef inA i a) →
      HalfEdge V G τ (frontRef inA i a) ⊕ Fin (frontRef inA i a).length)
    (x : Fin K → M) (σ : S → N) (s : Fin k → S) (y : Fin (boundaryCount G a) → N)
    (hy : ∃ v, y v ∈ range σ)
    (hfield : ∀ b s, (boundaryForm (G := G) ((boundaryPositions G a).get b) (σ s)).2 = 0) {D : ℕ} :
    wedgeForm D (frontFactors P x (Fin.append (σ ∘ s) y)) = 0 := by
  obtain ⟨v, t, ht⟩ := hy
  have hz : (Sum.inl (Sum.inr (frontBehindVertex inA i a (fun _ => 0) 0 v)) :
      GraphSlot V G τ (frontRef inA i a)) ∈ frontRest V G τ (frontRef inA i a) k P :=
    List.mem_append_left _ (List.mem_append_right _ (List.mem_map.2 ⟨_,
      List.mem_filter.2 ⟨List.mem_finRange _, by simp [frontBehindVertex]⟩, rfl⟩))
  ext w
  rw [wedgeForm_apply]
  refine _root_.BVBFV.wedgeValue_eq_zero_of_mem
    (q := (boundaryForm (G := G) ((boundaryPositions G a).get v) (σ t)).1)
    (List.mem_map.2 ⟨_, hz, ?_⟩) w
  rw [slotHom_boundary]
  have hp := frontPoints_behind inA i a σ s y v
  simp only [frontPoints] at hp
  rw [hp, boundaryForm_congr (G := G) (l := a) (a := (boundaryPositions G a).get v) (by
    rw [get_boundaryPositions_frontRef_behind, get_behindPosition]) (y v), ← ht]
  refine Sigma.ext rfl (heq_of_eq ?_)
  ext u
  simp only [HomForm.comp, hfield v t]
  rfl

end Seam

variable {n : ℕ} {P₁ P₂ P : PolarisedManifold n} (Gl : BoundaryGluing P₁ P₂ P)
  {gf₁ : GaugeFixing P₁} {gf₂ : GaugeFixing P₂} (c₁ : ResidualBases gf₁)
  (c₂ : ResidualBases gf₂)
  {chi : (r : c₁.gaugeData.Res ⊕ c₂.gaugeData.Res) → (x : P.M) →
    TangentSpace (𝓡∂ (n + 1)) x [⋀^Fin (joinedDegree c₁ c₂ r)]→L[ℝ] ℝ}
  {chiDual : (r : c₁.gaugeData.Res ⊕ c₂.gaugeData.Res) → (x : P.M) →
    TangentSpace (𝓡∂ (n + 1)) x [⋀^Fin (n + 1 - joinedDegree c₁ c₂ r)]→L[ℝ] ℝ}
  {eta : (p : P.M × P.M) →
    TangentSpace ((𝓡∂ (n + 1)).prod (𝓡∂ (n + 1))) p [⋀^Fin n]→L[ℝ] ℝ}
  {ι : Type} {V : Interaction n P.M ι} {V₁ : Interaction n P₁.M ι} {V₂ : Interaction n P₂.M ι}
  {K K₁ K₂ : ℕ} {τ : Fin K → V.Monomial}
  {l : List ((joinedData c₁ c₂ Gl chi chiDual eta).variables ι).Point}
  {τ₁ : Fin K₁ → V₁.Monomial} {a : List (c₁.gaugeData.variables ι).Point}
  {τ₂ : Fin K₂ → V₂.Monomial} {c : List (c₂.gaugeData.variables ι).Point} {k : ℕ}
  (S : PartSplit (G := joinedData c₁ c₂ Gl chi chiDual eta) Sum.isRight τ l τ₁ a τ₂ c)
  (D : SeamPairings (endField (V := V₁) (τ := τ₁) (l := a))
    (endField (V := V₂) (τ := τ₂) (l := c)) endOk endOk k)


/-- The integral over tuples of seam points of the product of the fibre integrals of both
pieces. -/
def seamPairIntegral (D₁ D₂ : ℕ) : ℂ :=
  configurationIntegral P.orientation Gl.seamOrientation
    (frontPairIntegrand Gl (graphFst D) (graphSnd D) D₁ D₂)

/-- The exponent of the sign of the integral of a joined graph. -/
def joinedIntegralExponent (D₁ D₂ : ℕ) : ℤ :=
  let d₁ : ℤ := (K₁ : ℤ) * (n + 1) + (boundaryCount c₁.gaugeData a : ℤ) * n
  let d₂ : ℤ := (K₂ : ℤ) * (n + 1) + (boundaryCount c₂.gaugeData c : ℤ) * n
  joinedExponent S D (fun j => (crossDegree D j : ℤ)) ((D₁ : ℤ) + d₁) +
    ((n : ℤ) * ∑ j : Fin k, ((j : ℕ) : ℤ) * (crossDegree D j : ℤ) + d₁ * D₂ +
      (k : ℤ) * n * (d₁ + d₂))

open Classical in
/-- The sign of the crossings replaced by single factors. -/
def mergedSign : ℝ :=
  signValue (itemSign (joinedItemDegree D) ((joinedIndices S D).map (crossedFactor S D))
      ((actionSlots V (joinedData c₁ c₂ Gl chi chiDual eta) τ l).map (joinedEmb S D)) *
    dataSign
      (configurationDimension n K (boundaryCount (joinedData c₁ c₂ Gl chi chiDual eta) l) : ℕ)
      (factorsData ((joinedIndices S D).map (crossedFactor S D))))

/-- A product of crossing signs is a sign. -/
theorem prod_crossSign_mul_self : (∏ r, crossSign D r) * ∏ r, crossSign D r = 1 := by
  rw [← Finset.prod_mul_distrib]
  refine Finset.prod_eq_one fun r _ => ?_
  unfold crossSign
  split
  · rw [← mul_pow]; norm_num
  · exact one_mul 1

/-- An interior point does not lie on the seam of the first piece. -/
theorem notMem_range_seamPointFst {x : P₁.M} (hx : (𝓡∂ (n + 1)).IsInteriorPoint x) :
    x ∉ range (seamPointFst Gl) := by
  rintro ⟨s, rfl⟩
  exact (ModelWithCorners.isBoundaryPoint_iff_not_isInteriorPoint _).1
    (isBoundaryPoint_incl P₁ _) hx

/-- An interior point does not lie on the seam of the second piece. -/
theorem notMem_range_seamPointSnd {x : P₂.M} (hx : (𝓡∂ (n + 1)).IsInteriorPoint x) :
    x ∉ range (seamPointSnd Gl) := by
  rintro ⟨s, rfl⟩
  exact (ModelWithCorners.isBoundaryPoint_iff_not_isInteriorPoint _).1
    (isBoundaryPoint_incl P₂ _) hx

/-- The differentials of the map of boundary points into both pieces can be inverted. -/
theorem isInvertible_pointsTangent_outer {m : ℕ} (x : Fin K → P.M) (z : Fin m → P.N) :
    (pointsTangent (n := n) (id : P.M → P.M) Gl.outer x z).IsInvertible := by
  have hb : Bijective (pointsTangent (n := n) (id : P.M → P.M) Gl.outer x z) := by
    have ho : ∀ v, Bijective (mfderiv (𝓡 n) (𝓡 n) Gl.outer (z v)) := fun v =>
      (isPointMap_outer Gl (isOpen_univ : IsOpen (univ : Set P.N))).bijective (z v) (mem_univ _)
    refine ⟨fun u u' h => Prod.ext (funext fun v => ?_) (funext fun v => ?_), fun q => ?_⟩
    · have := congrFun (congrArg Prod.fst h) v
      simp only [pointsTangent, mfderiv_id, ContinuousLinearMap.prod_apply,
        ContinuousLinearMap.pi_apply] at this
      exact this
    · exact (ho v).injective (congrFun (congrArg Prod.snd h) v)
    · choose u hu using fun v => (ho v).surjective (q.2 v)
      refine ⟨(q.1, u), Prod.ext (funext fun v => ?_) (funext fun v => hu v)⟩
      simp only [pointsTangent, mfderiv_id, ContinuousLinearMap.prod_apply,
        ContinuousLinearMap.pi_apply]
      rfl
  exact ⟨(LinearEquiv.ofBijective (pointsTangent id Gl.outer x z).toLinearMap hb
    ).toContinuousLinearEquiv, ContinuousLinearMap.ext fun _ => rfl⟩

/-- The vectors at configurations of both pieces, glued. -/
def gluedVector {K₁ K₂ K m₁ m₂ m : ℕ} (σ : Fin K₁ ⊕ Fin K₂ ≃ Fin K) (ρ : Fin m₁ ⊕ Fin m₂ ≃ Fin m)
    (x₁ : Fin K₁ → P₁.M) (y₁ : Fin m₁ → P₁.N) (x₂ : Fin K₂ → P₂.M) (y₂ : Fin m₂ → P₂.N)
    (z : Fin m → P.N) :
    ConfigurationVector n K₁ m₁ × ConfigurationVector n K₂ m₂ →L[ℝ] ConfigurationVector n K m :=
  (pointsTangent id Gl.outer (splitFamily σ (fun j => Gl.fold (Sum.inl (x₁ j)))
      fun j => Gl.fold (Sum.inr (x₂ j))) z).inverse.comp
    ((splitVector n σ ρ).toLinearMap.toContinuousLinearMap.comp
      ((pointsTangent (Gl.fold ∘ Sum.inl) (Sum.inl : P₁.N → P₁.N ⊕ P₂.N) x₁ y₁).prodMap
        (pointsTangent (Gl.fold ∘ Sum.inr) (Sum.inr : P₂.N → P₁.N ⊕ P₂.N) x₂ y₂)))

/-- The glued vectors are those of a glued configuration. -/
theorem isGluedTangent_gluedVector {x₁ : Fin K₁ → P₁.M}
    {y₁ : Fin (boundaryCount c₁.gaugeData a) → P₁.N} {x₂ : Fin K₂ → P₂.M}
    {y₂ : Fin (boundaryCount c₂.gaugeData c) → P₂.N}
    (z : Fin (boundaryCount (joinedData c₁ c₂ Gl chi chiDual eta) l) → P.N) :
    IsGluedTangent Gl S x₁ x₂ z (gluedVector Gl S.bulk S.boundary x₁ y₁ x₂ y₂ z) := by
  set x := splitFamily S.bulk (fun j => Gl.fold (Sum.inl (x₁ j)))
    fun j => Gl.fold (Sum.inr (x₂ j))
  set T := gluedVector Gl S.bulk S.boundary x₁ y₁ x₂ y₂ z with hT
  have hJ : ∀ u, pointsTangent id Gl.outer x z (T u) = splitVector n S.bulk S.boundary
      (pointsTangent (Gl.fold ∘ Sum.inl) (Sum.inl : P₁.N → P₁.N ⊕ P₂.N) x₁ y₁ u.1,
        pointsTangent (Gl.fold ∘ Sum.inr) (Sum.inr : P₂.N → P₁.N ⊕ P₂.N) x₂ y₂ u.2) := fun u =>
    (isInvertible_pointsTangent_outer Gl x z).self_apply_inverse _
  constructor
  · intro u j
    have h := congrFun (congrArg Prod.fst (hJ u)) (S.bulk (Sum.inl j))
    simp only [pointsTangent, mfderiv_id, splitVector_apply, splitFamily_inl,
      ContinuousLinearMap.prod_apply, ContinuousLinearMap.pi_apply] at h
    exact h
  · intro u j
    have h := congrFun (congrArg Prod.fst (hJ u)) (S.bulk (Sum.inr j))
    simp only [pointsTangent, mfderiv_id, splitVector_apply, splitFamily_inr,
      ContinuousLinearMap.prod_apply, ContinuousLinearMap.pi_apply] at h
    exact h
  · intro u b
    have h := congrFun (congrArg Prod.snd (hJ u)) (S.boundary (Sum.inl b))
    simp only [pointsTangent, splitVector_apply, splitFamily_inl, ContinuousLinearMap.prod_apply,
      ContinuousLinearMap.pi_apply] at h
    exact h.trans (DFunLike.congr_fun (mfderiv_sumInl (I := 𝓡 n) (M := P₁.N) (M' := P₂.N)
      (p := Sum.inl (y₁ b))) _)
  · intro u b
    have h := congrFun (congrArg Prod.snd (hJ u)) (S.boundary (Sum.inr b))
    simp only [pointsTangent, splitVector_apply, splitFamily_inr, ContinuousLinearMap.prod_apply,
      ContinuousLinearMap.pi_apply] at h
    exact h.trans (DFunLike.congr_fun (mfderiv_sumInr (I := 𝓡 n) (M := P₁.N) (M' := P₂.N)
      (q' := y₂ b)) _)

/-- The degree of a product of forms. -/
theorem degreeSum_cast_map {J E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (φ : J → HomForm E) (f : J → ℤ) :
    ∀ L : List J, (∀ i ∈ L, ((φ i).1 : ℤ) = f i) → (degreeSum (L.map φ) : ℤ) = (L.map f).sum
  | [], _ => rfl
  | i :: L, h => by
    have := degreeSum_cast_map φ f L fun j hj => h j (List.mem_cons_of_mem _ hj)
    simp [degreeSum, h i List.mem_cons_self, this]

/-- The degree of what replaces a crossing, in the joined graph. -/
theorem sum_mergedIndices (hm : IsMatchedSplit S)
    (hLL : ∀ r j j', D.end₂ r = Sum.inr j → D.end₁ r = Sum.inr j' →
      variableFormDegree c₂.gaugeData (c.get j.1).1 +
        variableFormDegree c₁.gaugeData (a.get j'.1).1 = n) (r : Fin k) :
    (((mergedIndices S D r).map (crossedFactor S D)).map fun f => f.1.1).sum =
      (crossDegree D r : ℤ) := by
  rw [crossDegree_eq Gl c₁ c₂ (S := S) D hLL r]
  show ((seamCrossing S D r).merged.map fun f => f.1.1).sum = _
  rcases e₂ : D.end₂ r with x | j
  · obtain ⟨hf, hme⟩ := seamCrossing_of_inl S D hm e₂
    simp [hme, hf]
  · rcases e₁ : D.end₁ r with g | j'
    · obtain ⟨hs, hme⟩ := seamCrossing_of_inr_inl S D hm e₂ e₁
      simp [hme, hs]
    · obtain ⟨hf, hs, -, -, hme⟩ := seamCrossing_of_inr_inr S D hm e₂ e₁
      have := hLL r j j' e₂ e₁
      simp [hme, hf, hs, -List.get_eq_getElem]
      omega

/-- The degrees away from the seam and at the crossings fill the configurations of both pieces. -/
theorem sum_uncrossedIndices (hm : IsMatchedSplit S)
    (hLL : ∀ r j j', D.end₂ r = Sum.inr j → D.end₁ r = Sum.inr j' →
      variableFormDegree c₂.gaugeData (c.get j.1).1 +
        variableFormDegree c₁.gaugeData (a.get j'.1).1 = n)
    {D₁ D₂ : ℕ} (hD : D₁ + D₂ = k * n)
    (hD₁ : ((frontRest V₁ c₁.gaugeData τ₁ (frontRef false D.1.1 a) k (graphFst D)).map
        (slotDegree (graphFst D))).sum =
      D₁ + (K₁ * (n + 1) + boundaryCount c₁.gaugeData a * n))
    (hD₂ : ((frontRest V₂ c₂.gaugeData τ₂ (frontRef true D.1.1 c) k (graphSnd D)).map
        (slotDegree (graphSnd D))).sum =
      D₂ + (K₂ * (n + 1) + boundaryCount c₂.gaugeData c * n)) :
    (((uncrossedIndices S D).map (crossedFactor S D)).map fun f => f.1.1).sum +
        ∑ r, (crossDegree D r : ℤ) =
      ((K₁ * (n + 1) + boundaryCount c₁.gaugeData a * n +
        (K₂ * (n + 1) + boundaryCount c₂.gaugeData c * n) : ℕ) : ℤ) := by
  have h := ((pieceIndices_perm D).map fun i => (pieceFactor S D i).1.1).sum_eq
  have h' := congrArg (fun L => (L.map fun f => f.1.1).sum)
    (map_pieceFactor_openedIndices S D hm.res_fst hm.res_snd hm.coeff_fst hm.coeff_snd)
  have ho : ((List.ofFn (seamCrossing S D)).flatMap Crossing.opened |>.map fun f => f.1.1).sum =
      ∑ r, ((crossDegree D r : ℤ) + n) := by
    have := sum_fst_opened (List.ofFn (seamCrossing S D))
    simp only [factorsData, List.map_map, List.map_ofFn, Function.comp_def, List.sum_ofFn] at this
    refine this.trans (Finset.sum_congr rfl fun r _ => ?_)
    rw [crossDegree_eq Gl c₁ c₂ (S := S) D hLL r]
    ring
  simp only [List.map_map, Function.comp_def, List.map_append, List.sum_append, pieceIndices,
    pieceFactor, Sum.elim_inl, Sum.elim_inr, slotData] at h h' ho ⊢
  rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
    nsmul_eq_mul] at ho
  have c₁' := congrArg (Nat.cast : ℕ → ℤ) hD₁
  have c₂' := congrArg (Nat.cast : ℕ → ℤ) hD₂
  have c₃' := congrArg (Nat.cast : ℕ → ℤ) hD
  push_cast [Nat.cast_list_sum, List.map_map, Function.comp_def] at c₁' c₂' c₃' ⊢
  linarith

open Classical in
/-- **The integrand of a joined graph is integrable, and its integral**, where no value of the seam
at a pair of residual coordinates vanishes for the first. -/
theorem isConfigurationIntegrable_and_integral_crossedIntegrand (hn : 1 ≤ n) (hm : IsMatchedSplit S)
    (h : IsGluedSplit Gl S) (hfst : S.resFst = Sum.inl) (hsnd : S.resSnd = Sum.inr)
    (hJ : IsJoinedForms Gl c₁ c₂ chi chiDual eta)
    (hLL : ∀ r j j', D.end₂ r = Sum.inr j → D.end₁ r = Sum.inr j' →
      variableFormDegree c₂.gaugeData (c.get j.1).1 +
        variableFormDegree c₁.gaugeData (a.get j'.1).1 = n)
    (hfield₁ : ∀ b s, (boundaryForm (G := c₁.gaugeData)
      ((boundaryPositions c₁.gaugeData a).get b) (Gl.seam₁ s)).2 = 0)
    (hfield₂ : ∀ b s, (boundaryForm (G := c₂.gaugeData)
      ((boundaryPositions c₂.gaugeData c).get b) (Gl.seam₂ s)).2 = 0)
    {D₁ D₂ : ℕ} (hD : D₁ + D₂ = k * n)
    (hD₁ : ((frontRest V₁ c₁.gaugeData τ₁ (frontRef false D.1.1 a) k (graphFst D)).map
        (slotDegree (graphFst D))).sum =
      D₁ + (K₁ * (n + 1) + boundaryCount c₁.gaugeData a * n))
    (hD₂ : ((frontRest V₂ c₂.gaugeData τ₂ (frontRef true D.1.1 c) k (graphSnd D)).map
        (slotDegree (graphSnd D))).sum =
      D₂ + (K₂ * (n + 1) + boundaryCount c₂.gaugeData c * n))
    (hint : ∀ p e, IntegrableOn
      (tripleValue Gl (frontFactors (graphFst D)) (frontFactors (graphSnd D)) p e)
      ((configurationTarget p.1.1 p.1.2 ×ˢ configurationTarget p.2.1 p.2.2) ×ˢ
        (univ.pi fun r => (extChartAt (𝓡 n) (e r)).target))
      ((volume.prod volume).prod volume))
    (hfib₁ : ∀ (b : (Fin K₁ → P₁.M) × (Fin (boundaryCount c₁.gaugeData a) → P₁.N))
      (e : Fin k → Gl.S), ∀ᵐ v : PowerVector n k, v ∈ powerTarget e →
        IntegrableOn (fibreValue P₁.orientation P₁.boundaryOrientation (frontFactors (graphFst D))
            D₁ b.1 b.2 (Gl.seam₁ ∘ fun r => (extChartAt (𝓡 n) (e r)).symm (v r)))
          (fibreTarget b.1 b.2 (Gl.seam₁ ∘ fun r => (extChartAt (𝓡 n) (e r)).symm (v r))))
    (hfib₂ : ∀ (b : (Fin K₂ → P₂.M) × (Fin (boundaryCount c₂.gaugeData c) → P₂.N))
      (e : Fin k → Gl.S), ∀ᵐ v : PowerVector n k, v ∈ powerTarget e →
        IntegrableOn (fibreValue P₂.orientation P₂.boundaryOrientation (frontFactors (graphSnd D))
            D₂ b.1 b.2 (Gl.seam₂ ∘ fun r => (extChartAt (𝓡 n) (e r)).symm (v r)))
          (fibreTarget b.1 b.2 (Gl.seam₂ ∘ fun r => (extChartAt (𝓡 n) (e r)).symm (v r)))) :
    ((∏ r, (crossValue Gl D r : ℂ)) ≠ 0 →
        IsConfigurationIntegrable P.orientation P.boundaryOrientation
          (crossedIntegrand V (joinedData c₁ c₂ Gl chi chiDual eta) τ l (joinedBulk Gl)
            (joinedBdry Gl) Sum.isRight S.part (joinedPairing S D))) ∧
    (∏ r, (crossValue Gl D r : ℂ)) * configurationIntegral P.orientation P.boundaryOrientation
        (crossedIntegrand V (joinedData c₁ c₂ Gl chi chiDual eta) τ l (joinedBulk Gl)
          (joinedBdry Gl) Sum.isRight S.part (joinedPairing S D)) =
      (∏ r, (crossSign D r : ℂ)) *
        (signValue ((joinedIntegralExponent Gl c₁ c₂ S D D₁ D₂).negOnePow *
          frontRestSign k (graphFst D) * frontRestSign k (graphSnd D)) : ℂ) *
        seamPairIntegral Gl c₁ c₂ D D₁ D₂ := by
  set m := boundaryCount (joinedData c₁ c₂ Gl chi chiDual eta) l with hm_def
  set σ := S.bulk
  set ρ := S.boundary
  set dims := (K₁ * (n + 1) + boundaryCount c₁.gaugeData a * n) +
    (K₂ * (n + 1) + boundaryCount c₂.gaugeData c * n) with hdims
  have hKm : configurationDimension n K m = dims := splitVector_dimension n σ ρ
  set sj := mergedSign Gl c₁ c₂ S D with hsj
  have hsj2 : sj * sj = 1 := signValue_mul_self _
  set cv := ∏ r, crossValue Gl D r
  set cs := ∏ r, crossSign D r
  have hcs2 : cs * cs = 1 := prod_crossSign_mul_self _ _ D
  set F := crossedIntegrand V (joinedData c₁ c₂ Gl chi chiDual eta) τ l (joinedBulk Gl)
    (joinedBdry Gl) Sum.isRight S.part (joinedPairing S D) with hF
  set Γ := pairingGraph (joinedPairing S D)
  -- The integrand as a product of forms on its support.
  have hΓ : ∀ h p, Γ h = Sum.inr p → CompositeIndex.block? (l.get p).1 = none := by
    intro h p e
    simp only [Γ, pairingGraph] at e
    rcases e' : joinedPairing S D (Sum.inl h) with g | q <;> simp [e'] at e
    exact e ▸ q.2
  have hFval : ∀ x z, (∀ v, x v ∈ joinedBulk Gl (S.part (Sum.inl v))) →
      (∀ b, z b ∈ joinedBdry Gl (S.part (Sum.inr b))) → ∀ w, F x z w =
        ((sj * wedgeValue ((joinedIndices S D).map (crossedHom S D x z)) w : ℝ) : ℂ) := by
    intro x z hx hz w
    simp only [F, crossedIntegrand, if_pos (And.intro hx hz)]
    rw [graphFactors_eq_map_slots _ hΓ, List.map_map, ← Complex.ofReal_intCast,
      ← Complex.ofReal_mul, Complex.ofReal_inj, hsj, mergedSign,
      ← crossedSign_mul_wedgeValue S D hm hLL (crossedHom S D x z)
        (fun i _ => degree_crossedHom Gl c₁ c₂ D x z i) w]
    refine congrArg₂ (· * ·) rfl ?_
    simp only [crossedIndices, List.map_append, List.map_map, List.map_flatMap]
    refine (wedgeValue_units_append _ _ (fun u hu => ?_) w).symm
    obtain ⟨ab, -, hu⟩ := List.mem_flatMap.1 hu
    simp only [List.map_cons, List.map_nil, List.mem_cons, List.not_mem_nil, or_false] at hu
    rcases hu with rfl | rfl <;> rfl
  -- The form on configurations of the boundaries of both pieces.
  set B : (Fin K → P.M) → (Fin m → P₁.N ⊕ P₂.N) →
      (Fin (K * (n + 1) + m * n) → ConfigurationVector n K m) → ℂ := fun x y w =>
    if h : ∀ b, y b ∈ range Gl.outer then ((sj * cs * cv : ℝ) : ℂ) * F x (fun b => (h b).choose)
      ((pointsTangent id Gl.outer x fun b => (h b).choose).inverse ∘ w) else 0 with hBdef
  have hpull : piecePullback id Gl.outer B = fun x z w => ((sj * cs * cv : ℝ) : ℂ) * F x z w := by
    funext x z w
    have h : ∀ b, (Gl.outer ∘ z) b ∈ range Gl.outer := fun b => mem_range_self _
    have hz : (fun b => (h b).choose) = z :=
      funext fun b => Gl.outer_spec.2.1 (h b).choose_spec
    simp only [piecePullback, B, id_comp, dif_pos h]
    rw [hz]
    refine congrArg (((sj * cs * cv : ℝ) : ℂ) * F x z ·) (funext fun i => ?_)
    exact (isInvertible_pointsTangent_outer Gl x z).inverse_apply_self _
  have hB : IsTopForm B := by
    intro x y
    by_cases h : ∀ b, y b ∈ range Gl.outer
    · obtain ⟨Ω, hΩ⟩ := isTopForm_crossedIntegrand (V := V) (τ := τ) (l := l) (joinedBulk Gl)
        (joinedBdry Gl) Sum.isRight S.part (joinedPairing S D) x fun b => (h b).choose
      exact ⟨((sj * cs * cv : ℝ) : ℂ) • Ω.compLinearMap
        (pointsTangent id Gl.outer x fun b => (h b).choose).inverse.toLinearMap, fun w => by
          simp only [B, dif_pos h, F]; rw [hΩ]; rfl⟩
    · exact ⟨0, fun w => by simp only [B, dif_neg h]; rfl⟩
  have hne : ∀ x y w, B x y w ≠ 0 → ∃ z, Gl.outer ∘ z = y ∧
      (∀ v, x v ∈ joinedBulk Gl (S.part (Sum.inl v))) ∧
        ∀ b, z b ∈ joinedBdry Gl (S.part (Sum.inr b)) := by
    intro x y w hne
    simp only [B] at hne
    split_ifs at hne with h
    · have hF0 := (mul_ne_zero_iff.1 hne).2
      simp only [F, crossedIntegrand, ne_eq, ite_eq_right_iff, not_forall] at hF0
      obtain ⟨hxz, -⟩ := hF0
      exact ⟨_, funext fun b => (h b).choose_spec, hxz⟩
    · exact absurd rfl hne
  have hpart₁ : ∀ j, S.part (Sum.inl (σ (Sum.inl j))) = false := fun j => by
    simp [PartSplit.part, σ]
  have hpart₂ : ∀ j, S.part (Sum.inl (σ (Sum.inr j))) = true := fun j => by
    simp [PartSplit.part, σ]
  have hbpart₁ : ∀ j, S.part (Sum.inr (ρ (Sum.inl j))) = false := fun j => by
    simp [PartSplit.part, ρ]
  have hbpart₂ : ∀ j, S.part (Sum.inr (ρ (Sum.inr j))) = true := fun j => by
    simp [PartSplit.part, ρ]
  have hover : PieceMaps.IsOverPieces (gluedBulk Gl) (boundaryPieces Gl) σ ρ B := by
    intro x y w hw
    obtain ⟨z, rfl, hx, hz⟩ := hne x y w hw
    refine ⟨⟨fun j => ?_, fun j => ?_⟩, fun j => ?_, fun j => ?_⟩
    · have := hx (σ (Sum.inl j))
      rw [hpart₁] at this
      simpa [joinedBulk, gluedBulk, image_image] using this
    · have := hx (σ (Sum.inr j))
      rw [hpart₂] at this
      simpa [joinedBulk, gluedBulk, image_image] using this
    · have := hz (ρ (Sum.inl j))
      rw [hbpart₁] at this
      exact (image_inl_compl_seam Gl).symm.subset ⟨mem_range_self _, this⟩
    · have := hz (ρ (Sum.inr j))
      rw [hbpart₂] at this
      exact (image_inr_compl_seam Gl).symm.subset ⟨mem_range_self _, this⟩
  -- The lists of both sides.
  set L : (Fin K₁ → P₁.M) → (Fin (boundaryCount c₁.gaugeData a) → P₁.N) → (Fin K₂ → P₂.M) →
      (Fin (boundaryCount c₂.gaugeData c) → P₂.N) → List (HomForm
        (ConfigurationVector n K₁ (boundaryCount c₁.gaugeData a) ×
          ConfigurationVector n K₂ (boundaryCount c₂.gaugeData c))) :=
    fun x₁ y₁ x₂ y₂ => (uncrossedIndices S D).map fun i =>
      if h : ∀ b, splitFamily ρ (Sum.inl ∘ y₁) (Sum.inr ∘ y₂) b ∈ range Gl.outer then
        (crossedHom S D (splitFamily σ (fun j => Gl.fold (Sum.inl (x₁ j)))
          fun j => Gl.fold (Sum.inr (x₂ j))) (fun b => (h b).choose) i).comp
            (gluedVector Gl σ ρ x₁ y₁ x₂ y₂ fun b => (h b).choose)
      else ⟨Sum.elim (slotDegree Γ) (fun _ => 0) i, 0⟩ with hLdef
  have hrange : ∀ (y₁ : Fin (boundaryCount c₁.gaugeData a) → P₁.N)
      (y₂ : Fin (boundaryCount c₂.gaugeData c) → P₂.N), (∀ v, y₁ v ∉ range Gl.seam₁) →
      (∀ v, y₂ v ∉ range Gl.seam₂) →
        ∀ b, splitFamily ρ (Sum.inl ∘ y₁) (Sum.inr ∘ y₂) b ∈ range Gl.outer := by
    intro y₁ y₂ h₁ h₂ b
    obtain ⟨j | j, rfl⟩ := ρ.surjective b
    · rw [splitFamily_inl]
      exact ((image_inl_compl_seam Gl).subset ⟨_, h₁ j, rfl⟩).1
    · rw [splitFamily_inr]
      exact ((image_inr_compl_seam Gl).subset ⟨_, h₂ j, rfl⟩).1
  have hz₁ : ∀ {y₁ y₂} (h : ∀ b, splitFamily ρ (Sum.inl ∘ y₁) (Sum.inr ∘ y₂) b ∈ range Gl.outer)
      (b : Fin (boundaryCount c₁.gaugeData a)),
      Gl.outer (h (ρ (Sum.inl b))).choose = Sum.inl (y₁ b) := fun h b => by
    rw [(h _).choose_spec, splitFamily_inl]; rfl
  have hz₂ : ∀ {y₁ y₂} (h : ∀ b, splitFamily ρ (Sum.inl ∘ y₁) (Sum.inr ∘ y₂) b ∈ range Gl.outer)
      (b : Fin (boundaryCount c₂.gaugeData c)),
      Gl.outer (h (ρ (Sum.inr b))).choose = Sum.inr (y₂ b) := fun h b => by
    rw [(h _).choose_spec, splitFamily_inr]; rfl
  have hdim := sum_uncrossedIndices Gl c₁ c₂ S D hm hLL hD hD₁ hD₂
  have hLdeg : ∀ x₁ y₁ x₂ y₂, degreeSum (L x₁ y₁ x₂ y₂) + ∑ j, crossDegree D j = dims := by
    intro x₁ y₁ x₂ y₂
    have := degreeSum_cast_map (fun i => if h : ∀ b, splitFamily ρ (Sum.inl ∘ y₁) (Sum.inr ∘ y₂) b
          ∈ range Gl.outer then
        (crossedHom S D (splitFamily σ (fun j => Gl.fold (Sum.inl (x₁ j)))
          fun j => Gl.fold (Sum.inr (x₂ j))) (fun b => (h b).choose) i).comp
            (gluedVector Gl σ ρ x₁ y₁ x₂ y₂ fun b => (h b).choose)
      else ⟨Sum.elim (slotDegree Γ) (fun _ => 0) i, 0⟩) (fun i => (crossedFactor S D i).1.1)
      (uncrossedIndices S D) fun i _ => by
        split_ifs
        · exact degree_crossedHom Gl c₁ c₂ D _ _ i
        · rcases i with z | p <;> rfl
    simp only [List.map_map, Function.comp_def] at hdim
    rw [← this] at hdim
    exact_mod_cast hdim
  have hjoin : PieceMaps.JoinsOverPieces (gluedBulk Gl) (boundaryPieces Gl) σ ρ B
      fun x₁ y₁ x₂ y₂ w₁ w₂ => (wedgeValue (L x₁ y₁ x₂ y₂ ++ List.ofFn fun j =>
        ⟨crossDegree D j, seamFibre Gl.seamOrientation (crossDegree D j)
          fun s => crossForms Gl D x₁ y₁ x₂ y₂ j s⟩) (pairFrame w₁ w₂) : ℂ) := by
    intro x₁ y₁ x₂ y₂ h₁ h₂ hx₁ hy₁ hx₂ hy₂ w₁ w₂
    have hr := hrange y₁ y₂ h₁.2 h₂.2
    show B _ (splitFamily ρ (Sum.inl ∘ y₁) (Sum.inr ∘ y₂)) _ = _
    show (if _h : _ then _ else _) = _
    rw [dif_pos hr]
    simp only [L, dif_pos hr]
    rw [hFval _ _ (fun v => ?_) (fun b => ?_), ← Complex.ofReal_mul, Complex.ofReal_inj]
    · have hT := isGluedTangent_gluedVector Gl c₁ c₂ S (x₁ := x₁) (y₁ := y₁) (x₂ := x₂) (y₂ := y₂)
        fun b => (hr b).choose
      have hd := crossValue_mul_wedgeValue_crossedHom D h hfst hsnd hJ
        (fun v => notMem_range_seamPointFst Gl (h₁.1 v)) h₁.2
        (fun v => notMem_range_seamPointSnd Gl (h₂.1 v)) h₂.2 (hz₁ hr) (hz₂ hr) hT
        (pairFrame w₁ w₂)
      have hfr : wedgeValue ((joinedIndices S D).map fun i => (crossedHom S D
            (splitFamily σ (fun j => Gl.fold (Sum.inl (x₁ j))) fun j => Gl.fold (Sum.inr (x₂ j)))
            (fun b => (hr b).choose) i).comp
              (gluedVector Gl σ ρ x₁ y₁ x₂ y₂ fun b => (hr b).choose)) (pairFrame w₁ w₂) =
          wedgeValue ((joinedIndices S D).map (crossedHom S D
            (splitFamily σ (fun j => Gl.fold (Sum.inl (x₁ j))) fun j => Gl.fold (Sum.inr (x₂ j)))
            fun b => (hr b).choose))
            ((pointsTangent id Gl.outer (splitFamily σ (fun j => Gl.fold (Sum.inl (x₁ j)))
              fun j => Gl.fold (Sum.inr (x₂ j))) fun b => (hr b).choose).inverse ∘
              splitVector n σ ρ ∘ pairedFrame n σ ρ
                (pointsTangent (Gl.fold ∘ Sum.inl) (Sum.inl : P₁.N → P₁.N ⊕ P₂.N) x₁ y₁ ∘ w₁)
                (pointsTangent (Gl.fold ∘ Sum.inr) (Sum.inr : P₂.N → P₁.N ⊕ P₂.N) x₂ y₂ ∘ w₂)) := by
        refine (congrArg (fun l => wedgeValue l (pairFrame w₁ w₂)) (List.map_map
          (g := fun f : HomForm (ConfigurationVector n K m) =>
            f.comp (gluedVector Gl σ ρ x₁ y₁ x₂ y₂ fun b => (hr b).choose))
          (f := crossedHom S D (splitFamily σ (fun j => Gl.fold (Sum.inl (x₁ j)))
            fun j => Gl.fold (Sum.inr (x₂ j))) fun b => (hr b).choose)).symm).trans
          ((wedgeValue_map_comp _ _ _).trans ?_)
        refine (wedgeValue_congr_cast (V := ConfigurationVector n K m) _
          (splitVector_dimension n σ ρ) _).trans ?_
        refine congrArg (wedgeValue _) (funext fun i => ?_)
        simp only [comp_apply, gluedVector, pairedFrame]
        generalize Fin.cast (splitVector_dimension n σ ρ) i = q
        induction q using Fin.addCases <;> simp [pairFrame] <;> rfl
      rw [hfr] at hd
      show sj * cs * cv * (sj * wedgeValue _ _) = _
      calc sj * cs * cv * (sj * wedgeValue _ _) = (sj * sj) * cs * (cv * wedgeValue _ _) := by ring
        _ = _ := by
          refine (congrArg (sj * sj * cs * ·) hd).trans ?_
          rw [← mul_assoc, hsj2, one_mul, hcs2, one_mul]
    · obtain ⟨j | j, rfl⟩ := σ.surjective v
      · rw [hpart₁]
        exact ⟨Sum.inl (x₁ j), ⟨x₁ j, h₁.1 j, rfl⟩, by rw [splitFamily_inl]; rfl⟩
      · rw [hpart₂]
        exact ⟨Sum.inr (x₂ j), ⟨x₂ j, h₂.1 j, rfl⟩, by rw [splitFamily_inr]; rfl⟩
    · rw [mem_joinedBdry_iff]
      obtain ⟨j | j, rfl⟩ := ρ.surjective b
      · rw [hbpart₁, hz₁ hr]; rfl
      · rw [hbpart₂, hz₂ hr]; rfl
  set sp : ℝ := signValue ((joinedExponent S D
      (fun j => (seamCrossing S D j).first.1 + (seamCrossing S D j).second.1 - n)
      ((frontRest V₁ c₁.gaugeData τ₁ (frontRef false D.1.1 a) k (graphFst D)).map fun z =>
        (slotDegree (graphFst D) z : ℤ)).sum).negOnePow *
    shuffleSign S * frontRestSign k (graphFst D) * frontRestSign k (graphSnd D)) with hsp
  have hbig : ∀ x₁ y₁ x₂ y₂, (∀ v, (𝓡∂ (n + 1)).IsInteriorPoint (x₁ v)) →
      (∀ v, (𝓡∂ (n + 1)).IsInteriorPoint (x₂ v)) → (∀ v, y₁ v ∉ range Gl.seam₁) →
      (∀ v, y₂ v ∉ range Gl.seam₂) → ∀ (s : Fin k → Gl.S) w,
        wedgeValue ((L x₁ y₁ x₂ y₂).map (·.comp (ContinuousLinearMap.fst ℝ _ (PowerVector n k))) ++
            crossingForms fun j => crossForms Gl D x₁ y₁ x₂ y₂ j (s j))
          (w : Fin ((K₁ * (n + 1) + boundaryCount c₁.gaugeData a * n) +
            (K₂ * (n + 1) + boundaryCount c₂.gaugeData c * n) + k * n) → _) =
        (sj * sp) * wedgeValue
          ((frontFactors (graphFst D) x₁ (Fin.append (Gl.seam₁ ∘ s) y₁)).map
              (·.comp (bigFst Gl s)) ++
            (frontFactors (graphSnd D) x₂ (Fin.append (Gl.seam₂ ∘ s) y₂)).map
              (·.comp (bigSnd Gl s))) w := by
    intro x₁ y₁ x₂ y₂ hx₁ hx₂ hy₁ hy₂ s w
    have hr := hrange y₁ y₂ hy₁ hy₂
    have ho := pieceHom_openedIndices D h hfst hsnd hJ
      (fun v => notMem_range_seamPointFst Gl (hx₁ v)) hy₁
      (fun v => notMem_range_seamPointSnd Gl (hx₂ v)) hy₂ (hz₁ hr) (hz₂ hr)
      (isGluedTangent_gluedVector Gl c₁ c₂ S (y₁ := y₁) (y₂ := y₂) fun b => (hr b).choose) s
    have hd : ((factorsData ((joinedIndices S D).map (crossedFactor S D))).map Prod.fst).sum =
        (configurationDimension n K m : ℕ) := by
      rw [hKm, ← hdim]
      simp only [factorsData, joinedIndices, List.map_append, List.sum_append, List.map_map,
        Function.comp_def, List.flatMap, List.map_flatten, List.sum_flatten]
      refine congrArg₂ _ rfl ?_
      rw [Fin.sum_univ_def]
      refine congrArg List.sum (List.map_congr_left fun r _ => ?_)
      simpa [List.map_map, Function.comp_def] using sum_mergedIndices Gl c₁ c₂ S D hm hLL r
    have hs := joinedSign_mul_wedgeValue S D hm hLL hd (pieceHom Gl D x₁ y₁ x₂ y₂ s)
      (fun i _ => degree_pieceHom Gl c₁ c₂ D s i) w
    rw [ho] at hs
    rw [show L x₁ y₁ x₂ y₂ = (uncrossedIndices S D).map fun i => (crossedHom S D
        (splitFamily σ (fun j => Gl.fold (Sum.inl (x₁ j))) fun j => Gl.fold (Sum.inr (x₂ j)))
        (fun b => (hr b).choose) i).comp (gluedVector Gl σ ρ x₁ y₁ x₂ y₂ fun b => (hr b).choose)
      from List.map_congr_left fun i _ => dif_pos hr, List.map_map]
    calc _ = sj * sj * _ := by rw [hsj2, one_mul]
      _ = sj * (sp * wedgeValue ((pieceIndices D).map (pieceHom Gl D x₁ y₁ x₂ y₂ s)) w) := by
          rw [mul_assoc]; exact congrArg (sj * ·) hs
      _ = _ := by
          rw [← mul_assoc]
          refine congrArg (fun l => sj * sp * wedgeValue l w) ?_
          simp only [pieceIndices, List.map_append, List.map_map, frontFactors, Function.comp_def]
          rfl
  -- The fields vanish on the seam.
  have hR₁ : ∀ x y, degreeSum (frontFactors (graphFst D) x y) =
      D₁ + (K₁ * (n + 1) + boundaryCount c₁.gaugeData a * n) := fun x y => by
    rw [← hD₁]
    exact degreeSum_map_mk _ (slotDegree (graphFst D)) _
  have hR₂ : ∀ x y, degreeSum (frontFactors (graphSnd D) x y) =
      D₂ + (K₂ * (n + 1) + boundaryCount c₂.gaugeData c * n) := fun x y => by
    rw [← hD₂]
    exact degreeSum_map_mk _ (slotDegree (graphSnd D)) _
  obtain ⟨hBint, hBval⟩ := configurationIntegral_crossing Gl (frontFactors (graphFst D))
    (frontFactors (graphSnd D)) D₁ D₂ σ ρ (crossDegree D) L
    (fun x₁ y₁ x₂ y₂ j s => crossForms Gl D x₁ y₁ x₂ y₂ j s) B (sj * sp) hB hover hjoin
    (fun x₁ y₁ x₂ y₂ j s => degreeSum_crossForms Gl D hLL j s)
    (fun x₁ y₁ x₂ y₂ hx₁ hx₂ hy₁ hy₂ j e => integrable_seamDensity_crossForms Gl D
      (fun v => notMem_range_seamPointFst Gl (hx₁ v)) hy₁
      (fun v => notMem_range_seamPointSnd Gl (hx₂ v)) hy₂ j e)
    hLdeg hR₁ hR₂ hD (fun h0 => absurd h0 (by omega))
    (fun x s y hy => wedgeForm_frontFactors_eq_zero (graphFst D) x Gl.seam₁ s y hy hfield₁)
    (fun x s y hy => wedgeForm_frontFactors_eq_zero (graphSnd D) x Gl.seam₂ s y hy hfield₂)
    hbig hint
    (fun b e => (hfib₁ b e).mono fun v hv ht _ => hv ht)
    (fun b e => (hfib₂ b e).mono fun v hv ht _ => hv ht)
  -- Back on the glued manifold.
  have hidM := isPointMap_id P.orientation (isOpen_univ : IsOpen (univ : Set P.M))
  obtain ⟨hiff, hval⟩ :=
    configurationIntegral_piecePullback hidM (isPointMap_outer Gl isOpen_univ) hB
    (fun x y w hw => ⟨fun j => ⟨x j, mem_univ _, rfl⟩, fun j => by
      obtain ⟨z, hz, -⟩ := hne x y w hw
      exact ⟨z j, mem_univ _, congrFun hz j⟩⟩)
    (fun x y w _ => ⟨fun _ => mem_univ _, fun _ => mem_univ _⟩)
  have hInt := (hval hBint).symm
  have hcF := hiff.2 hBint
  rw [hpull] at hcF
  refine ⟨fun hcv => ?_, ?_⟩
  · have hcv' : cv ≠ 0 := fun h0 => hcv (by
      rw [← Complex.ofReal_prod, Complex.ofReal_eq_zero]; exact h0)
    have hne0 : ((sj * cs * cv : ℝ) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2
      (mul_ne_zero (mul_ne_zero (left_ne_zero_of_mul (hsj2.trans_ne one_ne_zero))
        (left_ne_zero_of_mul (hcs2.trans_ne one_ne_zero))) hcv')
    have hmul := hcF.mul_left (((sj * cs * cv : ℝ) : ℂ))⁻¹
    simpa only [inv_mul_cancel_left₀ hne0] using hmul
  rw [hpull, configurationIntegral_mul_left] at hInt
  have hI : ((cv : ℝ) : ℂ) * configurationIntegral P.orientation P.boundaryOrientation F =
      ((sj * cs : ℝ) : ℂ) * configurationIntegral P.orientation
        (P₁.boundaryOrientation.sum P₂.boundaryOrientation) B := by
    rw [← hInt, ← mul_assoc, ← Complex.ofReal_mul]
    congr 2
    calc cv = (sj * sj) * (cs * cs) * cv := by rw [hsj2, hcs2, one_mul, one_mul]
      _ = _ := by ring
  rw [← Complex.ofReal_prod, ← Complex.ofReal_prod]
  refine hI.trans ?_
  rw [hBval]
  show ((sj * cs : ℝ) : ℂ) * ((_ : ℝ) * seamPairIntegral Gl c₁ c₂ D D₁ D₂) = _
  rw [← mul_assoc, ← Complex.ofReal_mul, ← Complex.ofReal_mul]
  refine congrArg (fun x : ℝ => (x : ℂ) * _) ?_
  have hsplit : splitSign n σ ρ = signValue (shuffleSign S) := splitSign_eq_sortingSign σ ρ
  have hR : ((frontRest V₁ c₁.gaugeData τ₁ (frontRef false D.1.1 a) k (graphFst D)).map fun z =>
      (slotDegree (graphFst D) z : ℤ)).sum =
      (D₁ : ℤ) + ((K₁ : ℤ) * (n + 1) + (boundaryCount c₁.gaugeData a : ℤ) * n) := by
    have := congrArg (Nat.cast : ℕ → ℤ) hD₁
    push_cast [Nat.cast_list_sum, List.map_map, Function.comp_def] at this
    exact this
  have hd' : (fun j => (seamCrossing S D j).first.1 + (seamCrossing S D j).second.1 - n) =
      fun j => (crossDegree D j : ℤ) := funext fun j => (crossDegree_eq Gl c₁ c₂ D hLL j).symm
  rw [hsp, hd', hR, hsplit, ← signValue_negOnePow]
  push_cast
  simp only [joinedIntegralExponent, Int.negOnePow_add, signValue_mul]
  have hsh := signValue_mul_self (shuffleSign S)
  generalize signValue (shuffleSign S) = sh at hsh ⊢
  rcases mul_self_eq_one_iff.1 hsh with rfl | rfl <;>
    rcases mul_self_eq_one_iff.1 hsj2 with e | e <;> rw [e] <;> ring

open Classical in
/-- **The integral of a joined graph.** -/
theorem crossValue_mul_configurationIntegral_crossedIntegrand (hn : 1 ≤ n) (hm : IsMatchedSplit S)
    (h : IsGluedSplit Gl S) (hfst : S.resFst = Sum.inl) (hsnd : S.resSnd = Sum.inr)
    (hJ : IsJoinedForms Gl c₁ c₂ chi chiDual eta)
    (hLL : ∀ r j j', D.end₂ r = Sum.inr j → D.end₁ r = Sum.inr j' →
      variableFormDegree c₂.gaugeData (c.get j.1).1 +
        variableFormDegree c₁.gaugeData (a.get j'.1).1 = n)
    (hfield₁ : ∀ b s, (boundaryForm (G := c₁.gaugeData)
      ((boundaryPositions c₁.gaugeData a).get b) (Gl.seam₁ s)).2 = 0)
    (hfield₂ : ∀ b s, (boundaryForm (G := c₂.gaugeData)
      ((boundaryPositions c₂.gaugeData c).get b) (Gl.seam₂ s)).2 = 0)
    {D₁ D₂ : ℕ} (hD : D₁ + D₂ = k * n)
    (hD₁ : ((frontRest V₁ c₁.gaugeData τ₁ (frontRef false D.1.1 a) k (graphFst D)).map
        (slotDegree (graphFst D))).sum =
      D₁ + (K₁ * (n + 1) + boundaryCount c₁.gaugeData a * n))
    (hD₂ : ((frontRest V₂ c₂.gaugeData τ₂ (frontRef true D.1.1 c) k (graphSnd D)).map
        (slotDegree (graphSnd D))).sum =
      D₂ + (K₂ * (n + 1) + boundaryCount c₂.gaugeData c * n))
    (hint : ∀ p e, IntegrableOn
      (tripleValue Gl (frontFactors (graphFst D)) (frontFactors (graphSnd D)) p e)
      ((configurationTarget p.1.1 p.1.2 ×ˢ configurationTarget p.2.1 p.2.2) ×ˢ
        (univ.pi fun r => (extChartAt (𝓡 n) (e r)).target))
      ((volume.prod volume).prod volume))
    (hfib₁ : ∀ (b : (Fin K₁ → P₁.M) × (Fin (boundaryCount c₁.gaugeData a) → P₁.N))
      (e : Fin k → Gl.S), ∀ᵐ v : PowerVector n k, v ∈ powerTarget e →
        IntegrableOn (fibreValue P₁.orientation P₁.boundaryOrientation (frontFactors (graphFst D))
            D₁ b.1 b.2 (Gl.seam₁ ∘ fun r => (extChartAt (𝓡 n) (e r)).symm (v r)))
          (fibreTarget b.1 b.2 (Gl.seam₁ ∘ fun r => (extChartAt (𝓡 n) (e r)).symm (v r))))
    (hfib₂ : ∀ (b : (Fin K₂ → P₂.M) × (Fin (boundaryCount c₂.gaugeData c) → P₂.N))
      (e : Fin k → Gl.S), ∀ᵐ v : PowerVector n k, v ∈ powerTarget e →
        IntegrableOn (fibreValue P₂.orientation P₂.boundaryOrientation (frontFactors (graphSnd D))
            D₂ b.1 b.2 (Gl.seam₂ ∘ fun r => (extChartAt (𝓡 n) (e r)).symm (v r)))
          (fibreTarget b.1 b.2 (Gl.seam₂ ∘ fun r => (extChartAt (𝓡 n) (e r)).symm (v r)))) :
    (∏ r, (crossValue Gl D r : ℂ)) * configurationIntegral P.orientation P.boundaryOrientation
        (crossedIntegrand V (joinedData c₁ c₂ Gl chi chiDual eta) τ l (joinedBulk Gl)
          (joinedBdry Gl) Sum.isRight S.part (joinedPairing S D)) =
      (∏ r, (crossSign D r : ℂ)) *
        (signValue ((joinedIntegralExponent Gl c₁ c₂ S D D₁ D₂).negOnePow *
          frontRestSign k (graphFst D) * frontRestSign k (graphSnd D)) : ℂ) *
        seamPairIntegral Gl c₁ c₂ D D₁ D₂ :=
  (isConfigurationIntegrable_and_integral_crossedIntegrand Gl c₁ c₂ S D hn hm h hfst hsnd hJ hLL
    hfield₁ hfield₂ hD hD₁ hD₂ hint hfib₁ hfib₂).2

end QuantisationTheory.BVBFV
