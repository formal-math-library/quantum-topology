/-
The degrees of the graphs of the pieces and what vanishes without balance.
-/
import Canon.Lemmas.FieldTheory.BVBFV.CohomologyPairing
import Canon.Lemmas.QuantisationTheory.BVBFV.GluedGraphs.JoinedForms
import Canon.Lemmas.QuantisationTheory.BVBFV.GluedGraphs.JoinedParts
import Canon.Lemmas.QuantisationTheory.BVBFV.GluedGraphs.JoinedPerms
import Canon.Lemmas.QuantisationTheory.BVBFV.GluedGraphs.KernelPair
import Canon.Lemmas.QuantisationTheory.BVBFV.SingleStateDegree

/-!
# Degrees of graphs with seam fields

The forms and parameters of a graph have together the dimension of its configurations and of the
insertions at the seam.  If the degrees of the two pieces do not complement each other or one of
them is negative, the paired graphs and the joined graph both give zero: then some of the factors
come from fewer vectors than their degree.

## Main results

* `QuantisationTheory.BVBFV.sum_frontRest_degree`
* `QuantisationTheory.BVBFV.frontPairIntegrand_eq_zero_of_unbalanced`
* `QuantisationTheory.BVBFV.crossedIntegrand_eq_zero_of_unbalanced`
* `QuantisationTheory.BVBFV.crossValue_mul_configurationIntegral_eq_zero_of_unbalanced`
-/

open MeasureTheory Module Function Set
open scoped Manifold ContDiff
open _root_.BVBFV

set_option maxSynthPendingDepth 3

noncomputable section

namespace QuantisationTheory.BVBFV

section Linear

variable {W X : Type*} [NormedAddCommGroup W] [NormedSpace ℝ W] [NormedAddCommGroup X]
  [NormedSpace ℝ X]

/-- **A product with some factors from too few vectors vanishes.** -/
theorem wedgeValue_eq_zero_of_perm_through {J : Type*} {L B A : List J} (φ : J → HomForm W)
    (hperm : L.Perm (B ++ A)) (π : W →L[ℝ] X) [FiniteDimensional ℝ X]
    (hfac : ∀ j ∈ B, ∃ a : HomForm X, φ j = a.comp π)
    (hdeg : finrank ℝ X < (B.map fun j => (φ j).1).sum) {N : ℕ} (w : Fin N → W) :
    wedgeValue (L.map φ) w = 0 := by
  classical
  obtain ⟨B', hB'⟩ : ∃ B' : List (HomForm X), B.map φ = B'.map (·.comp π) := by
    clear hperm hdeg
    induction B with
    | nil => exact ⟨[], rfl⟩
    | cons j B ih =>
      obtain ⟨a, ha⟩ := hfac j List.mem_cons_self
      obtain ⟨B', hB'⟩ := ih fun i hi => hfac i (List.mem_cons_of_mem _ hi)
      exact ⟨a :: B', by simp [ha, hB']⟩
  have hsum : degreeSum (B.map φ) = (B.map fun j => (φ j).1).sum :=
    degreeSum_map B _ fun j => (φ j).2
  have hBv : ∀ (M : ℕ) (u : Fin M → W), degreeSum (B.map φ) = M →
      wedgeValue (B.map φ) u = 0 := by
    intro M u hM
    rw [hB', wedgeValue_map_comp, ← wedgeForm_apply]
    refine (wedgeForm M B').toAlternatingMap.map_linearDependent _ fun hli => ?_
    have h := hli.fintype_card_le_finrank
    rw [Fintype.card_fin] at h
    omega
  have hB0 : wedgeForm (degreeSum (B.map φ)) (B.map φ) = 0 :=
    ContinuousAlternatingMap.ext fun u => by
      rw [wedgeForm_apply, hBv _ u rfl]
      rfl
  have happ : ∀ {M : ℕ} (u : Fin M → W), wedgeValue ((B ++ A).map φ) u = 0 := by
    intro M u
    rw [List.map_append]
    by_cases hM : degreeSum (B.map φ) + degreeSum (A.map φ) = M
    · rw [← wedgeForm_apply]
      subst hM
      rw [wedgeForm_append _ _ rfl rfl, hB0]
      simp [Manifold.WedgeAlgebra.wedgeAt_apply, Manifold.WedgeAlgebra.altSum]
    · exact wedgeValue_of_degreeSum_ne (by rwa [degreeSum_append]) u
  obtain ⟨-, s, -, hs⟩ := exists_sign_wedgeValue_perm (hperm.map φ)
  rw [hs, happ, mul_zero]

/-- A form vanishing on the vectors from a surjective map vanishes. -/
theorem eq_zero_of_comp_surjective_eq_zero {q : ℕ} (a : X [⋀^Fin q]→L[ℝ] ℝ) (A : W →L[ℝ] X)
    (hA : Surjective A) (h : a.compContinuousLinearMap A = 0) : a = 0 := by
  refine ContinuousAlternatingMap.ext fun v => ?_
  choose u hu using fun i => hA (v i)
  have := DFunLike.congr_fun h u
  rwa [ContinuousAlternatingMap.compContinuousLinearMap_apply,
    show ⇑A ∘ u = v from funext hu] at this

end Linear

section Balance

variable {n : ℕ} {M : Type} [TopologicalSpace M] [ChartedSpace (EuclideanHalfSpace (n + 1)) M]
  [IsManifold (𝓡∂ (n + 1)) ∞ M]
  {N : Type} [TopologicalSpace N] [ChartedSpace (EuclideanSpace ℝ (Fin n)) N]
  [IsManifold (𝓡 n) ∞ N]
  {ι : Type} {V : Interaction n M ι} {G : GaugeData n M N} {K k : ℕ} {τ : Fin K → V.Monomial}
  {inA : Bool} {i : Fin k → ι} {a : List (G.variables ι).Point}
  {Γ : HalfEdge V G τ (frontRef inA i a) →
    HalfEdge V G τ (frontRef inA i a) ⊕ Fin (frontRef inA i a).length}

omit [IsManifold (𝓡∂ (n + 1)) ∞ M] in
variable (V G τ inA i a Γ) in
/-- The slots of a graph with seam fields are those in front and the others. -/
theorem graphSlots_frontRef_perm :
    (graphSlots V G τ (frontRef inA i a) Γ).Perm
      ((List.finRange k).map ((isFront_frontList inA i a (fun _ => 0) 0).slot (τ := τ)) ++
        frontRest V G τ (frontRef inA i a) k Γ) := by
  rw [graphSlots, frontRest]
  conv_lhs => rw [finRange_eq_castLE_append (isFront_frontList inA i a (fun _ => 0) 0).le]
  simp only [List.map_append, List.map_map, ← List.append_assoc]
  exact (List.perm_append_comm.append_right _).append_right _

omit [IsManifold (𝓡∂ (n + 1)) ∞ M] in
/-- A field in front has degree zero and the parameter of one composite field. -/
theorem slotData_frontRef_slot (r : Fin k) :
    slotDegree Γ ((isFront_frontList inA i a (fun _ => 0) 0).slot r) = 0 ∧
      degreeTotal (dataItems [slotData Γ ((isFront_frontList inA i a (fun _ => 0) 0).slot r)]) =
        compositeDegree n inA 1 := by
  have hget := get_frontList_front inA i a (fun _ => 0) 0
    ((boundaryPositions G (frontRef inA i a)).get
      (Fin.castLE (isFront_frontList inA i a (fun _ => 0) 0).le r)) r
    (get_boundaryPositions_frontList inA i a (fun _ => 0) 0 _ r.2)
  refine ⟨congrArg (fun z : (G.variables ι).Point => variableFormDegree G z.1) hget, ?_⟩
  have h : (G.variables ι).degree ((frontRef inA i a).get _).1 = compositeDegree n inA 1 - 0 :=
    congrArg (fun z : (G.variables ι).Point => (G.variables ι).degree z.1) hget
  simp [dataItems, slotData, slotPosition, IsFront.slot, degreeTotal, parameterDegree,
    -List.get_eq_getElem] at h ⊢
  exact h

omit [IsManifold (𝓡∂ (n + 1)) ∞ M] in
/-- The degree of the variables with seam fields in front. -/
theorem listDegree_frontRef :
    (G.variables ι).listDegree (frontRef inA i a) =
      (k : ℤ) * compositeDegree n inA 1 + (G.variables ι).listDegree a := by
  simp only [frontRef, frontList, GradedSpace.listDegree, List.map_append, List.sum_append,
    List.map_ofFn, List.sum_ofFn]
  simp [GaugeData.variables, compositeSpace]

omit [IsManifold (𝓡∂ (n + 1)) ∞ M] in
/-- **Forms and parameters of a graph with seam fields fill its dimension.** -/
theorem sum_frontRest_degree (hdeg : ∀ r, G.deg r ≤ n + 1)
    (hΓ : IsGraph V G τ (frontRef inA i a) Γ) :
    (((frontRest V G τ (frontRef inA i a) k Γ).map (slotDegree Γ)).sum : ℤ) +
        (G.variables ι).listDegree a =
      (K : ℤ) * (n + 1) + (boundaryCount G a : ℤ) * n +
        (k : ℤ) * (if inA then (n : ℤ) - 1 else 1) := by
  have h := sum_graphSlots_degree hΓ hdeg
  rw [slotDegreeSum, ((graphSlots_frontRef_perm V G τ inA i a Γ).map _).sum_eq, List.map_append,
    List.sum_append, List.map_map, List.sum_eq_zero (fun x hx => ?_), zero_add,
    listDegree_frontRef, boundaryCount_frontList] at h
  · have hc : compositeDegree n inA 1 + (if inA then (n : ℤ) - 1 else 1) = n := by
      cases inA <;> simp [compositeDegree]
    push_cast at h ⊢
    linear_combination h - (k : ℤ) * hc
  · obtain ⟨r, -, rfl⟩ := List.mem_map.1 hx
    exact (slotData_frontRef_slot r).1

omit [IsManifold (𝓡∂ (n + 1)) ∞ M] in
/-- The parameters other than the fields in front are those of the variables behind. -/
theorem degreeTotal_frontRest (hΓ : IsGraph V G τ (frontRef inA i a) Γ) :
    degreeTotal (dataItems ((frontRest V G τ (frontRef inA i a) k Γ).map (slotData Γ))) =
      (G.variables ι).listDegree a := by
  have h := degreeTotal_dataItems_graphSlots hΓ
  have hp : (dataItems ((graphSlots V G τ (frontRef inA i a) Γ).map (slotData Γ))).Perm
      (dataItems (((List.finRange k).map
          ((isFront_frontList inA i a (fun _ => 0) 0).slot (τ := τ)) ++
        frontRest V G τ (frontRef inA i a) k Γ).map (slotData Γ))) :=
    ((graphSlots_frontRef_perm V G τ inA i a Γ).map _).filterMap _
  rw [degreeTotal_perm hp, List.map_append, dataItems_append, degreeTotal_append,
    List.map_map, listDegree_frontRef] at h
  have key : ∀ L : List (Fin k), degreeTotal (dataItems (L.map
      (slotData Γ ∘ (isFront_frontList inA i a (fun _ => 0) 0).slot (τ := τ)))) =
        (L.length : ℤ) * compositeDegree n inA 1 := by
    intro L
    induction L with
    | nil => simp [dataItems, degreeTotal]
    | cons r L ih =>
      rw [List.map_cons, ← List.singleton_append, dataItems_append, degreeTotal_append, ih,
        comp_apply, (slotData_frontRef_slot r).2]
      push_cast [List.length_cons]
      ring
  rw [key, List.length_finRange] at h
  linarith

variable [T2Space M] [CompactSpace M] [T2Space N] [CompactSpace N]

/-- The fibre integral of forms of another degree vanishes. -/
theorem fibreForm_frontFactors_eq_zero (oM : Manifold.Orientation (𝓡∂ (n + 1)) M)
    (oN : Manifold.Orientation (𝓡 n) N) {D : ℕ}
    (hD : ((frontRest V G τ (frontRef inA i a) k Γ).map (slotDegree Γ)).sum ≠
      D + (K * (n + 1) + boundaryCount G a * n)) (y : Fin k → N) :
    fibreForm oM oN (frontFactors Γ) D y = 0 := by
  have h0 : ∀ x z, wedgeForm (D + (K * (n + 1) + boundaryCount G a * n))
      ((frontFactors Γ x z).map (·.comp seamJoin)) = 0 := fun x z =>
    ContinuousAlternatingMap.ext fun u => by
      rw [wedgeForm_apply, frontFactors, List.map_map]
      exact wedgeValue_of_degreeSum_ne ((degreeSum_map _ (slotDegree Γ) _).trans_ne hD) u
  refine finsum_eq_zero_of_forall_eq_zero fun ce => setIntegral_eq_zero_of_forall_eq_zero
    fun u _ => ?_
  simp only [fibreValue, h0]
  refine smul_eq_zero_of_right _ (ContinuousAlternatingMap.ext fun v => ?_)
  rw [secondSlot_apply]
  rfl

end Balance

variable {n : ℕ} {P₁ P₂ P : PolarisedManifold n} (Gl : BoundaryGluing P₁ P₂ P) {ι : Type}
  {G₁ : GaugeData n P₁.M P₁.N} {G₂ : GaugeData n P₂.M P₂.N}
  {V : Interaction n P.M ι} {V₁ : Interaction n P₁.M ι} {V₂ : Interaction n P₂.M ι}
  {k K K₁ K₂ : ℕ} {τ₁ : Fin K₁ → V₁.Monomial} {a : List (G₁.variables ι).Point}
  {τ₂ : Fin K₂ → V₂.Monomial} {c : List (G₂.variables ι).Point}

/-- **Two paired graphs out of balance give zero.** -/
theorem frontPairIntegrand_eq_zero_of_unbalanced (hdeg₁ : ∀ r, G₁.deg r ≤ n + 1)
    (hdeg₂ : ∀ r, G₂.deg r ≤ n + 1) {i : Fin k → ι}
    {Γ₁ : HalfEdge V₁ G₁ τ₁ (frontRef false i a) →
      HalfEdge V₁ G₁ τ₁ (frontRef false i a) ⊕ Fin (frontRef false i a).length}
    {Γ₂ : HalfEdge V₂ G₂ τ₂ (frontRef true i c) →
      HalfEdge V₂ G₂ τ₂ (frontRef true i c) ⊕ Fin (frontRef true i c).length}
    (hΓ₁ : IsGraph V₁ G₁ τ₁ (frontRef false i a) Γ₁)
    (hΓ₂ : IsGraph V₂ G₂ τ₂ (frontRef true i c) Γ₂)
    (h : (G₁.variables ι).listDegree a + (G₂.variables ι).listDegree c ≠ 0 ∨
      (k : ℤ) < (G₁.variables ι).listDegree a ∨
      (k : ℤ) * ((n : ℤ) - 1) < (G₂.variables ι).listDegree c) :
    frontPairIntegrand Gl Γ₁ Γ₂ (frontDegree Γ₁) (frontDegree Γ₂) = fun _ _ _ => 0 := by
  have h₁ := sum_frontRest_degree hdeg₁ hΓ₁
  have h₂ := sum_frontRest_degree hdeg₂ hΓ₂
  simp only [Bool.false_eq_true, if_false, mul_one, if_true] at h₁ h₂
  funext x y w
  simp only [frontPairIntegrand, Complex.ofReal_eq_zero]
  set S₁ := ((frontRest V₁ G₁ τ₁ (frontRef false i a) k Γ₁).map (slotDegree Γ₁)).sum
  set S₂ := ((frontRest V₂ G₂ τ₂ (frontRef true i c) k Γ₂).map (slotDegree Γ₂)).sum
  by_cases e₁ : S₁ = frontDegree Γ₁ + (K₁ * (n + 1) + boundaryCount G₁ a * n)
  swap
  · rw [fibreForm_frontFactors_eq_zero _ _ e₁]
    exact wedgeValue_eq_zero_of_mem (q := frontDegree Γ₁) (List.mem_cons.2 (Or.inl rfl)) _
  by_cases e₂ : S₂ = frontDegree Γ₂ + (K₂ * (n + 1) + boundaryCount G₂ c * n)
  swap
  · rw [fibreForm_frontFactors_eq_zero _ _ e₂]
    exact wedgeValue_eq_zero_of_mem (q := frontDegree Γ₂)
      (List.mem_cons.2 (Or.inr (List.mem_cons.2 (Or.inl rfl)))) _
  refine wedgeValue_of_degreeSum_ne ?_ _
  show frontDegree Γ₁ + (frontDegree Γ₂ + 0) ≠ _
  intro hsum
  have hsum' : (frontDegree Γ₁ : ℤ) + frontDegree Γ₂ = k * n := by
    exact_mod_cast (by linarith [Nat.zero_mul (n + 1)] : frontDegree Γ₁ + frontDegree Γ₂ = k * n)
  rw [e₁] at h₁
  rw [e₂] at h₂
  push_cast at h₁ h₂
  have := Int.natCast_nonneg (frontDegree Γ₁)
  have := Int.natCast_nonneg (frontDegree Γ₂)
  rcases h with h | h | h
  · exact h (by linarith)
  · linarith
  · linarith

section Joined

variable {M M₁ M₂ N N₁ N₂ : Type} [TopologicalSpace M]
  [ChartedSpace (EuclideanHalfSpace (n + 1)) M] [TopologicalSpace M₁]
  [ChartedSpace (EuclideanHalfSpace (n + 1)) M₁] [TopologicalSpace M₂]
  [ChartedSpace (EuclideanHalfSpace (n + 1)) M₂] [TopologicalSpace N]
  [ChartedSpace (EuclideanSpace ℝ (Fin n)) N] [IsManifold (𝓡 n) ∞ N] [TopologicalSpace N₁]
  [ChartedSpace (EuclideanSpace ℝ (Fin n)) N₁] [IsManifold (𝓡 n) ∞ N₁] [TopologicalSpace N₂]
  [ChartedSpace (EuclideanSpace ℝ (Fin n)) N₂] [IsManifold (𝓡 n) ∞ N₂]
  {W : Interaction n M ι} {W₁ : Interaction n M₁ ι} {W₂ : Interaction n M₂ ι}
  {H : GaugeData n M N} {H₁ : GaugeData n M₁ N₁} {H₂ : GaugeData n M₂ N₂}
  {side : H.Res → Bool} {σ : Fin K → W.Monomial} {l : List (H.variables ι).Point}
  {σ₁ : Fin K₁ → W₁.Monomial} {a₁ : List (H₁.variables ι).Point}
  {σ₂ : Fin K₂ → W₂.Monomial} {a₂ : List (H₂.variables ι).Point}

/-- The monomials of both parts keep the degrees of their coefficients. -/
theorem coeffDegree_partSplit (S : PartSplit side σ l σ₁ a₁ σ₂ a₂) :
    (∀ v, W.coeffDegree (σ (S.bulk (Sum.inl v))) = W₁.coeffDegree (σ₁ v)) ∧
      ∀ v, W.coeffDegree (σ (S.bulk (Sum.inr v))) = W₂.coeffDegree (σ₂ v) := by
  constructor <;> intro v
  · have h := W.degree_eq (σ (S.bulk (Sum.inl v)))
    rw [← (finCongr (S.arity_fst v).symm).sum_comp] at h
    simp only [finCongr_apply, S.field_fst] at h
    have h' := W₁.degree_eq (σ₁ v)
    omega
  · have h := W.degree_eq (σ (S.bulk (Sum.inr v)))
    rw [← (finCongr (S.arity_snd v).symm).sum_comp] at h
    simp only [finCongr_apply, S.field_snd] at h
    have h' := W₂.degree_eq (σ₂ v)
    omega

/-- A factor all of whose vectors go through a map comes from that map. -/
theorem exists_slotHom_eq_comp {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    (π : ConfigurationVector n K (boundaryCount H l) →L[ℝ] X)
    (Γ : HalfEdge W H σ l → HalfEdge W H σ l ⊕ Fin l.length) (x : Fin K → M)
    (y : Fin (boundaryCount H l) → N) {z : GraphSlot W H σ l}
    (hbulk : ∀ v, z = Sum.inl (Sum.inl v) →
      ∃ A, (bulkProjection n v : ConfigurationVector n K (boundaryCount H l) →L[ℝ] _) =
        ContinuousLinearMap.comp A π)
    (hbdry : ∀ b, z = Sum.inl (Sum.inr b) →
      ∃ A, (boundaryProjection n b : ConfigurationVector n K (boundaryCount H l) →L[ℝ] _) =
        ContinuousLinearMap.comp A π)
    (hins : ∀ g, z = Sum.inr g → (∃ A, g.pointDeriv y = ContinuousLinearMap.comp A π) ∧
      ∀ g', Γ g = Sum.inl g' → ∃ A, g'.pointDeriv y = ContinuousLinearMap.comp A π) :
    ∃ a : HomForm X, slotHom Γ x y z = a.comp π := by
  rcases z with (v | b) | g
  · obtain ⟨A, hA⟩ := hbulk v rfl
    refine ⟨⟨_, (show EuclideanSpace ℝ (Fin (n + 1)) [⋀^Fin (W.coeffDegree (σ v))]→L[ℝ] ℝ from
      W.coeff (σ v) (x v)).compContinuousLinearMap A⟩, ?_⟩
    simp only [slotHom, slotFormAt, hA]
    rfl
  · obtain ⟨A, hA⟩ := hbdry b rfl
    refine ⟨⟨_, (show EuclideanSpace ℝ (Fin n) [⋀^Fin _]→L[ℝ] ℝ from
      boundaryFieldForm b (y b)).compContinuousLinearMap A⟩, ?_⟩
    simp only [slotHom, slotFormAt, hA]
    rfl
  · obtain ⟨⟨A, hA⟩, hedge⟩ := hins g rfl
    simp only [slotHom, slotDegree, slotFormAt]
    rcases e : Γ g with g' | p
    · obtain ⟨A', hA'⟩ := hedge g' e
      refine ⟨⟨n, (show (EuclideanSpace ℝ (Fin (n + 1)) × EuclideanSpace ℝ (Fin (n + 1)))
        [⋀^Fin n]→L[ℝ] ℝ from
          H.eta (g.point x y, g'.point x y)).compContinuousLinearMap (A.prod A')⟩, ?_⟩
      simp only [insertionFormAt, hA, hA']
      rfl
    · refine ⟨⟨_, (show EuclideanSpace ℝ (Fin (n + 1)) [⋀^Fin _]→L[ℝ] ℝ from
        residualFieldForm p (g.point x y)).compContinuousLinearMap A⟩, ?_⟩
      simp only [insertionFormAt, hA]
      rfl

/-- An insertion at a residual coordinate whose form vanishes gives a vanishing factor. -/
theorem slotHom_insertion_eq_zero {Γ : HalfEdge W H σ l → HalfEdge W H σ l ⊕ Fin l.length}
    (x : Fin K → M) (y : Fin (boundaryCount H l) → N) {g : HalfEdge W H σ l} {p : Fin l.length}
    (e : Γ g = Sum.inr p)
    (h0 : ∀ u : Fin (variableFormDegree H (l.get p).1) → EuclideanSpace ℝ (Fin (n + 1)),
      (show EuclideanSpace ℝ (Fin (n + 1)) [⋀^Fin _]→L[ℝ] ℝ from
        residualFieldForm p (g.point x y)) u = 0) :
    ∀ u, (slotHom Γ x y (Sum.inr g)).2 u = 0 := by
  show ∀ u : Fin (insertionDegree (Γ g)) → _, insertionFormAt x y g (Γ g) u = 0
  rw [e]
  exact fun u => h0 _

/-- The velocities of the points of the first part. -/
theorem exists_through_fst (S : PartSplit side σ l σ₁ a₁ σ₂ a₂)
    (y : Fin (boundaryCount H l) → N) :
    ∃ π : ConfigurationVector n K (boundaryCount H l) →L[ℝ]
        ConfigurationVector n K₁ (boundaryCount H₁ a₁),
      (∀ v, ∃ A, bulkProjection n (S.bulk (Sum.inl v)) = ContinuousLinearMap.comp A π) ∧
      (∀ b, ∃ A, boundaryProjection n (S.boundary (Sum.inl b)) = ContinuousLinearMap.comp A π) ∧
      ∀ g, ∃ A, HalfEdge.pointDeriv y (S.halfEdgeEquiv (Sum.inl g)) =
        ContinuousLinearMap.comp A π := by
  refine ⟨(ContinuousLinearMap.pi fun v => bulkProjection n (S.bulk (Sum.inl v))).prod
    (ContinuousLinearMap.pi fun b => boundaryProjection n (S.boundary (Sum.inl b))),
    fun v => ⟨bulkProjection n v, rfl⟩, fun b => ⟨boundaryProjection n b, rfl⟩, ?_⟩
  rintro (⟨v, p⟩ | ⟨b, p⟩)
  · exact ⟨bulkProjection n v, rfl⟩
  · exact ⟨(show EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin (n + 1)) from
      mfderiv (𝓡 n) (𝓡∂ (n + 1)) H.incl (y (S.boundary (Sum.inl b)))).comp
        (boundaryProjection n b), rfl⟩

/-- The velocities of the points of the second part. -/
theorem exists_through_snd (S : PartSplit side σ l σ₁ a₁ σ₂ a₂)
    (y : Fin (boundaryCount H l) → N) :
    ∃ π : ConfigurationVector n K (boundaryCount H l) →L[ℝ]
        ConfigurationVector n K₂ (boundaryCount H₂ a₂),
      (∀ v, ∃ A, bulkProjection n (S.bulk (Sum.inr v)) = ContinuousLinearMap.comp A π) ∧
      (∀ b, ∃ A, boundaryProjection n (S.boundary (Sum.inr b)) = ContinuousLinearMap.comp A π) ∧
      ∀ g, ∃ A, HalfEdge.pointDeriv y (S.halfEdgeEquiv (Sum.inr g)) =
        ContinuousLinearMap.comp A π := by
  refine ⟨(ContinuousLinearMap.pi fun v => bulkProjection n (S.bulk (Sum.inr v))).prod
    (ContinuousLinearMap.pi fun b => boundaryProjection n (S.boundary (Sum.inr b))),
    fun v => ⟨bulkProjection n v, rfl⟩, fun b => ⟨boundaryProjection n b, rfl⟩, ?_⟩
  rintro (⟨v, p⟩ | ⟨b, p⟩)
  · exact ⟨bulkProjection n v, rfl⟩
  · exact ⟨(show EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin (n + 1)) from
      mfderiv (𝓡 n) (𝓡∂ (n + 1)) H.incl (y (S.boundary (Sum.inr b)))).comp
        (boundaryProjection n b), rfl⟩

end Joined

/-- A fibre integral of products with a vanishing factor vanishes. -/
theorem seamFibre_eq_zero_of_mem {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {q : ℕ}
    {F : Gl.S → List (HomForm (E × SeamVector n))}
    (h : ∀ s, ∃ p, (⟨p, 0⟩ : HomForm (E × SeamVector n)) ∈ F s) :
    seamFibre Gl.seamOrientation q F = 0 := by
  refine finsum_eq_zero_of_forall_eq_zero fun c => setIntegral_eq_zero_of_forall_eq_zero
    fun z _ => smul_eq_zero_of_right _ (ContinuousAlternatingMap.ext fun v => ?_)
  obtain ⟨p, hp⟩ := h ((extChartAt (𝓡 n) c).symm z)
  rw [secondSlot_apply, wedgeForm_apply, wedgeValue_eq_zero_of_mem hp]
  rfl

variable {gf₁ : GaugeFixing P₁} {gf₂ : GaugeFixing P₂} (c₁ : ResidualBases gf₁)
  (c₂ : ResidualBases gf₂)
  {chi : (r : c₁.gaugeData.Res ⊕ c₂.gaugeData.Res) → (x : P.M) →
    TangentSpace (𝓡∂ (n + 1)) x [⋀^Fin (joinedDegree c₁ c₂ r)]→L[ℝ] ℝ}
  {chiDual : (r : c₁.gaugeData.Res ⊕ c₂.gaugeData.Res) → (x : P.M) →
    TangentSpace (𝓡∂ (n + 1)) x [⋀^Fin (n + 1 - joinedDegree c₁ c₂ r)]→L[ℝ] ℝ}
  {eta : (p : P.M × P.M) →
    TangentSpace ((𝓡∂ (n + 1)).prod (𝓡∂ (n + 1))) p [⋀^Fin n]→L[ℝ] ℝ}
  {τ : Fin K → V.Monomial}
  {l : List ((joinedData c₁ c₂ Gl chi chiDual eta).variables ι).Point}
  {τ₁' : Fin K₁ → V₁.Monomial} {a' : List (c₁.gaugeData.variables ι).Point}
  {τ₂' : Fin K₂ → V₂.Monomial} {c' : List (c₂.gaugeData.variables ι).Point}

/-- A representative of the first piece of degree above the seam is zero on the second. -/
theorem chi_cross_eq_zero (hJ : IsJoinedForms Gl c₁ c₂ chi chiDual eta) {r : c₁.gaugeData.Res}
    (hr : n < c₁.gaugeData.deg r) {x : P₂.M} (hx : x ∉ range (seamPointSnd Gl)) :
    (show PointVector n [⋀^Fin (c₁.gaugeData.deg r)]→L[ℝ] ℝ from
      chi (Sum.inl r) (Gl.fold (Sum.inr x))) = 0 := by
  refine eq_zero_of_comp_surjective_eq_zero _ _ (bijective_foldTangentSnd Gl x).2 ?_
  rw [hJ.chi_cross r x hx, seamFibre_eq_zero_of_mem, smul_zero]
  refine fun s => ⟨c₁.gaugeData.deg r, List.mem_cons.2 (Or.inr (List.mem_cons.2 (Or.inl ?_)))⟩
  refine congrArg (Sigma.mk _) (ContinuousAlternatingMap.ext fun v => ?_).symm
  exact DFunLike.congr_fun (PolarisedManifold.alternating_eq_zero hr
    ((show PointVector n [⋀^Fin (c₁.gaugeData.deg r)]→L[ℝ] ℝ from
      c₁.gaugeData.chi r (seamPointFst Gl s)).compContinuousLinearMap (seamTangentFst Gl s)))
    fun i => (v i).2

/-- A representative of the second piece of degree above the seam is zero on the first. -/
theorem chiDual_cross_eq_zero (hJ : IsJoinedForms Gl c₁ c₂ chi chiDual eta)
    {r : c₂.gaugeData.Res} (hr : n < n + 1 - c₂.gaugeData.deg r) {x : P₁.M}
    (hx : x ∉ range (seamPointFst Gl)) :
    (show PointVector n [⋀^Fin (n + 1 - c₂.gaugeData.deg r)]→L[ℝ] ℝ from
      chiDual (Sum.inr r) (Gl.fold (Sum.inl x))) = 0 := by
  refine eq_zero_of_comp_surjective_eq_zero _ _ (bijective_foldTangentFst Gl x).2 ?_
  rw [hJ.chiDual_cross r x hx, seamFibre_eq_zero_of_mem]
  refine fun s => ⟨n + 1 - c₂.gaugeData.deg r, List.mem_cons.2 (Or.inl ?_)⟩
  refine congrArg (Sigma.mk _) (ContinuousAlternatingMap.ext fun v => ?_).symm
  exact DFunLike.congr_fun (PolarisedManifold.alternating_eq_zero hr
    ((show PointVector n [⋀^Fin (n + 1 - c₂.gaugeData.deg r)]→L[ℝ] ℝ from
      c₂.gaugeData.chiDual r (seamPointSnd Gl s)).compContinuousLinearMap (seamTangentSnd Gl s)))
    fun i => (v i).2

variable (S : PartSplit (G := joinedData c₁ c₂ Gl chi chiDual eta) Sum.isRight τ l τ₁' a' τ₂' c')
  (D : SeamPairings (endField (V := V₁) (τ := τ₁') (l := a'))
    (endField (V := V₂) (τ := τ₂') (l := c')) endOk endOk k)

open Classical in
/-- **A joined graph out of balance has no integrand.** -/
theorem crossedIntegrand_eq_zero_of_unbalanced
    (hfst : S.resFst = Sum.inl) (hsnd : S.resSnd = Sum.inr)
    (hJ : IsJoinedForms Gl c₁ c₂ chi chiDual eta)
    (hLL : ∀ r j j', D.end₂ r = Sum.inr j → D.end₁ r = Sum.inr j' →
      variableFormDegree c₂.gaugeData (c'.get j.1).1 +
        variableFormDegree c₁.gaugeData (a'.get j'.1).1 = n)
    (h : (c₁.gaugeData.variables ι).listDegree a' + (c₂.gaugeData.variables ι).listDegree c' ≠ 0 ∨
      (k : ℤ) < (c₁.gaugeData.variables ι).listDegree a' ∨
      (k : ℤ) * ((n : ℤ) - 1) < (c₂.gaugeData.variables ι).listDegree c') :
    crossedIntegrand V (joinedData c₁ c₂ Gl chi chiDual eta) τ l (joinedBulk Gl)
      (joinedBdry Gl) Sum.isRight S.part (joinedPairing S D) = fun _ _ _ => 0 := by
  funext x y w
  unfold crossedIntegrand
  refine (ite_eq_right_iff).2 fun ⟨hx, hy⟩ => ?_
  set Q := pairingGraph (joinedPairing S D) with hQdef
  have hdeg₁ : ∀ r, c₁.gaugeData.deg r ≤ n + 1 := fun r => Nat.le_of_lt_succ r.1.2
  have hdeg₂ : ∀ r, c₂.gaugeData.deg r ≤ n + 1 := fun r => Nat.le_of_lt_succ r.1.2
  have hres₁ : ∀ r, (joinedData c₁ c₂ Gl chi chiDual eta).deg (S.resFst r) =
      c₁.gaugeData.deg r := fun r => by rw [hfst]; rfl
  have hres₂ : ∀ r, (joinedData c₁ c₂ Gl chi chiDual eta).deg (S.resSnd r) =
      c₂.gaugeData.deg r := fun r => by rw [hsnd]; rfl
  obtain ⟨hc₁, hc₂⟩ := coeffDegree_partSplit S
  -- graphs of the pieces
  have hg₁ : IsGraph V₁ c₁.gaugeData τ₁' (frontRef false D.1.1 a') (graphFst D) :=
    isGraph_pairingGraph (frontPairingEquiv false D.1.1 a' τ₁' ⟨D.1.2.1, D.2.1⟩).2
  have hg₂ : IsGraph V₂ c₂.gaugeData τ₂' (frontRef true D.1.1 c') (graphSnd D) :=
    isGraph_pairingGraph (frontPairingEquiv true D.1.1 c' τ₂' ⟨D.1.2.2, D.2.2⟩).2
  -- what the crossings become
  let merged : Fin k → List (GraphSlot V (joinedData c₁ c₂ Gl chi chiDual eta) τ l) := fun r =>
    (mergedIndices S D r).filterMap Sum.getLeft?
  let U₁ := (uncrossedFst D).map (slotEquiv S ∘ Sum.inl)
  let U₂ := (uncrossedSnd D).map (slotEquiv S ∘ Sum.inr)
  have hL : (graphSlots V _ τ l Q).Perm (U₁ ++ U₂ ++ (List.finRange k).flatMap merged) := by
    have hp := (crossedIndices_perm S D).filterMap Sum.getLeft?
    simp only [crossedIndices, joinedIndices, uncrossedIndices, List.filterMap_append,
      List.filterMap_map, List.filterMap_flatMap, List.map_append, List.map_map] at hp
    simpa [comp_def, U₁, U₂, merged, ← hQdef, List.filterMap_cons,
      List.flatMap_eq_nil_iff.2 (fun _ _ => rfl)] using hp
  let deg₁ : Fin k → ℕ := fun r => slotDegree (graphFst D) (crossSlotFst D r)
  let deg₂ : Fin k → ℕ := fun r => slotDegree (graphSnd D) (crossSlotSnd D r)
  have hS₁ : ((frontRest V₁ c₁.gaugeData τ₁' (frontRef false D.1.1 a') k (graphFst D)).map
      (slotDegree (graphFst D))).sum =
        (U₁.map (slotDegree Q)).sum + ((List.finRange k).map deg₁).sum := by
    have hp := (pieceIndices_perm D).filterMap Sum.getLeft?
    simp only [pieceIndices, openedIndices, List.filterMap_append, List.filterMap_map,
      List.filterMap_flatMap] at hp
    have hp' : (frontRest V₁ c₁.gaugeData τ₁' (frontRef false D.1.1 a') k (graphFst D)).Perm
        ((uncrossedFst D).map (behindSlot false D.1.1 a' τ₁') ++
          (List.finRange k).map (crossSlotFst D)) := by
      simpa [comp_def, List.filterMap_cons, ← List.map_eq_flatMap] using hp
    rw [(hp'.map _).sum_eq, List.map_append, List.sum_append]
    simp only [U₁, List.map_map]
    refine congrArg₂ (fun u v => List.sum u + List.sum v) (List.map_congr_left fun z hz => ?_) rfl
    have := congrArg (fun f => f.1.1) (pieceFactor_behind_fst S D hres₁ hc₁ z fun g e => by
      subst e
      simp [uncrossedFst, List.mem_filter] at hz
      exact hz.2)
    exact Int.ofNat.inj this
  have hS₂ : ((frontRest V₂ c₂.gaugeData τ₂' (frontRef true D.1.1 c') k (graphSnd D)).map
      (slotDegree (graphSnd D))).sum =
        (U₂.map (slotDegree Q)).sum + ((List.finRange k).map deg₂).sum := by
    have hp := (pieceIndices_perm D).filterMap Sum.getRight?
    simp only [pieceIndices, openedIndices, List.filterMap_append, List.filterMap_map,
      List.filterMap_flatMap] at hp
    have hp' : (frontRest V₂ c₂.gaugeData τ₂' (frontRef true D.1.1 c') k (graphSnd D)).Perm
        ((uncrossedSnd D).map (behindSlot true D.1.1 c' τ₂') ++
          (List.finRange k).map (crossSlotSnd D)) := by
      simpa [comp_def, List.filterMap_cons, ← List.map_eq_flatMap] using hp
    rw [(hp'.map _).sum_eq, List.map_append, List.sum_append]
    simp only [U₂, List.map_map]
    refine congrArg₂ (fun u v => List.sum u + List.sum v) (List.map_congr_left fun z hz => ?_) rfl
    have := congrArg (fun f => f.1.1) (pieceFactor_behind_snd S D hres₂ hc₂ z fun g e => by
      subst e
      simp [uncrossedSnd, List.mem_filter] at hz
      exact hz.2.2)
    exact Int.ofNat.inj this
  -- the degrees at a crossing
  have hd₁ : ∀ r, deg₁ r = (D.end₁ r).elim (fun _ => n)
      fun j => variableFormDegree c₁.gaugeData (a'.get j.1).1 := fun r => by
    simp only [deg₁, crossSlotFst, slotDegree, graphFst, frontGraph_seam, D.apply_inr₁]
    rcases D.end₁ r with g | j
    · rfl
    · show variableFormDegree _ ((frontRef false D.1.1 a').get _).1 = _
      rw [get_behindPosition]
      rfl
  have hd₂ : ∀ r, deg₂ r = (D.end₂ r).elim (fun _ => n)
      fun j => variableFormDegree c₂.gaugeData (c'.get j.1).1 := fun r => by
    rcases e : D.end₂ r with g | j
    · have h' := seamPairings_apply_end₂ D r
      rw [e] at h'
      simp only [deg₂, crossSlotSnd, e, Sum.elim_inl, slotDegree, graphSnd, frontGraph_behind, h']
      rfl
    · simp only [deg₂, crossSlotSnd, e, Sum.elim_inr, slotDegree, graphSnd, frontGraph_seam,
        D.apply_inr₂]
      show variableFormDegree _ ((frontRef true D.1.1 c').get _).1 = _
      rw [get_behindPosition]
  have hQsnd : ∀ r g, D.end₂ r = Sum.inl g → Q (S.halfEdgeEquiv (Sum.inr g)) =
      (D.end₁ r).map (fun g' => S.halfEdgeEquiv (Sum.inl g')) fun j => S.posFst j.1 := by
    intro r g e
    have h' := seamPairings_apply_end₂ D r
    rw [e] at h'
    have e' : joinedPairing S D (Sum.inl (S.halfEdgeEquiv (Sum.inr g))) = _ :=
      joinedPairing_snd S D (Sum.inl g)
    rw [hQdef, pairingGraph, e', h', Sum.elim_inr]
    rcases D.end₁ r with g' | j <;> rfl
  have hQfst : ∀ r g, D.end₁ r = Sum.inl g → Q (S.halfEdgeEquiv (Sum.inl g)) =
      (D.end₂ r).map (fun g' => S.halfEdgeEquiv (Sum.inr g')) fun j => S.posSnd j.1 := by
    intro r g e
    have h' := seamPairings_apply_end₁ D r
    rw [e] at h'
    have e' : joinedPairing S D (Sum.inl (S.halfEdgeEquiv (Sum.inl g))) = _ :=
      joinedPairing_fst S D (Sum.inl g)
    rw [hQdef, pairingGraph, e', h', Sum.elim_inr]
    rcases D.end₂ r with g' | j <;> rfl
  have hdm : ∀ r, ((merged r).map (slotDegree Q)).sum + n = deg₁ r + deg₂ r := by
    intro r
    rw [hd₁, hd₂]
    rcases e₂ : D.end₂ r with g | j <;> rcases e₁ : D.end₁ r with g' | j'
    · simp [merged, mergedIndices, e₂, slotDegree, hQsnd r g e₂, e₁, insertionDegree]
    · simp [merged, mergedIndices, e₂, slotDegree, hQsnd r g e₂, e₁, insertionDegree,
        -List.get_eq_getElem,
        (variableData_partIndex hres₁ (S.index_fst j'.1)).1]
    · simp [merged, mergedIndices, e₂, e₁, slotDegree, hQfst r g' e₁, insertionDegree,
        -List.get_eq_getElem,
        (variableData_partIndex hres₂ (S.index_snd j.1)).1]
      omega
    · have := hLL r j j' e₂ e₁
      simp [merged, mergedIndices, e₂, e₁, List.filterMap_cons] at this ⊢
      omega
  have hb₁ := sum_frontRest_degree hdeg₁ hg₁
  have hb₂ := sum_frontRest_degree hdeg₂ hg₂
  simp only [Bool.false_eq_true, if_false, mul_one, if_true] at hb₁ hb₂
  rw [hS₁] at hb₁
  rw [hS₂] at hb₂
  have hflat : ∀ F : Fin k → List (GraphSlot V (joinedData c₁ c₂ Gl chi chiDual eta) τ l),
      (((List.finRange k).flatMap F).map (slotDegree Q)).sum =
        ∑ r, ((F r).map (slotDegree Q)).sum := fun F => by
    rw [List.map_flatMap, List.flatMap, List.sum_flatten, List.map_map, Fin.sum_univ_def]
    rfl
  have hfin : ∀ f : Fin k → ℕ, ((List.finRange k).map f).sum = ∑ r, f r := fun f => by
    rw [Fin.sum_univ_def]
  rw [hfin] at hb₁ hb₂
  have htot : (∑ r, ((merged r).map (slotDegree Q)).sum) + k * n =
      (∑ r, deg₁ r) + ∑ r, deg₂ r := by
    rw [← Finset.sum_add_distrib, ← Finset.sum_congr rfl fun r _ => hdm r, Finset.sum_add_distrib]
    simp
  have hK : K = K₁ + K₂ := by
    simpa using (Fintype.card_congr S.bulk).symm
  have hB : boundaryCount _ l = boundaryCount c₁.gaugeData a' + boundaryCount c₂.gaugeData c' := by
    simpa using (Fintype.card_congr S.boundary).symm
  -- the factors
  have hleaf : ∀ g p, Q g = Sum.inr p → CompositeIndex.block? (l.get p).1 = none := fun g p e => by
    rcases e' : joinedPairing S D (Sum.inl g) with g' | j <;>
      simp [hQdef, pairingGraph, e'] at e
    exact e ▸ j.2
  refine mul_eq_zero_of_right _ (Complex.ofReal_eq_zero.2 ?_)
  rw [graphFactors_eq_map_slots Q hleaf x y, List.map_map]
  show wedgeValue ((graphSlots V _ τ l Q).map (slotHom Q x y)) w = 0
  -- a factor of too high degree at the seam
  have hzero : ∀ z, (∀ u, (slotHom Q x y z).2 u = 0) → z ∈ graphSlots V _ τ l Q →
      wedgeValue ((graphSlots V _ τ l Q).map (slotHom Q x y)) w = 0 := fun z hz hmem =>
    wedgeValue_eq_zero_of_mem (q := slotDegree Q z)
      (List.mem_map.2 ⟨z, hmem, congrArg (Sigma.mk (slotDegree Q z))
        (ContinuousAlternatingMap.ext hz : (slotHom Q x y z).2 = 0)⟩) w
  have hmem : ∀ r z, z ∈ merged r → z ∈ graphSlots V _ τ l Q := fun r z hz =>
    hL.mem_iff.2 (List.mem_append_right _ (List.mem_flatMap.2 ⟨r, List.mem_finRange r, hz⟩))
  by_cases hbal : ((c₁.gaugeData.variables ι).listDegree a' +
      (c₂.gaugeData.variables ι).listDegree c') = 0
  swap
  · refine wedgeValue_of_degreeSum_ne (fun hsum => hbal ?_) w
    rw [show slotHom Q x y = fun z => (⟨slotDegree Q z, slotFormAt Q x y z⟩ : HomForm _) from rfl,
      degreeSum_map, (hL.map _).sum_eq, List.map_append, List.map_append, List.sum_append,
      List.sum_append, hflat] at hsum
    have : ((_ : ℕ) : ℤ) = ((_ : ℕ) : ℤ) := congrArg Nat.cast hsum
    have htot' := congrArg (Nat.cast : ℕ → ℤ) htot
    have hK' := congrArg (Nat.cast : ℕ → ℤ) hK
    have hB' := congrArg (Nat.cast : ℕ → ℤ) hB
    push_cast at this htot' hb₁ hb₂ hK' hB'
    rw [hK', hB'] at this
    linarith
  rcases h.resolve_left (not_not.2 hbal) with hneg | hneg
  · -- the first piece has negative degree
    by_cases hle : ∀ r g' j, D.end₂ r = Sum.inr j → D.end₁ r = Sum.inl g' →
        variableFormDegree c₂.gaugeData (c'.get j.1).1 ≤ n
    swap
    · simp only [not_forall, not_le] at hle
      obtain ⟨r, g', j, e₂, e₁, hj⟩ := hle
      refine hzero (Sum.inr (S.halfEdgeEquiv (Sum.inl g'))) ?_
        (hmem r _ (by simp [merged, mergedIndices, e₂, e₁]))
      have hQ := hQfst r g' e₁
      rw [e₂] at hQ
      have hf := D.field_end₂ r
      rw [e₂] at hf
      obtain ⟨z, hz, ez⟩ := exists_point_fst Gl c₁ c₂ hx hy (S.halfEdgeEquiv (Sum.inl g'))
        (S.endPart_endEquiv (Sum.inl (Sum.inl g')))
      rcases hv : (c'.get j.1).1 with ⟨_ | _, i₀, r₀⟩ | q
      · have hl : (l.get (S.posSnd j.1)).1 = Sum.inl (false, i₀, Sum.inr r₀) := by
          rw [S.index_snd, hv, hsnd]
          rfl
        rw [hv] at hj
        refine slotHom_insertion_eq_zero x y (p := S.posSnd j.1) hQ fun u => ?_
        rw [residualFieldForm, dif_pos (by rw [hl]; rfl), castDegree_apply]
        refine residualForm_apply_of_chiDual_eq_zero hl (fun v => ?_) _
        rw [ez]
        exact DFunLike.congr_fun (chiDual_cross_eq_zero Gl c₁ c₂ hJ hj hz) v
      · exact absurd hf (by simp [endField, residualEndField, hv, -List.get_eq_getElem])
      · exact absurd j.2 (by simp [CompositeIndex.block?, hv, -List.get_eq_getElem])
    let sel : Fin k → Bool := fun r => (D.end₂ r).isLeft && (D.end₁ r).isRight
    obtain ⟨π, hπ₁, hπ₂, hπ₃⟩ := exists_through_snd S y
    refine wedgeValue_eq_zero_of_perm_through (slotHom Q x y)
      (B := U₂ ++ (List.finRange k).flatMap fun r => if sel r then merged r else [])
      (A := U₁ ++ (List.finRange k).flatMap fun r => if sel r then [] else merged r)
      (hL.trans ?_) π (fun z hz => ?_) ?_ w
    · have hp : ((List.finRange k).flatMap merged).Perm
          ((List.finRange k).flatMap (fun r => if sel r then merged r else []) ++
            (List.finRange k).flatMap fun r => if sel r then [] else merged r) := by
        refine (List.Perm.of_eq (List.flatMap_congr fun r _ => ?_)).trans
          (List.flatMap_append_perm _ _ _).symm
        split <;> simp
      refine (hp.append_left _).trans (List.Perm.of_eq rfl |>.trans ?_)
      simp only [← Multiset.coe_eq_coe, ← Multiset.coe_add]
      abel
    · simp only [List.mem_append, U₂, List.mem_map, List.mem_flatMap] at hz
      rcases hz with ⟨u, hu, rfl⟩ | ⟨r, -, hz⟩
      · refine exists_slotHom_eq_comp π Q x y ?_ ?_ ?_ <;> rcases u with (v | b) | g <;>
          rintro _ e <;> cases e
        · exact hπ₁ v
        · exact hπ₂ b
        · refine ⟨hπ₃ g, fun g' e => ?_⟩
          simp [uncrossedSnd, List.mem_filter] at hu
          obtain ⟨u', hu'⟩ := Sum.isLeft_iff.1 hu.2.2
          have e' : joinedPairing S D (Sum.inl (S.halfEdgeEquiv (Sum.inr g))) = _ :=
            joinedPairing_snd S D (Sum.inl g)
          change Q (S.halfEdgeEquiv (Sum.inr g)) = Sum.inl g' at e
          rw [hQdef, pairingGraph, e', hu'] at e
          rcases u' with u' | j
          · obtain rfl := Sum.inl_injective e
            exact hπ₃ u'
          · cases e
      · split_ifs at hz with hs
        swap
        · simp at hz
        rcases e₂ : D.end₂ r with g | j <;> rcases e₁ : D.end₁ r with g' | j' <;>
          simp [sel, e₂, e₁] at hs
        simp [merged, mergedIndices, e₂] at hz
        subst hz
        refine exists_slotHom_eq_comp π Q x y ?_ ?_ ?_ <;> rintro _ e <;> cases e
        refine ⟨hπ₃ g, fun g₀ e => ?_⟩
        rw [hQsnd r g e₂, e₁] at e
        cases e
    · have hA : ∑ r, ((if sel r then [] else merged r).map (slotDegree Q)).sum ≤
          ∑ r, deg₁ r := Finset.sum_le_sum fun r _ => by
        have := hdm r
        rw [hd₁, hd₂] at this
        rw [hd₁]
        rcases e₂ : D.end₂ r with g | j <;> rcases e₁ : D.end₁ r with g' | j' <;>
          simp [sel, e₂, e₁, -List.get_eq_getElem] at this ⊢
        · omega
        · have := hle r g' j e₂ e₁
          omega
        · have := hLL r j j' e₂ e₁
          omega
      have hsplit : ∑ r, ((if sel r then merged r else []).map (slotDegree Q)).sum +
          ∑ r, ((if sel r then [] else merged r).map (slotDegree Q)).sum =
            ∑ r, ((merged r).map (slotDegree Q)).sum := by
        rw [← Finset.sum_add_distrib]
        exact Finset.sum_congr rfl fun r _ => by split <;> simp
      show _ < ((_ : List _).map (slotDegree Q)).sum
      rw [List.map_append, List.sum_append, hflat]
      simp only [finrank_prod, finrank_pi_fintype, finrank_euclideanSpace_fin, Finset.sum_const,
        Finset.card_univ, Fintype.card_fin, smul_eq_mul]
      have hA' := (Int.ofNat_le).2 hA
      have htot' := congrArg (Nat.cast : ℕ → ℤ) htot
      have hsplit' := congrArg (Nat.cast : ℕ → ℤ) hsplit
      push_cast at hA' htot' hsplit' hb₁ hb₂
      zify
      linarith
  · -- the second piece has negative degree
    by_cases hle : ∀ r g j', D.end₂ r = Sum.inl g → D.end₁ r = Sum.inr j' →
        variableFormDegree c₁.gaugeData (a'.get j'.1).1 ≤ n
    swap
    · simp only [not_forall, not_le] at hle
      obtain ⟨r, g, j', e₂, e₁, hj⟩ := hle
      refine hzero (Sum.inr (S.halfEdgeEquiv (Sum.inr g))) ?_
        (hmem r _ (by simp [merged, mergedIndices, e₂]))
      have hQ := hQsnd r g e₂
      rw [e₁] at hQ
      have hf := D.field_end₁ r
      rw [e₁] at hf
      obtain ⟨z, hz, ez⟩ := exists_point_snd Gl c₁ c₂ hx hy (S.halfEdgeEquiv (Sum.inr g))
        (S.endPart_endEquiv (Sum.inr (Sum.inl g)))
      rcases hv : (a'.get j'.1).1 with ⟨_ | _, i₀, r₀⟩ | q
      · exact absurd hf (by simp [endField, residualEndField, hv, -List.get_eq_getElem])
      · have hl : (l.get (S.posFst j'.1)).1 = Sum.inl (true, i₀, Sum.inl r₀) := by
          rw [S.index_fst, hv, hfst]
          rfl
        rw [hv] at hj
        refine slotHom_insertion_eq_zero x y (p := S.posFst j'.1) hQ fun u => ?_
        rw [residualFieldForm, dif_pos (by rw [hl]; rfl), castDegree_apply]
        refine residualForm_apply_of_chi_eq_zero hl (fun v => ?_) _
        rw [ez]
        exact DFunLike.congr_fun (chi_cross_eq_zero Gl c₁ c₂ hJ hj hz) v
      · exact absurd j'.2 (by simp [CompositeIndex.block?, hv, -List.get_eq_getElem])
    let sel : Fin k → Bool := fun r => (D.end₂ r).isRight && (D.end₁ r).isLeft
    obtain ⟨π, hπ₁, hπ₂, hπ₃⟩ := exists_through_fst S y
    refine wedgeValue_eq_zero_of_perm_through (slotHom Q x y)
      (B := U₁ ++ (List.finRange k).flatMap fun r => if sel r then merged r else [])
      (A := U₂ ++ (List.finRange k).flatMap fun r => if sel r then [] else merged r)
      (hL.trans ?_) π (fun z hz => ?_) ?_ w
    · have hp : ((List.finRange k).flatMap merged).Perm
          ((List.finRange k).flatMap (fun r => if sel r then merged r else []) ++
            (List.finRange k).flatMap fun r => if sel r then [] else merged r) := by
        refine (List.Perm.of_eq (List.flatMap_congr fun r _ => ?_)).trans
          (List.flatMap_append_perm _ _ _).symm
        split <;> simp
      refine (hp.append_left _).trans (List.Perm.of_eq rfl |>.trans ?_)
      simp only [← Multiset.coe_eq_coe, ← Multiset.coe_add]
      abel
    · simp only [List.mem_append, U₁, List.mem_map, List.mem_flatMap] at hz
      rcases hz with ⟨u, hu, rfl⟩ | ⟨r, -, hz⟩
      · refine exists_slotHom_eq_comp π Q x y ?_ ?_ ?_ <;> rcases u with (v | b) | g <;>
          rintro _ e <;> cases e
        · exact hπ₁ v
        · exact hπ₂ b
        · refine ⟨hπ₃ g, fun g' e => ?_⟩
          simp [uncrossedFst, List.mem_filter] at hu
          have hu' := residualCrossing_eq_false_of_hasFactor D g hu.2
          rcases e₀ : D.1.2.1 (Sum.inl (Sum.inl g)) with u' | r
          · have e' : joinedPairing S D (Sum.inl (S.halfEdgeEquiv (Sum.inl g))) = _ :=
              joinedPairing_fst S D (Sum.inl g)
            change Q (S.halfEdgeEquiv (Sum.inl g)) = Sum.inl g' at e
            rw [hQdef, pairingGraph, e', e₀] at e
            rcases u' with u' | j
            · obtain rfl := Sum.inl_injective e
              exact hπ₃ u'
            · cases e
          · have hF : g.field = Sum.inr (D.1.1 r) :=
              (congrArg endField (eq_end₁_of_apply D e₀)).trans (D.field_end₁ r)
            have := hu.2
            simp [HalfEdge.hasFactor, graphFst, frontGraph_behind, e₀, behindJoin,
              field_behindInsertion, hF] at this
      · split_ifs at hz with hs
        swap
        · simp at hz
        rcases e₂ : D.end₂ r with g | j <;> rcases e₁ : D.end₁ r with g' | j' <;>
          simp [sel, e₂, e₁] at hs
        simp [merged, mergedIndices, e₂, e₁] at hz
        subst hz
        refine exists_slotHom_eq_comp π Q x y ?_ ?_ ?_ <;> rintro _ e <;> cases e
        refine ⟨hπ₃ g', fun g₀ e => ?_⟩
        rw [hQfst r g' e₁, e₂] at e
        cases e
    · have hA : ∑ r, ((if sel r then [] else merged r).map (slotDegree Q)).sum ≤
          ∑ r, deg₂ r := Finset.sum_le_sum fun r _ => by
        have := hdm r
        rw [hd₁, hd₂] at this
        rw [hd₂]
        rcases e₂ : D.end₂ r with g | j <;> rcases e₁ : D.end₁ r with g' | j' <;>
          simp [sel, e₂, e₁, -List.get_eq_getElem] at this ⊢
        · omega
        · have := hle r g j' e₂ e₁
          omega
        · have := hLL r j j' e₂ e₁
          omega
      have hsplit : ∑ r, ((if sel r then merged r else []).map (slotDegree Q)).sum +
          ∑ r, ((if sel r then [] else merged r).map (slotDegree Q)).sum =
            ∑ r, ((merged r).map (slotDegree Q)).sum := by
        rw [← Finset.sum_add_distrib]
        exact Finset.sum_congr rfl fun r _ => by split <;> simp
      show _ < ((_ : List _).map (slotDegree Q)).sum
      rw [List.map_append, List.sum_append, hflat]
      simp only [finrank_prod, finrank_pi_fintype, finrank_euclideanSpace_fin, Finset.sum_const,
        Finset.card_univ, Fintype.card_fin, smul_eq_mul]
      have hA' := (Int.ofNat_le).2 hA
      have htot' := congrArg (Nat.cast : ℕ → ℤ) htot
      have hsplit' := congrArg (Nat.cast : ℕ → ℤ) hsplit
      push_cast at hA' htot' hsplit' hb₁ hb₂
      zify
      linarith

/-- **A joined graph out of balance gives zero**, where at every crossing of two representatives
the degrees are complementary. -/
theorem crossValue_mul_configurationIntegral_eq_zero_of_unbalanced
    (hfst : S.resFst = Sum.inl) (hsnd : S.resSnd = Sum.inr)
    (hJ : IsJoinedForms Gl c₁ c₂ chi chiDual eta)
    (hLL : ∀ r j j', D.end₂ r = Sum.inr j → D.end₁ r = Sum.inr j' →
      variableFormDegree c₂.gaugeData (c'.get j.1).1 +
        variableFormDegree c₁.gaugeData (a'.get j'.1).1 = n)
    (h : (c₁.gaugeData.variables ι).listDegree a' + (c₂.gaugeData.variables ι).listDegree c' ≠ 0 ∨
      (k : ℤ) < (c₁.gaugeData.variables ι).listDegree a' ∨
      (k : ℤ) * ((n : ℤ) - 1) < (c₂.gaugeData.variables ι).listDegree c') :
    (∏ r, (crossValue Gl D r : ℂ)) * configurationIntegral P.orientation P.boundaryOrientation
      (crossedIntegrand V (joinedData c₁ c₂ Gl chi chiDual eta) τ l (joinedBulk Gl)
        (joinedBdry Gl) Sum.isRight S.part (joinedPairing S D)) = 0 := by
  rw [crossedIntegrand_eq_zero_of_unbalanced Gl c₁ c₂ S D hfst hsnd hJ hLL h]
  refine mul_eq_zero_of_right _ ?_
  simp [configurationIntegral, configurationIntegrand]

end QuantisationTheory.BVBFV
