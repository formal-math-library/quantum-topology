/-
The integrand of two graphs side by side on vectors of the two parts.
-/
import Canon.Lemmas.QuantisationTheory.BVBFV.DisjointUnion.SplitGraph
import Canon.Lemmas.QuantisationTheory.BVBFV.BlockFrame

/-!
# The integrand of two graphs side by side

On tangent vectors of the first group of points followed by those of the second, the integrand
of two graphs side by side is the product of their integrands, with the sign of ordering the
vertices by groups and the Koszul sign of the division of the variables.  If the forms of a graph do
not have the degree of its configurations both sides vanish.

## Main definitions

* `Supplements.splittingSign`: the Koszul sign of a division of a list of variables.

## Main results

* `QuantisationTheory.BVBFV.Union.wedgeValue_split`: two lists of forms on split vectors.
* `Supplements.graphIntegrand_splitGraph`: **the integrand is the product.**
* `QuantisationTheory.BVBFV.Union.graphIntegrand_splitGraph`: the case of variables in two blocks.

This file contains lemmas and auxiliary definitions only.
-/

open scoped Manifold ContDiff
open Function Module
open _root_.BVBFV

set_option maxSynthPendingDepth 3

noncomputable section

namespace QuantisationTheory.BVBFV.Union

/-- **Two lists of forms on split vectors**: the products multiply. -/
theorem wedgeValue_split {V V₁ V₂ : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    [NormedAddCommGroup V₁] [NormedSpace ℝ V₁] [FiniteDimensional ℝ V₁]
    [NormedAddCommGroup V₂] [NormedSpace ℝ V₂] [FiniteDimensional ℝ V₂]
    (L₁ : V →L[ℝ] V₁) (L₂ : V →L[ℝ] V₂) (A : List (HomForm V₁)) (B : List (HomForm V₂))
    {D₁ D₂ D : ℕ} (hD : D = D₁ + D₂) (hd₁ : finrank ℝ V₁ = D₁) (hd₂ : finrank ℝ V₂ = D₂)
    {w : Fin D → V} {w₁ : Fin D₁ → V₁} {w₂ : Fin D₂ → V₂}
    (hw₁ : ∀ i, L₁ (w i) = Fin.append w₁ (fun _ => 0) (Fin.cast hD i))
    (hw₂ : ∀ i, L₂ (w i) = Fin.append (fun _ => 0) w₂ (Fin.cast hD i)) :
    wedgeValue (A.map (fun f => f.comp L₁) ++ B.map fun f => f.comp L₂) w =
      wedgeValue A w₁ * wedgeValue B w₂ := by
  subst hD
  set m₁ := A.map fun f => (⟨f.1, f.2.compContinuousLinearMap (ContinuousLinearMap.fst ℝ V₁ V₂)⟩ :
    HomForm (V₁ × V₂))
  set m₂ := B.map fun f => (⟨f.1, f.2.compContinuousLinearMap (ContinuousLinearMap.snd ℝ V₁ V₂)⟩ :
    HomForm (V₁ × V₂))
  have hL : A.map (fun f => f.comp L₁) ++ B.map (fun f => f.comp L₂) =
      (m₁ ++ m₂).map fun f : HomForm (V₁ × V₂) => HomForm.comp f (L₁.prod L₂) := by
    simp only [List.map_append, m₁, m₂, List.map_map]
    rfl
  have hw : ⇑(L₁.prod L₂) ∘ w =
      Fin.append (fun i => (w₁ i, (0 : V₂))) fun j => ((0 : V₁), w₂ j) := funext fun i => by
    refine Prod.ext ((hw₁ i).trans ?_) ((hw₂ i).trans ?_) <;>
      (rw [Fin.cast_eq_self]; refine Fin.addCases (fun j => ?_) (fun j => ?_) i <;> simp)
  rw [hL, wedgeValue_map_comp, hw]
  by_cases h : degreeSum A = D₁ ∧ degreeSum B = D₂
  · exact wedgeValue_fst_snd A B h.1 h.2 w₁ w₂
  · have hR : wedgeValue A w₁ * wedgeValue B w₂ = 0 := by
      rcases not_and_or.1 h with h | h
      · rw [wedgeValue_of_degreeSum_ne h, zero_mul]
      · rw [wedgeValue_of_degreeSum_ne h, mul_zero]
    rw [hR]
    by_cases hs : degreeSum A + degreeSum B = D₁ + D₂
    · exact wedgeValue_fst_snd_eq_zero A B (by omega) _
    · refine wedgeValue_of_degreeSum_ne ?_ _
      rw [degreeSum_append, degreeSum_map_compContinuousLinearMap,
        degreeSum_map_compContinuousLinearMap]
      exact hs

variable {n : ℕ} {M : Type} [TopologicalSpace M] [ChartedSpace (EuclideanHalfSpace (n + 1)) M]
  [IsManifold (𝓡∂ (n + 1)) ∞ M]
  {N : Type} [TopologicalSpace N] [ChartedSpace (EuclideanSpace ℝ (Fin n)) N]
  [IsManifold (𝓡 n) ∞ N]
  {ι : Type} {V : Interaction n M ι} {G : GaugeData n M N}

/-- The dimension of the tangent vectors of configurations. -/
theorem finrank_configurationVector (n k m : ℕ) :
    finrank ℝ (ConfigurationVector n k m) = k * (n + 1) + m * n := by
  simp [Module.finrank_pi_fintype]

omit [IsManifold (𝓡∂ (n + 1)) ∞ M] in
/-- The sum of the degrees of the forms at the slots. -/
theorem degreeSum_map_slotHom {k : ℕ} {τ : Fin k → V.Monomial}
    {l : List (G.variables ι).Point} (P : HalfEdge V G τ l → HalfEdge V G τ l ⊕ Fin l.length)
    (x : Fin k → M) (y : Fin (boundaryCount G l) → N) (s : List (GraphSlot V G τ l)) :
    (degreeSum (s.map (slotHom P x y)) : ℤ) = (s.map fun z => (slotDegree P z : ℤ)).sum := by
  induction s with
  | nil => rfl
  | cons z s ih => simp [degreeSum, slotHom, ← ih]

variable {S R l : List (G.variables ι).Point} (L : ListSplit S R l) {a o K : ℕ}
  (e : Fin a ⊕ Fin o ≃ Fin K) {τ : Fin K → V.Monomial}
  {Q₁ : L.OuterEdge e τ → L.OuterEdge e τ ⊕ Fin R.length}
  {Q₂ : L.InnerEdge e τ → L.InnerEdge e τ ⊕ Fin S.length}

include L e in
omit [IsManifold (𝓡∂ (n + 1)) ∞ M] in
/-- The dimensions add up. -/
theorem dimension_split : K * (n + 1) + boundaryCount G l * n =
    (o * (n + 1) + boundaryCount G R * n) + (a * (n + 1) + boundaryCount G S * n) := by
  have h₁ := Fintype.card_congr e
  have h₂ := Fintype.card_congr L.vertexEquiv
  simp only [Fintype.card_sum, Fintype.card_fin] at h₁ h₂
  rw [← h₁, ← h₂]
  ring

end QuantisationTheory.BVBFV.Union

namespace Supplements

open QuantisationTheory.BVBFV.Union

section Sign

variable {W : GradedSpace} {S R l : List W.Point}

/-- The degrees and the positions of the variables of a part of a list. -/
def partDegrees (f : VariableEmbedding S l) : List (ℤ × ℕ) :=
  (List.finRange S.length).map fun i => (W.degree (S.get i).1, (f.position i).1)

/-- The Koszul sign of a division of a list of variables: that of moving those of the second group
behind those of the first. -/
def splittingSign (L : ListSplit S R l) : ℤˣ :=
  (crossParity (partDegrees L.outer) (partDegrees L.inner)).negOnePow

/-- There is no sign when the first group stands in front. -/
theorem splittingSign_eq_one (L : ListSplit S R l)
    (h : ∀ i j, L.outer.position i ≤ L.inner.position j) : splittingSign L = 1 := by
  rw [splittingSign, crossParity_eq_zero, Int.negOnePow_zero]
  simp only [partDegrees, List.mem_map]
  rintro _ ⟨i, -, rfl⟩ _ ⟨j, -, rfl⟩
  exact h i j

/-- The positions of a part, continued to an increasing function of all numbers. -/
private theorem exists_strictMono_position (f : VariableEmbedding S l) :
    ∃ φ : ℕ → ℕ, StrictMono φ ∧ ∀ i, (f.position i).1 = φ i.1 := by
  refine ⟨fun i => if h : i < S.length then (f.position ⟨i, h⟩).1 else l.length + i,
    fun i j hij => ?_, fun i => by simp⟩
  dsimp only
  split_ifs with hi hj hj
  · exact f.strictMono (Fin.mk_lt_mk.2 hij)
  · exact (f.position _).2.trans_le (Nat.le_add_right _ _)
  · exact absurd (hij.trans hj) hi
  · exact Nat.add_lt_add_left hij _

end Sign

variable {n : ℕ} {M : Type} [TopologicalSpace M] [ChartedSpace (EuclideanHalfSpace (n + 1)) M]
  {N : Type} [TopologicalSpace N] [ChartedSpace (EuclideanSpace ℝ (Fin n)) N]
  [IsManifold (𝓡 n) ∞ N]
  {ι : Type} {V : Interaction n M ι} {G : GaugeData n M N}
  {S R l : List (G.variables ι).Point} (L : ListSplit S R l) {a o K : ℕ}
  (e : Fin a ⊕ Fin o ≃ Fin K) {τ : Fin K → V.Monomial}
  {Q₁ : L.OuterEdge e τ → L.OuterEdge e τ ⊕ Fin R.length}
  {Q₂ : L.InnerEdge e τ → L.InnerEdge e τ ⊕ Fin S.length}

/-- The parameters of a graph on a part, at their positions in the list. -/
theorem perm_dataItems_partDegrees {k : ℕ} {τ : Fin k → V.Monomial} (f : VariableEmbedding S l)
    {φ : ℕ → ℕ} (hφ : ∀ i, (f.position i).1 = φ i.1)
    {Q : HalfEdge V G τ S → HalfEdge V G τ S ⊕ Fin S.length} (hQ : IsGraph V G τ S Q) :
    (dataItems (((graphSlots V G τ S Q).map (slotData Q)).map
      fun d => (d.1, d.2.map fun p => (p.1, φ p.2)))).Perm (partDegrees f) := by
  have h : dataItems (((graphSlots V G τ S Q).map (slotData Q)).map
      fun d => (d.1, d.2.map fun p => (p.1, φ p.2))) =
        (dataItems ((graphSlots V G τ S Q).map (slotData Q))).map fun p => (p.1, φ p.2) := by
    simp only [dataItems, List.filterMap_map, List.map_filterMap]
    rfl
  rw [h]
  refine ((perm_dataItems_graphSlots hQ).map _).trans (List.Perm.of_eq ?_)
  rw [partDegrees, List.map_map]
  exact List.map_congr_left fun i _ => Prod.ext rfl (hφ i).symm

/-- **The integrand of two graphs side by side is the product of their integrands**, on vectors
of the first group followed by those of the second, with the sign of ordering the vertices and that
of the division of the variables. -/
theorem graphIntegrand_splitGraph (hdeg : ∀ r, G.deg r ≤ n + 1)
    (h₁ : IsGraph V G _ R Q₁) (h₂ : IsGraph V G _ S Q₂) (x : Fin K → M)
    (y : Fin (boundaryCount G l) → N)
    {w : Fin (K * (n + 1) + boundaryCount G l * n) → ConfigurationVector n K (boundaryCount G l)}
    {w₁ : Fin (o * (n + 1) + boundaryCount G R * n) → ConfigurationVector n o (boundaryCount G R)}
    {w₂ : Fin (a * (n + 1) + boundaryCount G S * n) → ConfigurationVector n a (boundaryCount G S)}
    (hw₁ : ∀ i, L.outer.restrict (e ∘ Sum.inr) (w i) =
      Fin.append w₁ (fun _ => 0) (Fin.cast (dimension_split L e) i))
    (hw₂ : ∀ i, L.inner.restrict (e ∘ Sum.inl) (w i) =
      Fin.append (fun _ => 0) w₂ (Fin.cast (dimension_split L e) i)) :
    graphIntegrand V G τ l (splitGraph L e Q₁ Q₂) x y w =
      (((splittingSign L * L.unitsSign e : ℤˣ) : ℤ) : ℂ) *
        (graphIntegrand V G _ R Q₁ (x ∘ e ∘ Sum.inr) (y ∘ L.outer.vertex) w₁ *
          graphIntegrand V G _ S Q₂ (x ∘ e ∘ Sum.inl) (y ∘ L.inner.vertex) w₂) := by
  obtain ⟨φ₁, hφ₁, hf₁⟩ := exists_strictMono_position L.outer
  obtain ⟨φ₂, hφ₂, hf₂⟩ := exists_strictMono_position L.inner
  set P := splitGraph L e Q₁ Q₂
  have hP : IsGraph V G τ l P := (isGraph_splitGraph L e Q₁ Q₂).2 ⟨h₁, h₂⟩
  set A := (graphSlots V G _ R Q₁).map (slotHom Q₁ (x ∘ e ∘ Sum.inr) (y ∘ L.outer.vertex))
  set B := (graphSlots V G _ S Q₂).map (slotHom Q₂ (x ∘ e ∘ Sum.inl) (y ∘ L.inner.vertex))
  set dA := (graphSlots V G _ R Q₁).map (slotData Q₁)
  set dB := (graphSlots V G _ S Q₂).map (slotData Q₂)
  set dA' := dA.map fun d => (d.1, d.2.map fun p => (p.1, φ₁ p.2))
  set dB' := dB.map fun d => (d.1, d.2.map fun p => (p.1, φ₂ p.2))
  have hv : wedgeValue (A.map (fun f => f.comp (L.outer.restrict (e ∘ Sum.inr))) ++
      B.map fun f => f.comp (L.inner.restrict (e ∘ Sum.inl))) w =
        wedgeValue A w₁ * wedgeValue B w₂ :=
    wedgeValue_split _ _ A B (dimension_split L e) (finrank_configurationVector ..)
      (finrank_configurationVector ..) hw₁ hw₂
  have hint : graphIntegrand V G τ l P x y w =
      ((signValue (L.unitsSign e * (sortingSign (actionOrder V G _ R (HalfEdge.rank Q₁)) *
        sortingSign (actionOrder V G _ S (HalfEdge.rank Q₂))) *
          dataSign ((K * (n + 1) + boundaryCount G l * n : ℕ) : ℤ) (dA' ++ dB')) *
            (wedgeValue A w₁ * wedgeValue B w₂) : ℝ) : ℂ) := by
    have e' := graphIntegrand_eq_signedProduct hP hdeg (splitKey L e Q₁ Q₂)
      (perm_graphSlots_splitGraph L e) (pairwise_splitKey L e h₁ h₂) x y w
      (K * (n + 1) + boundaryCount G l * n)
    have hcast : graphIntegrand V G τ l P x y w =
        ((signValue (sortingSign (actionOrder V G τ l (HalfEdge.rank P))) *
          signedProduct (graphFactors V G τ l P x y) (K * (n + 1) + boundaryCount G l * n) w :
            ℝ) : ℂ) := by
      simp only [graphIntegrand, signedProduct, signValue, Units.val_mul, Int.cast_mul]
      push_cast
      ring
    rw [hcast, e', sortingSign_splitKey L e h₁ h₂, signedProduct, parameterSign_eq_dataSign,
      ← mul_assoc, ← signValue_mul, ← hv]
    congr 2
    · refine congrArg signValue (congrArg (_ * ·) (congrArg (dataSign _) ?_))
      simp only [List.map_append, List.map_map, dA', dA, dB', dB]
      exact congrArg₂ (· ++ ·)
        (List.map_congr_left fun s _ =>
          (isSubgraph_outer L e Q₁ Q₂).slotData_placeMap_of_position hf₁ s)
        (List.map_congr_left fun s _ =>
          (isSubgraph_inner L e Q₁ Q₂).slotData_placeMap_of_position hf₂ s)
    · refine congrArg (fun L => wedgeValue L w) ?_
      simp only [List.map_append, List.map_map, A, B]
      refine congrArg₂ (· ++ ·) (List.map_congr_left fun s _ => ?_)
        (List.map_congr_left fun s _ => ?_)
      · exact (isSubgraph_outer L e Q₁ Q₂).slotHom_placeMap h₁ x y s
      · exact (isSubgraph_inner L e Q₁ Q₂).slotHom_placeMap h₂ x y s
  rw [hint, graphIntegrand_eq_graphSign Q₁ h₁, graphIntegrand_eq_graphSign Q₂ h₂]
  by_cases hA : wedgeValue A w₁ = 0
  · rw [hA]
    simp
  have hdA : (((graphSlots V G _ R Q₁).map fun s => (slotDegree Q₁ s : ℤ)).sum) =
      ((o * (n + 1) + boundaryCount G R * n : ℕ) : ℤ) := by
    rw [← degreeSum_map_slotHom Q₁ (x ∘ e ∘ Sum.inr) (y ∘ L.outer.vertex)]
    by_contra h
    exact hA (wedgeValue_of_degreeSum_ne (fun h' => h (by exact_mod_cast h')) _)
  have hT : Even (degreeTotal (dataItems dA')) := by
    have h2 := slotDegree_add_listDegree h₁ hdeg
    rw [hdA, configurationDimension, Int.cast_add, add_eq_left, ← Int.cast_zero,
      ZMod.intCast_eq_intCast_iff_dvd_sub] at h2
    have h3 : degreeTotal (dataItems dA') = degreeTotal (dataItems dA) := by
      simp only [dA', degreeTotal, dataItems, List.filterMap_map, List.map_filterMap]
      refine congrArg (fun g => (List.filterMap g dA).sum) (funext fun d => ?_)
      rcases h : d.2 with _ | p <;> simp [h]
    rw [h3, degreeTotal_graphSlots h₁]
    exact even_iff_two_dvd.2 (by simpa using h2)
  have hcross : crossParity (dataItems dA') (dataItems dB') =
      crossParity (partDegrees L.outer) (partDegrees L.inner) :=
    (crossParity_perm_left (perm_dataItems_partDegrees L.outer hf₁ h₁)).trans
      (crossParity_perm_right (perm_dataItems_partDegrees L.inner hf₂ h₂))
  have hsum : (dA'.map Prod.fst).sum = ((o * (n + 1) + boundaryCount G R * n : ℕ) : ℤ) := by
    rw [← hdA]
    simp only [dA', dA, List.map_map]
    rfl
  have hsign : dataSign ((K * (n + 1) + boundaryCount G l * n : ℕ) : ℤ) (dA' ++ dB') =
      splittingSign L * (dataSign ((o * (n + 1) + boundaryCount G R * n : ℕ) : ℤ) dA *
        dataSign ((a * (n + 1) + boundaryCount G S * n : ℕ) : ℤ) dB) := by
    rw [dimension_split L e, Nat.cast_add, dataSign_product, hcross, hsum,
      dataSign_map_key _ φ₁ hφ₁, dataSign_map_key _ φ₂ hφ₂, splittingSign]
    refine congrArg (· * _) ((Int.negOnePow_eq_iff _ _).2 ?_)
    obtain ⟨t, ht⟩ := hT
    refine ⟨((o * (n + 1) + boundaryCount G R * n : ℕ) : ℤ) * degreeTotal (dataItems dB') +
      ((a * (n + 1) + boundaryCount G S * n : ℕ) : ℤ) * t, ?_⟩
    rw [ht]
    ring
  rw [hsign]
  simp only [graphSign, signValue, A, B, dA, dB, configurationDimension]
  push_cast
  ring

end Supplements

namespace QuantisationTheory.BVBFV.Union

variable {n : ℕ} {M : Type} [TopologicalSpace M] [ChartedSpace (EuclideanHalfSpace (n + 1)) M]
  {N : Type} [TopologicalSpace N] [ChartedSpace (EuclideanSpace ℝ (Fin n)) N]
  [IsManifold (𝓡 n) ∞ N]
  {ι : Type} {V : Interaction n M ι} {G : GaugeData n M N}
  {S R l : List (G.variables ι).Point} (L : ListSplit S R l) {a o K : ℕ}
  (e : Fin a ⊕ Fin o ≃ Fin K) {τ : Fin K → V.Monomial}
  {Q₁ : L.OuterEdge e τ → L.OuterEdge e τ ⊕ Fin R.length}
  {Q₂ : L.InnerEdge e τ → L.InnerEdge e τ ⊕ Fin S.length}

/-- **The integrand of two graphs side by side is the product of their integrands**, on vectors
of the first group followed by those of the second, with the sign of ordering the vertices, when the
variables of the first group stand in front. -/
theorem graphIntegrand_splitGraph (hdeg : ∀ r, G.deg r ≤ n + 1)
    (hfirst : ∀ i, (L.outer.position i).1 = i.1)
    (hsecond : ∀ j, (L.inner.position j).1 = R.length + j.1)
    (h₁ : IsGraph V G _ R Q₁) (h₂ : IsGraph V G _ S Q₂) (x : Fin K → M)
    (y : Fin (boundaryCount G l) → N)
    {w : Fin (K * (n + 1) + boundaryCount G l * n) → ConfigurationVector n K (boundaryCount G l)}
    {w₁ : Fin (o * (n + 1) + boundaryCount G R * n) → ConfigurationVector n o (boundaryCount G R)}
    {w₂ : Fin (a * (n + 1) + boundaryCount G S * n) → ConfigurationVector n a (boundaryCount G S)}
    (hw₁ : ∀ i, L.outer.restrict (e ∘ Sum.inr) (w i) =
      Fin.append w₁ (fun _ => 0) (Fin.cast (dimension_split L e) i))
    (hw₂ : ∀ i, L.inner.restrict (e ∘ Sum.inl) (w i) =
      Fin.append (fun _ => 0) w₂ (Fin.cast (dimension_split L e) i)) :
    graphIntegrand V G τ l (splitGraph L e Q₁ Q₂) x y w =
      ((L.unitsSign e : ℤ) : ℂ) *
        (graphIntegrand V G _ R Q₁ (x ∘ e ∘ Sum.inr) (y ∘ L.outer.vertex) w₁ *
          graphIntegrand V G _ S Q₂ (x ∘ e ∘ Sum.inl) (y ∘ L.inner.vertex) w₂) := by
  have h : Supplements.splittingSign L = 1 := Supplements.splittingSign_eq_one L fun i j =>
    Fin.le_def.2 (by rw [hfirst i, hsecond j]; omega)
  rw [Supplements.graphIntegrand_splitGraph L e hdeg h₁ h₂ x y hw₁ hw₂, h, one_mul]

end QuantisationTheory.BVBFV.Union
