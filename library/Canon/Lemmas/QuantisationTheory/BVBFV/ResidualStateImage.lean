/-
The image of a state under the boundary operator is a state.
-/
import Canon.Lemmas.QuantisationTheory.BVBFV.Plugging.Plugging
import Canon.Lemmas.QuantisationTheory.BVBFV.RegularState.Equivalence
import Canon.Lemmas.QuantisationTheory.BVBFV.ResidualCoboundary
import Canon.Lemmas.QuantisationTheory.BVBFV.SingleStateSpace
import Canon.Lemmas.QuantisationTheory.BVBFV.Changes.MasterImage

/-!
# The boundary operator on the space of states

A state is regular with the derivation of its fields, and the perturbation of `Ω` is a finite sum
of collapses at each order, which keep regular functionals regular.  So the image `F'` of a state
is regular; as the image of `F'` is zero the derivation of `F'` is up to a constant the
perturbation of `F'`, so it is regular too.

## Main results

* `QuantisationTheory.BVBFV.coeff_boundaryOperator_orderPart`: `Ω` on one order.
* `QuantisationTheory.BVBFV.mem_stateSpace_omega`: **images of states are states.**
* `QuantisationTheory.BVBFV.isCoboundaryOperator_omega`: **`Ω` is a coboundary operator.**
-/

open scoped Manifold ContDiff

set_option maxSynthPendingDepth 3

noncomputable section

namespace QuantisationTheory.BVBFV

open _root_.BVBFV FieldTheoryResults.BVBFV

attribute [local instance] emptyChartedSpace emptyIsManifold

variable {n : ℕ} {P : PolarisedManifold n} (W : ResidualSpace P)
  {ι : Type} {V : Interaction n P.M ι}

/-- **`Ω` on one order**: the derivation of the fields and the collapses. -/
theorem coeff_boundaryOperator_orderPart [Fintype ι]
    (F : List ((boundaryFieldData W).variables ι).Point → LaurentSeries ℂ) (p e : ℤ) (K : ℕ)
    (l : List ((boundaryFieldData W).variables ι).Point) :
    (PowerSeries.coeff K (boundaryOperator V (boundaryFieldData W) P.boundaryOrientation
        (orderPart F p) l)).coeff e =
      (if K = 0 ∧ e = p + 1 then (-1) ^ (n + 1) * Complex.I *
        (fieldDerivation (aPart := (boundaryFieldData W).aPart)
          (deg := (boundaryFieldData W).deg) F l).coeff p else 0) +
      ∑ k' ∈ Finset.range K, (PowerSeries.coeff (K - (k' + 1)) (collapseTerm V (boundaryFieldData W)
        P.boundaryOrientation k' (orderPart F p) l)).coeff e := by
  rw [boundaryOperator, Pi.add_apply, map_add, AddMonoidAlgebra.coeff_add, Finsupp.add_apply,
    boundaryDeRhamOperator, boundaryDeRhamAux_orderPart, constantCoefficient_mul,
    coeff_coeff_constantCoefficient, perturbativeBoundaryOperator, PowerSeries.coeff_mk,
    AddMonoidAlgebra.coeff_sum, Finsupp.finsetSum_apply, add_comm 1 p]
  rfl

/-- The words of composite fields of given kinds. -/
theorem wordShape_variableList {k : ℕ} (c : Fin k → WordKind ι) (q : Fin k → ℕ)
    (β : ∀ i, KindForms n P.N P.aPart ((c i).inDegree (q i))) :
    wordShape (G := boundaryFieldData W) (variableList [] (fun i => (c i).inDegree (q i)) β) =
      List.ofFn fun i => some ((c i).1, (c i).2.1) := by
  simp [wordShape, variableList, Function.comp_def, CompositeIndex.block?]

variable [Fintype ι] [DecidableEq ι]
  (hn : n ≠ 0) (hcme : V.SatisfiesCME) (hV : V.IsUnimodular)
  (hhidden : HiddenFacesVanish V W.gaugeData)
  (h3 : ∀ t, 3 ≤ V.arity t) (hwords : HasBoundedWords V (boundaryFieldData W))

include hn hcme hV hhidden h3 hwords

/-- **One order of an image on fields of given words**: a constant times the derivation of the
fields, and a regular functional. -/
theorem exists_coeff_isFormalImage_omega
    {F F' : List (boundarySpace n P.N ι P.aPart).Point → LaurentSeries ℂ}
    (hF : F ∈ formalFunctionals (boundarySpace n P.N ι P.aPart) (LaurentSeries ℂ))
    (hFl : IsLetterSymmetric F) (hlow : HasLowerOrders (G := boundaryFieldData W) F)
    (hreg : IsRegularOnFields P.boundaryOrientation F) (h : IsFormalImage (W.omega V) F F')
    {k : ℕ} (c : Fin k → WordKind ι) (e : ℤ) :
    ∃ Φ, IsLogSum P.boundaryOrientation c Φ ∧ ∀ q β,
      orderCoefficient F' [] c e q β = (-1) ^ (n + 1) * Complex.I *
        orderCoefficient (fieldDerivation F) [] c (e - 1) q β + Φ q β := by
  obtain ⟨e₀, he₀⟩ := exists_orders_omega W hn hcme hV hhidden h3 hwords hlow hF hFl
    (List.ofFn fun i => some ((c i).1, (c i).2.1))
  set L := shapeLetters (List.ofFn fun i => some ((c i).1, (c i).2.1))
  set B : Finset (ℤ × ℕ) := insert (e - 1, 0)
    (Finset.Icc e₀ (e + L) ×ˢ Finset.range ((2 * (e - e₀) + L).toNat + 1))
  refine ⟨fun q β => ∑ x ∈ B, ∑ k' ∈ Finset.range x.2,
      (PowerSeries.coeff (x.2 - (k' + 1)) (collapseTerm V (boundaryFieldData W)
        P.boundaryOrientation k' (orderPart F x.1)
          (variableList [] (fun i => (c i).inDegree (q i)) β))).coeff e,
    isLogSum_finsetSum _ fun x _ => isLogSum_finsetSum _ fun k' _ =>
      isLogSum_collapseTerm (G := boundaryFieldData W) (V := V) hn rfl
        W.smooth_propagator P.isClopen_aPart hF
        (fun k c e => (hreg k c).choose_spec e |>.2) k' x.1 e _ c, fun q β => ?_⟩
  set m : List ((boundaryFieldData W).variables ι).Point :=
    variableList [] (fun i => (c i).inDegree (q i)) β
  have hsub : (Function.support fun x : ℤ × ℕ => (PowerSeries.coeff x.2
      (W.omega V (orderPart F x.1) m)).coeff e) ⊆ B := fun x hx => by
    obtain ⟨h1, h2⟩ := he₀ m (wordShape_variableList W c q β) x.1 x.2 e hx
    refine Finset.mem_coe.2 (Finset.mem_insert_of_mem ?_)
    simp only [Finset.mem_product, Finset.mem_Icc, Finset.mem_range]
    omega
  refine ((h m e).2.trans (finsum_eq_sum_of_support_subset _ hsub)).trans ?_
  refine (Finset.sum_congr rfl fun x _ =>
    coeff_boundaryOperator_orderPart W F x.1 e x.2 m).trans ?_
  rw [Finset.sum_add_distrib, Finset.sum_eq_single_of_mem (e - 1, 0) (Finset.mem_insert_self ..)
    fun x _ hx => if_neg fun hx' => hx (Prod.ext (by omega) hx'.1), if_pos ⟨rfl, by omega⟩]
  rfl

/-- **Images of states are states.** -/
theorem mem_stateSpace_omega
    {F F' : List (boundarySpace n P.N ι P.aPart).Point → LaurentSeries ℂ}
    (hF : F ∈ stateSpace ι P.aPart Empty Empty.elim P.boundaryOrientation)
    (h : IsFormalImage (W.omega V) F F') :
    F' ∈ stateSpace ι P.aPart Empty Empty.elim P.boundaryOrientation := by
  have hlow : HasLowerOrders (G := boundaryFieldData W) F :=
    hasLowerOrders_of_mem_stateSpace (G := W.gaugeData) (η := W.propagator) hF
  obtain ⟨hformal, hFl, hreg⟩ := hF
  obtain ⟨h₁, h₂⟩ := isLogRegular_iff.1 ((isRegularState_iff P.isClopen_aPart).1 hreg)
  have hlow' := hasLowerOrders_omega W hn hcme hV hhidden h3 hwords hformal hFl hlow h
  have hformal' := mem_formalFunctionals_omega W hn hcme hV hhidden hformal hFl h
  have hFl' := isLetterSymmetric_omega W hn hcme hV hhidden hformal hFl h
  have hreg' : IsRegularOnFields P.boundaryOrientation F' := by
    intro k c
    obtain ⟨e₀, he₀⟩ := hlow' (List.ofFn fun i => some ((c i).1, (c i).2.1))
    refine ⟨e₀, fun e => ⟨fun he q β => he₀ _ (wordShape_variableList W c q β) e he, ?_⟩⟩
    obtain ⟨Φ, hΦ, hval⟩ := exists_coeff_isFormalImage_omega W hn hcme hV hhidden h3 hwords
      hformal hFl hlow h₁ h c e
    rw [show orderCoefficient F' [] c e = _ from funext fun q => funext fun β => hval q β]
    exact (((h₂ k c).choose_spec (e - 1)).2.const_mul _).add hΦ
  refine ⟨hformal', hFl', (isRegularState_iff P.isClopen_aPart).2 (isLogRegular_iff.2 ⟨hreg', fun k c => ?_⟩)⟩
  obtain ⟨e₀, he₀⟩ := hlow' (List.ofFn fun i => some ((c i).1, (c i).2.1))
  refine ⟨e₀, fun e => ⟨fun he q β => coeff_fieldDerivationAux_eq_zero [] _ fun m hm =>
    he₀ m (hm.trans (wordShape_variableList W c q β)) e he, ?_⟩⟩
  obtain ⟨Φ, hΦ, hval⟩ := exists_coeff_isFormalImage_omega W hn hcme hV hhidden h3 hwords
    hformal' hFl' hlow' hreg'
    (isFormalImage_omega_zero W hn hcme hV hhidden h3 hwords hformal hFl hlow h) c (e + 1)
  suffices heq : ∀ q β, orderCoefficient (fieldDerivation F') [] c e q β =
      -((-1) ^ (n + 1) * Complex.I)⁻¹ * Φ q β by
    rw [show orderCoefficient (fieldDerivation F') [] c e = _ from
      funext fun q => funext fun β => heq q β]
    exact hΦ.const_mul _
  intro q β
  have ha : ((-1) ^ (n + 1) * Complex.I : ℂ) ≠ 0 := by simp
  have h0 := hval q β
  rw [show e + 1 - 1 = e by omega] at h0
  refine mul_left_cancel₀ ha ?_
  rw [neg_mul, mul_neg, mul_inv_cancel_left₀ ha]
  exact eq_neg_of_add_eq_zero_left (h0.symm.trans rfl)

/-- **`Ω` is a coboundary operator on states**: linear over series in `ħ`, of degree one, with
square zero. -/
theorem isCoboundaryOperator_omega :
    IsCoboundaryOperator (W.omega V)
      (stateSpace ι P.aPart Empty Empty.elim P.boundaryOrientation) := by
  set H := stateSpace ι P.aPart Empty Empty.elim P.boundaryOrientation
  have hlow : ∀ F : H, HasLowerOrders (G := boundaryFieldData W) F.1 := fun F =>
    hasLowerOrders_of_mem_stateSpace (G := W.gaugeData) (η := W.propagator) F.2
  choose L hL using fun F : H => exists_isFormalImage_boundaryOperator P.boundaryOrientation hn h3
    hwords F.2.1 (hlow F)
  have huniq : ∀ {F G₁ G₂ : List (boundarySpace n P.N ι P.aPart).Point → LaurentSeries ℂ},
      IsFormalImage (W.omega V) F G₁ → IsFormalImage (W.omega V) F G₂ → G₁ = G₂ := fun h₁ h₂ =>
    funext fun l => HahnSeries.ext (funext fun e => (h₁ l e).2.trans (h₂ l e).2.symm)
  have hbound : ∀ (F : H) l, ∃ (S : Set (List (boundarySpace n P.N ι P.aPart).Point)) (e₀ : ℤ)
      (N : ℕ), (∀ m ∈ S, ∀ a < e₀, (F.1 m).coeff a = 0) ∧
      ∀ G ∈ formalFunctionals (boundarySpace n P.N ι P.aPart) (LaurentSeries ℂ),
        ∀ (p : ℤ) (i : ℕ) (e : ℤ),
          (PowerSeries.coeff i (W.omega V (orderPart G p) l)).coeff e ≠ 0 →
            (∃ m ∈ S, (G m).coeff p ≠ 0) ∧ p ≤ e + N := fun F l => by
    obtain ⟨Ws, hWs, hshapes⟩ := exists_shapes_boundaryOperator (G := boundaryFieldData W)
      P.boundaryOrientation hn h3 hwords l
    choose low hlow' using hlow F
    obtain ⟨e₀, he₀⟩ := (hWs.image low).bddBelow
    refine ⟨{m | wordShape (G := boundaryFieldData W) m ∈ Ws}, e₀,
      letterCount (G := boundaryFieldData W) l, fun m hm a ha =>
        hlow' _ m rfl a (ha.trans_le (he₀ ⟨_, hm, rfl⟩)), fun G hG p i e hne => ?_⟩
    obtain ⟨hm, hi⟩ := hshapes G hG p i e hne
    exact ⟨hm, by omega⟩
  refine ⟨{ toFun := fun F => ⟨L F, mem_stateSpace_omega W hn hcme hV hhidden h3 hwords
              F.2 (hL F)⟩
            map_add' := fun F G => Subtype.ext (huniq (hL (F + G))
              (isFormalImage_add (hasCombinations_omega W hn) (hL F) (hL G)))
            map_smul' := fun κ F => Subtype.ext (huniq (hL (κ • F))
              (isFormalImage_series_smul (hasCombinations_omega W hn) (hL F) κ F.2.1 (hbound F))) },
    hL, LinearMap.ext fun F => Subtype.ext (huniq (hL _) (isFormalImage_omega_zero W hn hcme hV
      hhidden h3 hwords F.2.1 F.2.2.1 (hlow F) (hL F))),
    fun m F hm => hasDegree_omega W hn F.2.1 (hL F) hm⟩

end QuantisationTheory.BVBFV

end
