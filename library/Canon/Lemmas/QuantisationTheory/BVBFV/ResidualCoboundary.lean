/-
The image of a state under the boundary operator of a space of residual fields.
-/
import Canon.Lemmas.QuantisationTheory.BVBFV.FormalImageClosure
import Canon.Lemmas.QuantisationTheory.BVBFV.ResidualFormalPreservation
import Canon.Lemmas.QuantisationTheory.BVBFV.ResidualImage

/-!
# The image of a state under `Ω`

In a theory with cubic monomials and bounded words the image of a formal functional of composite
fields symmetric in the letters with orders bounded below is again one, of degree one more, and
its image is zero.  The bounds are uniform on lists of given words, since only fields of form
degree at most the dimension of the boundary give values that are not zero.

## Main results

* `QuantisationTheory.BVBFV.exists_orders_omega`: the orders and vertices that contribute.
* `QuantisationTheory.BVBFV.mem_formalFunctionals_omega`
* `QuantisationTheory.BVBFV.isLetterSymmetric_omega`
* `QuantisationTheory.BVBFV.hasLowerOrders_omega`
* `QuantisationTheory.BVBFV.hasDegree_omega`
* `QuantisationTheory.BVBFV.isFormalImage_omega_zero`

This file contains lemmas and auxiliary definitions only.
-/

open scoped Manifold ContDiff

set_option maxSynthPendingDepth 3

noncomputable section

namespace QuantisationTheory.BVBFV

open _root_.BVBFV FieldTheoryResults.BVBFV

section Shapes

variable {n : ℕ} {M : Type} [TopologicalSpace M] [ChartedSpace (EuclideanHalfSpace (n + 1)) M]
  [IsManifold (𝓡∂ (n + 1)) ∞ M]
  {N : Type} [TopologicalSpace N] [ChartedSpace (EuclideanSpace ℝ (Fin n)) N]
  [IsManifold (𝓡 n) ∞ N] {ι : Type} {G : GaugeData n M N}

/-- The letters of a list of words. -/
def shapeLetters (s : List (Option (Bool × List ι))) : ℕ :=
  (s.map fun o => (o.getD (true, [])).2.length).sum

/-- A bound on the degrees of composite fields of given words with forms up to top degree. -/
def shapeDegreeBound (n : ℕ) (s : List (Option (Bool × List ι))) : ℕ :=
  (s.map fun o => o.elim 0 fun p => (compositeDegree n p.1 p.2.length).natAbs + n).sum

omit [IsManifold (𝓡∂ (n + 1)) ∞ M] in
/-- The letters of a list are those of its words. -/
theorem letterCount_eq_shapeLetters (l : List (G.variables ι).Point) :
    letterCount l = shapeLetters (wordShape l) := by
  rw [letterCount, shapeLetters, wordShape, List.map_map]
  rfl

omit [IsManifold (𝓡∂ (n + 1)) ∞ M] in
/-- A formal functional vanishes on fields of form degree above the dimension. -/
theorem apply_eq_zero_of_degree_gt {R : Type} [CommRing R] [Algebra ℝ R]
    {f : List (G.variables ι).Point → R} (hf : f ∈ formalFunctionals (G.variables ι) R)
    {m : List (G.variables ι).Point} {b : Bool} {I : {J : List ι // J ≠ []}} {q : ℕ}
    {α : sideForms n N (bif b then G.aPart else G.aPartᶜ) q}
    (hx : ⟨Sum.inr (b, I, q), α⟩ ∈ m) (hq : n < q) : f m = 0 := by
  obtain ⟨pre, post, rfl⟩ := List.append_of_mem hx
  obtain rfl : α = 0 := Subtype.ext (funext fun y =>
    ContinuousAlternatingMap.eq_zero_of_finrank_lt (E := EuclideanSpace ℝ (Fin n))
      (by rw [finrank_euclideanSpace_fin]; omega) _)
  exact ResidualStates.map_zero_vector hf pre post (Sum.inr (b, I, q))

omit [IsManifold (𝓡∂ (n + 1)) ∞ M] in
/-- Where a formal functional of composite fields is not zero the degrees are bounded. -/
theorem sum_natAbs_degree_le [IsEmpty G.Res] {R : Type} [CommRing R] [Algebra ℝ R]
    {f : List (G.variables ι).Point → R} (hf : f ∈ formalFunctionals (G.variables ι) R)
    {m : List (G.variables ι).Point} (hm : f m ≠ 0) :
    (m.map fun x => ((G.variables ι).degree x.1).natAbs).sum ≤
      shapeDegreeBound n (wordShape m) := by
  rw [shapeDegreeBound, wordShape, List.map_map]
  refine List.sum_le_sum fun x hx => ?_
  obtain ⟨⟨_, _, r⟩ | ⟨b, I, q⟩, α⟩ := x
  · exact isEmptyElim r
  · have hq : q ≤ n := not_lt.1 fun h => hm (apply_eq_zero_of_degree_gt hf hx h)
    show (compositeDegree n b I.1.length - (q : ℤ)).natAbs ≤
      (compositeDegree n b I.1.length).natAbs + n
    omega

end Shapes

variable {n : ℕ} {P : PolarisedManifold n} (W : ResidualSpace P)
  {ι : Type} [Fintype ι] [DecidableEq ι] {V : Interaction n P.M ι}
  (hn : n ≠ 0) (hcme : V.SatisfiesCME) (hV : V.IsUnimodular)
  (hhidden : HiddenFacesVanish V W.gaugeData)
  (h3 : ∀ t, 3 ≤ V.arity t) (hwords : HasBoundedWords V (boundaryFieldData W))
  {F F' : List ((boundaryFieldData W).variables ι).Point → LaurentSeries ℂ}
  (hF : F ∈ formalFunctionals ((boundaryFieldData W).variables ι) (LaurentSeries ℂ))
  (hFl : IsLetterSymmetric (aPart := (boundaryFieldData W).aPart)
    (deg := (boundaryFieldData W).deg) F)

include hn hcme hV hhidden hF hFl in
/-- The operator gives symmetric functionals on the orders. -/
theorem isSymmetricFunctional_omega_orderPart (p : ℤ) :
    IsSymmetricFunctional (boundaryOperator V (boundaryFieldData W) P.boundaryOrientation
      (orderPart F p)) :=
  isSymmetricFunctional_boundaryOperator W hn hcme hV hhidden
    (isSymmetricFunctional_orderPart hF hFl p)

include hn hcme hV hhidden h3 hwords in
/-- **The orders and vertices that contribute**, uniformly on lists of given words. -/
theorem exists_orders_omega (hlow : HasLowerOrders F) (hF : F ∈ formalFunctionals
      ((boundaryFieldData W).variables ι) (LaurentSeries ℂ))
    (hFl : IsLetterSymmetric (aPart := (boundaryFieldData W).aPart)
      (deg := (boundaryFieldData W).deg) F) (s : List (Option (Bool × List ι))) :
    ∃ e₀ : ℤ, ∀ m : List ((boundaryFieldData W).variables ι).Point, wordShape m = s →
      ∀ (p : ℤ) (K : ℕ) (e : ℤ), (PowerSeries.coeff K (boundaryOperator V (boundaryFieldData W)
          P.boundaryOrientation (orderPart F p) m)).coeff e ≠ 0 →
        e₀ ≤ p ∧ (K : ℤ) ≤ 2 * (e - p) + shapeLetters s := by
  have : IsEmpty (boundaryFieldData W).Res := inferInstanceAs (IsEmpty Empty)
  obtain ⟨Ws, hWs, hshapes⟩ := exists_shapes_boundaryOperator_of_wordShape
    P.boundaryOrientation hn h3 hwords s (shapeDegreeBound n s)
  choose low hlow using hlow
  obtain ⟨e₀, he₀⟩ := (hWs.image low).bddBelow
  refine ⟨e₀, fun m hm p K e hne => ?_⟩
  have hdeg := sum_natAbs_degree_le
    (isSymmetricFunctional_omega_orderPart W hn hcme hV hhidden hF hFl p).1 (m := m)
      fun h => hne (by rw [h]; simp)
  obtain ⟨⟨m', hm', hne'⟩, hK⟩ := hshapes m hm (hm ▸ hdeg) F hF p K e hne
  refine ⟨(he₀ ⟨_, hm', rfl⟩).trans (not_lt.1 fun h => hne' (hlow _ m' rfl p h)), ?_⟩
  rwa [letterCount_eq_shapeLetters, hm] at hK

include hn hcme hV hhidden hF hFl in
/-- **The image is formal.** -/
theorem mem_formalFunctionals_omega (h : IsFormalImage (W.omega V) F F') :
    F' ∈ formalFunctionals ((boundaryFieldData W).variables ι) (LaurentSeries ℂ) :=
  mem_formalFunctionals_of_isFormalImage h fun p =>
    (isSymmetricFunctional_omega_orderPart W hn hcme hV hhidden hF hFl p).1

include hn hcme hV hhidden hF hFl in
/-- **The image is symmetric in the letters.** -/
theorem isLetterSymmetric_omega (h : IsFormalImage (W.omega V) F F') :
    IsLetterSymmetric (aPart := (boundaryFieldData W).aPart)
      (deg := (boundaryFieldData W).deg) F' :=
  isLetterSymmetric_of_isFormalImage h fun p =>
    (isSymmetricFunctional_omega_orderPart W hn hcme hV hhidden hF hFl p).2

include hn hcme hV hhidden h3 hwords hF hFl in
/-- **The image has orders bounded below** on lists of given words. -/
theorem hasLowerOrders_omega (hlow : HasLowerOrders F) (h : IsFormalImage (W.omega V) F F') :
    HasLowerOrders F' := by
  intro s
  obtain ⟨e₀, he₀⟩ := exists_orders_omega W hn hcme hV hhidden h3 hwords hlow hF hFl s
  refine ⟨e₀ - shapeLetters s, fun m hm a ha => ?_⟩
  rw [(h m a).2]
  refine finsum_eq_zero_of_forall_eq_zero fun x => ?_
  by_contra hne
  obtain ⟨h1, h2⟩ := he₀ m hm x.1 x.2 a hne
  omega

include hn hF in
omit [Fintype ι] [DecidableEq ι] in
/-- **The image has degree one more.** -/
theorem hasDegree_omega (h : IsFormalImage (W.omega V) F F') {m : ℤ} (hm : HasDegree m F) :
    HasDegree (m + 1) F' := by
  refine hasDegree_of_isFormalImage h fun p l hl => PowerSeries.ext fun j => ?_
  rw [map_zero]
  have hA : IsClopen (boundaryFieldData W).aPart := P.isClopen_aPart
  have h1 := hasDegree_derivation (boundaryMap (ι := ι) (boundaryFieldData W) hA)
    (hasDegree_orderPart hm p) l fun hc => hl (hc.trans (sub_neg_eq_add m 1))
  have h2 := hasDegree_collapseField (isOddKernel_operatorKernel V (boundaryFieldData W) hn
    P.boundaryOrientation j (ResidualStates.orderPart_mem hF p)) (hasDegree_orderPart hm p) l hl
  refine (agreeUpTo_boundaryOperator (boundaryFieldData W) hA V hn P.boundaryOrientation j
    (orderPart F p) l j le_rfl).trans ?_
  rw [h1, h2]
  simp

include hn in
omit [Fintype ι] [DecidableEq ι] in
/-- The operator is a finite combination up to each order. -/
theorem hasCombinations_omega : HasCombinations (W.omega V (ι := ι)) :=
  hasCombinations_boundaryOperator (G := boundaryFieldData W) P.boundaryOrientation hn
    P.isClopen_aPart

include hn hcme hV hhidden h3 hwords hF hFl in
/-- **The image has image zero.** -/
theorem isFormalImage_omega_zero (hlow : HasLowerOrders F)
    (h : IsFormalImage (W.omega V) F F') : IsFormalImage (W.omega V) F' 0 := by
  set T := boundaryOperator V (boundaryFieldData W) (ι := ι) P.boundaryOrientation
  have hsym := isSymmetricFunctional_orderPart (G := boundaryFieldData W) hF hFl
  choose e₀ he₀ using fun s => exists_orders_omega W hn hcme hV hhidden h3 hwords hlow hF hFl s
  refine isFormalImage_formalImage_zero (hasCombinations_omega W hn) (fun p =>
      boundaryOperator_boundaryOperator_residualSpace_eq_zero W hn hcme hV hhidden (hsym p).1
        (hsym p).2) h (fun m => ⟨e₀ (wordShape (G := boundaryFieldData W) m) -
        shapeLetters (wordShape (G := boundaryFieldData W) m),
      fun p K e hne => ?_⟩) fun l e => ?_
  · obtain ⟨h1, h2⟩ := he₀ _ m rfl p K e hne
    omega
  · obtain ⟨Ws, hWfin, hWs⟩ :=
      exists_shapes_boundaryOperator P.boundaryOrientation hn h3 hwords l
    obtain ⟨B, hB⟩ := (hWfin.image shapeLetters).bddAbove
    obtain ⟨A, hA⟩ := (hWfin.image e₀).bddBelow
    refine ((Set.finite_Icc A (e + letterCount (G := boundaryFieldData W) l + B)).prod
      (((Set.finite_Icc (A - B) (e + letterCount (G := boundaryFieldData W) l)).prod
        (Set.finite_Iic (2 * (e - A + B) + letterCount (G := boundaryFieldData W) l).toNat)).prod
        (Set.finite_Iic (2 * (e + letterCount (G := boundaryFieldData W) l - A) + B).toNat))).subset
          ?_
    rintro ⟨p, ⟨⟨a, i⟩, j⟩⟩ hx
    obtain ⟨⟨m, hm, hne⟩, hi⟩ := hWs _ (seriesPart_mem
      (isSymmetricFunctional_omega_orderPart W hn hcme hV hhidden hF hFl p).1 j) a i e hx
    obtain ⟨h1, h2⟩ := he₀ _ m rfl p j a hne
    have hB' : shapeLetters (wordShape m) ≤ B := hB ⟨_, hm, rfl⟩
    have hA' : A ≤ e₀ (wordShape m) := hA ⟨_, hm, rfl⟩
    refine ⟨⟨?_, ?_⟩, ⟨⟨?_, ?_⟩, ?_⟩, ?_⟩ <;> simp only [Set.mem_Iic] <;> omega

end QuantisationTheory.BVBFV
