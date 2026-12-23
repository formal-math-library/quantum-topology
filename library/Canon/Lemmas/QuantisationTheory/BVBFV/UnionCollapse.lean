/-
The collapsing field of the perturbed boundary operator splits over unions of components.
-/
import Canon.Lemmas.QuantisationTheory.BVBFV.UnionLeibniz
import Canon.Lemmas.QuantisationTheory.BVBFV.UnionLocality
import Canon.Lemmas.FieldTheory.BVBFV.Interacting.OperatorDegree
import Canon.Lemmas.Manifold.Integral.SupportParametrization
import Canon.FieldTheory.BVBFV.ModifiedMasterEquation
import Canon.FieldTheory.BVBFV.GaugeEquivalence

/-!
# The kernel of the boundary operator on a union of components

For a fixed number of collapsing vertices the perturbation of the boundary operator is a
collapsing field with values in Laurent series.  A collapsed subgraph whose fields lie on
complementary unions of components has zero form, one without fields and without external
insertions has a form of degree above that of the boundary, and so the field is split.

## Main definitions

* `QuantisationTheory.BVBFV.Union.laurentOfPolynomial`: a Laurent polynomial as a series.
* `QuantisationTheory.BVBFV.Union.orderKernel`: the collapsing field of a number of vertices.

## Main results

* `QuantisationTheory.BVBFV.Union.isSplitKernel_orderKernel`

This file contains lemmas and auxiliary definitions only.
-/

open scoped Manifold ContDiff Topology
open Filter
open _root_.BVBFV FieldTheoryResults.BVBFV

set_option maxSynthPendingDepth 3

noncomputable section

namespace QuantisationTheory.BVBFV.Union

/-- A Laurent polynomial as a Laurent series. -/
def laurentOfPolynomial (p : LaurentPolynomial ℂ) : LaurentSeries ℂ where
  coeff i := p.coeff i
  isPWO_support' := (p.coeff.support.finite_toSet.subset fun i hi => by
    simpa [Function.mem_support] using hi).isPWO

/-- A monomial as a Laurent series. -/
theorem laurentOfPolynomial_hbarMonomial (c : ℂ) (e : ℤ) :
    laurentOfPolynomial (hbarMonomial c e) = HahnSeries.single e c := by
  ext i
  simp [laurentOfPolynomial, hbarMonomial, ← LaurentPolynomial.single_eq_C_mul_T,
    HahnSeries.coeff_single, Finsupp.single_apply, eq_comm]

variable {n : ℕ} {M : Type} [TopologicalSpace M] [ChartedSpace (EuclideanHalfSpace (n + 1)) M]
  [IsManifold (𝓡∂ (n + 1)) ∞ M]
  {N : Type} [TopologicalSpace N] [ChartedSpace (EuclideanSpace ℝ (Fin n)) N]
  [IsManifold (𝓡 n) ∞ N] [T2Space N] [CompactSpace N]
  {ι : Type}

section Entry

variable {aPart : Set N}

open Classical in
/-- What a collapse puts in the place of its variables, over Laurent series. -/
def seriesEntry (oN : Manifold.Orientation (𝓡 n) N) (inA : Bool) (J : List ι)
    (z : Σ q, (y : N) → TangentSpace (𝓡 n) y [⋀^Fin q]→L[ℝ] ℝ) :
    List (LaurentSeries ℂ × List (boundarySpace n N ι aPart).Point) :=
  if hJ : J ≠ [] then
    if hσ : z.2 ∈ sideForms n N (bif inA then aPart else aPartᶜ) z.1 then
      [(1, [⟨Sum.inr (inA, ⟨J, hJ⟩, z.1), (⟨z.2, hσ⟩ :
        sideForms n N (bif inA then aPart else aPartᶜ) z.1)⟩])]
    else []
  else if z.1 = n then
    [(HahnSeries.C ((Manifold.integral (𝓡 n) oN z.2 : ℝ) : ℂ), [])]
  else []

/-- **One entry splits**, given the forms on the two parts and the count of degrees. -/
theorem seriesEntry_split (oN : Manifold.Orientation (𝓡 n) N) (s : TopologicalSpace.Clopens N)
    (inA : Bool) (J : List ι) (q : ℕ)
    {σ σ₁ σ₂ : (y : N) → TangentSpace (𝓡 n) y [⋀^Fin q]→L[ℝ] ℝ}
    (hσ : σ ∈ sideForms n N (bif inA then aPart else aPartᶜ) q)
    (hσ₁ : σ₁ ∈ sideForms n N (bif inA then aPart else aPartᶜ) q)
    (hσ₂ : σ₂ ∈ sideForms n N (bif inA then aPart else aPartᶜ) q)
    (h₁ : ∀ y ∈ (s : Set N), σ₁ y = σ y) (h₂ : ∀ y ∉ (s : Set N), σ₂ y = σ y) {d : ℤ}
    (hJ : J ≠ [] → compositeDegree n inA J.length - (q : ℤ) = d - 1 ∨ σ = 0 ∧ σ₁ = 0 ∧ σ₂ = 0)
    (h0 : J = [] → q = n → Manifold.integral (𝓡 n) oN σ =
        Manifold.integral (𝓡 n) oN σ₁ + Manifold.integral (𝓡 n) oN σ₂ ∧
      (d = 1 ∨ σ = 0 ∧ σ₁ = 0 ∧ σ₂ = 0))
    {f g : List (boundarySpace n N ι aPart).Point → LaurentSeries ℂ}
    (hf : f ∈ formalFunctionals (boundarySpace n N ι aPart) (LaurentSeries ℂ))
    (hg : g ∈ formalFunctionals (boundarySpace n N ι aPart) (LaurentSeries ℂ))
    (hfs : IsSeenOn f (s : Set N)) (hgs : IsSeenOn g ((sᶜ : TopologicalSpace.Clopens N) : Set N))
    (T₁ T₂ : List (boundarySpace n N ι aPart).Point) :
    listKernelValue (seriesEntry oN inA J ⟨q, σ⟩) (pairValue f g T₁ T₂) =
      listKernelValue (seriesEntry oN inA J ⟨q, σ₁⟩) (fun z => f (z ++ T₁)) * g T₂ +
        koszulSign (LaurentSeries ℂ) (d + 1) ((boundarySpace n N ι aPart).listDegree T₁) *
          (f T₁ * listKernelValue (seriesEntry oN inA J ⟨q, σ₂⟩) fun z => g (z ++ T₂)) := by
  have hpar : ∀ a : ℤ, koszulSign (LaurentSeries ℂ) (d + 1) a =
      koszulSign (LaurentSeries ℂ) (d - 1) a := fun a => by
    rw [show d + 1 = d - 1 + 2 by ring, koszulSign_add_left,
      koszulSign_comm 2, koszulSign_of_even a even_two, mul_one]
  unfold seriesEntry
  by_cases hJe : J = []
  · rw [dif_neg (not_not.2 hJe), dif_neg (not_not.2 hJe), dif_neg (not_not.2 hJe)]
    by_cases hq : q = n
    · obtain ⟨hadd, hd⟩ := h0 hJe hq
      simp only [if_pos hq, listKernelValue, List.map_cons, List.map_nil, List.sum_cons,
        List.sum_nil, add_zero, pairValue, List.nil_append]
      rcases hd with hd | ⟨hz, hz₁, hz₂⟩
      · rw [hd, hadd, Complex.ofReal_add, map_add,
          show (1 : ℤ) + 1 = 2 from rfl, koszulSign_comm 2, koszulSign_of_even _ even_two]
        ring
      · subst hz hz₁ hz₂
        have hi : Manifold.integral (𝓡 n) oN
            (0 : (y : N) → TangentSpace (𝓡 n) y [⋀^Fin q]→L[ℝ] ℝ) = 0 := by linarith
        simp [hi]
    · simp [if_neg hq]
  · rw [dif_pos hJe, dif_pos hσ, dif_pos hJe, dif_pos hσ₁, dif_pos hJe, dif_pos hσ₂]
    simp only [listKernelValue, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil,
      add_zero, one_mul, pairValue, List.singleton_append]
    have ef := hfs.congr_entry hf [] T₁ (inA, ⟨J, hJe⟩, q) (α := ⟨σ₁, hσ₁⟩) (β := ⟨σ, hσ⟩) h₁
    have eg := hgs.congr_entry hg [] T₂ (inA, ⟨J, hJe⟩, q) (α := ⟨σ₂, hσ₂⟩) (β := ⟨σ, hσ⟩)
      (fun y hy => h₂ y hy)
    simp only [List.nil_append] at ef eg
    rcases hJ hJe with hd | ⟨hz, -, -⟩
    · rw [ef, eg, hpar]
      refine congrArg₂ (· + ·) rfl (congrArg (· * _) (congrArg (koszulSign _ · _) ?_))
      exact hd
    · subst hz
      have g0 := hg.2.1 [] T₂ (Sum.inr (inA, ⟨J, hJe⟩, q)) 0 (⟨0, hσ⟩ : sideForms n N _ q)
      simp only [List.nil_append] at g0
      have g1 := ((congrArg (fun z => g (⟨Sum.inr (inA, ⟨J, hJe⟩, q), z⟩ :: T₂))
        (zero_smul ℝ (⟨0, hσ⟩ : sideForms n N (bif inA then aPart else aPartᶜ) q)).symm).trans
          g0).trans (by rw [Algebra.smul_def, map_zero, zero_mul])
      rw [ef, eg]
      exact congrArg₂ (· + ·) rfl
        (((congrArg (fun a => _ * (_ * a)) g1).trans (mul_eq_zero_of_right _ (mul_zero _))).trans
          ((congrArg (fun a => _ * (_ * a)) g1).trans
            (mul_eq_zero_of_right _ (mul_zero _))).symm)

end Entry

variable (V : Interaction n M ι) (G : GaugeData n M N)

/-- The constant of a collapsed subgraph as a Laurent series. -/
def orderScalar (inA : Bool) {k' : ℕ} (τ : Fin (k' + 1) → V.Monomial)
    (S : List (G.variables ι).Point) (P : HalfEdge V G τ S → Option (HalfEdge V G τ S)) :
    LaurentSeries ℂ :=
  laurentOfPolynomial (PowerSeries.coeff 0 (collapseScalar V G inA τ S P))

variable {V G}

omit [IsManifold (𝓡∂ (n + 1)) ∞ M] [T2Space N] [CompactSpace N] in
/-- Changing the forms keeps the constants. -/
theorem orderScalar_relabel (φ : (G.variables ι).Point → (G.variables ι).Point)
    (hφ : ∀ x, (φ x).1 = x.1) (inA : Bool) {k' : ℕ} (τ : Fin (k' + 1) → V.Monomial)
    (S : List (G.variables ι).Point) (P : HalfEdge V G τ S → Option (HalfEdge V G τ S)) :
    orderScalar V G inA τ (S.map φ) (fieldRelabelJoins V φ hφ S τ P) =
      orderScalar V G inA τ S P := by
  have hc := boundaryCount_relabel (boundaryPositions_map φ hφ S)
  have hprod : (∏ b, blockConstant n (blockAt G (S.map φ) b).1 (blockAt G (S.map φ) b).2.length) =
      ∏ b, blockConstant n (blockAt G S b).1 (blockAt G S b).2.length :=
    (Fintype.prod_equiv (finCongr hc.symm) _ _ fun b => by
      rw [finCongr_apply, blockAt_relabel (boundaryPositions_map φ hφ S) (block_map φ hφ S)]).symm
  have hsum : (∑ b, ((blockAt G (S.map φ) b).2.length : ℤ)) =
      ∑ b, ((blockAt G S b).2.length : ℤ) :=
    (Fintype.sum_equiv (finCongr hc.symm) _ _ fun b => by
      rw [finCongr_apply, blockAt_relabel (boundaryPositions_map φ hφ S) (block_map φ hφ S)]).symm
  simp only [orderScalar, collapseScalar, hprod, hsum, internalEdgeCount_relabel,
    externalWord_relabel, externalInsertions_relabel, List.map_map, Function.comp_def,
    field_relabel, hc]

variable {η : (p : M × M) → TangentSpace ((𝓡∂ (n + 1)).prod (𝓡∂ (n + 1))) p [⋀^Fin n]→L[ℝ] ℝ}

variable (V G η) in
open Classical in
/-- **The collapsing field of `k' + 1` vertices**, over Laurent series. -/
def orderKernel (oN : Manifold.Orientation (𝓡 n) N) (k' : ℕ)
    (S : List (boundarySpace n N ι G.aPart).Point) :
    List (LaurentSeries ℂ × List (boundarySpace n N ι G.aPart).Point) :=
  [true, false].flatMap fun inA =>
    if IsOnPart (G.boundaryData η) inA S then
      (Finset.univ : Finset (Fin (k' + 1) → V.Monomial)).toList.flatMap fun τ =>
        (Finset.univ.filter (IsCollapsedGraph V (G.boundaryData η) τ S inA)).toList.flatMap
          fun P => (seriesEntry oN inA (externalWord V (G.boundaryData η) τ S P)
            ⟨_, boundaryFaceForm V (G.boundaryData η) S τ P oN inA⟩).map fun c =>
              (orderScalar V (G.boundaryData η) inA τ S P * c.1, c.2)
    else []

variable (oN : Manifold.Orientation (𝓡 n) N)

omit [IsManifold (𝓡∂ (n + 1)) ∞ M] in
open Classical in
/-- The value of the field as a sum over collapsed subgraphs. -/
theorem listKernelValue_orderKernel (k' : ℕ) (S : List (boundarySpace n N ι G.aPart).Point)
    (h : List (boundarySpace n N ι G.aPart).Point → LaurentSeries ℂ) :
    listKernelValue (orderKernel V G η oN k' S) h =
      ∑ inA : Bool, if IsOnPart (G.boundaryData η) inA S then
        ∑ τ : Fin (k' + 1) → V.Monomial,
          ∑ P ∈ Finset.univ.filter (IsCollapsedGraph V (G.boundaryData η) τ S inA),
            orderScalar V (G.boundaryData η) inA τ S P *
              listKernelValue (seriesEntry oN inA (externalWord V (G.boundaryData η) τ S P)
                ⟨_, boundaryFaceForm V (G.boundaryData η) S τ P oN inA⟩) h
      else 0 := by
  simp only [orderKernel, List.flatMap_cons, List.flatMap_nil, List.append_nil,
    listKernelValue_append, Fintype.sum_bool]
  refine congrArg₂ (· + ·) ?_ ?_
  all_goals
    split_ifs
    · simp only [listKernelValue_flatMap, Finset.sum_map_toList]
      refine Finset.sum_congr rfl fun τ _ => Finset.sum_congr rfl fun P _ => ?_
      simp only [listKernelValue, List.map_map, Function.comp_def, ← List.sum_map_mul_left]
      exact congrArg List.sum (List.map_congr_left fun c _ => by ring)
    · simp

omit [IsManifold (𝓡∂ (n + 1)) ∞ M] in
/-- The images under the field have at most one field. -/
theorem length_le_of_mem_orderKernel (k' : ℕ) (S : List (boundarySpace n N ι G.aPart).Point) :
    ∀ c ∈ orderKernel V G η oN k' S, c.2.length ≤ 1 := by
  classical
  intro c hc
  simp only [orderKernel, List.mem_flatMap] at hc
  obtain ⟨inA, -, hc⟩ := hc
  split_ifs at hc
  · simp only [List.mem_flatMap, List.mem_map] at hc
    obtain ⟨τ, -, P, -, d, hd, rfl⟩ := hc
    unfold seriesEntry at hd
    split_ifs at hd <;> simp at hd <;> subst hd <;> simp
  · simp at hc

omit [IsManifold (𝓡 n) ∞ N] [T2Space N] [CompactSpace N] in
/-- The forms of two kinds of the same degree, transported. -/
theorem exists_form_of_degree_eq {q q' : ℕ} (h : q' = q)
    (σ' : (y : N) → TangentSpace (𝓡 n) y [⋀^Fin q']→L[ℝ] ℝ) :
    ∃ σ : (y : N) → TangentSpace (𝓡 n) y [⋀^Fin q]→L[ℝ] ℝ,
      (⟨q', σ'⟩ : Σ q, (y : N) → TangentSpace (𝓡 n) y [⋀^Fin q]→L[ℝ] ℝ) = ⟨q, σ⟩ := by
  subst h
  exact ⟨σ', rfl⟩

omit [IsManifold (𝓡 n) ∞ N] [T2Space N] [CompactSpace N] in
/-- The value at a point of a transported form. -/
theorem homForm_of_sigma_eq {q q' : ℕ} {σ' : (y : N) → TangentSpace (𝓡 n) y [⋀^Fin q']→L[ℝ] ℝ}
    {σ : (y : N) → TangentSpace (𝓡 n) y [⋀^Fin q]→L[ℝ] ℝ}
    (h : (⟨q', σ'⟩ : Σ q, (y : N) → TangentSpace (𝓡 n) y [⋀^Fin q]→L[ℝ] ℝ) = ⟨q, σ⟩) (y : N) :
    (⟨q', (show EuclideanSpace ℝ (Fin n) [⋀^Fin q']→L[ℝ] ℝ from σ' y)⟩ :
      HomForm (EuclideanSpace ℝ (Fin n))) =
      ⟨q, (show EuclideanSpace ℝ (Fin n) [⋀^Fin q]→L[ℝ] ℝ from σ y)⟩ :=
  congrArg (fun z : Σ q, (y : N) → TangentSpace (𝓡 n) y [⋀^Fin q]→L[ℝ] ℝ =>
    (⟨z.1, z.2 y⟩ : HomForm (EuclideanSpace ℝ (Fin n)))) h

omit [T2Space N] [CompactSpace N] in
open Classical in
/-- The face of the parts of the fields: a form of the same degree, equal to the face on the set
and, if there are fields, zero off it. -/
theorem exists_faceForm_part (s : TopologicalSpace.Clopens N)
    (hsm : BoundaryFacesAreSmooth V (G.boundaryData η) oN) {inA : Bool} {k' : ℕ}
    {τ : Fin (k' + 1) → V.Monomial} {S : List (boundarySpace n N ι G.aPart).Point}
    (P : HalfEdge V (G.boundaryData η) τ S → Option (HalfEdge V (G.boundaryData η) τ S))
    (hS : IsOnPart (G.boundaryData η) inA S)
    (hP : IsCollapsedGraph V (G.boundaryData η) τ S inA P) :
    ∃ σ₁, (⟨_, boundaryFaceForm V (G.boundaryData η) (S.map (fieldPart s)) τ
          (fieldRelabelJoins V (G := G.boundaryData η) (fieldPart s) (fieldPart_fst s) S τ P) oN inA⟩ :
        Σ q, (y : N) → TangentSpace (𝓡 n) y [⋀^Fin q]→L[ℝ] ℝ) =
        ⟨boundaryFaceDegree V (G.boundaryData η) S τ P, σ₁⟩ ∧
      σ₁ ∈ sideForms n N (bif inA then G.aPart else G.aPartᶜ)
          (boundaryFaceDegree V (G.boundaryData η) S τ P) ∧
      (∀ y ∈ (s : Set N), σ₁ y = boundaryFaceForm V (G.boundaryData η) S τ P oN inA y) ∧
      (S = [] → σ₁ = boundaryFaceForm V (G.boundaryData η) S τ P oN inA) ∧
      (S ≠ [] → ∀ y ∉ (s : Set N), σ₁ y = 0) ∧
      (¬ k' * (n + 1) + boundaryCount (G.boundaryData η) S * n ≤
          internalDegree V (G.boundaryData η) τ S P → σ₁ = 0) := by
  obtain ⟨σ₁, hσ₁⟩ := exists_form_of_degree_eq
    (boundaryFaceDegree_relabel (G := G.boundaryData η) (fieldPart s) (fieldPart_fst s) S P)
    (boundaryFaceForm V (G.boundaryData η) (S.map (fieldPart s)) τ
      (fieldRelabelJoins V (G := G.boundaryData η) (fieldPart s) (fieldPart_fst s) S τ P) oN inA)
  have hS' : ∀ x ∈ S.map (fieldPart s), ∃ J, CompositeIndex.block? x.1 = some (inA, J) := by
    intro x hx
    obtain ⟨x₀, hx₀, rfl⟩ := List.mem_map.1 hx
    rw [fieldPart_fst]
    exact hS x₀ hx₀
  have hmem := (hsm inA k' τ (S.map (fieldPart s)) _ hS'
    ((isCollapsedGraph_relabel (G := G.boundaryData η) (fieldPart s) (fieldPart_fst s) S P inA).2 hP)).2
  have hcongr : ∀ y, (∀ x ∈ S, ∀ᶠ z in 𝓝 y,
      fieldAt (G := G.boundaryData η) (fieldPart s x) z = fieldAt (G := G.boundaryData η) x z) →
      σ₁ y = boundaryFaceForm V (G.boundaryData η) S τ P oN inA y := fun y hy => by
    have e := (homForm_of_sigma_eq hσ₁ y).symm.trans
      (faceForm_congr_nhds (G := G.boundaryData η) (fieldPart s) (fieldPart_fst s) S P oN inA y hy)
    exact eq_of_heq (Sigma.mk.inj_iff.1 e).2
  have hval : ∀ (y : N) (q : ℕ) (σ : (y : N) → TangentSpace (𝓡 n) y [⋀^Fin q]→L[ℝ] ℝ)
      (q' : ℕ) (σ' : (y : N) → TangentSpace (𝓡 n) y [⋀^Fin q']→L[ℝ] ℝ),
      (⟨q', σ'⟩ : Σ q, (y : N) → TangentSpace (𝓡 n) y [⋀^Fin q]→L[ℝ] ℝ) = ⟨q, σ⟩ →
      σ' y = 0 → σ y = 0 := by
    intro y q σ q' σ' h h0
    cases h
    exact h0
  refine ⟨σ₁, hσ₁, ?_, fun y hy => hcongr y fun x hx => ?_, fun h => funext fun y => hcongr y
    (fun x hx => by simp [h] at hx), fun h y hy => ?_, fun h => funext fun y => ?_⟩
  · have key : ∀ (q q' : ℕ) (σ : (y : N) → TangentSpace (𝓡 n) y [⋀^Fin q]→L[ℝ] ℝ)
        (σ' : (y : N) → TangentSpace (𝓡 n) y [⋀^Fin q']→L[ℝ] ℝ),
        (⟨q', σ'⟩ : Σ q, (y : N) → TangentSpace (𝓡 n) y [⋀^Fin q]→L[ℝ] ℝ) = ⟨q, σ⟩ →
        σ' ∈ sideForms n N (bif inA then G.aPart else G.aPartᶜ) q' →
        σ ∈ sideForms n N (bif inA then G.aPart else G.aPartᶜ) q := by
      intro q q' σ σ' h h'
      cases h
      exact h'
    exact key _ _ _ _ hσ₁ hmem
  · filter_upwards [s.isClopen.isOpen.mem_nhds hy] with z hz
    obtain ⟨⟨_, _, r⟩ | c, α⟩ := x
    · exact r.elim
    · exact congrArg (Sigma.mk c.2.2) (formPart_apply_of_mem s _ _ α hz)
  · refine hval y _ _ _ _ hσ₁ ?_
    have hpos : 0 < boundaryCount (G.boundaryData η) (S.map (fieldPart s)) := by
      show 0 < (boundaryPositions (G.boundaryData η) (S.map (fieldPart s))).length
      rw [boundaryPositions_of_isOnPart (G := G.boundaryData η) (inA := inA)
        (S := S.map (fieldPart s)) hS', List.length_finRange]
      exact lt_of_lt_of_eq (List.length_pos_of_ne_nil h) (List.length_map _).symm
    refine faceForm_eq_zero_nhds (G := G.boundaryData η) (S.map (fieldPart s)) _ oN inA y
      ⟨0, hpos⟩ ?_
    obtain ⟨x₀, -, hx₀⟩ := List.mem_map.1 (List.get_mem (S.map (fieldPart s))
      ((boundaryPositions (G.boundaryData η) (S.map (fieldPart s))).get ⟨0, hpos⟩))
    refine (congrArg (fun x => ∀ᶠ z in 𝓝 y, (fieldAt (G := G.boundaryData η) x z).2 = 0)
      hx₀).mp ?_
    filter_upwards [(s.isClopen.compl).isOpen.mem_nhds hy] with z hz
    obtain ⟨⟨_, _, r⟩ | c, α⟩ := x₀
    · exact r.elim
    · exact formPart_apply_of_notMem s _ _ α hz
  · refine hval y _ _ _ _ hσ₁ (if_neg fun hc => h ?_)
    have h2 := hc.2
    exact (boundaryCount_relabel (boundaryPositions_map (G := G.boundaryData η) (fieldPart s)
      (fieldPart_fst s) S) ▸ h2).trans
        (internalDegree_relabel (G := G.boundaryData η) (fieldPart s) (fieldPart_fst s) S P).le

open Classical in
/-- **The kernel of `Ω_pert` splits** over two complementary unions of components. -/
theorem isSplitKernel_orderKernel (s : TopologicalSpace.Clopens N)
    (hsm : BoundaryFacesAreSmooth V (G.boundaryData η) oN) (k' : ℕ)
    {f g : List (boundarySpace n N ι G.aPart).Point → LaurentSeries ℂ}
    (hf : f ∈ formalFunctionals (boundarySpace n N ι G.aPart) (LaurentSeries ℂ))
    (hg : g ∈ formalFunctionals (boundarySpace n N ι G.aPart) (LaurentSeries ℂ))
    (hfs : IsSeenOn f (s : Set N)) (hgs : IsSeenOn g ((sᶜ : TopologicalSpace.Clopens N) : Set N)) :
    IsSplitKernel s (orderKernel V G η oN k') f g := by
  intro S T₁ T₂
  have hpart : ∀ (t : TopologicalSpace.Clopens N) inA,
      IsOnPart (G.boundaryData η) inA (S.map (fieldPart t)) ↔
        IsOnPart (G.boundaryData η) inA S := fun t inA => by
    refine List.forall_mem_map.trans (forall₂_congr fun x _ => exists_congr fun J => ?_)
    exact Iff.of_eq (congrArg (fun i => CompositeIndex.block? i = some (inA, J)) (fieldPart_fst t x))
  have hsum : ∀ (t : TopologicalSpace.Clopens N) inA τ
      (Φ : (HalfEdge V (G.boundaryData η) τ (S.map (fieldPart t)) →
        Option (HalfEdge V (G.boundaryData η) τ (S.map (fieldPart t)))) → LaurentSeries ℂ),
      (∑ P ∈ Finset.univ.filter
        (IsCollapsedGraph (k := k' + 1) V (G.boundaryData η) τ (S.map (fieldPart t)) inA), Φ P) =
        ∑ P ∈ Finset.univ.filter (IsCollapsedGraph V (G.boundaryData η) τ S inA),
          Φ (fieldRelabelJoins V (G := G.boundaryData η) (fieldPart t) (fieldPart_fst t) S τ P) := fun t inA τ Φ =>
    (Finset.sum_equiv (fieldRelabelJoins V (G := G.boundaryData η) (fieldPart t) (fieldPart_fst t) S τ)
      (fun P => by
        have e := isCollapsedGraph_relabel (G := G.boundaryData η) (fieldPart t) (fieldPart_fst t)
          S P inA
        exact ⟨fun h => (@Finset.mem_filter _ _ (_) _ _).2 ⟨Finset.mem_univ _, e.2 ((@Finset.mem_filter _ _ (_) _ _).1 h).2⟩,
          fun h => (@Finset.mem_filter _ _ (_) _ _).2 ⟨Finset.mem_univ _, e.1 ((@Finset.mem_filter _ _ (_) _ _).1 h).2⟩⟩) fun P _ => rfl).symm
  have hvalue : ∀ (t : TopologicalSpace.Clopens N)
      (h : List (boundarySpace n N ι G.aPart).Point → LaurentSeries ℂ),
      listKernelValue (orderKernel V G η oN k' (S.map (fieldPart t))) h =
        ∑ inA : Bool, if IsOnPart (G.boundaryData η) inA S then
          ∑ τ : Fin (k' + 1) → V.Monomial,
            ∑ P ∈ Finset.univ.filter (IsCollapsedGraph V (G.boundaryData η) τ S inA),
              orderScalar V (G.boundaryData η) inA τ S P *
                listKernelValue (seriesEntry oN inA (externalWord V (G.boundaryData η) τ S P)
                  ⟨_, boundaryFaceForm V (G.boundaryData η) (S.map (fieldPart t)) τ
                    (fieldRelabelJoins V (G := G.boundaryData η) (fieldPart t) (fieldPart_fst t)
                      S τ P) oN inA⟩) h
        else 0 := fun t h => by
    rw [listKernelValue_orderKernel]
    refine Finset.sum_congr rfl fun inA _ => if_congr (hpart t inA) ?_ rfl
    refine Finset.sum_congr rfl fun τ _ => (hsum t inA τ _).trans
      (Finset.sum_congr rfl fun P _ => ?_)
    exact congrArg₂ (fun a J => a * listKernelValue (seriesEntry oN inA J ⟨_, _⟩) h)
      (orderScalar_relabel (G := G.boundaryData η) (fieldPart t) (fieldPart_fst t) inA τ S P)
      (externalWord_relabel (G := G.boundaryData η) (fieldPart t) (fieldPart_fst t) S P)
  rw [listKernelValue_orderKernel, hvalue, hvalue]
  simp only [Finset.sum_mul, Finset.mul_sum, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun inA _ => ?_
  by_cases hS : IsOnPart (G.boundaryData η) inA S
  swap
  · simp [if_neg hS]
  simp only [if_pos hS, Finset.sum_mul, Finset.mul_sum, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun τ _ => Finset.sum_congr rfl fun P hP => ?_
  have hP := (Finset.mem_filter.1 hP).2
  obtain ⟨σ₁, e₁, m₁, a₁, b₁, c₁, d₁⟩ := exists_faceForm_part oN s hsm P hS hP
  obtain ⟨σ₂, e₂, m₂, a₂, b₂, c₂, d₂⟩ := exists_faceForm_part oN sᶜ hsm P hS hP
  rw [e₁, e₂]
  have hσ := (hsm inA k' τ S P hS hP).2
  have hdeg := internalDegree_add hS hP
  have hzero : ¬ k' * (n + 1) + boundaryCount (G.boundaryData η) S * n ≤
      internalDegree V (G.boundaryData η) τ S P →
      boundaryFaceForm V (G.boundaryData η) S τ P oN inA = 0 := fun h =>
    funext fun y => if_neg fun hc => h hc.2
  have hq : k' * (n + 1) + boundaryCount (G.boundaryData η) S * n ≤
      internalDegree V (G.boundaryData η) τ S P →
      ((boundaryFaceDegree V (G.boundaryData η) S τ P : ℕ) : ℤ) =
        compositeDegree n inA (externalWord V (G.boundaryData η) τ S P).length + 1 -
          ((G.boundaryData η).variables ι).listDegree S := fun h => by
    show ((internalDegree V (G.boundaryData η) τ S P -
      (k' * (n + 1) + boundaryCount (G.boundaryData η) S * n) : ℕ) : ℤ) = _
    rw [Nat.cast_sub h]
    linarith
  refine (congrArg (orderScalar V (G.boundaryData η) inA τ S P * ·)
    (seriesEntry_split oN s inA _ _ hσ m₁ m₂ a₁ (fun y hy => a₂ y hy)
      (d := ((G.boundaryData η).variables ι).listDegree S) ?_ ?_ hf hg hfs hgs T₁ T₂)).trans ?_
  rotate_left 2
  · have key : ∀ a A b k c B : LaurentSeries ℂ,
        a * (A * b + k * (c * B)) = a * A * b + k * (c * (a * B)) := fun a A b k c B => by ring
    exact key _ _ _ _ _ _
  · intro _
    by_cases h : k' * (n + 1) + boundaryCount (G.boundaryData η) S * n ≤
        internalDegree V (G.boundaryData η) τ S P
    · left
      have := hq h
      linarith
    · exact Or.inr ⟨hzero h, d₁ h, d₂ h⟩
  · intro hJ hqn
    by_cases h : k' * (n + 1) + boundaryCount (G.boundaryData η) S * n ≤
        internalDegree V (G.boundaryData η) τ S P
    · have h' := hq h
      rw [hJ, hqn, List.length_nil,
        show compositeDegree n inA 0 = n by cases inA <;> simp [compositeDegree]] at h'
      have hd : ((G.boundaryData η).variables ι).listDegree S = 1 := by linarith
      have hne : S ≠ [] := fun e => by
        subst e
        exact zero_ne_one hd
      refine ⟨?_, Or.inl hd⟩
      rw [← Manifold.integral_add_of_continuousInCharts (𝓡 n) oN m₁.1.continuousInCharts
        m₂.1.continuousInCharts (by rw [hqn, finrank_euclideanSpace_fin])]
      refine congrArg _ (funext fun y => ?_)
      by_cases hy : y ∈ (s : Set N)
      · rw [a₁ y hy, c₂ hne y (by simpa using hy), add_zero]
      · rw [a₂ y (by simpa using hy), c₁ hne y hy, zero_add]
    · refine ⟨?_, Or.inr ⟨hzero h, d₁ h, d₂ h⟩⟩
      rw [← Manifold.integral_add_of_continuousInCharts (𝓡 n) oN m₁.1.continuousInCharts
        m₂.1.continuousInCharts (by rw [hqn, finrank_euclideanSpace_fin])]
      refine congrArg _ (funext fun y => ?_)
      rw [congrFun (hzero h) y, congrFun (d₁ h) y, congrFun (d₂ h) y]
      exact (add_zero _).symm

end QuantisationTheory.BVBFV.Union
