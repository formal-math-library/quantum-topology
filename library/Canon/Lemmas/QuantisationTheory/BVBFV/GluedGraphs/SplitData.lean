/-
Graphs of a glued manifold divided between the pieces.
-/
import Canon.Lemmas.QuantisationTheory.BVBFV.GluedGraphs.JoinedForms
import Canon.Lemmas.QuantisationTheory.BVBFV.GluedGraphs.JoinedValid
import Canon.Lemmas.QuantisationTheory.BVBFV.GluedGraphs.PartSums
import Canon.Lemmas.FieldTheoryResults.BVBFV.Seam.Restriction

/-!
# Divisions of graphs between the pieces

A division of the variables of a glued manifold in which every variable has a restriction to its
piece, with a division of the vertices, gives a division of a graph as the forms of the joined
data ask for.  These divisions are all parts of the vertices: on residual coordinates they are
fixed, on composite fields free.

## Main definitions

* `QuantisationTheory.BVBFV.GluedInteraction`: corresponding interactions.
* `QuantisationTheory.BVBFV.IsSidedParts`: every variable restricts to its piece.
* `QuantisationTheory.BVBFV.leftList`, `QuantisationTheory.BVBFV.rightList`: the restrictions.

## Main results

* `QuantisationTheory.BVBFV.exists_partSplit`
* `QuantisationTheory.BVBFV.sum_sidedParts`

This file contains lemmas and auxiliary definitions only.
-/

open Function Set
open scoped Manifold ContDiff
open _root_.BVBFV FieldTheoryResults.BVBFV

set_option maxSynthPendingDepth 3

noncomputable section

namespace QuantisationTheory.BVBFV

variable {n : ℕ} {P₁ P₂ P : PolarisedManifold n} (Gl : BoundaryGluing P₁ P₂ P)

/-- Interactions of the pieces that are those of the glued manifold. -/
structure GluedInteraction {ι : Type} (V : Interaction n P.M ι) (V₁ : Interaction n P₁.M ι)
    (V₂ : Interaction n P₂.M ι) where
  /-- The monomials on the first piece. -/
  toFst : V.Monomial ≃ V₁.Monomial
  /-- Those on the second. -/
  toSnd : V.Monomial ≃ V₂.Monomial
  /-- Their arities on the first piece. -/
  arity_fst : ∀ t, V.arity t = V₁.arity (toFst t)
  /-- And on the second. -/
  arity_snd : ∀ t, V.arity t = V₂.arity (toSnd t)
  /-- Their fields on the first piece. -/
  field_fst : ∀ t p, V.field t (Fin.cast (arity_fst t).symm p) = V₁.field (toFst t) p
  /-- And on the second. -/
  field_snd : ∀ t p, V.field t (Fin.cast (arity_snd t).symm p) = V₂.field (toSnd t) p
  /-- Their coefficient degrees on the first piece. -/
  degree_fst : ∀ t, V.coeffDegree t = V₁.coeffDegree (toFst t)
  /-- And on the second. -/
  degree_snd : ∀ t, V.coeffDegree t = V₂.coeffDegree (toSnd t)
  /-- Their coefficients on the first piece. -/
  coeff_fst : ∀ t, ∀ x : P₁.M, x ∉ range (seamPointFst Gl) →
    (⟨V.coeffDegree t,
        (show PointVector n [⋀^Fin (V.coeffDegree t)]→L[ℝ] ℝ from
          V.coeff t (Gl.fold (Sum.inl x))).compContinuousLinearMap (foldTangentFst Gl x)⟩ :
        HomForm (PointVector n)) = ⟨V₁.coeffDegree (toFst t), V₁.coeff (toFst t) x⟩
  /-- And on the second. -/
  coeff_snd : ∀ t, ∀ x : P₂.M, x ∉ range (seamPointSnd Gl) →
    (⟨V.coeffDegree t,
        (show PointVector n [⋀^Fin (V.coeffDegree t)]→L[ℝ] ℝ from
          V.coeff t (Gl.fold (Sum.inr x))).compContinuousLinearMap (foldTangentSnd Gl x)⟩ :
        HomForm (PointVector n)) = ⟨V₂.coeffDegree (toSnd t), V₂.coeff (toSnd t) x⟩

variable {gf₁ : GaugeFixing P₁} {gf₂ : GaugeFixing P₂} (c₁ : ResidualBases gf₁)
  (c₂ : ResidualBases gf₂)
  {chi : (r : c₁.gaugeData.Res ⊕ c₂.gaugeData.Res) → (x : P.M) →
    TangentSpace (𝓡∂ (n + 1)) x [⋀^Fin (joinedDegree c₁ c₂ r)]→L[ℝ] ℝ}
  {chiDual : (r : c₁.gaugeData.Res ⊕ c₂.gaugeData.Res) → (x : P.M) →
    TangentSpace (𝓡∂ (n + 1)) x [⋀^Fin (n + 1 - joinedDegree c₁ c₂ r)]→L[ℝ] ℝ}
  {eta : (p : P.M × P.M) →
    TangentSpace ((𝓡∂ (n + 1)).prod (𝓡∂ (n + 1))) p [⋀^Fin n]→L[ℝ] ℝ}
  {ι : Type} {V : Interaction n P.M ι} {V₁ : Interaction n P₁.M ι} {V₂ : Interaction n P₂.M ι}

variable (l : List (gluedVariables c₁ c₂ Gl ι).Point) (f : Fin l.length → Bool)

/-- Every variable has a restriction to its piece. -/
def IsSidedParts : Prop :=
  (∀ x ∈ partList l f false, ((leftVariable Gl c₁ c₂ ι).apply x).head?.isSome) ∧
    ∀ x ∈ partList l f true, ((rightVariable Gl c₁ c₂ ι).apply x).head?.isSome

/-- The restrictions to the first piece. -/
def leftList : List (c₁.gaugeData.variables ι).Point :=
  (partList l f false).filterMap fun x => ((leftVariable Gl c₁ c₂ ι).apply x).head?

/-- The restrictions to the second piece. -/
def rightList : List (c₂.gaugeData.variables ι).Point :=
  (partList l f true).filterMap fun x => ((rightVariable Gl c₁ c₂ ι).apply x).head?

/-- A renamed index has the degree it had, if the residual degrees are kept. -/
theorem degree_partIndex {M N M' N' : Type} [TopologicalSpace M]
    [ChartedSpace (EuclideanHalfSpace (n + 1)) M] [IsManifold (𝓡∂ (n + 1)) ∞ M]
    [TopologicalSpace N] [ChartedSpace (EuclideanSpace ℝ (Fin n)) N] [IsManifold (𝓡 n) ∞ N]
    [TopologicalSpace M'] [ChartedSpace (EuclideanHalfSpace (n + 1)) M']
    [IsManifold (𝓡∂ (n + 1)) ∞ M'] [TopologicalSpace N']
    [ChartedSpace (EuclideanSpace ℝ (Fin n)) N'] [IsManifold (𝓡 n) ∞ N']
    (G : GaugeData n M N) (G' : GaugeData n M' N') {f : G.Res → G'.Res}
    (hf : ∀ r, G'.deg (f r) = G.deg r) (x : CompositeIndex ι G.Res) :
    (G'.variables ι).degree (partIndex ι f x) = (G.variables ι).degree x := by
  rcases x with ⟨inA, i, r⟩ | z
  · simp only [partIndex, Sum.map_inl, GaugeData.variables, compositeSpace, hf]
  · rfl

/-- The restriction to the first piece of a variable. -/
theorem leftVariable_spec : ∀ (x : (gluedVariables c₁ c₂ Gl ι).Point)
    (y : (c₁.gaugeData.variables ι).Point), ((leftVariable Gl c₁ c₂ ι).apply x).head? = some y →
    x.1 = partIndex ι Sum.inl y.1 ∧
      ∀ (inA : Bool) (i : ι) (r : c₁.gaugeData.Res) (v : ℝ),
        y = ⟨Sum.inl (inA, i, r), v⟩ → x = ⟨Sum.inl (inA, i, Sum.inl r), v⟩
  | ⟨Sum.inl (_, _, Sum.inl _), _⟩, _, h => by
    cases h
    exact ⟨rfl, fun _ _ _ _ e => by cases e; rfl⟩
  | ⟨Sum.inl (_, _, Sum.inr _), _⟩, _, h => by cases h
  | ⟨Sum.inr (true, _, _), _⟩, _, h => by
    cases h
    exact ⟨rfl, fun _ _ _ _ e => by cases e⟩
  | ⟨Sum.inr (false, _, _), _⟩, _, h => by
    cases h
    exact ⟨rfl, fun _ _ _ _ e => by cases e⟩

/-- The restriction to the second piece of a variable. -/
theorem rightVariable_spec : ∀ (x : (gluedVariables c₁ c₂ Gl ι).Point)
    (y : (c₂.gaugeData.variables ι).Point), ((rightVariable Gl c₁ c₂ ι).apply x).head? = some y →
    x.1 = partIndex ι Sum.inr y.1 ∧
      ∀ (inA : Bool) (i : ι) (r : c₂.gaugeData.Res) (v : ℝ),
        y = ⟨Sum.inl (inA, i, r), v⟩ → x = ⟨Sum.inl (inA, i, Sum.inr r), v⟩
  | ⟨Sum.inl (_, _, Sum.inl _), _⟩, _, h => by cases h
  | ⟨Sum.inl (_, _, Sum.inr _), _⟩, _, h => by
    cases h
    exact ⟨rfl, fun _ _ _ _ e => by cases e; rfl⟩
  | ⟨Sum.inr (true, _, _), _⟩, _, h => by
    cases h
    exact ⟨rfl, fun _ _ _ _ e => by cases e⟩
  | ⟨Sum.inr (false, _, _), _⟩, _, h => by
    cases h
    exact ⟨rfl, fun _ _ _ _ e => by cases e⟩

/-- **Sided divisions** are fixed on residual coordinates and free on composite fields. -/
theorem isSidedParts_iff : IsSidedParts Gl c₁ c₂ l f ↔ ∀ p : Fin l.length,
    CompositeIndex.block? (l.get p).1 = none →
      f p = variablePart (G := joinedData c₁ c₂ Gl chi chiDual eta) Sum.isRight (l.get p).1 := by
  have key : ∀ (x : (gluedVariables c₁ c₂ Gl ι).Point) (b : Bool),
      ((cond b ((rightVariable Gl c₁ c₂ ι).apply x).head?.isSome
        ((leftVariable Gl c₁ c₂ ι).apply x).head?.isSome) = true ↔
      (CompositeIndex.block? x.1 = none →
        b = variablePart (G := joinedData c₁ c₂ Gl chi chiDual eta) Sum.isRight x.1)) := by
    rintro ⟨(⟨_, _, r | r⟩ | ⟨_ | _, _, _⟩), _⟩ (_ | _) <;>
      simp [leftVariable, rightVariable, restrictVariableLeft, restrictVariableRight,
        GradedMap.apply, variablePart, CompositeIndex.block?]
  unfold IsSidedParts
  simp only [partList, partPositions, List.mem_map, List.mem_filter, List.mem_finRange, true_and,
    beq_iff_eq, forall_exists_index, and_imp]
  constructor
  · intro h p
    refine (key _ (f p)).1 ?_
    cases hp : f p
    exacts [h.1 _ p hp rfl, h.2 _ p hp rfl]
  · intro h
    constructor <;> rintro x p hp rfl <;> have := (key _ (f p)).2 (h p) <;>
      rw [hp] at this <;> exact this

/-- A list of values given at every entry, entry by entry. -/
theorem exists_filterMap_get {α β : Type*} (r : α → Option β) (L : List α)
    (h : ∀ x ∈ L, (r x).isSome) :
    ∃ e : (L.filterMap r).length = L.length,
      ∀ j, r (L.get (Fin.cast e j)) = some ((L.filterMap r).get j) := by
  have hm : (L.filterMap r).map some = L.map r := by
    induction L with
    | nil => rfl
    | cons x L ih =>
      obtain ⟨y, hy⟩ := Option.isSome_iff_exists.1 (h x List.mem_cons_self)
      rw [List.filterMap_cons_some hy, List.map_cons, List.map_cons, hy,
        ih fun z hz => h z (List.mem_cons_of_mem _ hz)]
  refine ⟨by simpa using congrArg List.length hm, fun j => ?_⟩
  have := List.getElem_of_eq hm (i := j.1) (by simp)
  simpa using this.symm

/-- The boundary form of a composite field. -/
theorem boundaryForm_of_get_eq {M N : Type} [TopologicalSpace M]
    [ChartedSpace (EuclideanHalfSpace (n + 1)) M] [IsManifold (𝓡∂ (n + 1)) ∞ M]
    [TopologicalSpace N] [ChartedSpace (EuclideanSpace ℝ (Fin n)) N] [IsManifold (𝓡 n) ∞ N]
    {G : GaugeData n M N} {l : List (G.variables ι).Point} {a : Fin l.length} {inA : Bool}
    {I : {L : List ι // L ≠ []}} {q : ℕ}
    {α : (G.variables ι).space (Sum.inr (inA, I, q))}
    (h : l.get a = ⟨Sum.inr (inA, I, q), α⟩) (y : N) :
    boundaryForm a y = ⟨q, show EuclideanSpace ℝ (Fin n) [⋀^Fin q]→L[ℝ] ℝ from
      (show sideForms n N (bif inA then G.aPart else G.aPartᶜ) q from α).1 y⟩ := by
  unfold boundaryForm
  rw [h]

/-- The boundary form of a variable restricted to the first piece. -/
theorem boundaryForm_leftVariable {p : Fin l.length} {a : List (c₁.gaugeData.variables ι).Point}
    {j : Fin a.length} (h : ((leftVariable Gl c₁ c₂ ι).apply (l.get p)).head? = some (a.get j))
    (hb : CompositeIndex.block? (a.get j).1 ≠ none) :
    (∀ (z : P.N) (y : P₁.N), Gl.outer z = Sum.inl y →
      (boundaryForm (G := joinedData c₁ c₂ Gl chi chiDual eta) p z : HomForm (SeamVector n)) =
        (boundaryForm (G := c₁.gaugeData) j y).comp (mfderiv (𝓡 n) (𝓡 n) Gl.outer z)) ∧
      ∀ s, (boundaryForm (G := c₁.gaugeData) j (Gl.seam₁ s)).2 = 0 := by
  have hs := isVariableRestriction_variables Gl (c₁ := c₁) (c₂ := c₂) (l.get p)
  rcases hx : l.get p with ⟨⟨d, i, r | r⟩ | ⟨inA, I, q⟩, α⟩ <;> rw [hx] at h hs
  · exact absurd ((congrArg (fun y => CompositeIndex.block? (ι := ι) y.1)
      (Option.some_injective _ (h.symm.trans hs.1))).trans rfl) hb
  · exact (Option.some_ne_none _ (h.symm.trans hs.1)).elim
  · obtain ⟨α₁, α₂, hl, -, hv, hα⟩ := hs
    have hj := Option.some_injective _ (h.symm.trans hl)
    refine ⟨fun z y hy => ?_, fun s => ?_⟩
    · refine (boundaryForm_of_get_eq (G := joinedData c₁ c₂ Gl chi chiDual eta) hx z).trans
        (Eq.trans ?_ (congrArg (fun w : HomForm (SeamVector n) => w.comp
          (show SeamVector n →L[ℝ] SeamVector n from mfderiv (𝓡 n) (𝓡 n) Gl.outer z))
            (boundaryForm_of_get_eq hj y)).symm)
      refine Sigma.ext rfl (heq_of_eq ((congrFun hα z).trans ?_))
      refine ContinuousAlternatingMap.ext fun v => ?_
      show sumForm α₁.1 α₂.1 (Gl.outer z) (fun i => mfderiv (𝓡 n) (𝓡 n) Gl.outer z (v i)) = _
      rw [hy]
      rfl
    · rw [boundaryForm_of_get_eq hj]
      exact (hv s).1

/-- The boundary form of a variable restricted to the second piece. -/
theorem boundaryForm_rightVariable {p : Fin l.length} {a : List (c₂.gaugeData.variables ι).Point}
    {j : Fin a.length} (h : ((rightVariable Gl c₁ c₂ ι).apply (l.get p)).head? = some (a.get j))
    (hb : CompositeIndex.block? (a.get j).1 ≠ none) :
    (∀ (z : P.N) (y : P₂.N), Gl.outer z = Sum.inr y →
      (boundaryForm (G := joinedData c₁ c₂ Gl chi chiDual eta) p z : HomForm (SeamVector n)) =
        (boundaryForm (G := c₂.gaugeData) j y).comp (mfderiv (𝓡 n) (𝓡 n) Gl.outer z)) ∧
      ∀ s, (boundaryForm (G := c₂.gaugeData) j (Gl.seam₂ s)).2 = 0 := by
  have hs := isVariableRestriction_variables Gl (c₁ := c₁) (c₂ := c₂) (l.get p)
  rcases hx : l.get p with ⟨⟨d, i, r | r⟩ | ⟨inA, I, q⟩, α⟩ <;> rw [hx] at h hs
  · exact (Option.some_ne_none _ (h.symm.trans hs.2)).elim
  · exact absurd ((congrArg (fun y => CompositeIndex.block? (ι := ι) y.1)
      (Option.some_injective _ (h.symm.trans hs.2))).trans rfl) hb
  · obtain ⟨α₁, α₂, -, hl, hv, hα⟩ := hs
    have hj := Option.some_injective _ (h.symm.trans hl)
    refine ⟨fun z y hy => ?_, fun s => ?_⟩
    · refine (boundaryForm_of_get_eq (G := joinedData c₁ c₂ Gl chi chiDual eta) hx z).trans
        (Eq.trans ?_ (congrArg (fun w : HomForm (SeamVector n) => w.comp
          (show SeamVector n →L[ℝ] SeamVector n from mfderiv (𝓡 n) (𝓡 n) Gl.outer z))
            (boundaryForm_of_get_eq hj y)).symm)
      refine Sigma.ext rfl (heq_of_eq ((congrFun hα z).trans ?_))
      refine ContinuousAlternatingMap.ext fun v => ?_
      show sumForm α₁.1 α₂.1 (Gl.outer z) (fun i => mfderiv (𝓡 n) (𝓡 n) Gl.outer z (v i)) = _
      rw [hy]
      rfl
    · rw [boundaryForm_of_get_eq hj]
      exact (hv s).2

/-- **A sided division gives a division of graphs.** -/
theorem exists_partSplit (W : GluedInteraction Gl V V₁ V₂) (hf : IsSidedParts Gl c₁ c₂ l f)
    {K : ℕ} (τ : Fin K → V.Monomial) (g : Fin K → Bool) :
    ∃ S : PartSplit (G := joinedData c₁ c₂ Gl chi chiDual eta) Sum.isRight τ l
        (W.toFst ∘ τ ∘ (partPositions g false).get) (leftList Gl c₁ c₂ l f)
        (W.toSnd ∘ τ ∘ (partPositions g true).get) (rightList Gl c₁ c₂ l f),
      S.resFst = Sum.inl ∧ S.resSnd = Sum.inr ∧ IsMatchedSplit S ∧ IsGluedSplit Gl S ∧
      S.part = Sum.elim g (fun b =>
        f ((boundaryPositions (joinedData c₁ c₂ Gl chi chiDual eta) l).get b)) ∧
      crossParity ((List.finRange (leftList Gl c₁ c₂ l f).length).map fun j =>
          ((c₁.gaugeData.variables ι).degree ((leftList Gl c₁ c₂ l f).get j).1, (S.posFst j : ℕ)))
        ((List.finRange (rightList Gl c₁ c₂ l f).length).map fun j =>
          ((c₂.gaugeData.variables ι).degree ((rightList Gl c₁ c₂ l f).get j).1,
            (S.posSnd j : ℕ))) = crossParity (partItems l f false) (partItems l f true) ∧
      (∀ b s, (boundaryForm (G := c₁.gaugeData)
        ((boundaryPositions c₁.gaugeData (leftList Gl c₁ c₂ l f)).get b) (Gl.seam₁ s)).2 = 0) ∧
      ∀ b s, (boundaryForm (G := c₂.gaugeData)
        ((boundaryPositions c₂.gaugeData (rightList Gl c₁ c₂ l f)).get b) (Gl.seam₂ s)).2 = 0 := by
  set G := joinedData c₁ c₂ Gl chi chiDual eta
  set r₁ := fun p : Fin l.length => ((leftVariable Gl c₁ c₂ ι).apply (l.get p)).head?
  set r₂ := fun p : Fin l.length => ((rightVariable Gl c₁ c₂ ι).apply (l.get p)).head?
  obtain ⟨e₁, hget₁⟩ : ∃ e : (leftList Gl c₁ c₂ l f).length = (partPositions f false).length,
      ∀ j, r₁ ((partPositions f false).get (Fin.cast e j)) =
        some ((leftList Gl c₁ c₂ l f).get j) := by
    have h := exists_filterMap_get r₁ (partPositions f false) fun p hp =>
      hf.1 _ (List.mem_map_of_mem hp)
    have heq : leftList Gl c₁ c₂ l f = (partPositions f false).filterMap r₁ :=
      List.filterMap_map ..
    rw [heq]
    exact h
  obtain ⟨e₂, hget₂⟩ : ∃ e : (rightList Gl c₁ c₂ l f).length = (partPositions f true).length,
      ∀ j, r₂ ((partPositions f true).get (Fin.cast e j)) =
        some ((rightList Gl c₁ c₂ l f).get j) := by
    have h := exists_filterMap_get r₂ (partPositions f true) fun p hp =>
      hf.2 _ (List.mem_map_of_mem hp)
    have heq : rightList Gl c₁ c₂ l f = (partPositions f true).filterMap r₂ :=
      List.filterMap_map ..
    rw [heq]
    exact h
  have hmono : ∀ b, StrictMono (partPositions f b).get := fun b =>
    ((List.pairwise_lt_finRange _).filter _).sortedLT.strictMono_get
  let S : PartSplit (G := G) Sum.isRight τ l
      (W.toFst ∘ τ ∘ (partPositions g false).get) (leftList Gl c₁ c₂ l f)
      (W.toSnd ∘ τ ∘ (partPositions g true).get) (rightList Gl c₁ c₂ l f) :=
    { bulk := partBulk g
      arity_fst := fun v => W.arity_fst _
      field_fst := fun v p => W.field_fst _ p
      arity_snd := fun v => W.arity_snd _
      field_snd := fun v p => W.field_snd _ p
      resFst := Sum.inl
      side_fst := fun _ => rfl
      resSnd := Sum.inr
      side_snd := fun _ => rfl
      posFst := fun j => (partPositions f false).get (Fin.cast e₁ j)
      strictMono_fst := fun _ _ h => hmono false (Fin.cast_strictMono e₁ h)
      posSnd := fun j => (partPositions f true).get (Fin.cast e₂ j)
      strictMono_snd := fun _ _ h => hmono true (Fin.cast_strictMono e₂ h)
      bijective := by
        have h : Sum.elim (fun j => (partPositions f false).get (Fin.cast e₁ j))
            (fun j => (partPositions f true).get (Fin.cast e₂ j)) =
            ⇑(((finCongr e₁).sumCongr (finCongr e₂)).trans (partBulk f)) := by
          funext z
          rcases z with z | z <;> rfl
        exact Eq.mpr (congrArg Bijective h) (Equiv.bijective _)
      index_fst := fun j => (leftVariable_spec Gl c₁ c₂ _ _ (hget₁ j)).1
      index_snd := fun j => (rightVariable_spec Gl c₁ c₂ _ _ (hget₂ j)).1 }
  refine ⟨S, rfl, rfl, ⟨fun _ => rfl, fun _ => rfl, fun _ => W.degree_fst _,
    fun _ => W.degree_snd _, fun r => r.1.is_le, fun r => r.1.is_le, ?_⟩,
    ⟨fun _ x hx => W.coeff_fst _ x hx, fun _ x hx => W.coeff_snd _ x hx, fun b z y hy => ?_,
      fun b z y hy => ?_,
      fun j inA i r v h => (leftVariable_spec Gl c₁ c₂ _ _ (hget₁ j)).2 _ _ _ _ h,
      fun j inA i r v h => (rightVariable_spec Gl c₁ c₂ _ _ (hget₂ j)).2 _ _ _ _ h⟩,
    ?_, ?_, fun b s => ?_, fun b s => ?_⟩
  · rintro (r | r) <;> exact r.1.is_le
  · exact (congrArg (fun a => boundaryForm (G := G) a z)
      (S.get_boundaryPositions_boundary (Sum.inl b))).trans
        ((boundaryForm_leftVariable Gl c₁ c₂ l (hget₁ _)
          (Option.isSome_iff_ne_none.1 (isSome_block_boundaryPositions (G := c₁.gaugeData) b))).1
            z y hy)
  · exact (congrArg (fun a => boundaryForm (G := G) a z)
      (S.get_boundaryPositions_boundary (Sum.inr b))).trans
        ((boundaryForm_rightVariable Gl c₁ c₂ l (hget₂ _)
          (Option.isSome_iff_ne_none.1 (isSome_block_boundaryPositions (G := c₂.gaugeData) b))).1
            z y hy)
  · funext u
    rcases u with v | b
    · obtain ⟨z, rfl⟩ := (partBulk g).surjective v
      show ((partBulk g).symm (partBulk g z)).isRight = g (partBulk g z)
      rw [Equiv.symm_apply_apply]
      rcases z with z | z
      · exact (beq_iff_eq.1 (List.of_mem_filter (p := fun i => g i == false) (List.get_mem
          (partPositions g false) z))).symm
      · exact (beq_iff_eq.1 (List.of_mem_filter (p := fun i => g i == true) (List.get_mem
          (partPositions g true) z))).symm
    · obtain ⟨z, rfl⟩ := S.boundary.surjective b
      show (S.boundary.symm (S.boundary z)).isRight = f ((boundaryPositions G l).get (S.boundary z))
      rw [Equiv.symm_apply_apply, S.get_boundaryPositions_boundary]
      rcases z with z | z
      · exact (beq_iff_eq.1 (List.of_mem_filter (p := fun i => f i == false) (List.get_mem
          (partPositions f false) _))).symm
      · exact (beq_iff_eq.1 (List.of_mem_filter (p := fun i => f i == true) (List.get_mem
          (partPositions f true) _))).symm
  · congr 1
    · refine List.ext_getElem (by simp [partItems, e₁]) fun i h₁ h₂ => ?_
      simp only [partItems, List.getElem_map, List.getElem_finRange]
      refine Prod.ext ?_ rfl
      refine ((congrArg (G.variables ι).degree (leftVariable_spec Gl c₁ c₂ _ _ (hget₁ _)).1).trans
        (degree_partIndex c₁.gaugeData G (f := Sum.inl) (fun _ => rfl) _)).symm
    · refine List.ext_getElem (by simp [partItems, e₂]) fun i h₁ h₂ => ?_
      simp only [partItems, List.getElem_map, List.getElem_finRange]
      refine Prod.ext ?_ rfl
      refine ((congrArg (G.variables ι).degree (rightVariable_spec Gl c₁ c₂ _ _ (hget₂ _)).1).trans
        (degree_partIndex c₂.gaugeData G (f := Sum.inr) (fun _ => rfl) _)).symm
  · exact (boundaryForm_leftVariable Gl c₁ c₂ l (chi := chi) (chiDual := chiDual) (eta := eta)
      (hget₁ _)
      (Option.isSome_iff_ne_none.1 (isSome_block_boundaryPositions (G := c₁.gaugeData) b))).2 s
  · exact (boundaryForm_rightVariable Gl c₁ c₂ l (chi := chi) (chiDual := chiDual) (eta := eta)
      (hget₂ _)
      (Option.isSome_iff_ne_none.1 (isSome_block_boundaryPositions (G := c₂.gaugeData) b))).2 s

open Classical in
/-- **All parts of the vertices are sided divisions.** -/
theorem sum_sidedParts {A : Type*} [AddCommMonoid A] {K : ℕ}
    (F : (Fin K ⊕ Fin (boundaryCount (joinedData c₁ c₂ Gl chi chiDual eta) l) → Bool) → A) :
    ∑ part, F part = ∑ f ∈ Finset.univ.filter (fun f => IsSidedParts Gl c₁ c₂ l f),
      ∑ g : Fin K → Bool, F (Sum.elim g (fun b =>
        f ((boundaryPositions (joinedData c₁ c₂ Gl chi chiDual eta) l).get b))) := by
  set G := joinedData c₁ c₂ Gl chi chiDual eta
  set pos := (boundaryPositions G l).get
  have hpos : Injective pos := (strictMono_boundaryPositions G l).injective
  have hblock : ∀ b, CompositeIndex.block? (l.get (pos b)).1 ≠ none := fun b =>
    Option.isSome_iff_ne_none.1 (isSome_block_boundaryPositions (G := G) (l := l) b)
  rw [← (Equiv.sumArrowEquivProdArrow _ _ Bool).symm.sum_comp, Fintype.sum_prod_type,
    Finset.sum_comm (s := Finset.univ.filter _)]
  refine Finset.sum_congr rfl fun g _ => ?_
  refine (Finset.sum_nbij' (fun f => f ∘ pos)
    (fun h => Function.extend pos h fun p => variablePart (G := G) Sum.isRight (l.get p).1)
    (fun _ _ => Finset.mem_univ _) (fun h _ => ?_) (fun f hf => funext fun p => ?_)
    (fun h _ => funext fun b => hpos.extend_apply h _ b) fun f _ => rfl).symm
  · refine Finset.mem_coe.2 ((@Finset.mem_filter _ _ (Classical.decPred _) _ _).2
      ⟨Finset.mem_univ _, ?_⟩)
    exact (isSidedParts_iff Gl c₁ c₂ l _ (chi := chi) (chiDual := chiDual) (eta := eta)).2
      fun p hp => extend_apply' _ _ p fun ⟨b, hb⟩ => hblock b (by rw [hb]; exact hp)
  · by_cases hp : ∃ b, pos b = p
    · obtain ⟨b, rfl⟩ := hp
      exact hpos.extend_apply _ _ b
    · refine (extend_apply' _ _ p hp).trans ((isSidedParts_iff Gl c₁ c₂ l f (chi := chi)
        (chiDual := chiDual) (eta := eta)).1 ((@Finset.mem_filter _ _ (Classical.decPred _) _ _).1
          hf).2 p ?_).symm
      by_contra h
      have hm : p ∈ boundaryPositions G l :=
        List.mem_filter.2 ⟨List.mem_finRange p, Option.isSome_iff_ne_none.2 h⟩
      obtain ⟨b, hb⟩ := List.mem_iff_get.1 hm
      exact hp ⟨b, hb⟩

end QuantisationTheory.BVBFV
