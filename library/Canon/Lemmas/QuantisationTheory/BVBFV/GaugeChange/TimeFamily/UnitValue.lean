/-
The conjugation of a change of gauge keeps the functionals of the fields `A` in BF theory.
-/
import Canon.Lemmas.QuantisationTheory.BVBFV.GaugeChange.MarkedEdge.BoundaryKernel
import Canon.Lemmas.QuantisationTheory.BVBFV.GaugeChange.TimeFamily.SegmentOperators
import Canon.Lemmas.FieldTheory.BVBFV.Closure

/-!
# The conjugation of BF theory on functionals of the fields `A`

In BF theory a vertex has one `B` and two `A`.  So a collapse at the `B`-part of the boundary, and
a collapse without boundary variables, gives a composite field of the `B`-part: the functionals
that vanish on lists with such a variable are kept, and their value on the empty list is constant
along the transport.

## Main results

* `QuantisationTheory.BVBFV.exists_bSide_markedKernel`: where the faces with a mark go.
* `QuantisationTheory.BVBFV.pathExponential_bf`: **`u` keeps the functionals of the fields `A`** and
  their values on the empty list.
-/

open scoped Manifold ContDiff Polynomial
open BVBFV

set_option maxSynthPendingDepth 3

noncomputable section

namespace QuantisationTheory.BVBFV

open FieldTheoryResults.BVBFV

/-- An entry of a list is in one of the parts of each division. -/
theorem mem_parts_of_mem_splits {W : GradedSpace.{0}} {R : Type*} [CommRing R] {l : List W.Point}
    {s : List W.Point × List W.Point × R} (hs : s ∈ splits R l) {x : W.Point} (hx : x ∈ l) :
    x ∈ s.1 ∨ x ∈ s.2.1 := by
  induction l generalizing s with
  | nil => simp at hx
  | cons y l ih =>
    simp only [splits, List.mem_flatMap] at hs
    obtain ⟨t, ht, hs⟩ := hs
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hs
    rcases List.mem_cons.1 hx with rfl | hx'
    · rcases hs with rfl | rfl <;> simp
    · rcases hs with rfl | rfl <;> rcases ih ht hx' with h | h <;> simp [h]

variable {n : ℕ} {P : PolarisedManifold n} {ι : Type} [Fintype ι] {𝔤 : Type} [LieRing 𝔤]
  [LieAlgebra ℝ 𝔤] (b : Module.Basis ι ℝ 𝔤) {G : GaugeData n P.M P.N}

/-- **A collapse at the `B`-part, or without boundary variables, has a free `A`.** -/
theorem exists_free_left_bf {inA : Bool} {k' : ℕ}
    {τ : Fin (k' + 1) → (Interaction.bf n P.M b).Monomial} {S : List (G.variables ι).Point}
    (hS : IsOnPart G inA S) (hcase : inA = false ∨ S = [])
    {Q : HalfEdge (Interaction.bf n P.M b) G τ S → Option (HalfEdge (Interaction.bf n P.M b) G τ S)}
    (hQ : IsCollapsedGraph (Interaction.bf n P.M b) G τ S inA Q) :
    inA = false ∧ ∃ h, Q h = none := by
  classical
  suffices h : ∃ h, h.field.isLeft = true ∧ Q h = none by
    obtain ⟨h, hl, hh⟩ := h
    obtain ⟨i, hi⟩ := hQ.2 h hh
    refine ⟨?_, h, hh⟩
    cases inA
    · rfl
    · rw [hi] at hl
      simp at hl
  by_contra hcon
  simp only [not_exists, not_and] at hcon
  have hblock : ∀ a, (blockAt G S a).1 = inA := fun a => by
    obtain ⟨J, hJ⟩ := hS (S.get ((boundaryPositions G S).get a)) (List.get_mem _ _)
    rw [blockAt, hJ]
    rfl
  -- the insertions of a `B` are the first ones of the bulk vertices
  have hright : ∀ h : HalfEdge (Interaction.bf n P.M b) G τ S, h.field.isLeft = false →
      ∃ v, h = Sum.inl ⟨v, ⟨0, Nat.succ_pos _⟩⟩ := by
    rintro (⟨v, a⟩ | ⟨c, a⟩) hh
    · refine ⟨v, ?_⟩
      fin_cases a
      · rfl
      · simp [HalfEdge.field, Interaction.bf] at hh
      · simp [HalfEdge.field, Interaction.bf] at hh
    · rcases hcase with rfl | rfl
      · simp [HalfEdge.field, hblock] at hh
      · exact absurd c.2 (by simp [boundaryCount, boundaryPositions])
  let two : Fin (k' + 1) × Bool → HalfEdge (Interaction.bf n P.M b) G τ S := fun p =>
    Sum.inl ⟨p.1, if p.2 then ⟨1, by show 1 < 3; omega⟩ else ⟨2, by show 2 < 3; omega⟩⟩
  have hmate : ∀ p, ∃ v, Q (two p) = some (Sum.inl ⟨v, ⟨0, Nat.succ_pos _⟩⟩) := fun p => by
    have hl : (two p).field.isLeft = true := by
      rcases p with ⟨v, _ | _⟩ <;> simp [two, HalfEdge.field, Interaction.bf]
    obtain ⟨h', hh'⟩ := Option.ne_none_iff_exists'.1 (hcon _ hl)
    have hr : h'.field.isLeft = false := by
      obtain ⟨-, ⟨i, h₁, h₂⟩ | ⟨i, h₁, h₂⟩, -⟩ := hQ.1 _ _ hh'
      · simp [h₂]
      · simp [h₁] at hl
    obtain ⟨v, rfl⟩ := hright h' hr
    exact ⟨v, hh'⟩
  choose v hv using hmate
  have hinj : Function.Injective v := fun p p' e => by
    have h : two p = two p' := Option.some.inj
      (((hQ.1 _ _ (hv p)).1.symm.trans
        (congrArg (fun w => Q (Sum.inl ⟨w, ⟨0, Nat.succ_pos _⟩⟩)) e)).trans (hQ.1 _ _ (hv p')).1)
    simp only [two, Sum.inl.injEq, Sigma.mk.injEq] at h
    obtain ⟨h₁, h₂⟩ := h
    refine Prod.ext h₁ ?_
    obtain ⟨w, x⟩ := p
    obtain ⟨w', x'⟩ := p'
    subst h₁
    cases x <;> cases x' <;> simp at h₂ ⊢
  have h := Fintype.card_le_of_injective v hinj
  simp at h

/-- **Where the faces with a mark go** from the `B`-part and from nothing. -/
theorem exists_bSide_markedKernel {q : ℕ} (lam : P.PairForm q)
    (oN : Manifold.Orientation (𝓡 n) P.N) (K : ℕ) {S : List (G.variables ι).Point}
    (hcase : S = [] ∨ ∃ x ∈ S, ∃ J, CompositeIndex.block? x.1 = some (false, J))
    {c : StateRing × List (G.variables ι).Point}
    (hc : c ∈ markedKernel (Interaction.bf n P.M b) G lam oN K S) :
    ∃ x ∈ c.2, ∃ J, CompositeIndex.block? x.1 = some (false, J) := by
  classical
  simp only [markedKernel, List.mem_flatMap] at hc
  obtain ⟨inA, -, hc⟩ := hc
  split_ifs at hc with hS
  swap
  · simp at hc
  simp only [List.mem_flatMap, markedEntry, List.mem_map] at hc
  obtain ⟨k', -, τ, -, Q, hQ, g, -, d, hd, rfl⟩ := hc
  have hQ' : IsCollapsedGraph (Interaction.bf n P.M b) G τ S inA Q :=
    (Finset.mem_filter.1 (Finset.mem_toList.1 hQ)).2
  have hcase' : inA = false ∨ S = [] := by
    rcases hcase with h | ⟨x, hx, J, hJ⟩
    · exact Or.inr h
    · obtain ⟨J', hJ'⟩ := hS x hx
      rw [hJ] at hJ'
      exact Or.inl (congrArg Prod.fst (Option.some.inj hJ')).symm
  obtain ⟨rfl, h, hh⟩ := exists_free_left_bf b hS hcase' hQ'
  have hne : externalWord (Interaction.bf n P.M b) G τ S Q ≠ [] := by
    refine fun he => List.ne_nil_of_mem (a := h) ?_ (List.map_eq_nil_iff.1 he)
    simp [externalInsertions, hh, mem_insertionList]
  simp only [collapsedEntry, dif_pos hne] at hd
  split_ifs at hd
  · obtain rfl := List.mem_singleton.1 hd
    exact ⟨_, List.mem_singleton_self _, _, rfl⟩
  · simp at hd

/-- **The conjugation keeps the functionals of the fields `A`**, those that vanish on lists with a
composite field of the `B`-part, and their values on the empty list. -/
theorem pathExponential_bf {q : ℕ} (lam : P.PairForm q) (oN : Manifold.Orientation (𝓡 n) P.N)
    (η : ℕ → P.PairForm n)
    {Z : (List ((G.boundaryData G.eta).variables ι).Point →
        PowerSeries (LaurentPolynomial ℂ)[X]) →ₗ[PowerSeries (LaurentPolynomial ℂ)[X]]
      (List ((G.boundaryData G.eta).variables ι).Point → PowerSeries (LaurentPolynomial ℂ)[X])}
    (hZ : HasLowerRows Z)
    (hmem : ∀ F ∈ timeFunctionals ι (G.boundaryData G.eta),
      Z F ∈ timeFunctionals ι (G.boundaryData G.eta))
    (hval : ∀ (r : ℕ), ∀ x ∈ formalFunctionals ((G.boundaryData G.eta).variables ι) StateRing,
      ∀ (U : List ((G.boundaryData G.eta).variables ι).Point) (j K : ℕ), j ≤ K →
        PowerSeries.coeff j (timeValue Z (r : LaurentPolynomial ℂ) x U) = PowerSeries.coeff j
          (collapseField (markedKernel (Interaction.bf n P.M b) (G.boundaryData (η r)) lam oN K)
            x U))
    {F : List ((G.boundaryData G.eta).variables ι).Point → StateRing}
    (hF : F ∈ formalFunctionals ((G.boundaryData G.eta).variables ι) StateRing)
    (hFw : IsWordSymmetric (G.boundaryData G.eta) F)
    (hB : ∀ l, (∃ x ∈ l, ∃ J, CompositeIndex.block? x.1 = some (false, J)) → F l = 0) :
    (∀ l, (∃ x ∈ l, ∃ J, CompositeIndex.block? x.1 = some (false, J)) →
        pathExponential Z F l = 0) ∧ pathExponential Z F [] = F [] := by
  let B : List ((G.boundaryData G.eta).variables ι).Point → Prop := fun l =>
    ∃ x ∈ l, ∃ J, CompositeIndex.block? x.1 = some (false, J)
  let V₀ : Submodule (PowerSeries (LaurentPolynomial ℂ)[X])
      (List ((G.boundaryData G.eta).variables ι).Point → PowerSeries (LaurentPolynomial ℂ)[X]) :=
    { carrier := {F | ∀ l, B l → F l = 0}
      add_mem' := fun hF hF' l hl => by simp [hF l hl, hF' l hl]
      zero_mem' := fun l _ => rfl
      smul_mem' := fun a F hF l hl => by simp [hF l hl] }
  set S := timeFunctionals ι (G.boundaryData G.eta) ⊓ V₀
  have hzero : ∀ F ∈ S, ∀ l, (l = [] ∨ B l) → Z F l = 0 := fun F hF l hl =>
    eq_of_evalTime_eq fun r => PowerSeries.ext fun j => by
      have hx := (evalTime_mem hF.1 (r : LaurentPolynomial ℂ)).1
      have e := congrFun (timeValue_evalTime Z (r : LaurentPolynomial ℂ) F) l
      simp only [Function.comp_apply] at e
      rw [← e, hval r _ hx l j j le_rfl, map_zero, map_zero]
      refine (congrArg (PowerSeries.coeff j) ?_).trans (map_zero _)
      refine List.sum_eq_zero fun t ht => ?_
      obtain ⟨s, hs, rfl⟩ := List.mem_map.1 ht
      refine mul_eq_zero_of_right _ (listKernelValue_eq_zero _ fun c hc => ?_)
      show evalTime (r : LaurentPolynomial ℂ) (F (c.2 ++ s.2.1)) = 0
      suffices h : B (c.2 ++ s.2.1) by rw [hF.2 _ h, map_zero]
      have hside : (s.1 = [] ∨ B s.1) ∨ B s.2.1 := by
        rcases hl with rfl | ⟨x, hx, hJ⟩
        · exact Or.inl (Or.inl (List.eq_nil_of_length_eq_zero (by
            have h := (length_and_degree_of_mem_splits hs).1
            have h' : s.1.length + s.2.1.length = 0 := h
            omega)))
        · exact (mem_parts_of_mem_splits hs hx).elim (fun h => Or.inl (Or.inr ⟨x, h, hJ⟩))
            fun h => Or.inr ⟨x, h, hJ⟩
      rcases hside with hS | ⟨x, hx, hJ⟩
      · obtain ⟨x, hx, hJ⟩ := exists_bSide_markedKernel b lam oN j hS hc
        exact ⟨x, List.mem_append_left _ hx, hJ⟩
      · exact ⟨x, List.mem_append_right _ hx, hJ⟩
  have hP : IsPathInvariant Z S :=
    ⟨fun F hF => ⟨hmem F hF.1, fun l hl => hzero F hF l (Or.inr hl)⟩,
      fun F hF => ⟨(isPathInvariant_timeFunctionals hmem).integral_mem F hF.1, fun l hl => by
        simp [hF.2 l hl]⟩,
      fun F hF => ⟨(isPathInvariant_timeFunctionals hmem).closed F fun k =>
          let ⟨F', hF', e⟩ := hF k; ⟨F', hF'.1, e⟩,
        fun l hl => PowerSeries.ext fun k => by
          obtain ⟨F', hF', e⟩ := hF (k + 1)
          rw [← e l k k.lt_succ_self, hF'.2 l hl]⟩⟩
  have hflat := flatSection_mem hZ.constantCoeff_eq_zero hP (F := F)
    ⟨constTime_mem_timeFunctionals hF hFw, fun l hl => by simp [hB l hl]⟩
  set Φ := flatSection Z F
  refine ⟨fun l hl => (congrArg (evalTime 1) (hflat.2 l hl)).trans (map_zero _), ?_⟩
  have hd : timeDeriv (Φ []) = 0 :=
    (congrFun (timeDeriv_flatSection hZ.constantCoeff_eq_zero F) []).trans
      (hzero Φ hflat [] (Or.inl rfl))
  have h0 : evalTime 0 (Φ []) = F [] :=
    congrFun (evalTime_zero_flatSection hZ.constantCoeff_eq_zero F) []
  have h := constTime_add_timeIntegral (Φ [])
  rw [hd, map_zero, add_zero, h0] at h
  show evalTime 1 (Φ []) = F []
  rw [← h, evalTime_constTime]

end QuantisationTheory.BVBFV

end
