/-
Pieces of the targets of splittings.
-/
import Canon.Lemmas.Topology.Conical.OpenSubspace
import Canon.Lemmas.Topology.Conical.Splitting.Nerve

/-!
# Pieces of the targets of splittings

An open embedding into the target of a splitting splits its source into the inverse images of the
pieces, which are open and closed.  So morphisms over the identities into the targets and the
discarded members of a splitting lift to a morphism of splittings into it.

## Main results

* `Topology.ConicallySmoothStratifiedSpace.isOpenEmbeddingFamily_val`
* `Topology.SnglrFam.Splitting.exists_piece`
* `Topology.SnglrFam.Splitting.exists_edge_lift_tgt`
-/

open CategoryTheory Opposite Simplicial SimplicialCategory SSet Set MonoidalCategory

noncomputable section

namespace Topology

/-- The inclusion of an open subspace is a family of open embeddings. -/
theorem ConicallySmoothStratifiedSpace.isOpenEmbeddingFamily_val
    (X : ConicallySmoothStratifiedSpace) {U : Set X.carrier} (hU : IsOpen U) [ParacompactSpace U]
    (E : Type) [NormedAddCommGroup E] [NormedSpace ℝ E] :
    IsOpenEmbeddingFamily (X := X.openSubspace hU) (Y := X) E fun z => z.2.1 := by
  refine isOpenEmbeddingFamily_of_charts (X := X.openSubspace hU) (Y := X) E
    ⟨⟨Subtype.val, continuous_subtype_val⟩, ContinuousMap.id _, fun _ => rfl⟩ rfl
    hU.isOpenEmbedding_subtypeVal (fun _ _ h => h) fun x => ?_
  obtain ⟨φ, hφ, hx, -, hX⟩ := X.exists_chart_openSubspace hU x isOpen_univ trivial
  exact ⟨φ, hφ, hx, hX⟩

namespace SnglrFam.Splitting

variable {n l : ℕ} {α : Fin n → Option (Fin l)}

/-- The inverse image of a piece under an embedding into the target is a singular manifold, with
embeddings into the source and into the piece. -/
theorem exists_piece (hfac : HasFactors) (s : Splitting α) {M : Fin l → SnglrInfty}
    (g : ∀ j, (embeddingSpace (M j).space (s.tgt j).space) _⦋0⦌) {i : Fin n} {j : Fin l}
    (e : α i = some j) :
    ∃ (P : SnglrInfty) (a : (embeddingSpace P.space (M j).space) _⦋0⦌)
      (b : (embeddingSpace P.space (s.src i).space) _⦋0⦌),
      (∀ x, (g j).1 (vertexParam, a.1 (vertexParam, x)) =
        s.inclMap i j e (b.1 (vertexParam, x))) ∧
      ∀ y, (g j).1 (vertexParam, y) ∈ range (s.inclMap i j e) →
        ∃ x, a.1 (vertexParam, x) = y := by
  let φ : (M j).space.carrier → (s.tgt j).space.carrier := fun y => (g j).1 (vertexParam, y)
  have hφ : Continuous φ :=
    (continuous_snd.comp (g j).2.1.continuous).comp (continuous_const.prodMk continuous_id)
  let U : Set (M j).space.carrier := φ ⁻¹' range (s.inclMap i j e)
  have hU : IsOpen U := (s.isOpen_range_inclMap i j e).preimage hφ
  have hcl : IsClosed U := by
    refine ⟨?_⟩
    have : Uᶜ = ⋃ k : {k : Fin n // α k = some j ∧ k ≠ i},
        φ ⁻¹' range (s.inclMap k.1 j k.2.1) := by
      ext y
      constructor
      · intro hy
        obtain ⟨k, ek, x, hx⟩ := s.exists_inclMap_eq (φ y)
        refine mem_iUnion.2 ⟨⟨k, ek, ?_⟩, x, hx⟩
        rintro rfl
        exact hy ⟨x, hx⟩
      · intro hy hy'
        obtain ⟨k, x, hx⟩ := mem_iUnion.1 hy
        obtain ⟨x', hx'⟩ := hy'
        exact k.2.2 (s.eq_of_inclMap_eq (hx.trans hx'.symm))
    rw [this]
    exact isOpen_iUnion fun k => (s.isOpen_range_inclMap k.1 j k.2.1).preimage hφ
  have : ParacompactSpace U := hcl.isClosedEmbedding_subtypeVal.paracompactSpace
  let P : SnglrInfty := (M j).space.openSubspace hU
  let a : (embeddingSpace P.space (M j).space) _⦋0⦌ :=
    ⟨fun z => z.2.1, (M j).space.isOpenEmbeddingFamily_val hU _⟩
  let c : (embeddingSpace P.space (s.tgt j).space) _⦋0⦌ :=
    (embeddingSpace.comp _ _ _).app _ (a, g j)
  choose b hb using fun x : P.space.carrier => x.2
  refine ⟨P, a, ⟨fun z => b z.2, hfac _ _ _ (s.incl i j e) _ c _ fun z => ?_⟩,
    fun x => (hb x).symm, fun y hy => ⟨⟨y, hy⟩, rfl⟩⟩
  refine (hb z.2).trans ?_
  show (g j).1 (vertexParam, z.2.1) = (g j).1 (z.1, z.2.1)
  exact congrArg (fun t => (g j).1 (t, z.2.1)) (Subsingleton.elim _ _)

/-- Morphisms over the identities into the targets and into the discarded members of a splitting
lift to a morphism of splittings into it. -/
theorem exists_edge_lift_tgt (hfac : HasFactors) (s : Splitting α) {M : Fin l → SnglrInfty}
    (g : ofFn M ⟶ s.tgtFam) (hg : IsDiag (d := op ⦋0⦌) g)
    (N : {i : Fin n // α i = none} → SnglrInfty)
    (f : ∀ i, ofFn (fun _ : Fin 1 => N i) ⟶ (partFunctor α i.1).obj s)
    (hf : ∀ i, IsDiag (d := op ⦋0⦌) (f i)) :
    ∃ σ : (SimplicialNerve (Splitting α)) _⦋1⦌,
      (SimplicialNerve (Splitting α)).δ 0 σ =
          (CoherentNerve.ofNerve (Splitting α)).app (op ⦋0⦌) (nerveEquiv.symm s) ∧
        (CoherentNerve.mapOfEnriched (tgtFunctor α)).app _ σ =
          (CoherentNerve.ofNerve SnglrFam).app (op ⦋1⦌) (ComposableArrows.mk₁ g) ∧
        ∀ i, (CoherentNerve.mapOfEnriched (partFunctor α i.1)).app _ σ =
          (CoherentNerve.ofNerve SnglrFam).app (op ⦋1⦌) (ComposableArrows.mk₁ (f i)) := by
  have key : ∀ i : Fin n, ∃ (P : SnglrInfty)
      (b : (embeddingSpace P.space (s.src i).space) _⦋0⦌),
      (∀ j (e : α i = some j), ∃ a : (embeddingSpace P.space (M j).space) _⦋0⦌,
        (∀ x, (diagMap g hg.index_eq j).1 (vertexParam, a.1 (vertexParam, x)) =
          s.inclMap i j e (b.1 (vertexParam, x))) ∧
        ∀ y, (diagMap g hg.index_eq j).1 (vertexParam, y) ∈ range (s.inclMap i j e) →
          ∃ x, a.1 (vertexParam, x) = y) ∧
      ∀ e : α i = none, (⟨P, b⟩ : Σ Q : SnglrInfty,
          (embeddingSpace Q.space (s.src i).space) _⦋0⦌) =
        ⟨N ⟨i, e⟩, diagMap (f ⟨i, e⟩) (hf ⟨i, e⟩).index_eq (0 : Fin 1)⟩ := by
    intro i
    by_cases hn : α i = none
    · exact ⟨N ⟨i, hn⟩, diagMap (f ⟨i, hn⟩) (hf ⟨i, hn⟩).index_eq (0 : Fin 1),
        fun j e => (Option.some_ne_none j (e.symm.trans hn)).elim, fun _ => rfl⟩
    · obtain ⟨j, hj⟩ := Option.ne_none_iff_exists'.1 hn
      obtain ⟨P, a, b, hab, hy⟩ := exists_piece hfac s (diagMap g hg.index_eq) hj
      refine ⟨P, b, fun j' e => ?_, fun e => (hn e).elim⟩
      obtain rfl : j = j' := Option.some_injective _ (hj.symm.trans e)
      exact ⟨a, hab, hy⟩
  choose P b hP hPn using key
  choose a hab hy using hP
  let t : Splitting α :=
    { src := P
      tgt := M
      hom := ⟨⟨α, fun i j h => a i j h⟩, fun i i' j h h' hne τ => disjoint_left.2 <| by
        rintro _ ⟨x, rfl⟩ ⟨x', hx'⟩
        obtain rfl : τ = vertexParam := Subsingleton.elim _ _
        refine hne (s.eq_of_inclMap_eq (((hab i j h x).symm.trans ?_).trans (hab i' j h' x')))
        exact congrArg (fun y => (diagMap g hg.index_eq j).1 (vertexParam, y)) hx'.symm⟩
      index_hom := rfl
      exists_eq := fun j y => by
        obtain ⟨i, e, x, hx⟩ := s.exists_inclMap_eq ((diagMap g hg.index_eq j).1 (vertexParam, y))
        exact ⟨i, e, hy i j e y ⟨x, hx⟩⟩ }
  have hsq : IsSquare t s (diagSimplex b, g) :=
    isSquare_iff.2 ⟨rfl, hg.index_eq, fun i j e τ x => by
      obtain rfl : τ = vertexParam := Subsingleton.elim _ _
      exact hab i j e x⟩
  let p : t ⟶ s := ⟨(diagSimplex b, g), hsq⟩
  obtain ⟨σ, h₀, h₁⟩ := CoherentNerve.exists_edge_lift_of_lifts (G := outFunctor α) s
    (fun a => (CoherentNerve.underlying (outFunctor α a)).map p) ⟨t, p, fun _ => rfl⟩
  have hu : ∀ G : EnrichedFunctor SSet.{0} (Splitting α) SnglrFam,
      (CoherentNerve.underlying G).map p =
        (homEquiv' _ _).symm ((G.map t s).app (op ⦋0⦌) p) := fun G => by
    refine (CoherentNerve.underlying_map _ _).trans ?_
    exact congrArg (fun q => (homEquiv' _ _).symm ((G.map t s).app (op ⦋0⦌) q))
      (show homEquiv' t s p = p from (SSet.unitHomEquiv _).apply_symm_apply p)
  refine ⟨σ, h₀, (h₁ none).trans (congrArg (fun q : ofFn M ⟶ s.tgtFam =>
    (CoherentNerve.ofNerve SnglrFam).app (op ⦋1⦌) (ComposableArrows.mk₁ q)) ?_), fun i => ?_⟩
  · exact (hu (tgtFunctor α)).trans
      ((homEquiv' _ _).symm_apply_eq.2 ((SSet.unitHomEquiv _).apply_symm_apply g).symm)
  · refine (h₁ (some i)).trans ?_
    let F : (Σ Q : SnglrInfty, (embeddingSpace Q.space (s.src i.1).space) _⦋0⦌) →
        (SimplicialNerve SnglrFam) _⦋1⦌ := fun q =>
      (CoherentNerve.ofNerve SnglrFam).app (op ⦋1⦌) (ComposableArrows.mk₁
        (diagSimplex (M := fun _ : Fin 1 => q.1) (N := fun _ : Fin 1 => s.src i.1) fun _ => q.2 :
          ofFn (fun _ : Fin 1 => q.1) ⟶ (partFunctor α i.1).obj s))
    refine Eq.trans (b := F ⟨P i.1, b i.1⟩) ?_ ((congrArg F (hPn i.1 i.2)).trans ?_)
    · refine congrArg (fun q => (CoherentNerve.ofNerve SnglrFam).app (op ⦋1⦌)
        (ComposableArrows.mk₁ q)) ((hu (partFunctor α i.1)).trans
          ((homEquiv' _ _).symm_apply_eq.2 ((SSet.unitHomEquiv _).apply_symm_apply _).symm))
    · refine congrArg (fun q : ofFn (fun _ : Fin 1 => N i) ⟶ (partFunctor α i.1).obj s =>
        (CoherentNerve.ofNerve SnglrFam).app (op ⦋1⦌) (ComposableArrows.mk₁ q)) ?_
      refine diag_ext rfl (hf i).index_eq fun z w => ?_
      obtain rfl : z = (0 : Fin 1) := Subsingleton.elim _ _
      rfl

end SnglrFam.Splitting

end Topology
