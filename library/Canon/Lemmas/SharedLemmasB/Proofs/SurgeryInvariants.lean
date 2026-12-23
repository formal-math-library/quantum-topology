/-
The surgery invariant among the invariants of graphs and of bounding 4-manifolds.
-/
import Canon.Bridge.Proofs.Export.Invariant.RTValueFunction
import Canon.Homfly.GraphBasis.Proofs.Theory.GraphSubstitution
import Canon.Homfly.SUNTQFT.Proofs.EmptyGraph
import Canon.Lemmas.Braid.ClosureSurgeryBasic
import Canon.Lemmas.Checks.ReshetikhinTuraev.Proofs.PairInvariant
import Canon.Lemmas.Manifold.Orientation.OpensTop
import Canon.Lemmas.TensorCat.ModularRelations
import Canon.ReshetikhinTuraev.SurgeryInvariant

/-!
# Three Reshetikhin–Turaev invariants

For a modular category the surgery invariant of a connected closed manifold, the invariant of a
graph with a weight and the invariant of a pair with a bounding 4-manifold are one number up to
the anomaly: the empty graph of weight `n` and the pair with a 4-manifold of signature `n` have the
same invariant, the surgery invariant times `(D / Δ) ^ n`.

## Main results

* `SharedLemmasB.SurgeryInvariants.isGraphInvariant_iff_isSurgeryInvariant`
* `SharedLemmasB.SurgeryInvariants.isPairInvariant_iff_isSurgeryInvariant`
* `SharedLemmasB.SurgeryInvariants.isGraphInvariant_iff_isPairInvariant`
-/

open CategoryTheory MonoidalCategory TensorCat ReshetikhinTuraev
open scoped Manifold ContDiff

universe w v u

namespace SharedLemmasB.SurgeryInvariants

variable {k : Type w} [Field k] {C : Type u} [Category.{v} C] [Preadditive C] [Linear k C]
  [MonoidalCategory C] [BraidedCategory C] [RightRigidCategory C] {θ : 𝟭 C ≅ 𝟭 C} {D z : k}

/-- On a connected manifold the value of a surgery presentation is the invariant. -/
theorem isInvariant_of_isSurgeryValue {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M]
    [ChartedSpace H M] [IsManifold I ∞ M] [ConnectedSpace M] {o : Manifold.Orientation I M}
    (hmod : IsModular k θ) (hS : ∀ X : C, Simple X → IsSimpleObject k X)
    (hD : D ^ 2 = premodularDim k θ) (h : IsInvariant.IsSurgeryValue k θ D M o z) :
    IsInvariant k θ D M o z := by
  obtain ⟨n, w, hw, hz⟩ := h
  obtain ⟨x⟩ := (inferInstance : Nonempty M)
  let _ : Unique (ConnectedComponents M) := uniqueOfSubsingleton (ConnectedComponents.mk x)
  refine ⟨⟨hmod, hS⟩, hD, hw.finrank_eq, hw.compactSpace, fun _ => z, fun c => ⟨⊤, ?_, n, w,
    hw.of_diffeomorphic ⟨_, o.preserves_diffeomorphOpensTop⟩, hz⟩,
    (finprod_unique fun _ : ConnectedComponents M => z).symm⟩
  exact (Set.eq_univ_of_forall fun x => Subsingleton.elim _ _).symm

variable {N : BordismB.ClosedOrientedManifold 3} [ConnectedSpace N.carrier]
  {T : RibbonGraphB.InManifold C N.orientation}

/-- **The invariant of the empty graph is the surgery invariant**, times the power of the anomaly
that its weight prescribes. -/
theorem isGraphInvariant_iff_isSurgeryInvariant (hmod : IsModular k θ) (hT : T.figure = (∅, ∅))
    (n : ℤ) : IsGraphInvariant k θ D T n z ↔
      ∃ τ, IsSurgeryInvariant k θ D N.carrier N.orientation τ ∧ z = anomalyFactor k θ D n * τ := by
  have key {y : k} (hy : IsGraphInvariant k θ D T 0 y) :
      IsInvariant k θ D N.carrier N.orientation y :=
    isInvariant_of_isSurgeryValue hy.1.1 hy.1.2 hy.2.1
      (SkeinStructure.GraphBasis.isSurgeryValue_of_isGraphInvariant N hT hy)
  rw [SkeinStructure.IsGraphInvariant.iff_weightless]
  refine exists_congr fun τ => and_congr_left fun _ => ⟨fun h => ⟨‹_›, .inl (key h)⟩, fun h => ?_⟩
  have hτ := h.2.resolve_right fun h' => h'.1 hmod
  obtain ⟨y, hy⟩ := SkeinStructure.GraphBasis.exists_isGraphInvariant hmod hτ.1.2 hτ.2.1 T
  obtain ⟨x, hx, -⟩ := Export.exists_forall_isInvariant_iff (o := N.orientation) hmod hτ.1.2 hτ.2.1
  rwa [(hx τ).1 hτ, ← (hx y).1 (key hy)]

variable {W : Type} [TopologicalSpace W] [T2Space W] [CompactSpace W]
  [ChartedSpace (EuclideanHalfSpace 4) W] [IsManifold (𝓡∂ 4) 1 W]
  {oW : Manifold.Orientation (𝓡∂ 4) W} {j : N.carrier → W} {n : ℤ}

/-- **The invariant of a pair is the surgery invariant**, times the power of the anomaly for the
signature of the 4-manifold. -/
theorem isPairInvariant_iff_isSurgeryInvariant (hmod : IsModular k θ)
    (hj : N.orientation.IsBoundary j oW) (hn : Manifold.IsSignature 1 oW n) :
    IsPairInvariant k θ D N.orientation j oW z ↔
      ∃ τ, IsSurgeryInvariant k θ D N.carrier N.orientation τ ∧ z = anomalyFactor k θ D n * τ := by
  have hw [Fintype (TensorCat.SimpleClass C)] :
      signatureWeight k θ (fun a : TensorCat.SimpleClass C => a.out) D n =
        anomalyFactor k θ D n := by
    rw [anomalyFactor, signatureWeight, hmod.1.gaussSum_eq_sum k, div_eq_mul_inv]
    simp [braidClosureValue.gaussSumInv]
  constructor
  · rintro ⟨-, s, τ, _, hs, hτ, rfl⟩
    obtain rfl := (Checks.ReshetikhinTuraev.existsUnique_isSignature oW).unique hs hn
    exact ⟨τ, ⟨‹_›, .inl hτ⟩, by rw [hw]⟩
  · rintro ⟨τ, hτ, rfl⟩
    have := hmod.2.1
    let := Fintype.ofFinite (TensorCat.SimpleClass C)
    exact ⟨hj, n, τ, this, hn, hτ.2.resolve_right fun h => h.1 hmod, by rw [hw]⟩

/-- **The weight of a graph is a signature**: the empty graph has with the weight `n` the invariant
of the pair with a 4-manifold of signature `n`. -/
theorem isGraphInvariant_iff_isPairInvariant (hmod : IsModular k θ) (hT : T.figure = (∅, ∅))
    (hj : N.orientation.IsBoundary j oW) (hn : Manifold.IsSignature 1 oW n) :
    IsGraphInvariant k θ D T n z ↔ IsPairInvariant k θ D N.orientation j oW z :=
  (isGraphInvariant_iff_isSurgeryInvariant hmod hT n).trans
    (isPairInvariant_iff_isSurgeryInvariant hmod hj hn).symm

end SharedLemmasB.SurgeryInvariants
