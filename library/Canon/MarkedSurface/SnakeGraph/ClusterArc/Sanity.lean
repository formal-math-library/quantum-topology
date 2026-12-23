/-
Tests of the labelling of cluster variables by tagged arcs and of the weights.
-/
import Canon.MarkedSurface.SnakeGraph.ClusterArc
import Canon.Lemmas.Cluster.SemifieldSeed.PentagonExample
import Canon.Lemmas.Cluster.SemifieldSeed.RankOneExample
import Canon.Lemmas.FurtherTheory.MarkedSurface.ClusterArcCorrespondence
import Canon.Lemmas.FurtherTheory.MarkedSurface.HalfPlaneLoop
import Canon.Lemmas.FurtherTheory.MarkedSurface.SquareProductSeed
import Canon.Lemmas.MarkedSurface.TaggedArc.HalfPlaneChord
import Canon.Lemmas.Surface.Marked.Square
import Canon.MarkedSurface.BandGraph.Witnesses.Bordered
import Canon.MarkedSurface.SnakeGraph.Witnesses.CutSquare
import Canon.MarkedSurface.TaggedArc.Associated.Sanity
import Canon.MarkedSurface.TaggedArc.Witnesses.DigonTagged
import Canon.MarkedSurface.TaggedArc.Witnesses.Pentagon
import Canon.Surface.IdealTriangulation.SkewAdjacency.Sanity

/-!
# Tests on bordered surfaces

On every bordered surface with marked points a seed with the signed adjacency matrix of an ideal
triangulation has exactly one correspondence with the tagged arcs, and it follows mutations by
flips. The square, without coefficients, has two variables and two diagonals,
the pentagon five variables and five arcs. The once-punctured digon has the two arcs of a
self-folded triangle, the radius `0` and the loop `1`; the variable of the loop is that of the
radius notched.
-/

noncomputable section

namespace MarkedSurface

open Set Metric
open scoped Manifold

open ClusterAlgebra Cluster

section Surface

variable {S : Type*} [TopologicalSpace S] [ChartedSpace (EuclideanHalfSpace 2) S]
  [IsManifold (𝓡∂ 2) 1 S] [T2Space S] [CompactSpace S] [ConnectedSpace S]
  {o : Manifold.Orientation (𝓡∂ 2) S} {M : Finset S} {κ : Type*} {A : κ → Arc (𝓡∂ 2) M}

/-- On a surface that some arcs cut into triangles with at least four sides in all, as every
bordered surface with a puncture is, no arc has two tagged versions. -/
theorem eq_of_isTaggedVersion [Fintype κ] (R : Realisation o A)
    (h4 : 4 ≤ Fintype.card κ + R.segmentCount) {ι : Type*} (T : ι → Arc (𝓡∂ 2) M) {i : ι}
    {α β : TaggedArc (𝓡∂ 2) M} (hα : IsTaggedVersion T i α) (hβ : IsTaggedVersion T i β) :
    α = β := by
  obtain ⟨G, C, _, _, _, E, _, _, _, p, cusp, L, -⟩ := R.exists_isPositiveLift
  have := L.isFareyAction
  have hι : L.HasEnoughEdges := fun b u _ _ => by
    rw [Nat.card_eq_fintype_card, Fintype.card_sum, Fintype.card_fin]
    exact h4
  rcases hα with ⟨r, b, hl, ha, hn⟩ | ⟨hno, ha, hn⟩ <;>
    rcases hβ with ⟨r', b', hl', ha', hn'⟩ | ⟨hno', ha', hn'⟩
  · obtain ⟨q, rfl, hq⟩ := (isEnclosingLoop_iff L).1 hl
    obtain ⟨q', rfl, hq'⟩ := (isEnclosingLoop_iff L).1 hl'
    obtain ⟨he, rfl⟩ := (L.arcSystem hι).eq_of_isLoop hq hq'
    exact TaggedArc.ext ((ha.trans (arcOrbit_injective L he)).trans ha'.symm) (hn.trans hn'.symm)
  · exact absurd hl.cutsOut hno'
  · exact absurd hl'.cutsOut hno
  · exact TaggedArc.ext (ha.trans ha'.symm) (hn.trans hn'.symm)

/-- On a surface without punctures every arc of a triangulation weighs its variable and has its own
coefficient. -/
theorem weights_of_no_puncture [Fintype κ] [DecidableEq κ] (R : Realisation o A)
    (hM : ∀ x, ¬ IsPuncture (𝓡∂ 2) M x) {K G : Type*} [CommMonoid K] [CommGroup G] (x : κ → K)
    (y : κ → G) (i : κ) : arcWeight A x i = x i ∧ arcCoefficient A y i = y i := by
  classical
  obtain ⟨G, C, _, _, _, E, _, _, _, p, cusp, L, -⟩ := R.exists_isPositiveLift
  have := L.isFareyAction
  have h : ∀ l, enclosedLabels A l = ∅ := fun l =>
    Finset.filter_eq_empty_iff.2 fun r _ ⟨b, hb⟩ => by
      obtain ⟨q, -, hq⟩ := (isEnclosingLoop_iff L).1 hb
      exact hM _ ((isPuncture_markedPoint_iff L q).2 hq.ends_eq.1)
  simp [arcWeight, arcCoefficient, h]

end Surface

section Setting

variable {S : Type*} [TopologicalSpace S] [ChartedSpace (EuclideanHalfSpace 2) S]
  [IsManifold (𝓡∂ 2) (⊤ : ℕ∞) S] [T2Space S] [CompactSpace S] [ConnectedSpace S]
  [Fact (Module.finrank ℝ (EuclideanSpace ℝ (Fin 2)) = 2)]
  {o : Manifold.Orientation (𝓡∂ 2) S} {M : Finset S} {n : ℕ} {T : Fin n → Arc (𝓡∂ 2) M}
  {P F : Type*} [CoefficientSemifield P] [Field F] [Algebra (MonoidAlgebra ℤ P) F]
  {S₀ : SemifieldSeed P F (Fin n)}

/-- On a bordered surface each arc of an ideal triangulation, self-folded triangles allowed, has
exactly one tagged version, and these tagged arcs are a tagged triangulation. -/
theorem exists_tagged_triangulation (hS : IsBordered o M) (R : Realisation o T) :
    ∃ lab : Fin n → TaggedArc (𝓡∂ 2) M, (∀ i α, IsTaggedVersion T i α ↔ α = lab i) ∧
      Function.Injective lab ∧ IsTaggedTriangulation (range lab) :=
  FurtherTheory.MarkedSurface.exists_taggedVersions hS R

/-- The ideal triangulation associated with the tagged versions of the arcs of `T` is `T`. -/
theorem isAssociated_of_isTaggedVersion (hS : IsBordered o M) (R : Realisation o T)
    {lab : Fin n → TaggedArc (𝓡∂ 2) M} (h : ∀ i, IsTaggedVersion T i (lab i)) :
    IsAssociatedIdealTriangulation lab T := by
  obtain ⟨Γ, C, _, _, _, E, _, _, _, p, cusp, L, -, -, hTri⟩ := R.exists_isPositiveLift
  have := L.isFareyAction
  have hι := hS.hasEnoughEdges L
  have hY : (L.arcSystem hι).IsTriangulation (range fun i => arcOrbit L (T i)) := by
    have h := (isTriangulation_arcOrbit_iff L hι _).2 hTri
    rwa [← range_comp] at h
  have htag : (fun i => taggedOrbit L hι (lab i)) = fun i =>
      (L.arcSystem hι).tag (arcOrbit L (T i)) := funext fun i =>
    (FurtherTheory.MarkedSurface.taggedOrbit_eq_tag_iff L hι _ _).2 (h i)
  refine (isAssociatedIdealTriangulation_iff L hι _ _).2 (htag ▸ fun i => ⟨fun he => ?_,
    fun b hb => ArcSystem.isLoop_of_mem_notched_tag hb.1⟩)
  refine (ArcSystem.arc_eq_of_notched_tag_eq_empty (eq_empty_iff_forall_notMem.2 fun b hb =>
    eq_empty_iff_forall_notMem.1 he b ⟨hb, ?_⟩)).symm
  have hl := ArcSystem.isLoop_of_mem_notched_tag hb
  obtain ⟨r, hr⟩ := (hY.enclosed hl (mem_range_self i)).1
  obtain ⟨h1, h2⟩ := ArcSystem.tag_of_not_isEnclosing (ArcSystem.not_isEnclosing_of_isLoop hl)
  refine ⟨r, ?_⟩
  simp only [hr, h1, h2]
  exact ⟨(ArcSystem.Tagged.notched_subset _ hb).1, notMem_empty b⟩

/-- In an ideal triangulation of a bordered surface a loop around a puncture weighs its variable
times that of the one arc inside, and this arc has the quotient of its coefficient by that of the
loop. All other arcs weigh their variable, and those not enclosed keep their coefficient. -/
theorem weights_of_bordered (hS : IsBordered o M) (R : Realisation o T) {K G : Type*} [CommMonoid K]
    [CommGroup G] (x : Fin n → K) (y : Fin n → G) (i : Fin n) :
    ((T i).CutsOutOncePuncturedMonogon → ∃ r b, (T i).IsEnclosingLoop (T r) b ∧
      arcWeight T x i = x i * x r ∧ arcCoefficient T y r = y r / y i ∧
      arcCoefficient T y i = y i) ∧
    (¬ (T i).CutsOutOncePuncturedMonogon → arcWeight T x i = x i) ∧
    ((∀ l b, ¬ (T l).IsEnclosingLoop (T i) b) → arcCoefficient T y i = y i) := by
  classical
  obtain ⟨Γ, C, _, _, _, E, _, _, _, p, cusp, L, -, hinj, hTri⟩ := R.exists_isPositiveLift
  have := L.isFareyAction
  have hι := hS.hasEnoughEdges L
  have hY : (L.arcSystem hι).IsTriangulation (range fun i => arcOrbit L (T i)) := by
    have h := (isTriangulation_arcOrbit_iff L hι _).2 hTri
    rwa [← range_comp] at h
  have hT : ∀ {j k}, arcOrbit L (T j) = arcOrbit L (T k) → j = k := fun h =>
    hinj (arcOrbit_injective L h)
  have hkeep : ∀ j, (∀ l b, ¬ (T l).IsEnclosingLoop (T j) b) → arcCoefficient T y j = y j :=
    fun j h => by
      have h0 : Finset.univ.filter (fun l => j ∈ enclosedLabels T l) = ∅ :=
        Finset.filter_eq_empty_iff.2 fun l _ hl => by
          obtain ⟨b, hb⟩ := (Finset.mem_filter.1 hl).2
          exact h l b hb
      rw [arcCoefficient, h0, Finset.prod_empty, div_one]
  refine ⟨fun h => ?_, fun h => ?_, hkeep i⟩
  · obtain ⟨a, q, hl⟩ := (cutsOutOncePuncturedMonogon_iff L).1 h
    obtain ⟨r, rfl⟩ := (hY.enclosed (S := L.arcSystem hι) hl (mem_range_self i)).1
    have hir := (isEnclosingLoop_iff L).2 ⟨q, rfl, hl⟩
    have hi : enclosedLabels T i = {r} := by
      ext j
      rw [enclosedLabels, Finset.mem_filter, Finset.mem_singleton]
      refine ⟨fun ⟨_, b, hb⟩ => ?_, fun e => ⟨Finset.mem_univ _, _, e ▸ hir⟩⟩
      obtain ⟨q', -, hq'⟩ := (isEnclosingLoop_iff L).1 hb
      exact hT ((L.arcSystem hι).eq_of_isLoop hq' hl).1
    have hr : Finset.univ.filter (fun l => r ∈ enclosedLabels T l) = {i} := by
      ext l
      rw [Finset.mem_filter, Finset.mem_singleton]
      refine ⟨fun ⟨_, h'⟩ => ?_, fun e => ⟨Finset.mem_univ _, e ▸ hi ▸ Finset.mem_singleton_self r⟩⟩
      obtain ⟨b, hb⟩ := (Finset.mem_filter.1 h').2
      obtain ⟨q', -, hq'⟩ := (isEnclosingLoop_iff L).1 hb
      exact hT (L.eq_of_isLoopAround_isLoopAround hι hY (mem_range_self _) (mem_range_self _) hq'
        hl)
    refine ⟨r, _, hir, ?_, ?_, hkeep i fun l b hb => ?_⟩
    · rw [arcWeight, hi, Finset.prod_singleton]
    · rw [arcCoefficient, hr, Finset.prod_singleton]
    · obtain ⟨q', -, hq'⟩ := (isEnclosingLoop_iff L).1 hb
      exact (L.arcSystem hι).not_isLoop_of_isLoop hq' _ _ hl
  · have h0 : enclosedLabels T i = ∅ := Finset.filter_eq_empty_iff.2 fun r _ ⟨b, hb⟩ => h hb.cutsOut
    rw [arcWeight, h0, Finset.prod_empty, mul_one]

/-- On a bordered surface with marked points, closed with one of them or not, a seed with the
signed adjacency matrix of an ideal triangulation, self-folded triangles allowed, has exactly one
correspondence. -/
theorem existsUnique_of_bordered (hS : IsBordered o M)
    (hB : IsSignedAdjacencyMatrix o T S₀.B) : ∃! φ, IsClusterArcCorrespondence T S₀ φ := by
  obtain ⟨φ, hφ, -⟩ := FurtherTheory.MarkedSurface.exists_correspondence hS hB
  exact ⟨φ, (hφ φ).2 rfl, fun ψ => (hφ ψ).1⟩

/-- There the correspondence is the map that starts at the tagged versions of the arcs and follows
mutations by flips: at a mutation the label of the variable given up makes way for a tagged arc that
is new and completes the others to a tagged triangulation. -/
theorem correspondence_iff_flips (hS : IsBordered o M) (hB : IsSignedAdjacencyMatrix o T S₀.B) :
    ∀ φ : {z : F // z ∈ S₀.clusterVariables} → TaggedArc (𝓡∂ 2) M,
      IsClusterArcCorrespondence T S₀ φ ↔
        (∀ i z, z.1 = S₀.x i → IsTaggedVersion T i (φ z)) ∧
        ∀ U (hU : S₀.Reachable U) (k : Fin n),
          let γ := φ ⟨U.x k, Set.mem_biUnion hU ⟨k, rfl⟩⟩
          let γ' := φ ⟨(U.mutate k).x k, Set.mem_biUnion (hU.tail ⟨k, rfl⟩) ⟨k, rfl⟩⟩
          let Δ := φ '' {z | z.1 ∈ Set.range U.x}
          γ' ∉ Δ ∧ IsTaggedTriangulation (insert γ' (Δ \ {γ})) := by
  intro φ
  obtain ⟨φ₀, hφ, hflip, -⟩ := FurtherTheory.MarkedSurface.exists_correspondence hS hB
  refine (hφ φ).trans ((hflip φ).symm.trans (and_congr_right fun _ => ⟨fun h U hU k =>
    h U hU k ⟨U.x k, Set.mem_biUnion hU ⟨k, rfl⟩⟩
      ⟨(U.mutate k).x k, Set.mem_biUnion (hU.tail ⟨k, rfl⟩) ⟨k, rfl⟩⟩ rfl rfl, ?_⟩))
  rintro h U hU k ⟨_, _⟩ ⟨_, _⟩ rfl rfl
  exact h U hU k

/-- There each seed has the signed adjacency matrix of its tagged triangulation, and flipping the
label of a variable gives the label of the mutated one. -/
theorem seeds_of_bordered (hS : IsBordered o M) (hB : IsSignedAdjacencyMatrix o T S₀.B) :
    ∀ φ, IsClusterArcCorrespondence T S₀ φ → ∀ U (hU : S₀.Reachable U),
      let l := fun i => φ ⟨U.x i, Set.mem_biUnion hU ⟨i, rfl⟩⟩
      IsTaggedTriangulation (Set.range l) ∧ IsTaggedSignedAdjacencyMatrix o l U.B ∧
        ∀ k α, α ≠ l k → IsTaggedTriangulation (Set.range (Function.update l k α)) →
          α = φ ⟨(U.mutate k).x k, Set.mem_biUnion (hU.tail ⟨k, rfl⟩) ⟨k, rfl⟩⟩ := by
  intro φ h
  obtain ⟨φ₀, hφ, -, hU⟩ := FurtherTheory.MarkedSurface.exists_correspondence hS hB
  obtain rfl := (hφ φ).1 h
  intro U hr l
  obtain ⟨h₁, h₂, h₃⟩ := hU U hr l (by rintro i ⟨_, _⟩ rfl; rfl)
  exact ⟨h₁, h₂, fun k α => h₃ k α
    ⟨(U.mutate k).x k, Set.mem_biUnion (hr.tail ⟨k, rfl⟩) ⟨k, rfl⟩⟩ rfl⟩

/-- If the surface is not closed with one marked point, the variables are in bijection with all
tagged arcs, and the exchange graph is the graph of flips of all tagged triangulations. -/
theorem IsClusterArcCorrespondence.exists_iso
    {φ : {z : F // z ∈ S₀.clusterVariables} → TaggedArc (𝓡∂ 2) M}
    (h : IsClusterArcCorrespondence T S₀ φ) (hM : ¬ ((𝓡∂ 2).boundary S = ∅ ∧ M.card = 1)) :
    Function.Bijective φ ∧ ∃ ψ : S₀.exchangeGraph ≃g taggedFlipGraph (𝓡∂ 2) M,
      ∀ C, (ψ C).1 = φ '' SemifieldSeed.SeedClass.cluster C := by
  have hφ : Function.Surjective φ := fun α => by
    obtain ⟨z, -, hz⟩ := h.bijOn.surjOn (show α ∈ {α | _} from fun h h' => absurd ⟨h, h'⟩ hM)
    exact ⟨z, hz⟩
  obtain ⟨ψ, hψ⟩ := h.exists_exchangeGraph_iso
  exact ⟨⟨injOn_univ.1 h.bijOn.injOn, hφ⟩, ψ.trans
    ⟨Equiv.subtypeUnivEquiv fun Δ α _ => hφ α, Iff.rfl⟩, hψ⟩

/-- Only seeds with a skew-symmetric matrix with entries from `-2` to `2` have a correspondence. -/
theorem IsClusterArcCorrespondence.matrix
    {φ : {z : F // z ∈ S₀.clusterVariables} → TaggedArc (𝓡∂ 2) M}
    (h : IsClusterArcCorrespondence T S₀ φ) (i j : Fin n) :
    S₀.B j i = -S₀.B i j ∧ |S₀.B i j| ≤ 2 := by
  obtain ⟨o, -, -, R, hR⟩ := h.isBordered
  rw [← hR]
  exact ⟨Surface.SkewAdjacencySanity.signedAdjacency_skew R.triangulation _ _,
    Surface.SkewAdjacencySanity.abs_signedAdjacency_le_two R.triangulation _ _⟩

end Setting

namespace DigonTest

open Manifold DigonModel

/-- Only the loop encloses an arc, and it encloses the radius. -/
theorem encloses_iff (i r : Fin 2) :
    (∃ p, (arcs i).IsEnclosingLoop (arcs r) p) ↔ i = 1 ∧ r = 0 := by
  constructor
  · rintro ⟨p, h⟩
    fin_cases i <;> fin_cases r
    · exact absurd rfl h.ne
    · exact absurd h.cutsOut not_cutsOut_spoke'
    · exact ⟨rfl, rfl⟩
    · exact absurd rfl h.ne
  · rintro ⟨rfl, rfl⟩
    exact ⟨centre, isEnclosingLoop_loop⟩

/-- The radius stands for itself, plain, and the loop for the radius notched at the puncture. -/
theorem isTaggedVersion_pair : ∀ i, IsTaggedVersion arcs i (pair i) := by
  intro i
  fin_cases i
  · exact Or.inr ⟨not_cutsOut_spoke', rfl, rfl⟩
  · exact Or.inl ⟨arcs 0, centre, isEnclosingLoop_loop, rfl, rfl⟩

/-- The plain radius is not the tagged version of the loop, and the notched one is not that of the
radius. -/
theorem not_isTaggedVersion_swap :
    ¬ IsTaggedVersion arcs 1 (pair 0) ∧ ¬ IsTaggedVersion arcs 0 (pair 1) := by
  refine ⟨?_, ?_⟩
  · rintro (⟨r, p, -, -, h⟩ | ⟨h, -, -⟩)
    · exact Set.singleton_ne_empty p (h.symm.trans rfl)
    · exact h isEnclosingLoop_loop.cutsOut
  · rintro (⟨r, p, h, -, -⟩ | ⟨-, -, h⟩)
    · exact not_cutsOut_spoke' h.cutsOut
    · exact Set.singleton_ne_empty centre h

/-- The loop stands for a notched tagged arc. -/
theorem loop_version_notched : ∀ α, IsTaggedVersion arcs 1 α → α.notched ≠ ∅ := by
  rintro α (⟨r, p, -, -, h⟩ | ⟨h, -, -⟩) he
  · exact Set.singleton_ne_empty p (h.symm.trans he)
  · exact h isEnclosingLoop_loop.cutsOut

/-- The loop of the digon has one tagged version, the radius notched at the puncture. -/
theorem isTaggedVersion_loop_iff : ∀ α, IsTaggedVersion arcs 1 α ↔ α = pair 1 := fun α =>
  ⟨fun h => eq_of_isTaggedVersion realisation (by simp [realisation]) arcs h
    (isTaggedVersion_pair 1), fun h => h ▸ isTaggedVersion_pair 1⟩

/-- The tagged version depends on the loop alone: the loop without its radius still stands for
the radius notched at the puncture, and not for any plain arc. -/
theorem isTaggedVersion_loop_alone :
    IsTaggedVersion (fun _ : Fin 1 => arcs 1) 0 (pair 1) ∧
      ∀ α, IsTaggedVersion (fun _ : Fin 1 => arcs 1) 0 α → α.notched ≠ ∅ := by
  refine ⟨Or.inl ⟨arcs 0, centre, isEnclosingLoop_loop, rfl, rfl⟩, ?_⟩
  rintro α (⟨r, p, -, -, h⟩ | ⟨h, -, -⟩) he
  · exact Set.singleton_ne_empty p (h.symm.trans he)
  · exact h isEnclosingLoop_loop.cutsOut

open Classical in
theorem enclosedLabels_arcs (i : Fin 2) :
    enclosedLabels arcs i = if i = 1 then {0} else ∅ := by
  ext r
  simp only [enclosedLabels, Finset.mem_filter, Finset.mem_univ, true_and, encloses_iff]
  split_ifs with h <;> simp [h]

/-- The radius weighs its variable, the loop the product of both variables. -/
theorem arcWeight_digon :
    ∀ x : Fin 2 → ℚ, arcWeight arcs x 0 = x 0 ∧ arcWeight arcs x 1 = x 1 * x 0 := by
  intro x
  simp [arcWeight, enclosedLabels_arcs]

/-- The loop keeps its coefficient; the radius has the quotient by that of the loop. -/
theorem arcCoefficient_digon :
    ∀ y : Fin 2 → TropicalSemifield (Fin 2),
      arcCoefficient arcs y 1 = y 1 ∧ arcCoefficient arcs y 0 = y 0 / y 1 := by
  intro y
  have h1 : Finset.univ.filter (fun l : Fin 2 => (1 : Fin 2) ∈ enclosedLabels arcs l) = ∅ := by
    ext l
    fin_cases l <;> simp [enclosedLabels_arcs]
  have h0 : Finset.univ.filter (fun l : Fin 2 => (0 : Fin 2) ∈ enclosedLabels arcs l) = {1} := by
    ext l
    fin_cases l <;> simp [enclosedLabels_arcs]
  refine ⟨?_, ?_⟩
  · rw [arcCoefficient, h1]
    simp
  · rw [arcCoefficient, h0]
    simp

end DigonTest

namespace SquareExample

open Manifold SquareModel ArcSanity SemifieldSeed

/-- The square cut along one diagonal has one correspondence: `x` is the variable of this diagonal
and `2 / x` that of the other one. -/
theorem square_correspondence [Fact (Module.finrank ℝ (EuclideanSpace ℝ (Fin 2)) = 2)] :
    ∃ φ, IsClusterArcCorrespondence CutSquare.arcs RankOneExample.seed φ ∧
      φ RankOneExample.vx = taggedDiameter 1 ∧ φ RankOneExample.vx' = taggedDiameter 0 ∧
      ∀ ψ, IsClusterArcCorrespondence CutSquare.arcs RankOneExample.seed ψ → ψ = φ := by
  have hB : IsSignedAdjacencyMatrix _ CutSquare.arcs RankOneExample.seed.B :=
    ⟨CutSquare.realisation, CutSquare.seed_B.symm⟩
  obtain ⟨φ, hφ, huniq⟩ := existsUnique_of_bordered CutSquare.isBordered hB
  have hx : φ RankOneExample.vx = taggedDiameter 1 := by
    rcases hφ.isTaggedVersion 0 RankOneExample.vx rfl with ⟨r, p, h, -, -⟩ | ⟨-, ha, -⟩
    · exact absurd h.cutsOut (not_cutsOut _)
    · exact arc_bijective.1 ha
  refine ⟨φ, hφ, hx, (tagged_arcs.1 _).resolve_right fun h => ?_, huniq⟩
  exact RankOneExample.two_div_ne (congrArg Subtype.val
    (hφ.bijOn.injOn (mem_univ _) (mem_univ _) (h.trans hx.symm)))

/-- The seed of rank one has exactly one correspondence on some surface. -/
theorem exists_unique_correspondence : ∃ (S : Type) (_ : TopologicalSpace S)
    (_ : ChartedSpace (EuclideanHalfSpace 2) S) (_ : IsManifold (𝓡∂ 2) 1 S) (_ : T2Space S)
    (_ : CompactSpace S) (_ : ConnectedSpace S)
    (_ : Fact (Module.finrank ℝ (EuclideanSpace ℝ (Fin 2)) = 2)) (M : Finset S)
    (T : Fin 1 → Arc (𝓡∂ 2) M), ∃! φ, IsClusterArcCorrespondence T RankOneExample.seed φ := by
  have := fact_finrank_plane
  obtain ⟨φ, hφ, -, -, huniq⟩ := square_correspondence
  exact ⟨_, _, _, inferInstance, inferInstance, inferInstance, inferInstance, inferInstance, _,
    _, φ, hφ, huniq⟩

/-- Both variables on one diagonal are no correspondence, nor are the diagonals exchanged. -/
theorem square_no_correspondence [Fact (Module.finrank ℝ (EuclideanSpace ℝ (Fin 2)) = 2)] :
    ∀ φ, φ RankOneExample.vx = φ RankOneExample.vx' ∨ φ RankOneExample.vx = taggedDiameter 0 →
      ¬ IsClusterArcCorrespondence CutSquare.arcs RankOneExample.seed φ := by
  rintro φ h hφ
  obtain ⟨ψ, -, hx, hx', huniq⟩ := square_correspondence
  obtain rfl := huniq φ hφ
  rw [hx, hx'] at h
  exact h.elim tagged_arcs.2.1.symm tagged_arcs.2.1.symm

/-- Both diagonals cross and are no triangulation: with them in the place of `T` there is no
correspondence. -/
theorem square_crossing [Fact (Module.finrank ℝ (EuclideanSpace ℝ (Fin 2)) = 2)] :
    ∀ φ, ¬ IsClusterArcCorrespondence diameterArc PentagonSeedExample.seed φ := by
  intro φ h
  obtain ⟨-, -, hT, -⟩ := h.isBordered
  exact not_compatible_diameters (hT.1 (mem_range_self 0) (mem_range_self 1) diameterArc_ne)

/-- A disc without marked points has no arc, and a seed of rank zero has no variable. But this disc
is no bordered surface with marked points, and there is no correspondence. -/
theorem exists_no_marked_points : ∃ (S : Type) (_ : TopologicalSpace S)
    (_ : ChartedSpace (EuclideanHalfSpace 2) S) (_ : IsManifold (𝓡∂ 2) 1 S) (_ : T2Space S)
    (_ : CompactSpace S) (_ : ConnectedSpace S)
    (_ : Fact (Module.finrank ℝ (EuclideanSpace ℝ (Fin 2)) = 2)) (M : Finset S)
    (T : Fin 0 → Arc (𝓡∂ 2) M) (P F : Type) (_ : CoefficientSemifield P) (_ : Field F)
    (_ : Algebra (MonoidAlgebra ℤ P) F) (S₀ : SemifieldSeed P F (Fin 0)),
    IsEmpty (Arc (𝓡∂ 2) M) ∧ ∀ φ, ¬ IsClusterArcCorrespondence T S₀ φ := by
  have := fact_finrank_plane
  have := RankOneExample.isDomain
  let S₀ : SemifieldSeed RankOneExample.P (FractionRing (MonoidAlgebra ℤ RankOneExample.P))
      (Fin 0) :=
    ⟨Fin.elim0, Fin.elim0, 0,
      algebraicIndependent_empty_type_iff.2 (IsFractionRing.injective _ _), by
      refine eq_top_iff.2 fun z _ => ?_
      obtain ⟨a, b, -, rfl⟩ := IsFractionRing.div_surjective
        (A := MonoidAlgebra ℤ RankOneExample.P) z
      exact div_mem (Subfield.subset_closure (Or.inl ⟨a, rfl⟩))
        (Subfield.subset_closure (Or.inl ⟨b, rfl⟩)), ⟨1, fun i => i.elim0, fun i => i.elim0⟩⟩
  refine ⟨SquareModel.Disc, _, _, inferInstance, inferInstance, inferInstance, inferInstance,
    inferInstance, ∅, Fin.elim0, _, _, _, _, _, S₀, ⟨Quot.ind fun C => ?_⟩, fun φ h => ?_⟩
  · obtain ⟨g, hg⟩ := C.2.1
    exact Finset.notMem_empty _ hg.2.2.1
  · obtain ⟨o, hS, -⟩ := h.isBordered
    exact Finset.not_nonempty_empty hS.nonempty

end SquareExample

namespace PentagonTest

open Manifold PentagonModel SemifieldSeed

/-- More than one point of the pentagon is marked. -/
theorem one_lt_card_marked : 1 < PentagonModel.marked.card := by
  classical
  exact lt_of_lt_of_le (by rw [SquareModel.card_marked]; norm_num)
    (Finset.card_le_card (Finset.subset_insert _ _))

/-- The matrix of the cut pentagon. -/
theorem matrix_realisation : PentagonModel.realisation.matrix = !![0, 1; -1, 0] := by
  ext i j
  fin_cases i <;> fin_cases j <;> decide

/-- In the pentagon each arc weighs its variable and keeps its coefficient. -/
theorem pentagon_weights : ∀ (x : Fin 2 → ℚ) (y : Fin 2 → Multiplicative ℤ) (i : Fin 2),
    arcWeight PentagonModel.arcs x i = x i ∧ arcCoefficient PentagonModel.arcs y i = y i :=
  weights_of_no_puncture PentagonModel.realisation fun y hy => by
    refine ((𝓡∂ 2).isInteriorPoint_iff_not_isBoundaryPoint y).1 hy.2 ?_
    have h := hy.1
    simp only [PentagonModel.marked, Finset.mem_insert] at h
    rcases h with rfl | h
    · exact (PentagonModel.toDisc_mem_boundary_iff _).2 (by simp [middle])
    · exact SquareModel.marked_subset_boundary h

/-- The pentagon has one correspondence for the seed of type A₂, of the five variables with all
tagged arcs. -/
theorem pentagon_correspondence [Fact (Module.finrank ℝ (EuclideanSpace ℝ (Fin 2)) = 2)] :
    ∃ φ, IsClusterArcCorrespondence PentagonModel.arcs PentagonSeedExample.seed φ ∧
      Function.Bijective φ ∧
      ∀ ψ, IsClusterArcCorrespondence PentagonModel.arcs PentagonSeedExample.seed ψ → ψ = φ := by
  have hB : IsSignedAdjacencyMatrix (ClosedBall.orientation 2) PentagonModel.arcs
      PentagonSeedExample.seed.B := ⟨PentagonModel.realisation, matrix_realisation⟩
  obtain ⟨φ, hφ, huniq⟩ := existsUnique_of_bordered PentagonModel.isBordered hB
  exact ⟨φ, hφ, (hφ.exists_iso fun h => one_lt_card_marked.ne' h.2).1, huniq⟩

/-- The seeds reached from the seed with zero matrix have the variables `x i` and `2 / x i`. -/
theorem reachable_product {U : SemifieldSeed PentagonSeedExample.P PentagonSeedExample.F (Fin 2)}
    (hU : FurtherTheory.MarkedSurface.productSeed.Reachable U) : U.B = 0 ∧
      ∀ i, U.x i = PentagonSeedExample.seed.x i ∨ U.x i = 2 / PentagonSeedExample.seed.x i := by
  induction hU with
  | refl => exact ⟨rfl, fun i => Or.inl rfl⟩
  | @tail U U' hU hstep ih =>
    obtain ⟨k, rfl⟩ := hstep
    refine ⟨?_, fun i => ?_⟩
    · change matrixMutation id U.B k = 0
      rw [ih.1]
      ext i j
      simp [matrixMutation]
    · rcases eq_or_ne i k with rfl | hik
      · have hx : (U.mutate i).x i = 2 / U.x i := by
          simp [mutate, exchangeVariable, ih.1, PentagonSeedExample.coeff_eq_one,
            one_add_one_eq_two]
        have h0 : U.x i ≠ 0 := U.algebraicIndependent.ne_zero i
        rw [hx]
        refine (ih.2 i).symm.imp (fun h => ?_) fun h => by rw [h]
        rw [h] at h0 ⊢
        exact div_div_cancel₀ (div_ne_zero_iff.1 h0).1
      · rw [show (U.mutate k).x i = U.x i from Function.update_of_ne hik _ _]
        exact ih.2 i

/-- With zero matrix there are four variables, so the pentagon, with its five arcs, has no
correspondence for that seed. -/
theorem pentagon_other_matrix [Fact (Module.finrank ℝ (EuclideanSpace ℝ (Fin 2)) = 2)] :
    ∀ φ, ¬ IsClusterArcCorrespondence PentagonModel.arcs
      FurtherTheory.MarkedSurface.productSeed φ := by
  intro φ h
  classical
  obtain ⟨φ₅, -, h₅, -⟩ := pentagon_correspondence
  have hφ := (h.exists_iso fun h => one_lt_card_marked.ne' h.2).1.2
  have hfour : FurtherTheory.MarkedSurface.productSeed.clusterVariables ⊆
      (Finset.univ.image PentagonSeedExample.seed.x ∪
        Finset.univ.image fun i => 2 / PentagonSeedExample.seed.x i : Finset _) := fun z hz => by
    obtain ⟨U, hU, i, rfl⟩ := mem_iUnion₂.1 hz
    rcases (reachable_product hU).2 i with e | e <;> simp [e]
  have hfive : ∀ i, PentagonSeedExample.var i ∈ PentagonSeedExample.seed.clusterVariables :=
    fun i => by
      obtain ⟨U, hU, hi⟩ := PentagonSeedExample.exists_reachable_isAt i
      exact mem_biUnion hU (hi.range_eq.symm ▸ Or.inl rfl)
  choose g hg using hφ
  have hinj : Function.Injective fun i : Fin 5 => (g (φ₅ ⟨_, hfive i⟩)).1 := fun i j hij => by
    have e := congrArg φ (Subtype.ext hij : g (φ₅ ⟨_, hfive i⟩) = g (φ₅ ⟨_, hfive j⟩))
    rw [hg, hg] at e
    exact PentagonSeedExample.var_injective (congrArg Subtype.val (h₅.1 e))
  have h5 : 5 ≤ (Finset.univ.image PentagonSeedExample.seed.x ∪
      Finset.univ.image fun i => 2 / PentagonSeedExample.seed.x i).card := by
    simpa using Finset.card_le_card_of_injOn (s := (Finset.univ : Finset (Fin 5))) _
      (fun i _ => hfour (g (φ₅ ⟨_, hfive i⟩)).2) hinj.injOn
  have h4 := Finset.card_union_le (Finset.univ.image PentagonSeedExample.seed.x)
    (Finset.univ.image fun i => 2 / PentagonSeedExample.seed.x i)
  have h2 : ∀ f : Fin 2 → PentagonSeedExample.F, (Finset.univ.image f).card ≤ 2 := fun f =>
    Finset.card_image_le.trans (by simp)
  have := h2 PentagonSeedExample.seed.x
  have := h2 fun i => 2 / PentagonSeedExample.seed.x i
  omega

end PentagonTest

namespace DigonTest

open Manifold DigonModel
open SquareModel (Disc west east)

/-- The once-punctured digon is a bordered surface and has more than one marked point. -/
theorem isBordered_digon [Fact (Module.finrank ℝ (EuclideanSpace ℝ (Fin 2)) = 2)] :
    IsBordered (ClosedBall.orientation 2) DigonModel.marked ∧ DigonModel.marked.card = 3 := by
  classical
  have hb : ∀ y : Disc, y ∈ (𝓡∂ 2).boundary Disc ↔ y.val 0 ^ 2 + y.val 1 ^ 2 = 1 :=
    SquareModel.mem_boundary_iff
  have hc : centre ∉ (𝓡∂ 2).boundary Disc := fun h => by
    have := (hb _).1 h
    norm_num [centre] at this
  have hw : west ∈ (𝓡∂ 2).boundary Disc := (hb _).2 (by norm_num [west])
  have he : east ∈ (𝓡∂ 2).boundary Disc := (hb _).2 (by norm_num [east])
  have hne : west ≠ east := fun h => by
    have := congrArg (fun y : Disc => y.val 0) h
    norm_num [west, east] at this
  have hcard : DigonModel.marked.card = 3 := by
    rw [marked, Finset.card_insert_of_notMem, Finset.card_pair hne]
    rintro h
    rcases Finset.mem_insert.1 h with h | h
    · exact hc (h ▸ hw)
    · exact hc (Finset.mem_singleton.1 h ▸ he)
  have hbd : (DigonModel.marked : Set Disc) ∩ (𝓡∂ 2).boundary Disc = {west, east} := by
    ext y
    simp only [marked, Finset.coe_insert, Finset.coe_singleton, mem_inter_iff, mem_insert_iff,
      mem_singleton_iff]
    constructor
    · rintro ⟨rfl | h, hy⟩
      exacts [absurd hy hc, h]
    · rintro (rfl | rfl) <;> simp [hw, he]
  have hin : (DigonModel.marked : Set Disc) ∩ (𝓡∂ 2).interior Disc ≠ ∅ :=
    Set.Nonempty.ne_empty ⟨centre, by simp [marked],
      ((𝓡∂ 2).isInteriorPoint_iff_not_isBoundaryPoint _).2 hc⟩
  refine ⟨⟨⟨west, by simp [marked]⟩, fun x hx => ⟨west, by simp [marked], ?_⟩,
    fun ⟨e⟩ => ?_, fun _ h => ?_, fun _ _ => ?_, fun _ h => ?_⟩, hcard⟩
  · have hpre : IsPreconnected ((𝓡∂ 2).boundary Disc) := by
      refine ClosedBall.isEmbedding_val.isInducing.isPreconnected_image.1 ?_
      have : ClosedBall.val '' (𝓡∂ 2).boundary Disc = sphere (0 : EuclideanSpace ℝ (Fin 2)) 1 := by
        ext v
        rw [ClosedBall.boundary_eq, mem_sphere_zero_iff_norm]
        exact ⟨by rintro ⟨y, hy, rfl⟩; exact hy, fun h => ⟨ClosedBall.mk v h.le, h, rfl⟩⟩
      rw [this]
      exact isPreconnected_sphere (by rw [← Module.finrank_eq_rank]; simp) 0 1
    exact hpre.subset_connectedComponentIn hx subset_rfl hw
  · exact absurd ⟨Surface.MarkedSquare.squareHomeomorph.trans e⟩
      MarkedModel.not_nonempty_sq_homeomorph_sphere
  · rw [hbd, ncard_pair hne] at h
    omega
  · exact fun h => hin ((ncard_eq_zero (toFinite _)).1 h)
  · rw [hbd, ncard_pair hne] at h
    omega

/-- The self-folded triangle of the digon: the variable of the radius is named by the radius and
that of the loop by the radius notched; the mutation at the radius gives another arc, that does not
cross it and is notched at the puncture, and the variables are in bijection with the tagged arcs. -/
theorem digon_correspondence [Fact (Module.finrank ℝ (EuclideanSpace ℝ (Fin 2)) = 2)] :
    ∃ φ, IsClusterArcCorrespondence DigonModel.arcs FurtherTheory.MarkedSurface.productSeed φ ∧
      Function.Bijective φ ∧
      (∀ i z, z.1 = FurtherTheory.MarkedSurface.productSeed.x i → φ z = pair i) ∧
      ∀ z, z.1 = 2 / FurtherTheory.MarkedSurface.productSeed.x 0 →
        (φ z).arc ≠ DigonModel.arcs 0 ∧ (φ z).arc.Compatible (DigonModel.arcs 0) ∧
          (φ z).notched = {centre} := by
  have hB : IsSignedAdjacencyMatrix (ClosedBall.orientation 2) DigonModel.arcs
      FurtherTheory.MarkedSurface.productSeed.B :=
    ⟨DigonModel.realisation, by ext i j; fin_cases i <;> fin_cases j <;> decide⟩
  obtain ⟨φ, hφ, -⟩ := existsUnique_of_bordered isBordered_digon.1 hB
  obtain ⟨-, hflip⟩ := (correspondence_iff_flips isBordered_digon.1 hB φ).1 hφ
  have hinit : ∀ i z, z.1 = FurtherTheory.MarkedSurface.productSeed.x i → φ z = pair i :=
    fun i z hz => eq_of_isTaggedVersion realisation (by simp [realisation]) arcs
      (hφ.isTaggedVersion i z hz) (isTaggedVersion_pair i)
  refine ⟨φ, hφ, (hφ.exists_iso fun h => by rw [isBordered_digon.2] at h; omega).1, hinit,
    fun z hz => ?_⟩
  have hsub : (φ z).notched ⊆ {centre} := fun y hy => by
    obtain ⟨hy, hi⟩ := (φ z).notched_subset hy |>.2
    rw [((𝓡∂ 2).isInteriorPoint_iff_not_isBoundaryPoint y)] at hi
    simp only [DigonModel.marked, Finset.mem_insert, Finset.mem_singleton] at hy
    rcases hy with rfl | rfl | rfl
    · rfl
    · exact absurd ((SquareModel.mem_boundary_iff west).2 (by norm_num [west])) hi
    · exact absurd ((SquareModel.mem_boundary_iff east).2 (by norm_num [east])) hi
  obtain ⟨hnot, htri⟩ := hflip FurtherTheory.MarkedSurface.productSeed Relation.ReflTransGen.refl 0
  have hz' : φ z = φ ⟨(FurtherTheory.MarkedSurface.productSeed.mutate 0).x 0,
      Set.mem_biUnion (Relation.ReflTransGen.refl.tail ⟨0, rfl⟩) ⟨0, rfl⟩⟩ :=
    congrArg φ (Subtype.ext (hz.trans (FurtherTheory.MarkedSurface.productSeed_mutate 0).symm))
  rw [← hz'] at hnot
  simp only [← hz'] at htri
  have hmem : ∀ i, pair i ∈ φ '' {w | w.1 ∈ range FurtherTheory.MarkedSurface.productSeed.x} :=
    fun i => ⟨⟨_, Set.mem_biUnion Relation.ReflTransGen.refl ⟨i, rfl⟩⟩, ⟨i, rfl⟩, hinit i _ rfl⟩
  have harc : (φ z).arc ≠ DigonModel.arcs 0 := fun ha => by
    rcases Set.subset_singleton_iff_eq.1 hsub with h | h
    · exact hnot (Set.mem_of_eq_of_mem (TaggedArc.ext ha h) (hmem 0))
    · exact hnot (Set.mem_of_eq_of_mem (TaggedArc.ext ha h) (hmem 1))
  -- all four tagged arcs end at the puncture
  obtain ⟨p, n, a, a', V, hpn, haa, -, -, -, hn, ha', hV, h0, h1, h2, h3, -⟩ :=
    exists_taggedFlipGraph_cycle
  have hnc : centre ∈ n.arc.ends := (n.notched_subset (hn ▸ rfl)).1
  have hac : centre ∈ a'.arc.ends := (a'.notched_subset (ha' ▸ rfl)).1
  obtain ⟨i, hi⟩ := hV.2 ⟨_, htri⟩
  have hzi : φ z ∈ (V i).1 := by rw [hi]; exact Or.inl rfl
  have hends : ∀ x, x = p ∨ x = n ∨ x = a ∨ x = a' → centre ∈ x.arc.ends := by
    rintro x (rfl | rfl | rfl | rfl)
    exacts [hpn ▸ hnc, hnc, haa ▸ hac, hac]
  have hc : centre ∈ (φ z).arc.ends := by
    refine hends _ ?_
    rcases (show i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 by omega) with rfl | rfl | rfl | rfl
    · rw [h0] at hzi; exact hzi.elim Or.inl fun e => Or.inr (Or.inl e)
    · rw [h1] at hzi; exact hzi.elim Or.inl fun e => Or.inr (Or.inr (Or.inl e))
    · rw [h2] at hzi; exact hzi.elim (fun e => Or.inr (Or.inr (Or.inl e)))
        fun e => Or.inr (Or.inr (Or.inr e))
    · rw [h3] at hzi; exact hzi.elim (fun e => Or.inr (Or.inl e))
        fun e => Or.inr (Or.inr (Or.inr e))
  have h10 : pair 1 ≠ φ ⟨_, Set.mem_biUnion Relation.ReflTransGen.refl ⟨0, rfl⟩⟩ := by
    rw [hinit 0 _ rfl]
    exact fun e => Set.singleton_ne_empty centre (congrArg TaggedArc.notched e)
  have hne : φ z ≠ pair 1 := fun e => hnot (e ▸ hmem 1)
  have hcomp := htri.1 (Or.inl rfl) (Or.inr ⟨hmem 1, h10⟩) hne
  have hc1 : centre ∈ (pair 1).arc.ends := ((pair 1).notched_subset rfl).1
  refine ⟨harc, hcomp.1, hsub.antisymm (singleton_subset_iff.2 ?_)⟩
  exact (hcomp.2.1 harc centre hc hc1).2 rfl

/-- There are a surface, an ideal triangulation with a loop around a puncture and a correspondence
that names the variable of the loop by the arc inside, notched. -/
theorem exists_self_folded : ∃ (S : Type) (_ : TopologicalSpace S)
    (_ : ChartedSpace (EuclideanHalfSpace 2) S) (_ : IsManifold (𝓡∂ 2) 1 S) (_ : T2Space S)
    (_ : CompactSpace S) (_ : ConnectedSpace S)
    (_ : Fact (Module.finrank ℝ (EuclideanSpace ℝ (Fin 2)) = 2)) (M : Finset S)
    (T : Fin 2 → Arc (𝓡∂ 2) M) (φ : {z : SemifieldSeed.PentagonSeedExample.F //
      z ∈ FurtherTheory.MarkedSurface.productSeed.clusterVariables} → TaggedArc (𝓡∂ 2) M),
      IsClusterArcCorrespondence T FurtherTheory.MarkedSurface.productSeed φ ∧
        (T 1).CutsOutOncePuncturedMonogon ∧
        ∀ z, z.1 = FurtherTheory.MarkedSurface.productSeed.x 1 →
          (φ z).arc = T 0 ∧ (φ z).notched ≠ ∅ := by
  have := fact_finrank_plane
  obtain ⟨φ, hφ, -, hinit, -⟩ := digon_correspondence
  refine ⟨_, _, _, inferInstance, inferInstance, inferInstance, inferInstance, inferInstance, _,
    _, φ, hφ, isEnclosingLoop_loop.cutsOut, fun z hz => ?_⟩
  rw [hinit 1 z hz]
  exact ⟨rfl, singleton_ne_empty _⟩

open Classical in
/-- On some surface two labels are compatible as arcs, though not with their tags, and their
variables lie in no common cluster. -/
theorem exists_incompatible_tags : ∃ (S : Type) (_ : TopologicalSpace S)
    (_ : ChartedSpace (EuclideanHalfSpace 2) S) (_ : IsManifold (𝓡∂ 2) 1 S) (_ : T2Space S)
    (_ : CompactSpace S) (_ : ConnectedSpace S)
    (_ : Fact (Module.finrank ℝ (EuclideanSpace ℝ (Fin 2)) = 2)) (M : Finset S)
    (T : Fin 2 → Arc (𝓡∂ 2) M) (φ : {z : SemifieldSeed.PentagonSeedExample.F //
      z ∈ FurtherTheory.MarkedSurface.productSeed.clusterVariables} → TaggedArc (𝓡∂ 2) M), ∃ z w,
      IsClusterArcCorrespondence T FurtherTheory.MarkedSurface.productSeed φ ∧
        (φ z).arc.Compatible (φ w).arc ∧
        {z, w} ∉ FurtherTheory.MarkedSurface.productSeed.clusterComplex := by
  have := fact_finrank_plane
  obtain ⟨φ, hφ, -, hinit, hflip⟩ := digon_correspondence
  let w : {z // z ∈ FurtherTheory.MarkedSurface.productSeed.clusterVariables} :=
    ⟨_, mem_biUnion Relation.ReflTransGen.refl ⟨0, rfl⟩⟩
  let z : {z // z ∈ FurtherTheory.MarkedSurface.productSeed.clusterVariables} :=
    ⟨_, mem_biUnion (Relation.ReflTransGen.refl.tail ⟨0, rfl⟩) ⟨0, rfl⟩⟩
  have hw : φ w = pair 0 := hinit 0 w rfl
  obtain ⟨hne, hcomp, hn⟩ := hflip z (FurtherTheory.MarkedSurface.productSeed_mutate 0)
  have harc : (φ w).arc = DigonModel.arcs 0 := congrArg TaggedArc.arc hw
  refine ⟨_, _, _, inferInstance, inferInstance, inferInstance, inferInstance, inferInstance, _,
    _, φ, z, w, hφ, harc ▸ hcomp, fun h => ?_⟩
  obtain ⟨-, hpair⟩ := (hφ.mem_clusterComplex_iff _).1 h
  have hzw := hpair (Finset.mem_image_of_mem φ (Finset.mem_insert_self z {w}))
    (Finset.mem_image_of_mem φ (Finset.mem_insert_of_mem (Finset.mem_singleton_self w)))
    fun e => hne ((congrArg TaggedArc.arc e).trans harc)
  have hc : centre ∈ (φ w).notched := (hzw.2.1 (harc ▸ hne) centre
    ((φ z).notched_subset (hn ▸ rfl)).1 (harc ▸ ((pair 1).notched_subset rfl).1)).1 (hn ▸ rfl)
  rw [hw] at hc
  exact hc

end DigonTest

namespace HalfPlaneExample

attribute [local instance] t2Space

/-- Of the arcs `p q` and the loop at `p` around `q`, only the loop encloses, and the arc only. -/
theorem halfPlane_encloses_iff (i r : Fin 2) :
    (∃ b, (![pq, pp] i).IsEnclosingLoop (![pq, pp] r) b) ↔ i = 1 ∧ r = 0 := by
  constructor
  · rintro ⟨b, h⟩
    fin_cases i <;> fin_cases r
    · exact absurd rfl h.ne
    · obtain ⟨-, C, C', hC, -, e, he, hcirc, -, -⟩ := h
      exact (no_embedded_circle p_ne_q ends_pq hC he hcirc).elim
    · exact ⟨rfl, rfl⟩
    · exact absurd rfl h.ne
  · rintro ⟨rfl, rfl⟩
    exact ⟨q, pp_isEnclosingLoop⟩

/-- The loop around `q` stands for the arc `p q` notched. -/
theorem halfPlane_loop_version : ∀ α : TaggedArc (𝓡∂ 2) M,
    IsTaggedVersion ![pq, pp] 1 α → α.notched ≠ ∅ := by
  rintro α (⟨r, b, -, -, h⟩ | ⟨h, -, -⟩) he
  · exact Set.singleton_ne_empty b (h.symm.trans he)
  · exact h pp_isEnclosingLoop.cutsOut

/-- The loop alone, without the arc that it encloses, still has a tagged version: `p q` notched
at `q`. -/
theorem halfPlane_loop_alone :
    ∃ α : TaggedArc (𝓡∂ 2) M, IsTaggedVersion (fun _ : Fin 1 => pp) 0 α :=
  ⟨taggedPQ {q} (Set.singleton_subset_iff.2 (Or.inr rfl)),
    Or.inl ⟨pq, q, pp_isEnclosingLoop, rfl, rfl⟩⟩

/-- An arc notched at the puncture is the version of the loop only if it is the arc inside: `q r`,
notched at `q`, leaves the monogon and is none. -/
theorem halfPlane_loop_version_arc : ¬ IsTaggedVersion ![pq, pp] 1 qrNotched := by
  rintro (⟨a, b, hl, ha, hn⟩ | ⟨-, -, hn⟩)
  · obtain rfl : qr = a := ha
    obtain rfl : q = b := singleton_eq_singleton_iff.1 hn
    have hr : r ∈ qr.ends := by simp [ends_qr]
    rcases hl.ends_subset hr with h | h
    · exact q_ne_r h.symm
    · exact p_ne_r (mem_singleton_iff.1 (ends_pp ▸ h)).symm
  · exact singleton_ne_empty q hn

/-- The loop weighs the product of both variables. -/
theorem halfPlane_arcWeight : ∀ x : Fin 2 → ℚ, arcWeight ![pq, pp] x 1 = x 1 * x 0 := by
  classical
  intro x
  have h : enclosedLabels ![pq, pp] 1 = {0} := by
    ext r
    rw [enclosedLabels, Finset.mem_filter, halfPlane_encloses_iff]
    simp
  rw [arcWeight, h, Finset.prod_singleton]

/-- The radius has the quotient of its coefficient by that of the loop. -/
theorem halfPlane_arcCoefficient : ∀ y : Fin 2 → Multiplicative ℤ,
    arcCoefficient ![pq, pp] y 0 = y 0 / y 1 := by
  classical
  intro y
  have h : Finset.univ.filter (fun l : Fin 2 => 0 ∈ enclosedLabels ![pq, pp] l) = {1} := by
    ext l
    simp [enclosedLabels, halfPlane_encloses_iff]
  rw [arcCoefficient, h, Finset.prod_singleton]

/-- An arc from the base of the loop to a puncture outside is not enclosed: the loop weighs only the
product of its variable and that of the arc inside, and the arc outside keeps its coefficient. -/
theorem halfPlane_weights_outside : ∀ (x : Fin 3 → ℚ) (y : Fin 3 → Multiplicative ℤ),
    arcWeight ![pq, pp, pr] x 1 = x 1 * x 0 ∧ arcCoefficient ![pq, pp, pr] y 2 = y 2 := by
  classical
  have h : ∀ i j : Fin 3, (∃ b, (![pq, pp, pr] i).IsEnclosingLoop (![pq, pp, pr] j) b) ↔
      i = 1 ∧ j = 0 := by
    intro i j
    constructor
    · rintro ⟨b, hb⟩
      fin_cases i
      · obtain ⟨-, _, _, hC, -, e, he, hcirc, -, -⟩ := hb
        exact (no_embedded_circle p_ne_q ends_pq hC he hcirc).elim
      · fin_cases j
        · exact ⟨rfl, rfl⟩
        · exact absurd rfl hb.ne
        · obtain rfl := FurtherTheory.MarkedSurface.eq_of_isEnclosingLoop hb
          have : q ∈ pr.ends := hb.1
          simp [ends_pr, p_ne_q.symm, q_ne_r] at this
      · obtain ⟨-, _, _, hC, -, e, he, hcirc, -, -⟩ := hb
        exact (no_embedded_circle p_ne_r ends_pr hC he hcirc).elim
    · rintro ⟨rfl, rfl⟩
      exact ⟨q, pp_isEnclosingLoop⟩
  intro x y
  have h1 : enclosedLabels ![pq, pp, pr] 1 = {0} := by
    ext j
    rw [enclosedLabels, Finset.mem_filter, h]
    simp
  have h2 : Finset.univ.filter (fun l : Fin 3 => 2 ∈ enclosedLabels ![pq, pp, pr] l) = ∅ := by
    refine Finset.filter_eq_empty_iff.2 fun l _ hl => ?_
    rw [enclosedLabels, Finset.mem_filter, h] at hl
    exact absurd hl.2.2 (by decide)
  rw [arcWeight, h1, Finset.prod_singleton, arcCoefficient, h2, Finset.prod_empty, div_one]
  exact ⟨rfl, rfl⟩

end HalfPlaneExample

end MarkedSurface

end
