/-
Realisations of triangulations by arcs and triangulations on a Farey set.
-/
import Canon.Lemmas.FareySet.ArcMatrix
import Canon.Lemmas.FareySet.LiesOverFaces
import Canon.Lemmas.FareySet.PositiveFaces
import Canon.Lemmas.MarkedSurface.ArcCurve.EdgeCompare
import Canon.Lemmas.MarkedSurface.TaggedArc.ArcDictionary
import Canon.MarkedSurface.TaggedArc.Realisation

/-!
# The triangles cut out by arcs, in the universal cover

Let a positively oriented triangulation of a surface without its marked points have a lift to a
Farey set. The triangles of every triangulation on this Farey set are then positively oriented,
so every ideal triangulation by arcs has a realisation. Conversely the triangles of every
realisation lift to triangles with counterclockwise cusps, so that the triangulation on the Farey
set with the same arcs lies over them, and the signed adjacency matrix is the matrix of the
orbits of the arcs.

## Main definitions and results

* `MarkedSurface.IsPositiveLift o T`; `IsPositiveLift.isPositiveFaceMap`.
* `MarkedSurface.IsPositiveLift.exists_realisation`.
* `MarkedSurface.IsPositiveLift.isArcMatrix_realisation`,
  `MarkedSurface.IsPositiveLift.isSignedAdjacencyMatrix_iff`.
* `MarkedSurface.IsPositiveLift.not_isLoopAround_of_not_isFolded`.
-/

open Filter Topology Set Relation
open scoped Manifold

namespace MarkedSurface

variable {S : Type*} [TopologicalSpace S] [ChartedSpace (EuclideanHalfSpace 2) S]
  [T2Space S] [CompactSpace S] [IsManifold (𝓡∂ 2) 1 S]
  {M : Finset S} {G C E ι : Type*}
  [Group G] [CircularOrder C] [MulAction G C] [TopologicalSpace E] [MulAction G E]
  [SimplyConnectedSpace E] {p : E → {x : S // x ∉ (↑M : Set S)}} {cusp : C → Filter E}

/-- The triangulation `T` on the Farey set lifts one whose triangles are positively oriented. -/
def IsPositiveLift (o : Manifold.Orientation (𝓡∂ 2) S)
    (T : FareySet.IdealTriangulation G p cusp ι) : Prop :=
  ∃ (n : ℕ) (T₀ : Surface.IdealTriangulation {x : S // x ∉ (↑M : Set S)} (Fin n) ι)
    (π : C × C × C → Fin n × Fin 3),
    FareySet.IdealTriangulation.IsCornerMap G T.label T₀.side π ∧
      FareySet.HasFaceLifts p cusp T.label T₀ π ∧
      ∀ f, IsPositiveFaceMap o fun x => (T₀.faceMap f x).1

variable {o : Manifold.Orientation (𝓡∂ 2) S} {T : FareySet.IdealTriangulation G p cusp ι}

omit [T2Space S] [CompactSpace S] in
/-- The triangles of every triangulation on the Farey set are positively oriented. -/
theorem IsPositiveLift.isPositiveFaceMap (hT : IsPositiveLift o T)
    (U : FareySet.IdealTriangulation G p cusp ι) {n : ℕ}
    {T₁ : Surface.IdealTriangulation {x : S // x ∉ (↑M : Set S)} (Fin n) ι}
    {π : C × C × C → Fin n × Fin 3}
    (hπ : FareySet.IdealTriangulation.IsCornerMap G U.label T₁.side π)
    (hL : FareySet.HasFaceLifts p cusp U.label T₁ π) (f : Fin n) :
    IsPositiveFaceMap o fun x => (T₁.faceMap f x).1 := by
  obtain ⟨m, T₀, π₀, hπ₀, hL₀, hpos⟩ := hT
  exact T.isPositiveFaceMap_of_hasFaceLifts hπ₀ hL₀ hpos hπ hL f

/-- An ideal triangulation by arcs is realised by the triangles under the triangulation on the
Farey set with the same arcs. -/
theorem IsPositiveLift.exists_realisation (hT : IsPositiveLift o T) {κ : Type*}
    {A : κ → Arc (𝓡∂ 2) M} (hinj : Function.Injective A)
    (hA : IsIdealTriangulation (range A)) : Nonempty (Realisation o A) := by
  classical
  have := T.isFareyAction
  obtain ⟨U, -, hU⟩ := exists_arcs_eq_image_arcOrbit T hA
  obtain ⟨n, T₁, π, hπ, hL⟩ := exists_surface_hasFaceLifts U
  -- the label of the arc of an inner edge
  have hex : ∀ i : {i // U.IsInnerEdge i}, ∃ a,
      (A a).IsRepresentative (closure (Subtype.val '' T₁.edgeSet i.1)) := fun ⟨i, hi⟩ => by
    obtain ⟨s, hs⟩ := U.exists_label_eq i
    obtain ⟨hin, hsim, horb⟩ := arcOrbit_edge T U hπ hL hi hs
    have hmem : FareySet.ArcOrbit.mk s hin hsim ∈ U.arcs :=
      U.mk_mem_arcs_iff.2 (U.isEdge_of_label_eq_some hs)
    rw [hU] at hmem
    obtain ⟨_, ⟨a, rfl⟩, ha⟩ := hmem
    exact ⟨a, isRepresentative_closure_edgeSet_of_arcOrbit T U hπ hL ha hs⟩
  choose lab hlab using hex
  have hbij : Function.Bijective lab := by
    refine ⟨fun ⟨i, hi⟩ ⟨j, hj⟩ he => ?_, fun a => ?_⟩
    · obtain ⟨hX, e₁⟩ := hlab ⟨i, hi⟩
      obtain ⟨hY, e₂⟩ := hlab ⟨j, hj⟩
      obtain ⟨s, hs⟩ := U.exists_label_eq i
      obtain ⟨t, ht⟩ := U.exists_label_eq j
      obtain ⟨_, _, o₁⟩ := arcOrbit_edge T U hπ hL hi hs
      obtain ⟨_, _, o₂⟩ := arcOrbit_edge T U hπ hL hj ht
      rw [e₁, he, ← e₂, o₂] at o₁
      obtain ⟨g, rfl⟩ := FareySet.ArcOrbit.mk_eq_mk_iff.mp o₁
      rw [U.label_smul, ht] at hs
      exact Subtype.ext (Option.some_injective _ hs).symm
    · obtain ⟨s, hin, hsim, ha⟩ := (arcOrbit T (A a)).exists_mk
      have hmem : FareySet.ArcOrbit.mk s hin hsim ∈ U.arcs := by
        rw [hU, ha]
        exact mem_image_of_mem _ (mem_range_self a)
      obtain ⟨i, hs⟩ := U.isEdge_iff_exists.1 (U.mk_mem_arcs_iff.1 hmem)
      have hi : U.IsInnerEdge i := (U.isInnerPair_iff hs).1 hin
      obtain ⟨hX, e₁⟩ := isRepresentative_closure_edgeSet_of_arcOrbit T U hπ hL ha.symm hs
      obtain ⟨hY, e₂⟩ := hlab ⟨i, hi⟩
      exact ⟨⟨i, hi⟩, hinj (e₂.symm.trans e₁)⟩
  have := U.finite_index
  obtain ⟨r, ⟨φ⟩⟩ := Finite.exists_equiv_fin {i // ¬ U.IsInnerEdge i}
  let ψ : ι ≃ κ ⊕ Fin r :=
    (Equiv.sumCompl fun i => U.IsInnerEdge i).symm.trans
      ((Equiv.ofBijective lab hbij).sumCongr φ)
  have hψ : ∀ i, (ψ i).isRight ↔ ¬ U.IsInnerEdge i := fun i => by
    by_cases hi : U.IsInnerEdge i
    · simp [ψ, Equiv.sumCompl_symm_apply_of_pos, hi]
    · simp [ψ, Equiv.sumCompl_symm_apply_of_neg, hi]
  refine ⟨{ faceCount := n
            segmentCount := r
            triangulation := T₁.relabel ψ
            isBoundaryEdge_iff := fun e => ?_
            isRepresentative := fun a => ?_
            positive := fun f => hT.isPositiveFaceMap U hπ hL f }⟩
  · obtain ⟨i, rfl⟩ := ψ.surjective e
    rw [hψ, ← isBoundaryEdge_iff_not_isInnerEdge U hπ]
    simp only [Surface.IdealTriangulation.IsBoundaryEdge, Surface.IdealTriangulation.relabel_side,
      EmbeddingLike.apply_eq_iff_eq]
  · obtain ⟨⟨i, hi⟩, rfl⟩ := hbij.2 a
    have he : ψ i = Sum.inl (lab ⟨i, hi⟩) := by
      simp [ψ, Equiv.sumCompl_symm_apply_of_pos, hi]
    rw [← he]
    simp only [show ∀ e, (T₁.relabel ψ).edgeSet (ψ e) = T₁.edgeSet e from
      T₁.relabel_edgeSet ψ]
    exact hlab ⟨i, hi⟩

omit [IsManifold (𝓡∂ 2) 1 S] [CircularOrder C] [SimplyConnectedSpace E] in
/-- The pair of cusps of a lifted side on an interior edge is a pair of cusps of that edge with
its ends added. -/
theorem hasCuspPair_closure_edgeSet_of_lift {F ι' : Type*}
    {T₁ : Surface.IdealTriangulation {x : S // x ∉ (↑M : Set S)} F ι'} {f : F} {k : Fin 3}
    (hb : ¬ T₁.IsBoundaryEdge (T₁.side f k)) {L : Surface.idealTriangle → E} {v : Fin 3 → C}
    (hLc : Continuous L) (hLp : ∀ z, p (L z) = T₁.faceMap f z)
    (hv : ∀ k, Tendsto L (FareySet.IdealTriangulation.vertexFilter k) (cusp (v k))) :
    HasCuspPair p cusp (closure (Subtype.val '' T₁.edgeSet (T₁.side f k)))
      s(v k, v (k + 1)) := by
  obtain ⟨γ, hγ, hr, h0, h1, hinj, hγu⟩ := T₁.exists_path_closure_edgeArc M.finite_toSet f k
  have hint : ∀ t, t ≠ 0 → t ≠ 1 → γ t ∉ M ∧ γ t ∉ (𝓡∂ 2).boundary S := by
    intro t n0 n1
    rw [hγu t n0 n1]
    exact ⟨(FareySet.edgeArc T₁ f k _).2, T₁.notMem_boundary_of_mem_edgeSet M.finite_toSet hb
      (FareySet.range_edgeArc T₁ f k ▸ mem_range_self _)⟩
  obtain ⟨l0, l1⟩ := FareySet.IdealTriangulation.tendsto_comp_sideArc (cusp := cusp) hv k
  refine ⟨γ, hγ, hr, h0, h1, hinj, hint, _, _, _,
    ⟨hLc.comp (FareySet.continuous_sideArc k), fun t => ?_, l0, l1⟩, rfl⟩
  rw [Function.comp_apply, hLp, hγu _ (FareySet.toUnitInterval_ne_zero t)
    (FareySet.toUnitInterval_ne_one t)]
  rfl

omit [IsManifold (𝓡∂ 2) 1 S] in
/-- The pair of cusps of a lifted side on a boundary edge is a lift of the boundary edge of the
triangulation on the Farey set with the same points. -/
theorem exists_label_of_isBoundaryEdge (U : FareySet.IdealTriangulation G p cusp ι) {n : ℕ}
    {T₁ : Surface.IdealTriangulation {x : S // x ∉ (↑M : Set S)} (Fin n) ι}
    {π : C × C × C → Fin n × Fin 3}
    (hπ : FareySet.IdealTriangulation.IsCornerMap G U.label T₁.side π)
    (hL₁ : FareySet.HasFaceLifts p cusp U.label T₁ π) {F ι' : Type*} [Finite ι']
    (T₂ : Surface.IdealTriangulation {x : S // x ∉ (↑M : Set S)} F ι') {f : F} {k : Fin 3}
    (hb : T₂.IsBoundaryEdge (T₂.side f k)) {L : Surface.idealTriangle → E} {v : Fin 3 → C}
    (hLc : Continuous L) (hLp : ∀ z, p (L z) = T₂.faceMap f z)
    (hv : ∀ k, Tendsto L (FareySet.IdealTriangulation.vertexFilter k) (cusp (v k))) :
    ∃ i, U.label s(v k, v (k + 1)) = some i ∧ ¬ U.IsInnerEdge i ∧
      T₁.edgeSet i = T₂.edgeSet (T₂.side f k) := by
  have := U.finite_index
  obtain ⟨i, hi, hie⟩ := T₂.exists_edgeSet_eq_of_isBoundaryEdge M.finite_toSet T₁ hb
  obtain ⟨f', k', rfl⟩ := T₁.side_surjective i
  obtain ⟨x, y, z, hc, hxy⟩ := hπ.surj (f', k')
  obtain ⟨u', hu', hup', ha', hb'⟩ := U.exists_lift_edgeArc hL₁ hc
  rw [hxy] at hup'
  obtain ⟨l0, l1⟩ := FareySet.IdealTriangulation.tendsto_comp_sideArc (cusp := cusp) hv k
  obtain ⟨g, hg⟩ := U.exists_smul_eq_of_range_edgeArc_eq M.finite_toSet
    (T₁ := T₂) (T₂ := T₁) (f := f) (k := k) (f' := f') (k' := k')
    (by rw [FareySet.range_edgeArc, FareySet.range_edgeArc, hie])
    (hLc.comp (FareySet.continuous_sideArc k)) hu' (fun t => hLp _) hup' l0 l1 ha' hb'
  refine ⟨T₁.side f' k', ?_, (isBoundaryEdge_iff_not_isInnerEdge U hπ _).1 hi, hie.symm⟩
  rw [← U.label_smul g, Sym2.map_mk, hg, hπ.label_eq x y z hc, hxy]

/-- The triangulation on the Farey set with the arcs of a realisation lies over its triangles. -/
theorem IsPositiveLift.exists_liesOver (hT : IsPositiveLift o T) {κ : Type*} [DecidableEq κ]
    {A : κ → Arc (𝓡∂ 2) M} (hinj : Function.Injective A) (R : Realisation o A)
    {U : FareySet.IdealTriangulation G p cusp ι} (hU : U.arcs = arcOrbit T '' range A) :
    ∃ lab : κ ⊕ Fin R.segmentCount ≃ ι,
      FareySet.IdealTriangulation.LiesOver G U.label
        (fun f k => lab (R.triangulation.side f k)) ∧
      ∀ a s, Quotient.mk _ s = (arcOrbit T (A a)).1 → U.label s = some (lab (Sum.inl a)) := by
  classical
  have := T.isFareyAction
  have := U.finite_index
  have hU' : ∀ a, arcOrbit T (A a) ∈ U.arcs := fun a =>
    hU ▸ mem_image_of_mem _ (mem_range_self a)
  obtain ⟨n, T₁, π, hπ, hL₁⟩ := exists_surface_hasFaceLifts U
  let R₀ : Surface.IdealTriangulation {x : S // x ∉ (↑M : Set S)} (Fin R.faceCount)
      (κ ⊕ Fin R.segmentCount) := R.triangulation
  have hRb : ∀ e, R₀.IsBoundaryEdge e ↔ e.isRight := R.isBoundaryEdge_iff
  choose L v hLc hLp hv using U.exists_lift_faceMap R₀
  have : Finite (κ ⊕ Fin R.segmentCount) := Finite.of_surjective
    (fun c : Fin R.faceCount × Fin 3 => R₀.side c.1 c.2) fun e => by
      obtain ⟨f, k, h⟩ := R₀.side_surjective e
      exact ⟨(f, k), h⟩
  -- the labels of the two kinds of sides
  have hinl : ∀ f k a, R₀.side f k = Sum.inl a →
      Quotient.mk _ s(v f k, v f (k + 1)) = (arcOrbit T (A a)).1 := by
    intro f k a he
    have hb : ¬ R₀.IsBoundaryEdge (R₀.side f k) := by simp [hRb, he]
    have hp := hasCuspPair_closure_edgeSet_of_lift hb (hLc f) (hLp f) (hv f) (k := k)
    rw [he] at hp
    obtain ⟨_, _, h⟩ := arcOrbit_eq_mk T (R.isRepresentative a) hp
    rw [h]
    rfl
  have hedge : ∀ f k, ∃ i, U.label s(v f k, v f (k + 1)) = some i ∧
      (∀ j, R₀.side f k = Sum.inr j → ¬ U.IsInnerEdge i ∧
        T₁.edgeSet i = R₀.edgeSet (Sum.inr j)) := by
    intro f k
    match he : R₀.side f k with
    | Sum.inl a =>
      obtain ⟨s, hs, hse⟩ := hU' a
      obtain ⟨g, hg⟩ := Quotient.exact (hs.trans (hinl f k a he).symm)
      obtain ⟨i, hi⟩ := U.isEdge_iff_exists.1 hse
      exact ⟨i, by rw [← hg, U.label_smul, hi], by simp⟩
    | Sum.inr j =>
      obtain ⟨i, hi, hn, hie⟩ := exists_label_of_isBoundaryEdge U hπ hL₁ R₀ (k := k)
        (by simp [hRb, he]) (hLc f) (hLp f) (hv f)
      refine ⟨i, hi, fun j' hj' => ?_⟩
      obtain rfl : j = j' := by simpa using hj'
      exact ⟨hn, hie.trans (congrArg _ he)⟩
  choose lb hlb hlbb using hedge
  have hwd : ∀ f k f' k', R₀.side f k = R₀.side f' k' → lb f k = lb f' k' := by
    intro f k f' k' he
    by_cases hne : (f, k) = (f', k')
    · cases hne
      rfl
    obtain ⟨l0, l1⟩ := FareySet.IdealTriangulation.tendsto_comp_sideArc (cusp := cusp) (hv f) k
    obtain ⟨m0, m1⟩ := FareySet.IdealTriangulation.tendsto_comp_sideArc (cusp := cusp) (hv f') k'
    obtain ⟨g, g1, g2⟩ := U.exists_smul_eq_of_side_eq R₀ hne he
      ((hLc f).comp (FareySet.continuous_sideArc k))
      ((hLc f').comp (FareySet.continuous_sideArc k'))
      (fun t => hLp f _) (fun t => hLp f' _) l0 l1 m0 m1
    have h := hlb f' k'
    rw [Sym2.eq_swap, ← g1, ← g2, U.label_smul_mk, hlb] at h
    exact Option.some_injective _ h
  choose F K hFK using R₀.side_surjective
  let lab₀ : κ ⊕ Fin R.segmentCount → ι := fun e => lb (F e) (K e)
  have hlab₀ : ∀ f k, lb f k = lab₀ (R₀.side f k) := fun f k =>
    hwd f k _ _ (hFK _).symm
  have horb : ∀ a s, Quotient.mk _ s = (arcOrbit T (A a)).1 →
      U.label s = some (lab₀ (Sum.inl a)) := fun a s hs => by
    obtain ⟨g, rfl⟩ := Quotient.exact ((hinl _ _ a (hFK _)).trans hs.symm)
    rw [U.label_smul, hlb]
  have hinn : ∀ a, U.IsInnerEdge (lab₀ (Sum.inl a)) := fun a => by
    obtain ⟨s, hi, hsim, hs⟩ := (arcOrbit T (A a)).exists_mk
    exact (U.isInnerPair_iff (horb a s (by rw [← hs]; rfl))).1 hi
  have hbij : Function.Bijective lab₀ := by
    refine ⟨?_, fun i => ?_⟩
    · rintro (a | j) (b | j') he
      · refine congrArg _ (hinj (arcOrbit_injective T (Subtype.ext ?_)))
        rw [← hinl _ _ a (hFK _), ← hinl _ _ b (hFK _)]
        exact Quotient.sound (U.exists_smul_eq _ _ _ (hlb _ _)
          ((hlb _ _).trans (congrArg some he.symm)))
      · exact absurd
          (show U.IsInnerEdge (lb _ _) from Eq.subst (motive := U.IsInnerEdge) he (hinn a))
          (hlbb _ _ j' (hFK _)).1
      · exact absurd
          (show U.IsInnerEdge (lb _ _) from Eq.subst (motive := U.IsInnerEdge) he.symm (hinn b))
          (hlbb _ _ j (hFK _)).1
      · by_contra hne
        obtain ⟨x, hx⟩ := R₀.edgeSet_nonempty (Sum.inr j)
        refine Set.disjoint_left.1 (R₀.edgeSet_disjoint hne) hx ?_
        rw [← (hlbb _ _ j (hFK _)).2] at hx
        rw [← (hlbb _ _ j' (hFK _)).2]
        exact Eq.subst (motive := fun i => x ∈ T₁.edgeSet i) he hx
    · by_cases hi : U.IsInnerEdge i
      · obtain ⟨s, hs⟩ := U.exists_label_eq i
        have hmem : FareySet.ArcOrbit.mk s ((U.isInnerPair_iff hs).2 hi)
            (U.isSimplePair_of_isEdge (U.isEdge_of_label_eq_some hs)) ∈ U.arcs :=
          U.mk_mem_arcs_iff.2 (U.isEdge_of_label_eq_some hs)
        rw [hU] at hmem
        obtain ⟨_, ⟨a, rfl⟩, ha⟩ := hmem
        exact ⟨Sum.inl a, Option.some_injective _
          ((horb a s (congrArg Subtype.val ha).symm).symm.trans hs)⟩
      · have hb := (isBoundaryEdge_iff_not_isInnerEdge U hπ i).2 hi
        obtain ⟨e, he, hee⟩ := T₁.exists_edgeSet_eq_of_isBoundaryEdge M.finite_toSet R₀ hb
        rw [hRb] at he
        obtain ⟨j, rfl⟩ := Sum.isRight_iff.1 he
        refine ⟨Sum.inr j, ?_⟩
        by_contra hne
        obtain ⟨x, hx⟩ := T₁.edgeSet_nonempty i
        refine Set.disjoint_left.1 (T₁.edgeSet_disjoint hne) ?_ hx
        rw [show lab₀ (Sum.inr j) = lb _ _ from rfl, (hlbb _ _ j (hFK _)).2, ← hee]
        exact hx
  have hnd : ∀ f k, v f k ≠ v f (k + 1) := fun f k =>
    (U.isEdge_of_label_eq_some (hlb f k)).ne
  have hsb : ∀ f, sbtw (v f 0) (v f 1) (v f 2) := fun f => by
    obtain ⟨m, T₀, π₀, hπ₀, hL₀, hpos⟩ := hT
    refine (T.isPositiveFaceMap_iff_sbtw hπ₀ hL₀ hpos R₀ (hLc f) (hLp f) ?_ (hv f)).1
      (R.positive f)
    intro i j
    have h0 := hnd f 0
    have h1 := hnd f 1
    have h2 := hnd f 2
    simp only [show (0 : Fin 3) + 1 = 1 from rfl, show (1 : Fin 3) + 1 = 2 from rfl,
      show (2 : Fin 3) + 1 = 0 from rfl] at h0 h1 h2
    fin_cases i <;> fin_cases j <;> simp [h0, h0.symm, h1, h1.symm, h2, h2.symm]
  refine ⟨Equiv.ofBijective lab₀ hbij, ?_, horb⟩
  refine U.liesOver_of_vertices _ v (fun f k => ?_) (fun f k => ?_) (fun f k f' k' hne he => ?_)
    (fun f k hi => ?_) (fun i => ?_)
  · fin_cases k
    · exact hsb f
    · exact (hsb f).cyclic_left
    · exact (hsb f).cyclic_left.cyclic_left
  · rw [hlb, hlab₀]
    rfl
  · obtain ⟨l0, l1⟩ := FareySet.IdealTriangulation.tendsto_comp_sideArc (cusp := cusp) (hv f) k
    obtain ⟨m0, m1⟩ := FareySet.IdealTriangulation.tendsto_comp_sideArc (cusp := cusp) (hv f') k'
    exact U.exists_smul_eq_of_side_eq R₀ hne ((Equiv.injective _) he)
      ((hLc f).comp (FareySet.continuous_sideArc k))
      ((hLc f').comp (FareySet.continuous_sideArc k'))
      (fun t => hLp f _) (fun t => hLp f' _) l0 l1 m0 m1
  · by_contra hno
    simp only [not_exists, not_and] at hno
    have hb : R₀.IsBoundaryEdge (R₀.side f k) := ⟨(f, k), rfl, fun c hc => by
      by_contra hne
      exact hno c hne (congrArg _ hc)⟩
    rw [hRb] at hb
    obtain ⟨j, hj⟩ := Sum.isRight_iff.1 hb
    exact (hlbb f k j hj).1 (by rw [hlab₀]; exact hi)
  · obtain ⟨e, rfl⟩ := hbij.2 i
    exact ⟨F e, K e, congrArg lab₀ (hFK e)⟩

/-- The matrix of a realisation is the matrix of the orbits of its arcs. -/
theorem IsPositiveLift.isArcMatrix_realisation (hT : IsPositiveLift o T) [DecidableEq ι]
    {κ : Type*} [DecidableEq κ] {A : κ → Arc (𝓡∂ 2) M} (hinj : Function.Injective A)
    (hA : IsIdealTriangulation (range A)) (R : Realisation o A) :
    FareySet.IsArcMatrix ι p cusp (fun a => arcOrbit T (A a)) R.matrix := by
  obtain ⟨U, -, hU⟩ := exists_arcs_eq_image_arcOrbit T hA
  obtain ⟨lab, hlies, horb⟩ := hT.exists_liesOver hinj R hU
  refine ⟨U, R.faceCount, _, ⟨fun a => lab (Sum.inl a), fun a b h => by simpa using h⟩, hlies,
    ⟨horb, fun j hj => ?_⟩, ?_⟩
  · obtain ⟨e, rfl⟩ := lab.surjective j
    rcases e with a | r
    · exact ⟨a, rfl⟩
    · refine absurd hj ?_
      rw [hlies.isInnerEdge_iff, not_not]
      simpa [Surface.IdealTriangulation.IsBoundaryEdge] using
        (R.isBoundaryEdge_iff (Sum.inr r)).2 rfl
  · ext a b
    simp only [Realisation.matrix, Matrix.submatrix_apply,
      Surface.IdealTriangulation.signedAdjacency_eq_signedCount]
    exact (Surface.signedCount_comp lab _ _).symm

/-- The signed adjacency matrices of an ideal triangulation by arcs are the matrices of the
orbits of its arcs. -/
theorem IsPositiveLift.isSignedAdjacencyMatrix_iff (hT : IsPositiveLift o T) [DecidableEq ι]
    {κ : Type*} [DecidableEq κ] {A : κ → Arc (𝓡∂ 2) M} (hinj : Function.Injective A)
    (hA : IsIdealTriangulation (range A)) (B : Matrix κ κ ℤ) :
    IsSignedAdjacencyMatrix o A B ↔
      FareySet.IsArcMatrix ι p cusp (fun a => arcOrbit T (A a)) B := by
  refine ⟨fun ⟨R, hR⟩ => hR ▸ hT.isArcMatrix_realisation hinj hA R, fun h => ?_⟩
  obtain ⟨R⟩ := hT.exists_realisation hinj hA
  exact ⟨R, FareySet.IdealTriangulation.isArcMatrix_unique
    (hT.isArcMatrix_realisation hinj hA R) h⟩

/-- An arc that is not folded in a realisation is enclosed by no loop of the triangulation. -/
theorem IsPositiveLift.not_isLoopAround_of_not_isFolded (hT : IsPositiveLift o T) {κ : Type*}
    [DecidableEq κ] {A : κ → Arc (𝓡∂ 2) M} (hinj : Function.Injective A)
    (hA : IsIdealTriangulation (range A)) (R : Realisation o A) {k : κ} (hk : ¬ R.IsFolded k)
    (i : κ) (q : FareySet.CuspOrbit C G) :
    ¬ FareySet.IsLoopAround (arcOrbit T (A i)) (arcOrbit T (A k)) q := by
  rintro ⟨b, u, g, -, hg, -, ha, hl⟩
  obtain ⟨U, -, hU⟩ := exists_arcs_eq_image_arcOrbit T hA
  obtain ⟨lab, ⟨π, h1, h2, -, -⟩, horb⟩ := hT.exists_liesOver hinj R hU
  have hbu := horb k _ ha.symm
  have hug := horb i _ hl.symm
  have hgb : U.label s(g • u, b) = some (lab (Sum.inl k)) := by
    rw [Sym2.eq_swap]
    conv_lhs => rw [← hg.smul_eq, U.label_smul_mk]
    exact hbu
  have hc : FareySet.IdealTriangulation.IsCorner U.label (g • u) b u :=
    ⟨sbtw_cyclic_right hg.sbtw, U.isEdge_of_label_eq_some hgb, U.isEdge_of_label_eq_some hbu,
      U.isEdge_of_label_eq_some hug⟩
  have a0 := h1 _ _ _ hc
  have a1 := h1 _ _ _ (FareySet.IdealTriangulation.IsCorner.rotate hc)
  rw [h2 _ _ _ hc, hbu] at a1
  rw [hgb] at a0
  refine hk ⟨π (g • u, b, u), Finset.mem_filter.2 ⟨Finset.mem_univ _, ?_, ?_⟩⟩
  · exact lab.injective (Option.some_injective _ a0).symm
  · exact lab.injective (Option.some_injective _ a1).symm

end MarkedSurface
