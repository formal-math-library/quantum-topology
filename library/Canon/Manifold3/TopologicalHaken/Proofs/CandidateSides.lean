/-
The sides of a candidate surface as lists.
-/
import Canon.Lemmas.NormalSurfaces.Haken.ListComponents
import Canon.Lemmas.NormalSurfaces.Haken.Realise
import Canon.Manifold3.TopologicalHaken.Proofs.Assembly
import Canon.Manifold3.TopologicalHaken.Proofs.CollarSide
import Canon.Manifold3.TopologicalHaken.Proofs.CompressibleSide
import Canon.Manifold3.TopologicalHaken.Proofs.CutList
import Canon.Manifold3.TopologicalHaken.Proofs.FlatCut
import Canon.Manifold3.TopologicalHaken.Proofs.Separation

/-!
# The sides of a candidate

A candidate that passes the surface test is the flat surface of a cut with two sides, and the
components of the list cut along it are lists of these sides.  So the surface is injective on
fundamental groups exactly when the boundary of every listed side is.

## Main definitions and results

* `NormalSurfaces.Haken.candidateSides`, with `computable_candidateSides`.
* `NormalSurfaces.Haken.HasBandSides`: two sides of the band about a surface.
* `NormalSurfaces.Haken.exists_candidateCut`: the cut, its sides and their lists.
* `NormalSurfaces.Haken.HasBandSides.isPi1Injective_end`: the ends of an injective surface are
  injective in the sides.
-/

open Set Topology Metric Manifold3 NormalSurface TetrahedralGluing

namespace NormalSurfaces.Haken

/-- The lists of the sides of a candidate. -/
def candidateSides (d : ℕ × List (List ℕ)) (l : List ℕ) : List (ℕ × List (List ℕ)) :=
  componentsList (Retriangulate.cutList d l)

/-- The lists of the sides are computable. -/
theorem computable_candidateSides : Computable₂ candidateSides :=
  (computable_componentsList.comp Retriangulate.primrec_cutList.to_comp).to₂

/-- Two closed connected sets share the outside of the band of the heights below one of a cut and
hold the collar from the height one on, upwards and downwards. -/
structure HasBandSides {M : Type} [TopologicalSpace M] (C : Canon.TwoSidedCut M) (A B : Set M) :
    Prop where
  /-- The upper side is closed. -/
  isClosed_left : IsClosed A
  /-- The lower side is closed. -/
  isClosed_right : IsClosed B
  /-- The upper side is connected. -/
  isConnected_left : IsConnected A
  /-- The lower side is connected. -/
  isConnected_right : IsConnected B
  /-- They are disjoint. -/
  disjoint : Disjoint A B
  /-- They share the outside of the band. -/
  union_eq : A ∪ B = (C.collar '' (univ ×ˢ Ioo (-1) 1))ᶜ
  /-- The upper side holds the collar from the height one on. -/
  collar_mem_left : ∀ s t, C.collar (s, t) ∈ A ↔ 1 ≤ t
  /-- The lower side holds the collar up to the height minus one. -/
  collar_mem_right : ∀ s t, C.collar (s, t) ∈ B ↔ t ≤ -1

variable {M : Type} [TopologicalSpace M] {C : Canon.TwoSidedCut M} {A B : Set M}

/-- The collar run backwards exchanges the sides. -/
theorem HasBandSides.reverse (h : HasBandSides C A B) : HasBandSides (reverseCut C) B A where
  isClosed_left := h.isClosed_right
  isClosed_right := h.isClosed_left
  isConnected_left := h.isConnected_right
  isConnected_right := h.isConnected_left
  disjoint := h.disjoint.symm
  union_eq := by
    rw [union_comm, h.union_eq, image_reverseCut, neg_Ioo, neg_neg]
  collar_mem_left s t := (h.collar_mem_right s (-t)).trans neg_le_neg_iff
  collar_mem_right s t := (h.collar_mem_left s (-t)).trans le_neg

/-- The upper side is an orientable manifold with the upper end as its boundary. -/
theorem HasBandSides.isOrientableManifold_left [T2Space M] (h : HasBandSides C A B)
    (hor : Canon.IsOrientableManifold 3 M) (hMi : Canon.manifoldInterior 3 M = univ)
    (hSi : Canon.manifoldInterior 2 C.surface = univ) [Nonempty C.surface] :
    Canon.IsOrientableManifold 3 A ∧
      Canon.manifoldBoundary 3 A = Subtype.val ⁻¹' (C.collar '' (univ ×ˢ {1})) :=
  isOrientableManifold_side hor hMi C hSi zero_lt_one h.isClosed_left h.isClosed_right h.disjoint
    h.union_eq h.collar_mem_left

/-- The end of an injective surface is injective in the side. -/
theorem HasBandSides.isPi1Injective_end (h : HasBandSides C A B)
    (hS : Manifold3.IsPi1Injective C.surface) :
    Canon.IsPi1Injective ((Subtype.val : A → M) ⁻¹' (C.collar '' (univ ×ˢ {1}))) := by
  refine (TopManifold.injective_fundamentalGroup_map_iff_nullhomotopic _).2 fun f hf => ?_
  let φ : C(C.surface, ((Subtype.val : A → M) ⁻¹' (C.collar '' (univ ×ˢ {(1 : ℝ)})))) :=
    ⟨fun s => ⟨⟨C.collar (s, 1), (h.collar_mem_left s 1).2 le_rfl⟩, (s, 1), ⟨trivial, rfl⟩, rfl⟩,
      ((C.isOpenEmbedding.continuous.comp
        (continuous_id.prodMk continuous_const)).subtype_mk _).subtype_mk _⟩
  let ψ : C(((Subtype.val : A → M) ⁻¹' (C.collar '' (univ ×ˢ {(1 : ℝ)}))), C.surface) :=
    ⟨fun x => (C.coord ⟨(x.1 : M), image_subset_range _ _ x.2⟩).1,
      continuous_fst.comp (C.continuous_coord.comp
        ((continuous_subtype_val.comp continuous_subtype_val).subtype_mk _))⟩
  have hφψ : ∀ x, φ (ψ x) = x := by
    intro x
    obtain ⟨⟨s, t⟩, ⟨-, ht⟩, e⟩ := x.2
    obtain rfl : t = 1 := ht
    refine Subtype.ext (Subtype.ext ?_)
    show C.collar ((C.coord ⟨(x.1 : M), _⟩).1, 1) = (x.1 : M)
    rw [show C.coord ⟨(x.1 : M), image_subset_range _ _ x.2⟩ = (s, 1) from
      C.isOpenEmbedding.injective ((C.collar_coord _).trans e.symm)]
    exact e
  let out : C(A, M) := ⟨Subtype.val, continuous_subtype_val⟩
  obtain ⟨m, hm⟩ := hf.comp_right out
  have hnull : ((⟨Subtype.val, continuous_subtype_val⟩ : C(C.surface, M)).comp
      (ψ.comp f)).Nullhomotopic := by
    refine ⟨m, ContinuousMap.Homotopic.trans ⟨{
      toFun := fun q => C.collar (ψ (f q.2), (q.1 : ℝ))
      continuous_toFun := C.isOpenEmbedding.continuous.comp
        ((ψ.continuous.comp (f.continuous.comp continuous_snd)).prodMk
          (continuous_subtype_val.comp continuous_fst))
      map_zero_left := fun z => C.collar_zero _
      map_one_left := fun z => congrArg (fun e => (e.1 : M)) (hφψ (f z)) }⟩ hm⟩
  have hfin := ((TopManifold.injective_fundamentalGroup_map_iff_nullhomotopic _).1 hS _
    hnull).comp_right φ
  rwa [show φ.comp (ψ.comp f) = f from ContinuousMap.ext fun z => hφψ (f z)] at hfin

/-- A closed part of the band's outside is a whole component of a space homeomorphic to it. -/
theorem HasBandSides.exists_componentList (h : HasBandSides C A B) {c : ℕ × List (List ℕ)}
    (hc : IsTetrahedronList c)
    (e : tetrahedraSpace c ≃ₜ ↥(C.collar '' (univ ×ˢ Ioo (-1) 1))ᶜ) :
    (∀ d' ∈ componentsList c, Nonempty (tetrahedraSpace d' ≃ₜ A) ∨
      Nonempty (tetrahedraSpace d' ≃ₜ B)) ∧
      ∃ d' ∈ componentsList c, Nonempty (tetrahedraSpace d' ≃ₜ A) := by
  have hc' := ne_nil_and_le_of_isTetrahedronList hc
  have key : ∀ l ∈ c.2, ∀ P Q : Set M, IsClosed P → IsClosed Q → Disjoint P Q → IsConnected P →
      P ∪ Q = (C.collar '' (univ ×ˢ Ioo (-1) 1))ᶜ →
      ∀ x : tetrahedraSpace c, (x : Fin (c.1 + 1) → ℝ) ∈ tetrahedraSpace (componentList c l) →
        (e x : M) ∈ P → Nonempty (tetrahedraSpace (componentList c l) ≃ₜ P) := by
    intro l hl P Q hP hQ hd hPc hPQ x hx hxP
    have hsub := tetrahedraSpace_componentList_subset hl
    let F : tetrahedraSpace (componentList c l) → M := fun z => e (inclusion hsub z)
    have hF : IsEmbedding F :=
      IsEmbedding.subtypeVal.comp (e.isEmbedding.comp (IsEmbedding.inclusion hsub))
    have : PreconnectedSpace (tetrahedraSpace (componentList c l)) :=
      isPreconnected_iff_preconnectedSpace.1 (isConnected_componentList hc' hl).2
    have hin : range F ⊆ P := by
      have hcover : range F ⊆ P ∪ Q := by
        rintro _ ⟨z, rfl⟩
        exact hPQ.symm.subset (e (inclusion hsub z)).2
      have hpre : IsPreconnected (range F) := isPreconnected_range hF.continuous
      by_contra hcon
      obtain ⟨w, hw, hwP⟩ := not_subset.1 hcon
      obtain ⟨q, hq, hqP, hqQ⟩ := isPreconnected_closed_iff.1 hpre P Q hP hQ hcover
        ⟨_, ⟨⟨x, hx⟩, rfl⟩, hxP⟩ ⟨w, hw, (hcover hw).resolve_left hwP⟩
      exact disjoint_left.1 hd hqP hqQ
    have hPo : P ⊆ (C.collar '' (univ ×ˢ Ioo (-1) 1))ᶜ := subset_union_left.trans hPQ.subset
    let G : P → (Fin (c.1 + 1) → ℝ) := fun z => e.symm ⟨z, hPo z.2⟩
    have : PreconnectedSpace P := isPreconnected_iff_preconnectedSpace.1 hPc.2
    have hG : range G ⊆ tetrahedraSpace (componentList c l) := by
      rw [← connectedComponentIn_eq hc' hl hx]
      refine IsPreconnected.subset_connectedComponentIn (isPreconnected_range ?_)
        ⟨⟨e x, hxP⟩, congrArg Subtype.val (e.symm_apply_apply x)⟩ ?_
      · exact continuous_subtype_val.comp
          (e.symm.continuous.comp (continuous_subtype_val.subtype_mk _))
      · rintro _ ⟨z, rfl⟩
        exact (e.symm _).2
    have hr : range F = P := by
      refine hin.antisymm fun z hz => ⟨⟨G ⟨z, hz⟩, hG (mem_range_self _)⟩, ?_⟩
      exact congrArg Subtype.val (e.apply_symm_apply ⟨z, hPo hz⟩)
    exact ⟨hF.toHomeomorph.trans (Homeomorph.setCongr hr)⟩
  refine ⟨fun d' hd' => ?_, ?_⟩
  · obtain ⟨l, hl, rfl⟩ := List.mem_map.1 hd'
    obtain ⟨x, hx⟩ := (isConnected_componentList hc' hl).1
    rcases h.union_eq.symm.subset (e ⟨x, tetrahedraSpace_componentList_subset hl hx⟩).2 with
      hA | hB
    · exact Or.inl (key l hl A B h.isClosed_left h.isClosed_right h.disjoint h.isConnected_left
        h.union_eq _ hx hA)
    · exact Or.inr (key l hl B A h.isClosed_right h.isClosed_left h.disjoint.symm
        h.isConnected_right ((union_comm B A).trans h.union_eq) _ hx hB)
  · obtain ⟨z, hz⟩ := h.isConnected_left.1
    let x := e.symm ⟨z, h.union_eq.subset (Or.inl hz)⟩
    obtain ⟨l, hl, hmem, hx⟩ := exists_mem_componentsList x.2
    exact ⟨_, hmem, key l hl A B h.isClosed_left h.isClosed_right h.disjoint h.isConnected_left
      h.union_eq x hx (by rw [e.apply_symm_apply]; exact hz)⟩

/-- **The cut of a candidate.** -/
theorem exists_candidateCut {d : ℕ × List (List ℕ)}
    {g : TetrahedralGluing (Fin (tetraList d).length)} (hd : IsTriangulatedClosedManifold d)
    (hg : g.numberList = listedGluing d) (hin : IsHakenInput g) {p : ℕ} (hp : 2 ≤ p)
    (hex : hasExactCocyclesList g.numberList p = true)
    {y : Fin (tetraList d).length × Fin 10 → ℕ} (hy : IsFlatCoordinates g y)
    (htest : isGenusList g.numberList (coordinateList y) = true) :
    ∃ (C : Canon.TwoSidedCut g.space) (A B : Set g.space), C.surface = flatSurface y g ∧
      HasBandSides C A B ∧ IsConnected C.surface ∧
      TopManifold.IsProperSubmanifold 3 2 C.surface ∧ Manifold3.IsTwoSided C.surface ∧
      ¬ Nonempty (C.surface ≃ₜ sphere (0 : EuclideanSpace ℝ (Fin 3)) 1) ∧
      Canon.manifoldInterior 2 C.surface = univ ∧
      (∀ d' ∈ candidateSides d (coordinateList y), IsTetrahedronList d' ∧
        (Nonempty (tetrahedraSpace d' ≃ₜ A) ∨ Nonempty (tetrahedraSpace d' ≃ₜ B))) ∧
      (∃ d' ∈ candidateSides d (coordinateList y), Nonempty (tetrahedraSpace d' ≃ₜ A)) ∧
      ∃ d' ∈ candidateSides d (coordinateList y), Nonempty (tetrahedraSpace d' ≃ₜ B) := by
  have := hin.connected
  have := g.t2Space_space
  have := (TopManifold.isClosedManifold_iff_isTopologicalManifold.1 hin.closed).1
    |>.toOther.locallyPathConnectedSpace
  have : PathConnectedSpace g.space := pathConnectedSpace_iff_connectedSpace.2 inferInstance
  obtain ⟨hcon, ⟨ν, hν⟩, hne⟩ :=
    (isGenusList_iff ((g.solvesAll_matchingEquations_iff y).2 hy.matching)).1 htest
  obtain ⟨C, hC, hband⟩ := exists_flatCut hy hν
  have hpc : g.HasPieceCoordinates C.surface y :=
    hC.symm ▸ Retriangulate.hasPieceCoordinates_flatSurface hy
  have hconn : IsConnected C.surface :=
    isConnected_of_hasPieceCoordinates hpc hcon fun t => by simp [hy.octagon]
  have : ConnectedSpace C.surface := isConnected_iff_connectedSpace.1 hconn
  choose ch hch using exists_planeChart_of_hasPieceCoordinates hpc
  have hSi : Canon.manifoldInterior 2 C.surface = univ := eq_univ_of_forall fun z =>
    ⟨(ch z).symm.trans Complex.orthonormalBasisOneI.repr.toHomeomorph.toOpenPartialHomeomorph,
      hch z, mem_univ _⟩
  let _ : ChartedSpace (EuclideanSpace ℝ (Fin 2)) C.surface :=
    { atlas := univ
      chartAt := fun z => (ch z).symm.trans
        Complex.orthonormalBasisOneI.repr.toHomeomorph.toOpenPartialHomeomorph
      mem_chart_source := fun z => ⟨hch z, mem_univ _⟩
      chart_mem_atlas := fun _ => mem_univ _ }
  have hrange : (range fun z : C.surface => C.collar (z, 0)) = C.surface := by
    simp only [C.collar_zero, Subtype.range_coe]
  have hprop : TopManifold.IsProperSubmanifold 3 2 C.surface := by
    have h := TopManifold.isProperSubmanifold_of_bicollar (k := 2) C.isOpenEmbedding
      (hrange.symm ▸ C.isCompact.isClosed)
    rwa [hrange] at h
  have htwo : Manifold3.IsTwoSided C.surface := by
    have h := Manifold3.isTwoSidedRel_of_isOpenEmbedding_real_of_disjoint
      (B := TopManifold.boundary 3 g.space) C.isOpenEmbedding
      (by rw [hin.closed.boundary_eq_empty]; exact disjoint_empty _)
    rwa [hrange] at h
  obtain ⟨A, B, hA, hB, hAc, hBc, hdis, hAB, hAm, hBm⟩ := exists_shrunk_sides C
    (addHom_int_eq_zero_of_hasExactCocyclesList hin.closed hp hex) zero_lt_one
  have h : HasBandSides C A B := ⟨hA, hB, hAc, hBc, hdis, hAB, hAm, hBm⟩
  have hlist := Retriangulate.isTetrahedronList_cutList hd hg hy
  obtain ⟨e⟩ := Retriangulate.nonempty_homeomorph_cutList hd hg hy
  let e' := e.trans (Homeomorph.setCongr (congrArg compl hband.symm))
  obtain ⟨hall, hA'⟩ := h.exists_componentList hlist e'
  obtain ⟨-, hB'⟩ := h.reverse.exists_componentList hlist
    (e'.trans (Homeomorph.setCongr (by rw [image_reverseCut, neg_Ioo, neg_neg])))
  refine ⟨C, A, B, hC, h, hconn, hprop, htwo, fun hsph => hne ?_, hSi,
    fun d' hd' => ⟨?_, hall d' hd'⟩, hA', hB'⟩
  · exact (nonempty_sphere_iff_of_candidate hin.closed
      (Finset.sum_eq_zero fun t _ => by simp [hy.octagon]) hcon hpc).1 hsph
  · obtain ⟨l, hl, rfl⟩ := List.mem_map.1 hd'
    exact isTetrahedronList_componentList hlist hl

end NormalSurfaces.Haken
