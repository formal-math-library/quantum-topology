/-
Triangulations of no class get a full boundary with the same invariant value.
-/
import Canon.DefectTQFT.HQFT.Comparison.Proofs.RelTop.Links
import Canon.DefectTQFT.Proofs.SurgeryHQFT.Labels.StarInvariance
import Canon.DefectTQFT.Proofs.SurgeryHQFT.Labels.Twins

/-!
# Full boundaries without a class of differentiability

Let `T` be a triangulation of a compact three-manifold with boundary, of no class, and `Bd` the
faces whose open simplices make up the boundary.  The faces off `Bd` with all vertices on the
boundary are starred one by one until the boundary is a full subcomplex.  A complex with a full
boundary caps to spheres as links, and undoing a starring is carried by moves, so every stage
caps to spheres as links; hence each starring is a chain of changes and keeps invariant
quantities.

## Main results

* `ShortProofs.TVInvariance.sphereLinks_capped`: the capped complex has spheres as links.
* `ShortProofs.TVInvariance.exists_isBoundaryVertexSet_eq`: a full boundary with the same value.
-/

open Set Function AbstractSimplicialComplex DefectTQFT DefectTQFT.Away
open Canon.Stellar (baseFaces push)
open scoped Manifold

noncomputable section

namespace ShortProofs.TVInvariance

section Complex

variable {W : Type} [TopologicalSpace W] {T : TriangulationB W}
  {Bd : Set (Finset (Fin T.numVertices))} {f : Finset (Fin T.numVertices)}

variable (T Bd) in
/-- The boundary faces by the numbers of their vertices, with the empty face. -/
def boundFaces : Set (Finset ℕ) :=
  Pachner.rename (Fin.valEmbedding : Fin T.numVertices ↪ ℕ) (insert ∅ Bd)

/-- Membership of a renamed face. -/
theorem image_mem_boundFaces {s : Finset (Fin T.numVertices)} :
    s.image Fin.valEmbedding ∈ boundFaces T Bd ↔ s = ∅ ∨ s ∈ Bd := by
  refine ⟨fun ⟨u, hu, e⟩ => ?_, fun h => ⟨s, h, rfl⟩⟩
  obtain rfl : u = s := Finset.image_injective Fin.valEmbedding.injective e
  exact hu

/-- The faces of the boundary are faces. -/
theorem boundFaces_subset (hsub : Bd ⊆ T.faces) :
    boundFaces T Bd ⊆ (⟨T, Fin.valEmbedding⟩ : NamedTriangulation W ℕ).faces := by
  rintro _ ⟨s, hs, rfl⟩
  exact ⟨s, hs.imp id (hsub ·), rfl⟩

open Classical in
/-- The starring as an exchange of capped complexes, with the same cone. -/
theorem isExchange_capped_starred (hf : f ∈ T.complex.faces) (h2 : 1 < f.card)
    (hsub : Bd ⊆ T.faces) (hB : Pachner.IsFiniteComplex (boundFaces T Bd)) (hfB : f ∉ Bd) :
    Pachner.IsExchange
        (capped (boundFaces T Bd) (⟨T, Fin.valEmbedding⟩ : NamedTriangulation W ℕ).faces)
        ((f.image Fin.val).image some) {some T.numVertices} ∧
      capped (boundFaces T Bd)
          (⟨starTriangulation T f hf h2, Fin.valEmbedding⟩ : NamedTriangulation W ℕ).faces =
        Pachner.exchange
          (capped (boundFaces T Bd) (⟨T, Fin.valEmbedding⟩ : NamedTriangulation W ℕ).faces)
          ((f.image Fin.val).image some) {some T.numVertices} := by
  have hex := (isExchangeOf_starTriangulation (T := T) hf h2).exchange
  have hA : f.image Fin.val ∉ boundFaces T Bd := fun h =>
    (image_mem_boundFaces.1 h).elim (fun h0 => by simp [h0] at h2) hfB
  obtain ⟨hX, he⟩ := isExchange_capped hex (boundFaces_subset hsub)
    fun t _ hm => absurd (hB.mem_of_subset hm Finset.subset_union_left) hA
  rw [exchange_eq_self (fun _ _ => hB.mem_of_subset) hA] at he
  rw [Finset.image_singleton] at hX he
  refine ⟨hX, ?_⟩
  rw [← he]
  exact congrArg (capped _) (rename_baseFaces_starTriangulation hf h2)

/-- The new vertex is joined to no face of the old complex. -/
theorem some_numVertices_notMem {B : Set (Finset ℕ)} {t : Finset (Option ℕ)}
    (ht : t ∈ capped B (⟨T, Fin.valEmbedding⟩ : NamedTriangulation W ℕ).faces) :
    some T.numVertices ∉ t := fun hN => by
  obtain ⟨s, -, hs⟩ := ht.1
  have hs' : s.image Fin.valEmbedding = Finset.eraseNone t := hs
  obtain ⟨i, -, hi⟩ := Finset.mem_image.1 (hs'.symm ▸ Finset.mem_eraseNone.2 hN)
  exact (ne_of_lt i.isLt) hi

open Classical in
/-- The starred face spans no simplex with the apex. -/
theorem insert_none_notMem_capped (h2 : 1 < f.card) (hfB : f ∉ Bd) :
    insert none ((f.image Fin.val).image some) ∉
      capped (boundFaces T Bd) (⟨T, Fin.valEmbedding⟩ : NamedTriangulation W ℕ).faces := by
  intro h
  have hm := h.2 (Finset.mem_insert_self _ _)
  rw [show Finset.eraseNone (insert none ((f.image Fin.val).image some)) =
    f.image Fin.valEmbedding by ext; simp] at hm
  exact (image_mem_boundFaces.1 hm).elim (fun h0 => by simp [h0] at h2) hfB

open Classical in
/-- **Undoing a starring keeps spheres as links.** -/
theorem sphereLinks_capped_of_starred (hf : f ∈ T.complex.faces) (h2 : 1 < f.card)
    (hsub : Bd ⊆ T.faces) (hB : Pachner.IsFiniteComplex (boundFaces T Bd)) (hfB : f ∉ Bd)
    (h : SphereLinks none (3 + 1) (capped (boundFaces T Bd)
      (⟨starTriangulation T f hf h2, Fin.valEmbedding⟩ : NamedTriangulation W ℕ).faces)) :
    SphereLinks none (3 + 1)
      (capped (boundFaces T Bd) (⟨T, Fin.valEmbedding⟩ : NamedTriangulation W ℕ).faces) := by
  set p : NamedTriangulation W ℕ := ⟨T, Fin.valEmbedding⟩
  obtain ⟨hex, he⟩ := isExchange_capped_starred hf h2 hsub hB hfB
  have hX : Pachner.IsFiniteComplex (capped (boundFaces T Bd) p.faces) :=
    isFiniteComplex_capped p.isFiniteComplex_faces fun _ _ => hB.mem_of_subset
  have hM := hX.exchange hex.nonempty_left {some T.numVertices}
  rw [← he] at hM
  have hnone : {none} ∈ capped (boundFaces T Bd)
      (⟨starTriangulation T f hf h2, Fin.valEmbedding⟩ : NamedTriangulation W ℕ).faces :=
    ⟨by simpa using (NamedTriangulation.isFiniteComplex_faces _).empty_mem,
      fun _ => by simpa using hB.empty_mem⟩
  have hoQ : insert none ({some T.numVertices} : Finset (Option ℕ)) ∉
      capped (boundFaces T Bd)
        (⟨starTriangulation T f hf h2, Fin.valEmbedding⟩ : NamedTriangulation W ℕ).faces := by
    intro hm
    have hm' := boundFaces_subset hsub (hm.2 (Finset.mem_insert_self _ _))
    rw [show Finset.eraseNone (insert none ({some T.numVertices} : Finset (Option ℕ))) =
      {T.numVertices} by ext; simp] at hm'
    obtain ⟨i, hi⟩ := NamedTriangulation.singleton_mem_faces_iff.1 hm'
    exact (ne_of_lt i.isLt) hi
  have hback := hex.symm hX
  rw [← he] at hback
  have hres := (carries_exchange hM h (by norm_num) hnone hback hoQ (by simp)).moves.sphereLinks h
  rw [he, hex.exchange_exchange hX] at hres
  exact hres

end Complex

variable {W : Type} [TopologicalSpace W] [T2Space W] [CompactSpace W]
  [ChartedSpace (EuclideanHalfSpace (2 + 1)) W] [IsManifold (𝓡∂ (2 + 1)) 1 W]
  {o : Manifold.Orientation (𝓡∂ (2 + 1)) W} {α : Sort*}
  {v : ∀ T : TriangulationB W, (T.Simplex 3 → ℤˣ) →
    (Fin T.numVertices → Fin T.numVertices → PUnit.{1}) → α}
  {T : TriangulationB W} {Bd : Set (Finset (Fin T.numVertices))}

omit [T2Space W] [CompactSpace W] [ChartedSpace (EuclideanHalfSpace (2 + 1)) W]
  [IsManifold (𝓡∂ (2 + 1)) 1 W] in
/-- The support of a point is a face. -/
theorem support_mem_faces (y : T.complex.stdRealization) :
    Finset.univ.filter (fun i => (y : Fin T.numVertices → ℝ) i ≠ 0) ∈ T.faces := by
  obtain ⟨s, hs, hy⟩ := mem_iUnion₂.1 y.2
  refine T.down_closed s hs _
    (fun i hi => by_contra fun h => (Finset.mem_filter.1 hi).2 (hy.2 i h)) ?_
  obtain ⟨i, -, hi⟩ := Finset.exists_ne_zero_of_sum_ne_zero (hy.1.2.trans_ne one_ne_zero)
  exact ⟨i, Finset.mem_filter.2 ⟨Finset.mem_univ i, hi⟩⟩

omit [T2Space W] [CompactSpace W] in
/-- The boundary faces form a finite complex. -/
theorem isFiniteComplex_boundFaces (hsub : Bd ⊆ T.faces)
    (hBd : IsBoundarySet (m := 2) T Bd) : Pachner.IsFiniteComplex (boundFaces T Bd) := by
  refine Pachner.IsFiniteComplex.rename ⟨Or.inl rfl, fun {s t} hs hts => ?_,
    ⟨Finset.univ, fun _ _ => Finset.subset_univ _⟩⟩ _
  rcases t.eq_empty_or_nonempty with rfl | ht
  · exact Or.inl rfl
  · have hs' : s ∈ Bd := hs.resolve_left (ht.mono hts).ne_empty
    exact Or.inr (hBd.mem_of_subset (hsub hs') hs' hts ht)

omit [T2Space W] [CompactSpace W] in
/-- The boundary consists of the points whose carriers are boundary faces. -/
theorem mem_boundary_iff_inFaces_boundFaces (hsub : Bd ⊆ T.faces)
    (hBd : IsBoundarySet (m := 2) T Bd) (y : T.complex.stdRealization) :
    T.toHomeomorph y ∈ (𝓡∂ (2 + 1)).boundary W ↔ InFaces (boundFaces T Bd)
      ((⟨T, Fin.valEmbedding⟩ : NamedTriangulation W ℕ).coord y) := by
  set p : NamedTriangulation W ℕ := ⟨T, Fin.valEmbedding⟩
  set u := Finset.univ.filter fun i => (y : Fin T.numVertices → ℝ) i ≠ 0
  refine (hBd y).trans ⟨fun hu => ?_, ?_⟩
  · obtain ⟨r, -, hiff, h0, hsum⟩ :=
      (p.inFaces_coord y).exists_support p.isFiniteComplex_faces
    have hr : r = u.image Fin.valEmbedding := Finset.ext fun w => by
      rw [hiff, Finset.mem_image]
      constructor
      · intro hw
        obtain ⟨i, rfl⟩ : ∃ i, p.name i = w := by
          by_contra hne
          exact hw (Function.extend_apply' (f := p.name) _ _ w hne)
        exact ⟨i, Finset.mem_filter.2 ⟨Finset.mem_univ i, by rwa [p.coord_name] at hw⟩, rfl⟩
      · rintro ⟨i, hi, rfl⟩
        exact (p.coord_name y i).trans_ne (Finset.mem_filter.1 hi).2
    exact ⟨r, ⟨u, Or.inr hu, hr.symm⟩, h0, fun w hw => not_not.1 (mt (hiff w).2 hw), hsum⟩
  · rintro ⟨_, ⟨r, hr, rfl⟩, -, hsupp, -⟩
    have hur : u ⊆ r := fun i hi => by
      by_contra hn
      exact (Finset.mem_filter.1 hi).2 ((p.coord_name y i).symm.trans
        (hsupp _ fun h => hn (Fin.valEmbedding.injective.mem_finset_image.1 h)))
    have hne := T.nonempty_of_mem _ (support_mem_faces y)
    have hr' : r ∈ Bd := hr.resolve_left (hne.mono hur).ne_empty
    exact hBd.mem_of_subset (hsub hr') hr' hur hne

omit [T2Space W] [CompactSpace W] in
open Classical in
/-- The faces below the boundary vertices are in the boundary when no face spoils fullness. -/
theorem boundaryPart_eq_boundFaces (hsub : Bd ⊆ T.faces) (hBd : IsBoundarySet (m := 2) T Bd)
    (hfull : ∀ s ∈ T.faces, (∀ a ∈ s, {a} ∈ Bd) → s ∈ Bd) :
    boundaryPart ((Finset.univ.filter fun a => ({a} : Finset _) ∈ Bd).image Fin.valEmbedding)
        (⟨T, Fin.valEmbedding⟩ : NamedTriangulation W ℕ).faces = boundFaces T Bd := by
  ext t
  rw [mem_boundaryPart]
  constructor
  · rintro ⟨⟨s, hs, rfl⟩, hsB⟩
    refine image_mem_boundFaces.2 (hs.imp id fun h => hfull s h fun a ha => ?_)
    exact (Finset.mem_filter.1
      ((Finset.image_subset_image_iff Fin.valEmbedding.injective).1 hsB ha)).2
  · intro ht
    refine ⟨boundFaces_subset hsub ht, ?_⟩
    obtain ⟨s, hs, rfl⟩ := ht
    refine Finset.image_subset_image fun a ha => Finset.mem_filter.2 ⟨Finset.mem_univ a, ?_⟩
    have hs' : s ∈ Bd := hs.resolve_left (Finset.ne_empty_of_mem ha)
    exact hBd.mem_of_subset (hsub hs') hs' (Finset.singleton_subset_iff.2 ha)
      (Finset.singleton_nonempty a)

omit [T2Space W] [CompactSpace W] in
open Classical in
/-- With no face spoiling fullness the boundary is given by its vertices. -/
theorem isBoundaryVertexSet_of_full (hBd : IsBoundarySet (m := 2) T Bd) (hsub : Bd ⊆ T.faces)
    (hfull : ∀ s ∈ T.faces, (∀ a ∈ s, {a} ∈ Bd) → s ∈ Bd) :
    IsBoundaryVertexSet (m := 2) T (Finset.univ.filter fun a => ({a} : Finset _) ∈ Bd) := by
  refine fun y => (hBd y).trans ⟨fun h i hi => Finset.mem_filter.2 ⟨Finset.mem_univ i, ?_⟩,
    fun h => hfull _ (support_mem_faces y) fun a ha =>
      (Finset.mem_filter.1 (h a (Finset.mem_filter.1 ha).2)).2⟩
  exact hBd.mem_of_subset (hsub h) h
    (Finset.singleton_subset_iff.2 (Finset.mem_filter.2 ⟨Finset.mem_univ i, hi⟩))
    (Finset.singleton_nonempty i)

open Classical in
/-- A full boundary caps to spheres as links. -/
theorem sphereLinks_capped_of_full (hBd : IsBoundarySet (m := 2) T Bd) (hsub : Bd ⊆ T.faces)
    (hfull : ∀ s ∈ T.faces, (∀ a ∈ s, {a} ∈ Bd) → s ∈ Bd) :
    SphereLinks none (3 + 1)
      (capped (boundFaces T Bd) (⟨T, Fin.valEmbedding⟩ : NamedTriangulation W ℕ).faces) := by
  have : SecondCountableTopology (EuclideanHalfSpace (2 + 1)) :=
    inferInstanceAs (SecondCountableTopology {x : EuclideanSpace ℝ (Fin (2 + 1)) // 0 ≤ x 0})
  have : SecondCountableTopology W :=
    ChartedSpace.secondCountable_of_sigmaCompact (EuclideanHalfSpace (2 + 1)) W
  have hM : Canon.IsTopologicalManifoldWithBoundary 3 W :=
    Canon.isTopologicalManifoldWithBoundary_of_chartedSpace (n := 2 + 1)
  have hV := isBoundaryVertexSet_of_full hBd hsub hfull
  have h := FieldTheoryResults.RelTop.sphereLinks_coned (T := ⟨T.numVertices, T.complex, T.toHomeomorph⟩)
    (Fin.valEmbedding : Fin T.numVertices ↪ ℕ) hM
    (B := Finset.univ.filter fun a => ({a} : Finset _) ∈ Bd) fun x => by
      rw [Canon.manifoldBoundary_eq_boundary (n := 2 + 1)]
      exact hV x
  rw [FieldTheoryResults.RelTop.coned_eq_capped] at h
  exact (congrArg (fun P => SphereLinks none (3 + 1) (capped P
    (⟨T, Fin.valEmbedding⟩ : NamedTriangulation W ℕ).faces))
      (boundaryPart_eq_boundFaces hsub hBd hfull)).mp h

omit [CompactSpace W] in
open Classical in
/-- **Starring keeps invariant quantities** once the capped complex has spheres as links. -/
theorem exists_eq_starred (hv : IsChangeInvariant (d := 2) o v) (hsub : Bd ⊆ T.faces)
    (hBd : IsBoundarySet (m := 2) T Bd)
    (hlinks : SphereLinks none (3 + 1)
      (capped (boundFaces T Bd) (⟨T, Fin.valEmbedding⟩ : NamedTriangulation W ℕ).faces))
    {f : Finset (Fin T.numVertices)} (hf : f ∈ T.complex.faces) (h2 : 1 < f.card) (hfB : f ∉ Bd)
    {ε : T.Simplex 3 → ℤˣ} (hε : Manifold.IsFundamentalCycle o (T.signedChain ε))
    (h : Fin T.numVertices → Fin T.numVertices → PUnit.{1}) :
    ∃ ε₁ : (starTriangulation T f hf h2).Simplex 3 → ℤˣ,
      Manifold.IsFundamentalCycle o ((starTriangulation T f hf h2).signedChain ε₁) ∧
        ∀ h₁, v (starTriangulation T f hf h2) ε₁ h₁ = v T ε h := by
  set p : NamedTriangulation W ℕ := ⟨T, Fin.valEmbedding⟩
  set p₁ : NamedTriangulation W ℕ := ⟨starTriangulation T f hf h2, Fin.valEmbedding⟩
  set B := boundFaces T Bd
  set A : Finset ℕ := f.image Fin.val
  have hB : Pachner.IsFiniteComplex B := isFiniteComplex_boundFaces hsub hBd
  have hBp : B ⊆ p.faces := boundFaces_subset hsub
  have hbd := mem_boundary_iff_inFaces_boundFaces hsub hBd
  have hex : p.IsExchangeOf p₁ A {T.numVertices} := isExchangeOf_starTriangulation hf h2
  obtain ⟨hexX, hM⟩ := isExchange_capped_starred hf h2 hsub hB hfB
  set X := capped B p.faces
  have hX : Pachner.IsFiniteComplex X :=
    isFiniteComplex_capped p.isFiniteComplex_faces fun _ _ => hB.mem_of_subset
  have hnone : {none} ∈ X :=
    ⟨by simpa using p.isFiniteComplex_faces.empty_mem, fun _ => by simpa using hB.empty_mem⟩
  -- the signs are an orientation relative to the boundary
  have hor : IsOrientation (2 + 1) B p.faces (push p.name (signedTuples T ε)) := by
    refine isOrientation_push_signedTuples fun t ht => sum_face_sign_eq_zero hε t
      (b := stdSimplex.barycenter)
      (((𝓡∂ (2 + 1)).isInteriorPoint_or_isBoundaryPoint _).resolve_right fun hb => ht ?_)
    let z : T.complex.stdRealization := ⟨stdSimplex.map t.vertex stdSimplex.barycenter,
      T.complex.map_mem_realization t.vertex t.2.1 (Finset.orderEmbOfFin_mem _ _) _⟩
    have hz : Finset.univ.filter (fun i => (z : Fin T.numVertices → ℝ) i ≠ 0) = t.1 := by
      ext i
      simp only [Finset.mem_filter, Finset.mem_univ, true_and]
      refine ⟨fun hi => by_contra fun hn => hi ((AbstractSimplicialComplex.map_mem_closedFace
        t.vertex (Finset.orderEmbOfFin_mem _ _) _).2 i hn), fun hi => ?_⟩
      obtain ⟨j, rfl⟩ : ∃ j, t.vertex j = i := (Finset.range_orderEmbOfFin t.1 t.2.2).ge hi
      show (stdSimplex.map t.vertex stdSimplex.barycenter : Fin _ → ℝ) (t.vertex j) ≠ 0
      rw [t.map_vertex_apply]
      show (stdSimplex.barycenter : stdSimplex ℝ (Fin (2 + 1))).1 j ≠ 0
      simp [stdSimplex.barycenter_apply]
    exact image_mem_boundFaces.2 (Or.inr (hz ▸ (hBd z).1 hb))
  set c := coneCycle (⇑(push p.name (signedTuples T ε)))
  have hc : IsTopCycle (2 + 1) X c := hor.isTopCycle_capped p.isFiniteComplex_faces
  have hAX : A.image some ∈ X := hexX.mem
  have hoA := insert_none_notMem_capped (T := T) h2 hfB
  obtain ⟨cM, hcM, hagM, hmoves⟩ :=
    (carries_exchange hX hlinks (by norm_num) hnone hexX hoA (by simp)).1 c hc
  -- no degrees
  let D : Option ℕ → Option ℕ → PUnit.{1} := fun _ _ => PUnit.unit
  have hflat : ∀ K : Set (Finset (Option ℕ)), IsFlatOff none K D :=
    fun _ _ _ _ _ _ _ _ _ _ => Subsingleton.elim _ _
  have hch : LabelledChain none (X, c, D)
      (Pachner.exchange X (A.image some) {some T.numVertices}, cM, D) :=
    (labelledChain_star (o := none) (n := 2 + 1) (by norm_num) hX hlinks hnone hAX hoA
      fun _ => some_numVertices_notMem).2.2 c cM D D hc hcM hagM (hflat _) (hflat _)
      fun _ _ _ _ _ _ => rfl
  rw [← hM] at hch hcM hmoves
  -- the values after starring are signs
  obtain ⟨q, hq, hnamed, -, -, -⟩ := exists_namedChain hch hX (p := p) base_capped.symm
  have hsigned : ∀ a : NamedState W ℕ PUnit.{1} (2 + 1),
      Relation.ReflTransGen NamedStep ((p, (X, c, D)) : NamedState W ℕ PUnit.{1} (2 + 1)) a →
        a.1.IsSigned o a.2.2.1 := by
    intro a ha
    induction ha with
    | refl => exact ⟨ε, hε, baseCycle_coneCycle⟩
    | tail _ hstep ih => exact hstep.isSigned ih
  obtain ⟨εq, -, hq'⟩ := hsigned _ hnamed
  have hones : ∀ g, Injective g → Finset.univ.image g ∈ p₁.faces →
      (baseCycle cM g).natAbs = 1 := fun g hg hgm => by
    rw [show baseCycle cM = _ from hq']
    refine (isOrientation_push_signedTuples (B := Set.univ) (φ := q.name) (ε := εq)
      fun t ht => absurd (Set.mem_univ _) ht).natAbs_eq g hg ?_
    rwa [show Pachner.rename q.name (baseFaces q.T.complex) = base (capped B p₁.faces) from hq,
      base_capped]
  have hrel := hcM.isRelativeCycle_baseCycle (P := Set.univ) fun _ _ _ => Set.subset_univ _
  rw [base_capped] at hrel
  have hcons : ∀ g : Fin (2 + 1) → ℕ,
      Finset.univ.image (Fin.cons none (some ∘ g) : Fin (2 + 1 + 1) → Option ℕ) =
        insert none ((Finset.univ.image g).image some) := fun g => by
    ext x
    simp [Fin.exists_fin_succ, eq_comm]
  obtain ⟨ε₁, hε₁, hC₁⟩ := hex.agreeOff.exists_signs hex.exchange.nonempty_left hε
    hrel.mem_of_ne_zero hones hrel.alternating
    (fun g hAg hNg => by
      have hback : ∀ {C : Finset ℕ}, C.image some ⊆ Finset.univ.image (some ∘ g) →
          C ⊆ Finset.univ.image g := fun hC =>
        (Finset.image_subset_image_iff (Option.some_injective ℕ)).1
          (by rwa [Finset.image_image])
      exact (hagM (some ∘ g) (fun hs => hAg (hback hs))
        fun hs => hNg (hback (by rwa [Finset.image_singleton]))).trans (coneCycle_some g))
    (fun g => by
      rw [← baseCycle_coneCycle (ω := ⇑(push p.name (signedTuples T ε))),
        finsum_baseCycle_cons hc, finsum_baseCycle_cons hcM, neg_inj]
      exact SignedMoves.eq_of_apex_mem hmoves (hcons g ▸ Finset.mem_insert_self _ _))
    (fun g hAg => hor.boundary g fun hm => hoA (hX.mem_of_subset
      (s := insert none ((Finset.univ.image g).image some)) ((insert_none_mem_capped hBp).2 hm)
      (Finset.insert_subset_insert _ (Finset.image_subset_image hAg))))
    fun g hNg => finsum_eq_zero_of_forall_eq_zero fun x => not_not.1 fun hne =>
      hex.exchange.not_subset p.isFiniteComplex_faces (hor.mem_of_ne_zero _ hne).2
        (hNg.trans fun y hy => by
          obtain ⟨i, -, rfl⟩ := Finset.mem_image.1 hy
          exact Finset.mem_image.2 ⟨i.succ, Finset.mem_univ _, Fin.cons_succ _ _ _⟩)
  refine ⟨ε₁, hε₁, fun h₁ => ?_⟩
  have hres := hv.eq_of_labelledChain (p := p) (p' := p₁) hch hX hlinks hnone base_capped.symm
    base_capped.symm hc (hflat _) (fun z => ?_) (fun z z' _ e => hex.coincide z z' e)
    (fun i j i' j' ei ej _ hij => hex.lt_of_lt i j i' j' ei ej hij) hε baseCycle_coneCycle
    hε₁ hC₁
  · rw [show h₁ = p₁.degrees fun a b => D (some a) (some b) from
        funext fun _ => funext fun _ => Subsingleton.elim _ _,
      show h = p.degrees fun a b => D (some a) (some b) from
        funext fun _ => funext fun _ => Subsingleton.elim _ _]
    exact hres
  · rw [show apexFaces X = B from Set.ext fun t => insert_none_mem_capped hBp]
    exact hbd z

omit [T2Space W] [CompactSpace W] in
open Classical in
/-- The boundary of a starred triangulation. -/
theorem isBoundarySet_starred (hsub : Bd ⊆ T.faces) (hBd : IsBoundarySet (m := 2) T Bd)
    {f : Finset (Fin T.numVertices)} (hf : f ∈ T.complex.faces) (h2 : 1 < f.card)
    (hfB : f ∉ Bd) :
    IsBoundarySet (m := 2) (starTriangulation T f hf h2)
      ((fun s => s.image Fin.castSucc) '' Bd) := by
  intro y
  let w : Fin (T.numVertices + 1) → ℝ := y.1
  set S : Finset (Fin (T.numVertices + 1)) := Finset.univ.filter fun i => w i ≠ 0
  have hw : ∀ i, 0 ≤ w i := fun i => by
    obtain ⟨s, -, hs⟩ := mem_iUnion₂.1 y.2
    exact hs.1.1 i
  let z := starHomeomorph T.complex f hf h2 y
  have hz : ∀ i, (z : Fin T.numVertices → ℝ) i =
      w i.castSucc + if i ∈ f then w (Fin.last _) / f.card else 0 := fun _ => rfl
  refine (hBd z).trans ?_
  show _ ↔ S ∈ _
  by_cases hl : Fin.last T.numVertices ∈ S
  · have hpos : 0 < w (Fin.last _) :=
      lt_of_le_of_ne (hw _) (Ne.symm (Finset.mem_filter.1 hl).2)
    refine iff_of_false (fun hb => hfB ?_) ?_
    · refine hBd.mem_of_subset (hsub hb) hb (fun i hi => Finset.mem_filter.2
        ⟨Finset.mem_univ i, ?_⟩) (Finset.card_pos.1 (by omega))
      rw [hz, if_pos hi]
      exact (add_pos_of_nonneg_of_pos (hw _) (div_pos hpos (by positivity))).ne'
    · rintro ⟨r, -, e⟩
      obtain ⟨i, -, hi⟩ := Finset.mem_image.1 ((Finset.ext_iff.1 e _).2 hl)
      exact Fin.castSucc_ne_last i hi
  · have h0 : w (Fin.last _) = 0 :=
      not_not.1 fun h => hl (Finset.mem_filter.2 ⟨Finset.mem_univ _, h⟩)
    have hsupp :
        Finset.univ.filter (fun i => (z : Fin T.numVertices → ℝ) i ≠ 0) = oldPart S := by
      ext i
      simp [hz, h0, oldPart, S]
    rw [hsupp]
    refine ⟨fun h => ⟨_, h, image_oldPart hl⟩, ?_⟩
    rintro ⟨r, hr, e⟩
    rwa [show oldPart S = r from Finset.image_injective (Fin.castSucc_injective _)
      ((image_oldPart hl).trans e.symm)]

omit [T2Space W] [CompactSpace W] [ChartedSpace (EuclideanHalfSpace (2 + 1)) W]
  [IsManifold (𝓡∂ (2 + 1)) 1 W] in
open Classical in
/-- The boundary faces survive the starring. -/
theorem image_castSucc_subset_faces (hsub : Bd ⊆ T.faces) {f : Finset (Fin T.numVertices)}
    (hf : f ∈ T.complex.faces) (h2 : 1 < f.card) (hdown : ∀ s ∈ Bd, ¬f ⊆ s) :
    (fun s => s.image Fin.castSucc) '' Bd ⊆ (starTriangulation T f hf h2).faces := by
  rintro _ ⟨s, hs, rfl⟩
  have hl : Fin.last T.numVertices ∉ s.image Fin.castSucc := fun h => by
    obtain ⟨i, -, hi⟩ := Finset.mem_image.1 h
    exact Fin.castSucc_ne_last i hi
  have e : oldPart (s.image Fin.castSucc) = s :=
    Finset.image_injective (Fin.castSucc_injective _) (image_oldPart hl)
  refine (mem_starComplex (hf := hf) (h2 := h2)).2
    ⟨(T.nonempty_of_mem s (hsub hs)).image _, fun h => hdown s hs (h.trans_eq e), ?_⟩
  exact (if_neg hl).mpr ((congrArg (· ∈ baseFaces T.complex) e).mpr (Or.inr (hsub hs)))

omit [T2Space W] [CompactSpace W] [IsManifold (𝓡∂ (2 + 1)) 1 W]
  [ChartedSpace (EuclideanHalfSpace (2 + 1)) W] in
/-- The renamed boundary faces are the same after starring. -/
theorem boundFaces_starred {f : Finset (Fin T.numVertices)} (hf : f ∈ T.complex.faces)
    (h2 : 1 < f.card) :
    boundFaces (starTriangulation T f hf h2) ((fun s => s.image Fin.castSucc) '' Bd) =
      boundFaces T Bd := by
  classical
  have himg : ∀ s : Finset (Fin T.numVertices),
      (s.image Fin.castSucc).image (Fin.valEmbedding : Fin (T.numVertices + 1) ↪ ℕ) =
        s.image Fin.valEmbedding := fun s => Finset.image_image
  ext t
  constructor
  · rintro ⟨_, rfl | ⟨s, hs, rfl⟩, rfl⟩
    · exact ⟨∅, Or.inl rfl, rfl⟩
    · exact ⟨s, Or.inr hs, (himg s).symm⟩
  · rintro ⟨s, rfl | hs, rfl⟩
    · exact ⟨∅, Or.inl rfl, rfl⟩
    · exact ⟨_, Or.inr ⟨s, hs, rfl⟩, himg s⟩

open Classical in
/-- The faces that spoil fullness. -/
def badFaces (T : TriangulationB W) (Bd : Set (Finset (Fin T.numVertices))) :
    Set (Finset (Fin T.numVertices)) :=
  {s | s ∈ T.faces ∧ (∀ a ∈ s, {a} ∈ Bd) ∧ s ∉ Bd}

omit [T2Space W] [CompactSpace W] [IsManifold (𝓡∂ (2 + 1)) 1 W]
  [ChartedSpace (EuclideanHalfSpace (2 + 1)) W] in
open Classical in
/-- Starring a spoiling face leaves fewer of them. -/
theorem ncard_badFaces_lt {f : Finset (Fin T.numVertices)} (hbad : f ∈ badFaces T Bd)
    (hf : f ∈ T.complex.faces) (h2 : 1 < f.card) :
    (badFaces (starTriangulation T f hf h2) ((fun s => s.image Fin.castSucc) '' Bd)).ncard <
      (badFaces T Bd).ncard := by
  have hfin : (badFaces T Bd).Finite := Set.toFinite _
  refine lt_of_le_of_lt ?_ (Set.ncard_sdiff_singleton_lt_of_mem hbad hfin)
  have hlast : ∀ s ∈ badFaces (starTriangulation T f hf h2)
      ((fun s => s.image Fin.castSucc) '' Bd), Fin.last _ ∉ s := fun s hs hl => by
    obtain ⟨u, -, e⟩ := hs.2.1 _ hl
    obtain ⟨i, -, hi⟩ := Finset.mem_image.1
      ((show u.image Fin.castSucc = {Fin.last _} from e).symm ▸ Finset.mem_singleton_self _)
    exact Fin.castSucc_ne_last i hi
  refine Set.ncard_le_ncard_of_injOn oldPart (fun s hs => ?_) (fun s hs s' hs' e => ?_)
    hfin.sdiff
  · have hl := hlast s hs
    obtain ⟨hne, hnot, hm⟩ := (mem_starComplex (hf := hf) (h2 := h2)).1 hs.1
    have hm' : oldPart s ∈ baseFaces T.complex := (if_neg hl).mp hm
    refine ⟨⟨hm'.resolve_left ?_, fun a ha => ?_,
        fun h => hs.2.2 ⟨_, h, image_oldPart hl⟩⟩,
      fun h => hnot (Set.mem_singleton_iff.1 h).ge⟩
    · exact (Finset.image_nonempty.1 (show ((oldPart s).image Fin.castSucc).Nonempty by
        rwa [image_oldPart hl])).ne_empty
    · obtain ⟨u, hu, e⟩ := hs.2.1 _ (mem_oldPart.1 ha)
      exact Finset.image_injective (Fin.castSucc_injective _)
        (e.trans (Finset.image_singleton ..).symm) ▸ hu
  · rw [← image_oldPart (hlast s hs), ← image_oldPart (hlast s' hs'), e]

/-- **The capped complex of any triangulation has spheres as links.** -/
theorem sphereLinks_capped (T : TriangulationB W) (Bd : Set (Finset (Fin T.numVertices)))
    (hsub : Bd ⊆ T.faces) (hBd : IsBoundarySet (m := 2) T Bd) :
    SphereLinks none (3 + 1)
      (capped (boundFaces T Bd) (⟨T, Fin.valEmbedding⟩ : NamedTriangulation W ℕ).faces) := by
  classical
  induction k : (badFaces T Bd).ncard using Nat.strong_induction_on generalizing T Bd with
  | _ n ih =>
  subst k
  rcases Set.eq_empty_or_nonempty (badFaces T Bd) with hbad | ⟨f, hbad⟩
  · exact sphereLinks_capped_of_full hBd hsub fun s hs hv =>
      by_contra fun h => Set.eq_empty_iff_forall_notMem.1 hbad s ⟨hs, hv, h⟩
  have h2 : 1 < f.card := by
    by_contra hc
    obtain ⟨a, rfl⟩ := Finset.card_eq_one.1
      (le_antisymm (not_lt.1 hc) (T.nonempty_of_mem f hbad.1).card_pos)
    exact hbad.2.2 (hbad.2.1 a (Finset.mem_singleton_self a))
  have hdown : ∀ s ∈ Bd, ¬f ⊆ s := fun s hs h =>
    hbad.2.2 (hBd.mem_of_subset (hsub hs) hs h (Finset.card_pos.1 (by omega)))
  have hrec := ih _ (ncard_badFaces_lt hbad hbad.1 h2) _ _
    (image_castSucc_subset_faces hsub hbad.1 h2 hdown)
    (isBoundarySet_starred hsub hBd hbad.1 h2 hbad.2.2) rfl
  rw [boundFaces_starred] at hrec
  exact sphereLinks_capped_of_starred hbad.1 h2 hsub (isFiniteComplex_boundFaces hsub hBd)
    hbad.2.2 hrec

open Classical in
/-- **A full boundary with the same value.**  A triangulation of no class with fundamental signs
has another one with fundamental signs and the same value, in which the boundary is the full
subcomplex on the old boundary vertices, with the old faces, points and order. -/
theorem exists_isBoundaryVertexSet_eq (hv : IsChangeInvariant (d := 2) o v)
    (T : TriangulationB W) (Bd : Set (Finset (Fin T.numVertices))) (hsub : Bd ⊆ T.faces)
    (hBd : IsBoundarySet (m := 2) T Bd) {ε : T.Simplex 3 → ℤˣ}
    (hε : Manifold.IsFundamentalCycle o (T.signedChain ε))
    (h : Fin T.numVertices → Fin T.numVertices → PUnit.{1}) :
    ∃ (T' : TriangulationB W) (ι : Fin T.numVertices → Fin T'.numVertices)
      (ε' : T'.Simplex 3 → ℤˣ),
      StrictMono ι ∧
      IsBoundaryVertexSet (m := 2) T'
        ((Finset.univ.filter fun a => ({a} : Finset _) ∈ Bd).image ι) ∧
      (∀ s : Finset (Fin T.numVertices), (∀ a ∈ s, {a} ∈ Bd) →
        (s.image ι ∈ T'.faces ↔ s ∈ Bd)) ∧
      (∀ (y : T.complex.stdRealization) (z : T'.complex.stdRealization),
        Finset.univ.filter (fun i => (y : Fin T.numVertices → ℝ) i ≠ 0) ∈ Bd →
        (∀ a, (z : Fin T'.numVertices → ℝ) (ι a) = (y : Fin T.numVertices → ℝ) a) →
          T'.toHomeomorph z = T.toHomeomorph y) ∧
      Manifold.IsFundamentalCycle o (T'.signedChain ε') ∧ ∀ h', v T' ε' h' = v T ε h := by
  induction k : (badFaces T Bd).ncard using Nat.strong_induction_on generalizing T Bd with
  | _ n ih =>
  subst k
  rcases Set.eq_empty_or_nonempty (badFaces T Bd) with hbad | ⟨f, hbad⟩
  · have hfull : ∀ s ∈ T.faces, (∀ a ∈ s, {a} ∈ Bd) → s ∈ Bd := fun s hs hv' =>
      by_contra fun h' => Set.eq_empty_iff_forall_notMem.1 hbad s ⟨hs, hv', h'⟩
    refine ⟨T, id, ε, strictMono_id, ?_, fun s hs => ?_, fun y z _ e => ?_, hε,
      fun h' => congrArg (v T ε) (Subsingleton.elim _ _)⟩
    · rw [Finset.image_id]
      exact isBoundaryVertexSet_of_full hBd hsub hfull
    · rw [Finset.image_id]
      exact ⟨fun h' => hfull s h' hs, fun h' => hsub h'⟩
    · exact congrArg T.toHomeomorph (Subtype.ext (funext e))
  have h2 : 1 < f.card := by
    by_contra hc
    obtain ⟨a, rfl⟩ := Finset.card_eq_one.1
      (le_antisymm (not_lt.1 hc) (T.nonempty_of_mem f hbad.1).card_pos)
    exact hbad.2.2 (hbad.2.1 a (Finset.mem_singleton_self a))
  have hdown : ∀ s ∈ Bd, ¬f ⊆ s := fun s hs h' =>
    hbad.2.2 (hBd.mem_of_subset (hsub hs) hs h' (Finset.card_pos.1 (by omega)))
  obtain ⟨ε₁, hε₁, hval⟩ := exists_eq_starred hv hsub hBd
    (sphereLinks_capped T Bd hsub hBd)
    hbad.1 h2 hbad.2.2 hε h
  set T₁ := starTriangulation T f hbad.1 h2
  obtain ⟨T', ι, ε', hι, hV, hfaces, hpts, hε', hval'⟩ :=
    ih _ (ncard_badFaces_lt hbad hbad.1 h2) T₁ _
      (image_castSucc_subset_faces hsub hbad.1 h2 hdown)
      (isBoundarySet_starred hsub hBd hbad.1 h2 hbad.2.2) hε₁ (fun _ _ => PUnit.unit) rfl
  have hmem : ∀ s : Finset (Fin T.numVertices),
      s.image Fin.castSucc ∈ (fun s => s.image Fin.castSucc) '' Bd ↔ s ∈ Bd := fun s =>
    (Finset.image_injective (Fin.castSucc_injective _)).mem_set_image
  refine ⟨T', fun a => ι (Fin.castSucc a), ε', hι.comp Fin.strictMono_castSucc, ?_,
    fun s hs => ?_, fun y z hy e => ?_, hε', fun h' => (hval' h').trans (hval _)⟩
  · convert hV using 1
    ext i
    simp only [Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and]
    constructor
    · rintro ⟨a, ha, rfl⟩
      exact ⟨_, ⟨{a}, ha, Finset.image_singleton ..⟩, rfl⟩
    · rintro ⟨j, ⟨u, hu, e⟩, rfl⟩
      obtain ⟨a, -, rfl⟩ := Finset.mem_image.1
        ((show u.image Fin.castSucc = {j} from e).symm ▸ Finset.mem_singleton_self j)
      refine ⟨a, ?_, rfl⟩
      rwa [show ({a} : Finset _) = u from Finset.image_injective (Fin.castSucc_injective _)
        ((Finset.image_singleton ..).trans e.symm)]
  · have h' := hfaces (s.image Fin.castSucc) (fun b hb => by
      obtain ⟨a, ha, rfl⟩ := Finset.mem_image.1 hb
      exact ⟨{a}, hs a ha, Finset.image_singleton ..⟩)
    exact (iff_of_eq (congrArg (· ∈ T'.faces)
      (Finset.image_image (f := Fin.castSucc) (g := ι) (s := s)).symm)).trans (h'.trans (hmem s))
  · let w : Fin (T.numVertices + 1) → ℝ := Fin.snoc (y : Fin T.numVertices → ℝ) 0
    set u := Finset.univ.filter fun i => (y : Fin T.numVertices → ℝ) i ≠ 0
    obtain ⟨r, -, hyr⟩ := mem_iUnion₂.1 y.2
    have hwu : w ∈ closedFace (u.image Fin.castSucc) := by
      refine ⟨⟨Fin.lastCases (by simp [w]) fun i => by simpa [w] using hyr.1.1 i,
        by rw [Fin.sum_univ_castSucc]; simpa [w] using hyr.1.2⟩, fun j hj => ?_⟩
      refine Fin.lastCases (motive := fun j => j ∉ u.image Fin.castSucc → w j = 0)
        (by simp [w]) (fun i hi => ?_) j hj
      simp only [w, Fin.snoc_castSucc]
      exact by_contra fun h' =>
        hi (Finset.mem_image_of_mem _ (Finset.mem_filter.2 ⟨Finset.mem_univ i, h'⟩))
    let y₁ : T₁.complex.stdRealization :=
      ⟨w, mem_iUnion₂.2
        ⟨_, image_castSucc_subset_faces hsub hbad.1 h2 hdown ⟨u, hy, rfl⟩, hwu⟩⟩
    have hsupp : Finset.univ.filter (fun j => w j ≠ 0) = u.image Fin.castSucc := by
      ext j
      refine Fin.lastCases ?_ (fun i => ?_) j
      · simp [w, Fin.castSucc_ne_last]
      · simp [w, u]
    have hy₁ : T₁.toHomeomorph y₁ = T.toHomeomorph y := by
      refine congrArg T.toHomeomorph (Subtype.ext (funext fun i => ?_))
      show w i.castSucc + (if i ∈ f then w (Fin.last _) / f.card else 0) = _
      simp [w]
    rw [← hy₁]
    refine hpts y₁ z (hsupp.symm ▸ ⟨u, hy, rfl⟩) fun j => ?_
    -- the coordinates of `z` off the old vertices vanish
    obtain ⟨t, -, hzt⟩ := mem_iUnion₂.1 z.2
    refine Fin.lastCases ?_ (fun a => ?_) j
    · show _ = w (Fin.last _)
      rw [show w (Fin.last _) = 0 by simp [w]]
      refine le_antisymm ?_ (hzt.1.1 _)
      have hnot : ι (Fin.last _) ∉ Finset.univ.image fun a => ι (Fin.castSucc a) := fun h' => by
        obtain ⟨a, -, ha⟩ := Finset.mem_image.1 h'
        exact Fin.castSucc_ne_last a (hι.injective ha)
      have hle := Finset.sum_le_univ_sum_of_nonneg
        (s := insert (ι (Fin.last _)) (Finset.univ.image fun a => ι (Fin.castSucc a)))
        (fun i => hzt.1.1 i)
      rw [Finset.sum_insert hnot, Finset.sum_image fun a _ b _ e' =>
        Fin.castSucc_injective _ (hι.injective e'), hzt.1.2] at hle
      simp only [e, hyr.1.2] at hle
      linarith
    · show _ = w a.castSucc
      simp [w, e a]

end ShortProofs.TVInvariance

end
