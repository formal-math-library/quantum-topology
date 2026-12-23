/-
An invariant value of two triangulations of a manifold with the same boundary.
-/
import Canon.DefectTQFT.HQFT.Comparison.Proofs.RelTop.Links
import Canon.DefectTQFT.Orbifold.Proofs.Invariance.OrientedChain
import Canon.DefectTQFT.Proofs.PL.Degree
import Canon.DefectTQFT.Proofs.SurgeryHQFT.Labels.Invariance
import Canon.DefectTQFT.Proofs.SurgeryHQFT.Labels.Transport
import Canon.Lemmas.Manifold.Orientation.InteriorClass
import Canon.Bridge.Proofs.PiecewiseLinear.Ends.Transport
import Canon.Lemmas.FurtherProofs.HQFTComparison.Proofs.PLMapRel

/-!
# One value relative to the boundary of a manifold

Let `X` be a compact oriented three-manifold with boundary and `v` a quantity of its
triangulations with signs that is invariant under changes.  Two triangulations of `X`, of no
class, that have the same boundary with the same order on its edges and the fundamental signs
have the same value.

## Main results

* `ShortProofs.TVInvariance.exists_plHomeomorph_boundaryMatch`: a piecewise linear
  homeomorphism of the complexes over the identity of the boundary, homotopic to the identity
  relative to the boundary.
* `ShortProofs.TVInvariance.eq_of_boundaryMatch`: the equality of the values.
-/

open Set Function AbstractSimplicialComplex DefectTQFT DefectTQFT.Away
open FieldTheoryResults.Orbifold (BoundaryMatch)
open Canon.Stellar (baseFaces push)
open scoped Manifold

noncomputable section

namespace ShortProofs.TVInvariance

variable {X : Type} [TopologicalSpace X] [T2Space X] [CompactSpace X]
  [ChartedSpace (EuclideanHalfSpace (2 + 1)) X] [IsManifold (𝓡∂ (2 + 1)) 1 X]
  {o : Manifold.Orientation (𝓡∂ (2 + 1)) X} {S T : TriangulationB X}

omit [IsManifold (𝓡∂ (2 + 1)) 1 X] in
/-- A compact manifold with boundary as a topological manifold. -/
theorem isTopologicalManifoldWithBoundary_of_compact :
    Canon.IsTopologicalManifoldWithBoundary 3 X := by
  have : SecondCountableTopology (EuclideanHalfSpace (2 + 1)) :=
    inferInstanceAs (SecondCountableTopology {x : EuclideanSpace ℝ (Fin (2 + 1)) // 0 ≤ x 0})
  have : SecondCountableTopology X :=
    ChartedSpace.secondCountable_of_sigmaCompact (EuclideanHalfSpace (2 + 1)) X
  exact Canon.isTopologicalManifoldWithBoundary_of_chartedSpace (n := 2 + 1)

/-- **Comparing two triangulations relative to the boundary.**  Over an oriented manifold two
triangulations with the same boundary have complexes that are piecewise linearly homeomorphic
over the identity of the boundary, by a map homotopic to the identity relative to it. -/
theorem exists_plHomeomorph_boundaryMatch [Nonempty X] (o : Manifold.Orientation (𝓡∂ (2 + 1)) X)
    (D : BoundaryMatch T S ((𝓡∂ (2 + 1)).boundary X)) :
    ∃ (g : Canon.PLHomeomorph T.complex S.complex)
      (cc : C(T.complex.stdRealization, S.complex.stdRealization)),
      (∀ y, (cc y : Fin S.numVertices → ℝ) = g.toFun y.1) ∧
        (∀ y, T.toHomeomorph y ∈ (𝓡∂ (2 + 1)).boundary X →
          S.toHomeomorph (cc y) = T.toHomeomorph y) ∧
        (T.toHomeomorph : C(T.complex.stdRealization, X)).HomotopicRel
          ((S.toHomeomorph : C(S.complex.stdRealization, X)).comp cc)
          (T.toHomeomorph ⁻¹' (𝓡∂ (2 + 1)).boundary X) := by
  obtain ⟨μ⟩ := Manifold3.nonempty_rOrientation_compl_boundary (N := X) ⟨o⟩
  obtain ⟨q, cq, hq, hcq, hfix, hH⟩ := FieldTheoryResults.HQFTComparison.exists_plMap_rel
    isTopologicalManifoldWithBoundary_of_compact
    (Canon.manifoldBoundary_eq_boundary (n := 2 + 1)).symm μ
    ((𝓡∂ (2 + 1)).isClosed_boundary (n := 1) (by simp)) D
  set K := (⟨T.numVertices, T.complex, T.toHomeomorph⟩ : Canon.Triangulation X).geometricComplex
  have hK : K.space = T.complex.stdRealization := Canon.Triangulation.space_geometricComplex _
  obtain ⟨r, hr, hinv⟩ := Canon.Ends.exists_symm_space (L := K)
    (Canon.Triangulation.finite_faces_geometricComplex _) (f := q) (by rw [hK]; exact hq)
  rw [hK] at hr hinv
  exact ⟨⟨q, r, hq.bijOn.mapsTo, hr.bijOn.mapsTo, hinv.1, hinv.2, hq.isPiecewiseAffineOn,
    hr.isPiecewiseAffineOn⟩, cq, hcq, hfix, hH⟩

variable (M : BoundaryMatch S T ((𝓡∂ (2 + 1)).boundary X))

omit [T2Space X] [CompactSpace X] [IsManifold (𝓡∂ (2 + 1)) 1 X] in
/-- A point over the boundary in one triangulation is given in the other by the same common
coordinates. -/
theorem exists_matched_point (y : S.complex.stdRealization)
    (hy : ∀ i, (y : Fin S.numVertices → ℝ) i ≠ 0 → i ∈ range M.left) :
    ∃ z : T.complex.stdRealization, T.toHomeomorph z = S.toHomeomorph y ∧
      (∀ u, (z : Fin T.numVertices → ℝ) (M.right u) = (y : Fin S.numVertices → ℝ) (M.left u)) ∧
      ∀ a, (z : Fin T.numVertices → ℝ) a ≠ 0 → a ∈ range M.right := by
  classical
  -- the point with the common coordinates of `y`
  set w : Fin T.numVertices → ℝ := extend M.right (fun u => y.1 (M.left u)) 0
  obtain ⟨s, hs, hys⟩ := mem_iUnion₂.1 y.2
  set F := Finset.univ.filter fun u => y.1 (M.left u) ≠ 0
  have hy0 : ∀ i, i ∉ range M.left → y.1 i = 0 := fun i hi => by_contra fun h => hi (hy i h)
  have hsum : ∑ u, y.1 (M.left u) = 1 :=
    (Fintype.sum_of_injective M.left M.left.injective _ _ (fun i hi => hy0 i hi)
      fun _ => rfl).trans hys.1.2
  obtain ⟨u₀, -, hu₀⟩ := Finset.exists_ne_zero_of_sum_ne_zero (hsum.trans_ne one_ne_zero)
  have hF : F.image M.left ∈ S.faces := by
    refine S.down_closed s hs _ (fun i hi => ?_)
      ⟨M.left u₀, Finset.mem_image_of_mem _ (Finset.mem_filter.2 ⟨Finset.mem_univ _, hu₀⟩)⟩
    obtain ⟨u, hu, rfl⟩ := Finset.mem_image.1 hi
    exact by_contra fun h => (Finset.mem_filter.1 hu).2 (hys.2 _ h)
  have hw : ∀ u, w (M.right u) = y.1 (M.left u) := M.right.injective.extend_apply _ _
  have hw0 : ∀ a, a ∉ range M.right → w a = 0 := fun a ha => extend_apply' _ _ _ ha
  have hwT : w ∈ T.complex.stdRealization := by
    refine mem_iUnion₂.2 ⟨_, (M.mem_iff F).1 hF, ⟨fun a => ?_, ?_⟩, fun a ha => ?_⟩
    · by_cases h : a ∈ range M.right
      · obtain ⟨v, rfl⟩ := h
        exact (hys.1.1 _).trans_eq (hw v).symm
      · exact (hw0 a h).ge
    · exact (Fintype.sum_of_injective M.right M.right.injective _ _ (fun a h => hw0 a h)
        fun v => (hw v).symm).symm.trans hsum
    · by_cases h : a ∈ range M.right
      · obtain ⟨v, rfl⟩ := h
        exact (hw v).trans (not_not.1 fun hne => ha
          (Finset.mem_image_of_mem _ (Finset.mem_filter.2 ⟨Finset.mem_univ _, hne⟩)))
      · exact hw0 a h
  have hwsupp : ∀ a, w a ≠ 0 → a ∈ range M.right := fun a ha =>
    by_contra fun h => ha (hw0 a h)
  exact ⟨⟨w, hwT⟩, (M.apply_eq y ⟨w, hwT⟩ hy hwsupp fun v => (hw v).symm).symm, hw, hwsupp⟩

open Classical in
omit [T2Space X] [CompactSpace X] [IsManifold (𝓡∂ (2 + 1)) 1 X] in
/-- A homeomorphism over the identity of the boundary keeps the named carriers there. -/
theorem carrier_agree {θ : Fin S.numVertices ↪ ℕ} {θ' : Fin T.numVertices ↪ ℕ}
    (hθ : ∀ u, θ' (M.right u) = θ (M.left u))
    (hθ' : ∀ a, θ' a ∈ (Finset.univ.image M.left).image θ → a ∈ range M.right)
    (g : Canon.PLHomeomorph S.complex T.complex)
    {cc : C(S.complex.stdRealization, T.complex.stdRealization)}
    (hcc : ∀ y, (cc y : Fin T.numVertices → ℝ) = g.toFun y.1)
    (hfix : ∀ y, S.toHomeomorph y ∈ (𝓡∂ (2 + 1)).boundary X →
      T.toHomeomorph (cc y) = S.toHomeomorph y)
    (x : Fin S.numVertices → ℝ) (hx : x ∈ Canon.geometricRealization S.complex)
    (hor : (Finset.univ.filter (x · ≠ 0)).image θ ⊆ (Finset.univ.image M.left).image θ ∨
      (Finset.univ.filter (g.toFun x · ≠ 0)).image θ' ⊆ (Finset.univ.image M.left).image θ) :
    (Finset.univ.filter (x · ≠ 0)).image θ =
      (Finset.univ.filter (g.toFun x · ≠ 0)).image θ' := by
  let z : S.complex.stdRealization := ⟨x, hx⟩
  have hz : ∀ i, x i ≠ 0 → i ∈ range M.left := by
    rcases hor with h | h
    · intro i hi
      obtain ⟨j, hj, e⟩ := Finset.mem_image.1
        (h (Finset.mem_image_of_mem θ (Finset.mem_filter.2 ⟨Finset.mem_univ i, hi⟩)))
      obtain ⟨u, -, rfl⟩ := Finset.mem_image.1 hj
      exact ⟨u, θ.injective e⟩
    · obtain ⟨y, hy, -, hys⟩ := exists_matched_point M.symm (cc z) fun a ha => hθ' a
        (h (Finset.mem_image_of_mem θ' (Finset.mem_filter.2 ⟨Finset.mem_univ a, hcc z ▸ ha⟩)))
      have e : cc y = cc z :=
        T.toHomeomorph.injective ((hfix y ((M.mem_left y).2 hys)).trans hy)
      obtain rfl : y = z := Subtype.ext (g.leftInvOn.injOn y.2 z.2
        (((hcc y).symm.trans (congrArg Subtype.val e)).trans (hcc z)))
      exact hys
  obtain ⟨z', hz', hzu, hzs⟩ := exists_matched_point M z hz
  have hgx : g.toFun x = (z' : Fin T.numVertices → ℝ) :=
    (hcc z).symm.trans (congrArg Subtype.val
      (T.toHomeomorph.injective ((hfix z ((M.mem_left z).2 hz)).trans hz'.symm)))
  rw [hgx]
  ext c
  simp only [Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and]
  constructor
  · rintro ⟨i, hi, rfl⟩
    obtain ⟨u, rfl⟩ := hz i hi
    exact ⟨M.right u, (hzu u).trans_ne hi, hθ u⟩
  · rintro ⟨a, ha, rfl⟩
    obtain ⟨u, rfl⟩ := hzs a ha
    exact ⟨M.left u, (hzu u).symm.trans_ne ha, (hθ u).symm⟩

/-- Numbers for the vertices of the second triangulation that agree on the common vertices with
those of the first and are larger elsewhere. -/
theorem exists_matching_names {n N N' : ℕ} {ι : Fin n → Fin N} {κ : Fin n → Fin N'}
    (hι : Injective ι) (hκ : Injective κ) :
    ∃ θ : Fin N' ↪ ℕ, (∀ u, θ (κ u) = ι u) ∧ ∀ a, θ a < N → a ∈ range κ := by
  classical
  let φ : Fin N' → ℕ := fun a => if h : a ∈ range κ then ι h.choose else N + a
  have hφ : ∀ u, φ (κ u) = ι u := fun u => by
    have h : κ u ∈ range κ := mem_range_self u
    rw [show φ (κ u) = ι h.choose from dif_pos h, hκ h.choose_spec]
  have hlt : ∀ a, φ a < N → a ∈ range κ := fun a ha => by_contra fun h => by
    rw [show φ a = N + a from dif_neg h] at ha
    omega
  refine ⟨⟨φ, fun a b e => ?_⟩, hφ, hlt⟩
  by_cases ha : a ∈ range κ
  · obtain ⟨u, rfl⟩ := ha
    obtain ⟨w, rfl⟩ := hlt b (e ▸ (hφ u).trans_lt (ι u).isLt)
    exact congrArg κ (hι (Fin.ext ((hφ u).symm.trans (e.trans (hφ w)))))
  · by_cases hb : b ∈ range κ
    · obtain ⟨w, rfl⟩ := hb
      exact absurd (hlt a (e.symm ▸ (hφ w).trans_lt (ι w).isLt)) ha
    · rw [show φ a = N + a from dif_neg ha, show φ b = N + b from dif_neg hb] at e
      exact Fin.ext (Nat.add_left_cancel e)

/-- The faces below the apex of a cone over vertices. -/
theorem mem_apexFaces_coned {P : Finset ℕ} {K : Set (Finset ℕ)} {r : Finset ℕ} :
    r ∈ apexFaces (coned (P : Set ℕ) K) ↔ r ∈ K ∧ r ⊆ P := by
  show _ ∈ coned _ _ ↔ _
  rw [mem_coned, show Finset.eraseNone (insert none (r.image some)) = r by ext; simp]
  simp

open Classical in
/-- **One value relative to the boundary.** -/
theorem eq_of_boundaryMatch {α : Sort*}
    {v : ∀ T : TriangulationB X, (T.Simplex 3 → ℤˣ) →
      (Fin T.numVertices → Fin T.numVertices → PUnit.{1}) → α}
    (hv : IsChangeInvariant (d := 2) o v) [Nonempty X]
    (hlt : ∀ u w, {M.left u, M.left w} ∈ S.faces → M.left u < M.left w → M.right u < M.right w)
    {ε : S.Simplex 3 → ℤˣ} (hε : Manifold.IsFundamentalCycle o (S.signedChain ε))
    {ε' : T.Simplex 3 → ℤˣ} (hε' : Manifold.IsFundamentalCycle o (T.signedChain ε'))
    (h : Fin S.numVertices → Fin S.numVertices → PUnit.{1})
    (h' : Fin T.numVertices → Fin T.numVertices → PUnit.{1}) :
    v T ε' h' = v S ε h := by
  obtain ⟨g, cc, hcc, hfix, hH⟩ := exists_plHomeomorph_boundaryMatch o M
  obtain ⟨θ', hθ', hθ'lt⟩ :=
    exists_matching_names (N := S.numVertices) M.left.injective M.right.injective
  let θ : Fin S.numVertices ↪ ℕ := Fin.valEmbedding
  set P : Finset ℕ := (Finset.univ.image M.left).image θ with hPdef
  have hmemι : ∀ i, θ i ∈ P → i ∈ range M.left := fun i hi => by
    obtain ⟨j, hj, e⟩ := Finset.mem_image.1 hi
    obtain ⟨u, -, rfl⟩ := Finset.mem_image.1 hj
    exact ⟨u, θ.injective e⟩
  have hmemκ : ∀ a, θ' a ∈ P → a ∈ range M.right := fun a ha => hθ'lt a (by
    obtain ⟨j, -, e⟩ := Finset.mem_image.1 ha
    exact e ▸ j.isLt)
  have hPT : (Finset.univ.image M.right).image θ' = P := by
    rw [hPdef, Finset.image_image, Finset.image_image]
    exact Finset.image_congr fun u _ => hθ' u
  have hagree := carrier_agree M (θ := θ) hθ' hmemκ g hcc hfix
  have hB : IsBoundaryVertexSet (m := 2) S (Finset.univ.image M.left) :=
    fun y => (M.mem_left y).trans (forall₂_congr fun i _ => by simp)
  have hB' : IsBoundaryVertexSet (m := 2) T (Finset.univ.image M.right) :=
    fun y => (M.mem_right y).trans (forall₂_congr fun i _ => by simp)
  -- the links at the boundary
  have hM : Canon.IsTopologicalManifoldWithBoundary 3 X :=
    isTopologicalManifoldWithBoundary_of_compact
  have hbS : ∀ x : Canon.geometricRealization S.complex, S.toHomeomorph x ∈
      Canon.manifoldBoundary 3 X ↔ ∀ i, x.1 i ≠ 0 → i ∈ Finset.univ.image M.left := fun x => by
    rw [Canon.manifoldBoundary_eq_boundary (n := 2 + 1)]
    exact hB x
  have hbT : ∀ x : Canon.geometricRealization T.complex, T.toHomeomorph x ∈
      Canon.manifoldBoundary 3 X ↔ ∀ i, x.1 i ≠ 0 → i ∈ Finset.univ.image M.right := fun x => by
    rw [Canon.manifoldBoundary_eq_boundary (n := 2 + 1)]
    exact hB' x
  let S₀ : Canon.Triangulation X := ⟨S.numVertices, S.complex, S.toHomeomorph⟩
  let T₀ : Canon.Triangulation X := ⟨T.numVertices, T.complex, T.toHomeomorph⟩
  have hlink : ∀ u ∈ P, {u} ∈ Pachner.rename θ (baseFaces S.complex) →
      IsConeable P (Pachner.link (Pachner.rename θ (baseFaces S.complex)) {u}) := fun u hu _ => by
    obtain ⟨i, hi, rfl⟩ := Finset.mem_image.1 hu
    exact FieldTheoryResults.RelTop.isConeable_link (T := S₀) θ hM hbS hi
  have hlink' : ∀ u ∈ P, {u} ∈ Pachner.rename θ' (baseFaces T.complex) →
      IsConeable P (Pachner.link (Pachner.rename θ' (baseFaces T.complex)) {u}) := fun u hu _ => by
    rw [← hPT] at hu ⊢
    obtain ⟨i, hi, rfl⟩ := Finset.mem_image.1 hu
    exact FieldTheoryResults.RelTop.isConeable_link (T := T₀) θ' hM hbT hi
  -- the faces inside the boundary are triangles and their faces
  have hcard : ∀ b ∈ boundaryPart P (Pachner.rename θ (baseFaces S.complex)), b.card ≤ 3 := by
    intro b hb
    obtain ⟨⟨s, hs, rfl⟩, hsP⟩ := hb
    rw [Finset.card_image_of_injective _ θ.injective]
    rcases hs with rfl | hs
    · simp
    obtain ⟨x, hx, hpos⟩ := FieldTheoryResults.RelTop.exists_point_supported (T := S₀) hs
    have hxb := (S₀.mem_plBoundary_iff hM ⟨x.1, S₀.mem_space_geometricComplex x⟩).2 ((hbS x).2
      fun i hi => Finset.mem_image.2 (by
        obtain ⟨u, hu⟩ := hmemι i (hsP (Finset.mem_image_of_mem θ
          (by_contra fun hn => hi (hx.2 i hn))))
        exact ⟨u, Finset.mem_univ u, hu⟩))
    obtain ⟨F, hF, hsF⟩ := Canon.Triangulation.exists_isBoundaryTriangle_superset
      (S₀.isPLManifoldSet_geometricComplex hM) hs
      (Canon.mem_openFace_map_unitVertex hx hpos) hxb
    obtain ⟨_, -, -, hF3⟩ := (Canon.TetraComplex.mem_triangles _).1 hF.1
    exact hF3 ▸ Finset.card_le_card hsF
  -- the chain of changes
  let p : NamedTriangulation X ℕ := ⟨S, θ⟩
  let p' : NamedTriangulation X ℕ := ⟨T, θ'⟩
  let D : Option ℕ → Option ℕ → PUnit.{1} := fun _ _ => PUnit.unit
  have hflat : ∀ K : Set (Finset (Option ℕ)), IsFlatOff none K D :=
    fun _ _ _ _ _ _ _ _ _ _ => Subsingleton.elim _ _
  have hlinks : SphereLinks none (2 + 1 + 1) (coned (P : Set ℕ) p.faces) :=
    FieldTheoryResults.RelTop.sphereLinks_coned (T := S₀) θ hM hbS
  obtain ⟨C, hC, hCb, -⟩ := exists_coneChain p.isFiniteComplex_faces
    (isRelativeCycle_push_signedTuples hB hε θ)
  have hne : ∀ R : TriangulationB X, Nonempty (Fin R.numVertices) := fun R => by
    by_contra hno
    rw [not_nonempty_iff] at hno
    simpa using (realization_subset_stdSimplex R.complex
      (R.toHomeomorph.symm (Classical.arbitrary X)).2).2
  have := hne S
  have := hne T
  obtain ⟨z, χ, χ', q, C', hcar, hzC, hzC', -, hch⟩ :=
    exists_labelledChain_transport (P := P) (n := 2 + 1) (by omega) θ θ' g hagree hlink hlink'
      hcard hlinks (hflat _) (hflat _) (fun _ _ _ => rfl)
      (fun _ _ _ _ _ _ _ _ => ⟨fun _ => 1, fun _ _ _ => rfl, fun _ _ _ => Subsingleton.elim _ _⟩)
      hC
  have hinj : Injective (push θ : ((Fin (2 + 1 + 1) → Fin S.numVertices) →₀ ℤ) → _) :=
    Finsupp.mapDomain_injective θ.injective.comp_left
  have hχ : push χ z = signedTuples S ε := hinj (hzC.trans hCb)
  have hface : ∀ {R : TriangulationB X} {η : Fin R.numVertices ↪ ℕ}
      {j : Fin M.card → Fin R.numVertices},
      IsBoundaryVertexSet (m := 2) R (Finset.univ.image j) → (∀ a, η a ∈ P → a ∈ range j) →
      ∀ {b : Finset (Fin R.numVertices)}, b.image η ⊆ P → ∀ y : R.complex.stdRealization,
      (y : Fin R.numVertices → ℝ) ∈ closedFace b →
        R.toHomeomorph y ∈ (𝓡∂ (2 + 1)).boundary X := fun {R η j} hR hη b hb y hy =>
    (hR y).2 fun a ha => by
      obtain ⟨u, rfl⟩ := hη a (hb (Finset.mem_image_of_mem η
        (AbstractSimplicialComplex.mem_of_mem_closedFace_of_ne_zero hy ha)))
      exact Finset.mem_image_of_mem j (Finset.mem_univ u)
  have hχ' : push χ' z = signedTuples T ε' :=
    push_eq_signedTuples_of_homotopicRel hε hε' hcar.mapDomain_swap (q := g.toFun ∘ q)
      hcar.placed hcar.placed'
      (fun r hr => (hcar.boundary r hr).imp fun b hb => ⟨hface hB hmemι hb.1, hb.2⟩)
      (fun r hr => (hcar.boundary' r hr).imp fun b hb => ⟨hface hB' hmemκ hb.1, hb.2⟩)
      cc (fun s hs x y hy => by rw [hcc, hy]; exact hcar.linear s hs x) hH hχ
  -- compare the ends
  have hnone : {none} ∈ coned (P : Set ℕ) p.faces :=
    ⟨by simpa using p.isFiniteComplex_faces.empty_mem, fun _ => by simp⟩
  have hbd : ∀ y, S.toHomeomorph y ∈ (𝓡∂ (2 + 1)).boundary X ↔
      InFaces (apexFaces (coned (P : Set ℕ) p.faces)) (p.coord y) := fun y => by
    refine (hB y).trans ⟨fun hy => ?_, fun hy i hi => ?_⟩
    · obtain ⟨r, hr, hiff, h0, hsum⟩ :=
        (p.inFaces_coord y).exists_support p.isFiniteComplex_faces
      refine ⟨r, mem_apexFaces_coned.2 ⟨hr, fun w hw => ?_⟩, h0,
        fun w hw => not_not.1 (mt (hiff w).2 hw), hsum⟩
      obtain ⟨i, hi⟩ : ∃ i, θ i = w := by
        by_contra hne
        exact (hiff w).1 hw (Function.extend_apply' (f := p.name) _ _ w hne)
      exact Finset.mem_image.2 ⟨i, hy i ((p.coord_name y i) ▸ hi.symm ▸ (hiff w).1 hw), hi⟩
    · obtain ⟨r, hr, -, hsupp, -⟩ := hy
      obtain ⟨j, hj, e⟩ := Finset.mem_image.1 ((mem_apexFaces_coned.1 hr).2
        (show θ i ∈ r from by_contra fun hn =>
          hi ((p.coord_name y i).symm.trans (hsupp _ hn))))
      exact θ.injective e ▸ hj
  refine Eq.trans ?_ (Eq.trans (IsChangeInvariant.eq_of_labelledChain hv (p := p) (p' := p')
    hch (isFiniteComplex_coned p.isFiniteComplex_faces) hlinks hnone base_coned.symm
    base_coned.symm (isTopCycle_coe hC) (hflat _) hbd ?_ ?_ hε ?_ hε' ?_) ?_)
  · exact congrArg (v T ε') (Subsingleton.elim _ _)
  · -- the same points of the boundary
    intro y y' hy e
    obtain ⟨z', hz', hzu, hzs⟩ := exists_matched_point M y ((M.mem_left y).1 ((hbd y).2 hy))
    refine hz'.symm.trans (congrArg T.toHomeomorph (Subtype.ext (funext fun a => ?_)))
    have hy' : ∀ a, (y' : Fin T.numVertices → ℝ) a = p.coord y (θ' a) := fun a =>
      (p'.coord_name y' a).symm.trans (congrFun e _).symm
    by_cases ha : a ∈ range M.right
    · obtain ⟨u, rfl⟩ := ha
      rw [hzu, hy', hθ' u]
      exact (p.coord_name y (M.left u)).symm
    · rw [show (z' : Fin T.numVertices → ℝ) a = 0 from by_contra fun h => ha (hzs a h), hy']
      by_contra hne
      obtain ⟨r, hr, -, hsupp, -⟩ := hy
      exact ha (hmemκ a ((mem_apexFaces_coned.1 hr).2
        (by_contra fun hn => hne (hsupp _ hn).symm)))
  · -- the same order on the edges of the boundary
    intro i j i' j' hi hj hbe hij
    obtain ⟨hf, hsub⟩ := mem_apexFaces_coned.1 hbe
    obtain ⟨u, rfl⟩ := hmemι i (hsub (Finset.mem_insert_self _ _))
    obtain ⟨w, rfl⟩ := hmemι j (hsub (Finset.mem_insert_of_mem (Finset.mem_singleton_self _)))
    obtain rfl : M.right u = i' := θ'.injective ((hθ' u).trans hi)
    obtain rfl : M.right w = j' := θ'.injective ((hθ' w).trans hj)
    refine hlt u w ?_ hij
    obtain ⟨r, hr, he⟩ := hf
    have he' : r.image θ = ({M.left u, M.left w} : Finset _).image θ :=
      (show r.image θ = _ from he).trans (by rw [Finset.image_insert, Finset.image_singleton])
    obtain rfl := Finset.image_injective θ.injective he'
    exact hr.resolve_left (Finset.insert_nonempty _ _).ne_empty
  · funext f
    exact (baseChain_apply C f).symm.trans (DFunLike.congr_fun hCb f)
  · funext f
    exact (baseChain_apply C' f).symm.trans (DFunLike.congr_fun (hzC'.symm.trans
      (congrArg (push θ') hχ')) f)
  · exact congrArg (v S ε) (Subsingleton.elim _ _)

end ShortProofs.TVInvariance

end
