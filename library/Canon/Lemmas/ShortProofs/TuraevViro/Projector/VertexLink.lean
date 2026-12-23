/-
The link of a vertex in an oriented combinatorial 3-manifold with boundary.
-/
import Canon.Lemmas.FurtherTheory.SurfaceLinks
import Canon.Lemmas.FurtherNotions.LinkInvariance.BoundaryRule
import Canon.Lemmas.SimplicialComplex.BasisRealization
import Canon.Lemmas.SimplicialComplex.EulerCharacteristicSpace
import Canon.Lemmas.SimplicialComplex.SingularManifold
import Canon.Topology.PiecewiseLinear.CombinatorialManifold.Boundary

/-!
# The link of a vertex in an oriented 3-manifold with boundary

For a complex `L` whose standard realisation is a combinatorial 3-manifold with boundary and an
orientation `Q` of `L`, the triangles opposite a vertex `p` are read as oriented triangles
`(u, v, w)` with `![p, u, v, w]` positive.

## Main results

* `ShortProofs.TuraevViroExtended.eq_of_mem_orientation`: a dart is a side of one triangle.
* `ShortProofs.TuraevViroExtended.free_side_iff`: a dart whose reverse is no side spans, with
  the vertex, a triangle of the boundary, and conversely.
* `ShortProofs.TuraevViroExtended.mem_of_closed_of_link`: the triangles of a link are connected
  through their edges.
* `ShortProofs.TuraevViroExtended.ncard_link_vertices_add_triangles`: the link of a boundary
  vertex has Euler characteristic one.
-/

open PreAbstractSimplicialComplex Geometry Geometry.SimplicialComplex AlgebraicTopology
open FurtherTheory.SurfaceLinks FurtherNotions.LinkInvariance

noncomputable section

namespace ShortProofs.TuraevViroExtended

variable {m : ℕ} {L : PreAbstractSimplicialComplex (Fin m)} {Q : Set (Fin 4 → Fin m)}
  {p u v w w' : Fin m}

/-- The vertices of a positive tetrahedron are distinct. -/
theorem ne_of_mem_orientation (hQ : L.IsOrientation Q) (h : ![p, u, v, w] ∈ Q) :
    p ≠ u ∧ p ≠ v ∧ p ≠ w ∧ u ≠ v ∧ u ≠ w ∧ v ≠ w := by
  have hi := (hQ.1 _ h).1
  exact ⟨hi.ne (show (0 : Fin 4) ≠ 1 by decide), hi.ne (show (0 : Fin 4) ≠ 2 by decide),
    hi.ne (show (0 : Fin 4) ≠ 3 by decide), hi.ne (show (1 : Fin 4) ≠ 2 by decide),
    hi.ne (show (1 : Fin 4) ≠ 3 by decide), hi.ne (show (2 : Fin 4) ≠ 3 by decide)⟩

/-- A positive tetrahedron is a simplex. -/
theorem mem_faces_of_mem_orientation (hQ : L.IsOrientation Q) (h : ![p, u, v, w] ∈ Q) :
    ({p, u, v, w} : Finset (Fin m)) ∈ L.faces := by
  convert (hQ.1 _ h).2
  ext x
  simp [Fin.exists_fin_succ, eq_comm]

/-- A nonempty part of a positive tetrahedron is a simplex. -/
theorem mem_faces_of_subset_orientation (hQ : L.IsOrientation Q) (h : ![p, u, v, w] ∈ Q)
    {s : Finset (Fin m)} (hs : s.Nonempty) (hsub : s ⊆ {p, u, v, w}) : s ∈ L.faces :=
  (L.isRelLowerSet_faces (mem_faces_of_mem_orientation hQ h)).2 hsub hs

/-- Even exchanges of the last three vertices keep a tetrahedron positive. -/
theorem mem_orientation_rotate (hQ : L.IsOrientation Q) (h : ![p, u, v, w] ∈ Q) :
    ![p, v, w, u] ∈ Q := by
  have key := (hQ.comp_perm_mem_iff (hQ.1 _ h).1 (hQ.1 _ h).2
    (Equiv.swap 1 3 * Equiv.swap 1 2)).2 (iff_of_true h (by decide))
  convert key using 1
  funext i
  fin_cases i <;> rfl

/-- An exchange of two of the last three vertices makes a positive tetrahedron negative. -/
theorem not_mem_orientation_swap (hQ : L.IsOrientation Q) (h : ![p, u, v, w] ∈ Q) :
    ![p, v, u, w] ∉ Q := by
  intro h'
  have key := hQ.comp_swap_mem_iff (hQ.1 _ h).1 (hQ.1 _ h).2
    (show (1 : Fin 4) ≠ 2 by decide)
  rw [show ![p, u, v, w] ∘ Equiv.swap (1 : Fin 4) 2 = ![p, v, u, w] by
    funext i; fin_cases i <;> rfl] at key
  exact key.1 h' h

/-- **A dart of a link is a side of at most one triangle.** -/
theorem eq_of_mem_orientation (hQ : L.IsOrientation Q) (h : ![p, u, v, w] ∈ Q)
    (h' : ![p, u, v, w'] ∈ Q) : w = w' := by
  by_contra hne
  refine (hQ.mem_iff_notMem_of_eq_off (hQ.1 _ h).1 (hQ.1 _ h).2 (hQ.1 _ h').1 (hQ.1 _ h').2
    3 hne fun j hj => ?_).1 h h'
  fin_cases j <;> first | rfl | exact absurd rfl hj

/-- The four vertices of a tetrahedron at `p`, `u` and `v` have a positive ordering that begins
with `p, u, v` or with `p, v, u`. -/
theorem mem_orientation_or (hQ : L.IsOrientation Q)
    (hc : ({p, u, v, w} : Finset (Fin m)).card = 4)
    (hf : ({p, u, v, w} : Finset (Fin m)) ∈ L.faces) :
    ![p, u, v, w] ∈ Q ∨ ![p, v, u, w] ∈ Q := by
  have himg : (Finset.univ.image ![p, u, v, w]) = {p, u, v, w} := by
    ext x
    simp [Fin.exists_fin_succ, eq_comm]
  have hinj : Function.Injective ![p, u, v, w] := fun a b hab => by
    refine (Finset.card_image_iff.1 ?_) (Finset.mem_coe.2 (Finset.mem_univ a))
      (Finset.mem_coe.2 (Finset.mem_univ b)) hab
    rw [himg, hc]
    rfl
  by_cases h : ![p, u, v, w] ∈ Q
  · exact Or.inl h
  · right
    have key := (hQ.comp_swap_mem_iff hinj (himg.symm ▸ hf)
      (show (1 : Fin 4) ≠ 2 by decide)).2 h
    convert key using 1
    funext i
    fin_cases i <;> rfl

/-- A set of four elements that contains three given ones. -/
theorem exists_insert_eq_of_card_four {b : Finset (Fin m)} (hc : b.card = 4)
    (h3 : ({p, u, v} : Finset (Fin m)).card = 3) (hsub : ({p, u, v} : Finset (Fin m)) ⊆ b) :
    ∃ w, b = {p, u, v, w} := by
  obtain ⟨w, -, rfl⟩ := Finset.exists_eq_insert_iff.2 ⟨hsub, by rw [h3, hc]⟩
  exact ⟨w, by ext x; simp only [Finset.mem_insert, Finset.mem_singleton]; tauto⟩

/-- A triangle of the boundary is in exactly one tetrahedron. -/
theorem boundary_triangle_iff {s : Finset (Fin m)} (hs : s.card = 3) :
    (s.image fun x => Finsupp.single x (1 : ℝ)) ∈
        ((onFinsupp (𝕜 := ℝ) L).boundary 3).faces ↔
      s ∈ L.faces ∧ ∃! c, c ∈ L.faces ∧ s ⊆ c ∧ c.card = 4 := by
  constructor
  · rintro ⟨hs', b, -, hsb, hb, c, ⟨hc, hbc, hcc⟩, huniq⟩
    obtain rfl : s.image (fun x => Finsupp.single x (1 : ℝ)) = b :=
      Finset.eq_of_subset_of_card_le hsb
        (by rw [hb, Finset.card_image_of_injective _ single_one_injective, hs])
    obtain ⟨c, hc', rfl⟩ := exists_image_single_eq_of_mem_faces_onFinsupp hc
    rw [Finset.card_image_of_injective _ single_one_injective] at hcc
    rw [Finset.image_subset_image_iff single_one_injective] at hbc
    refine ⟨(image_single_mem_faces_onFinsupp L s).1 hs', c, ⟨hc', hbc, hcc⟩, fun d hd => ?_⟩
    refine Finset.image_injective single_one_injective
      (huniq _ ⟨(image_single_mem_faces_onFinsupp L d).2 hd.1,
        Finset.image_subset_image hd.2.1, ?_⟩)
    rw [Finset.card_image_of_injective _ single_one_injective, hd.2.2]
  · rintro ⟨hs', c, ⟨hc, hsc, hcc⟩, huniq⟩
    refine ⟨(image_single_mem_faces_onFinsupp L s).2 hs', _,
      (image_single_mem_faces_onFinsupp L s).2 hs', subset_rfl, ?_,
      c.image fun x => Finsupp.single x (1 : ℝ),
      ⟨(image_single_mem_faces_onFinsupp L c).2 hc, Finset.image_subset_image hsc, ?_⟩, ?_⟩
    · rw [Finset.card_image_of_injective _ single_one_injective, hs]
    · rw [Finset.card_image_of_injective _ single_one_injective, hcc]
    · rintro d ⟨hd, hsd, hdc⟩
      obtain ⟨d, hd', rfl⟩ := exists_image_single_eq_of_mem_faces_onFinsupp hd
      rw [Finset.card_image_of_injective _ single_one_injective] at hdc
      rw [Finset.image_subset_image_iff single_one_injective] at hsd
      rw [huniq d ⟨hd', hsd, hdc⟩]

/-- **The free darts of a link.**  A side of a triangle at `p` has a reverse that is no side
exactly when it spans, with `p`, a triangle of the boundary. -/
theorem free_side_iff (hQ : L.IsOrientation Q) (h : ![p, u, v, w] ∈ Q) :
    (∀ w', ![p, v, u, w'] ∉ Q) ↔
      (({p, u, v} : Finset (Fin m)).image fun x => Finsupp.single x (1 : ℝ)) ∈
        ((onFinsupp (𝕜 := ℝ) L).boundary 3).faces := by
  obtain ⟨hpu, hpv, hpw, huv, huw, hvw⟩ := ne_of_mem_orientation hQ h
  have h3 : ({p, u, v} : Finset (Fin m)).card = 3 := by simp [hpu, hpv, huv]
  rw [boundary_triangle_iff h3]
  constructor
  · intro hfree
    refine ⟨mem_faces_of_subset_orientation hQ h (by simp) (by
      intro x; simp only [Finset.mem_insert, Finset.mem_singleton]; tauto),
      {p, u, v, w}, ⟨mem_faces_of_mem_orientation hQ h, ?_, ?_⟩, ?_⟩
    · intro x; simp only [Finset.mem_insert, Finset.mem_singleton]; tauto
    · simp [hpu, hpv, hpw, huv, huw, hvw]
    · rintro b ⟨hb, hsub, hbc⟩
      obtain ⟨w', rfl⟩ := exists_insert_eq_of_card_four hbc h3 hsub
      rcases mem_orientation_or hQ hbc hb with h' | h'
      · rw [eq_of_mem_orientation hQ h h']
      · exact absurd h' (hfree w')
  · rintro ⟨-, c, -, huniq⟩ w' h'
    obtain ⟨-, -, hpw', -, hvw', huw'⟩ := ne_of_mem_orientation hQ h'
    have e1 := huniq {p, u, v, w} ⟨mem_faces_of_mem_orientation hQ h,
      (by intro x; simp only [Finset.mem_insert, Finset.mem_singleton]; tauto),
      by simp [hpu, hpv, hpw, huv, huw, hvw]⟩
    have e2 := huniq {p, u, v, w'} ⟨by
        convert mem_faces_of_mem_orientation hQ h' using 1
        ext x; simp only [Finset.mem_insert, Finset.mem_singleton]; tauto,
      (by intro x; simp only [Finset.mem_insert, Finset.mem_singleton]; tauto),
      by simp [hpu, hpv, hpw', huv, huw', hvw']⟩
    have hw : w' ∈ ({p, u, v, w} : Finset (Fin m)) := by
      rw [e1, ← e2]
      simp
    simp only [Finset.mem_insert, Finset.mem_singleton] at hw
    rcases hw with hw | hw | hw | hw
    · exact hpw' hw.symm
    · exact huw' hw.symm
    · exact hvw' hw.symm
    · exact not_mem_orientation_swap hQ h (hw ▸ h')

/-- The realisation on coordinate vectors. -/
private theorem exists_realisation (L : PreAbstractSimplicialComplex (Fin m)) :
    ∃ T : SimplicialComplex ℝ (Fin m → ℝ), IsBasisRealization T L := by
  refine ⟨(onFinsupp (𝕜 := ℝ) L).imageOfInjOn
    (Finsupp.linearEquivFunOnFinite ℝ ℝ (Fin m)).toLinearMap
    (Finsupp.linearEquivFunOnFinite ℝ ℝ (Fin m)).injective.injOn, ?_⟩
  show (fun s : Finset (Fin m →₀ ℝ) =>
      s.image (Finsupp.linearEquivFunOnFinite ℝ ℝ (Fin m)).toLinearMap) ''
        ((fun s : Finset (Fin m) => s.image fun x => Finsupp.single x (1 : ℝ)) '' L.faces) = _
  rw [Set.image_image]
  refine Set.image_congr fun s _ => ?_
  rw [Finset.image_image]
  refine Finset.image_congr fun x _ => ?_
  simp

variable (hL : (onFinsupp (𝕜 := ℝ) L).IsCombinatorialManifoldWithBoundary 3)

/-- A combinatorial sphere or ball has a vertex. -/
private theorem exists_vertex {E : Type*} [AddCommGroup E] [Module ℝ E]
    {T : SimplicialComplex ℝ E} {k : ℕ} (h : T.IsCombinatorialSphere k ∨ T.IsCombinatorialBall k) :
    ∃ x, {x} ∈ T.faces := by
  have key : T.space.Nonempty := by
    rcases h with ⟨⟨e⟩⟩ | ⟨⟨e⟩⟩
    · exact ⟨_, (e.invFun ⟨_, (single_zero_mem_space_stdSimplex_and_boundary k).2⟩).2⟩
    · exact ⟨_, (e.invFun ⟨_, (single_zero_mem_space_stdSimplex_and_boundary k).1⟩).2⟩
  obtain ⟨s, hs, -⟩ := mem_space_iff.1 key.some_mem
  obtain ⟨x, hx⟩ := T.nonempty_of_mem_faces hs
  exact ⟨x, T.down_closed hs (Finset.singleton_subset_iff.2 hx) (Finset.singleton_nonempty x)⟩

/-- Every simplex of an `n`-manifold lies in one of dimension `n`. -/
private theorem exists_topSimplex {E : Type*} [DecidableEq E] [AddCommGroup E] [Module ℝ E]
    {T : SimplicialComplex ℝ E} {n : ℕ} (hT : T.IsCombinatorialManifoldWithBoundary n)
    {s : Finset E} (hs : s ∈ T.faces) : ∃ t ∈ T.faces, s ⊆ t ∧ t.card = n + 1 := by
  obtain ⟨hle, hlink⟩ := card_le_and_link_face hT hs
  induction hd : n + 1 - s.card generalizing s with
  | zero => exact ⟨s, hs, subset_rfl, by omega⟩
  | succ j ih =>
    obtain ⟨w, hw⟩ := exists_vertex (hlink (by omega))
    have hws : w ∉ s := Finset.disjoint_singleton_right.1 hw.2.1
    have hins : insert w s ∈ T.faces := by
      rw [Finset.insert_eq, Finset.union_comm]
      exact hw.2.2
    obtain ⟨t, ht, hsub, hc⟩ := ih hins (card_le_and_link_face hT hins).1
      (card_le_and_link_face hT hins).2 (by rw [Finset.card_insert_of_notMem hws]; omega)
    exact ⟨t, ht, (Finset.subset_insert w s).trans hsub, hc⟩

include hL in
/-- Every simplex of a 3-manifold lies in a tetrahedron. -/
theorem exists_tetrahedron {s : Finset (Fin m)} (hs : s ∈ L.faces) :
    ∃ c ∈ L.faces, s ⊆ c ∧ c.card = 4 := by
  obtain ⟨c, hc, hsc, hcc⟩ := exists_topSimplex hL ((image_single_mem_faces_onFinsupp L s).2 hs)
  obtain ⟨c, hc', rfl⟩ := exists_image_single_eq_of_mem_faces_onFinsupp hc
  rw [Finset.card_image_of_injective _ single_one_injective] at hcc
  rw [Finset.image_subset_image_iff single_one_injective] at hsc
  exact ⟨c, hc', hsc, hcc⟩

include hL in
/-- Every edge of a link is a side of a triangle. -/
theorem exists_mem_orientation_of_edge (hQ : L.IsOrientation Q)
    (hf : ({p, u, v} : Finset (Fin m)) ∈ L.faces) (hpu : p ≠ u) (hpv : p ≠ v) (huv : u ≠ v) :
    (∃ w, ![p, u, v, w] ∈ Q) ∨ ∃ w, ![p, v, u, w] ∈ Q := by
  obtain ⟨c, hc, hsub, hcc⟩ := exists_tetrahedron hL hf
  obtain ⟨w, rfl⟩ := exists_insert_eq_of_card_four hcc (by simp [hpu, hpv, huv]) hsub
  exact (mem_orientation_or hQ hcc hc).imp (fun h => ⟨w, h⟩) fun h => ⟨w, h⟩

include hL in
/-- Every vertex of a link is a corner of a triangle. -/
theorem exists_mem_orientation_of_vertex (hQ : L.IsOrientation Q)
    (hf : ({p, u} : Finset (Fin m)) ∈ L.faces) (hpu : p ≠ u) :
    ∃ v w, ![p, u, v, w] ∈ Q := by
  obtain ⟨c, hc, hsub, hcc⟩ := exists_tetrahedron hL hf
  obtain ⟨v, hvc, hv⟩ := Finset.exists_mem_notMem_of_card_lt_card
    (show ({p, u} : Finset (Fin m)).card < c.card by rw [hcc, Finset.card_pair hpu]; omega)
  simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hv
  have hsub' : ({p, u, v} : Finset (Fin m)) ⊆ c := by
    intro x hx
    simp only [Finset.mem_insert, Finset.mem_singleton] at hx
    rcases hx with rfl | rfl | rfl
    exacts [hsub (by simp), hsub (by simp), hvc]
  rcases exists_mem_orientation_of_edge hL hQ
    ((L.isRelLowerSet_faces hc).2 hsub' (by simp)) hpu (Ne.symm hv.1) (Ne.symm hv.2)
    with ⟨w, h⟩ | ⟨w, h⟩
  · exact ⟨v, w, h⟩
  · exact ⟨w, v, mem_orientation_rotate hQ h⟩

/-- The polyhedron of a combinatorial 2-sphere or 2-ball is connected. -/
private theorem isPreconnected_space_sphere_or_ball {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] {T : SimplicialComplex ℝ E}
    (h : T.IsCombinatorialSphere 2 ∨ T.IsCombinatorialBall 2) : IsPreconnected T.space := by
  rcases h with ⟨⟨e⟩⟩ | ⟨⟨e⟩⟩ <;> obtain ⟨f, hf, hinj, himg⟩ := exists_coordinates e <;>
    refine isPreconnected_space e.isPLMap_toFun.1 hf hinj (himg ▸ ?_)
  · -- two faces of the tetrahedron have a common vertex
    have hmem : ∀ y : Fin 4 → ℝ, y ∈ (fun (y : Fin (3 + 1) →₀ ℝ) i => y i) ''
        (stdSimplexBoundary 3).space ↔ y ∈ _root_.stdSimplex ℝ (Fin 4) ∧ ∃ k, y k = 0 := by
      intro y
      constructor
      · rintro ⟨x, hx, rfl⟩
        obtain ⟨s, hs, -, -, h⟩ := (mem_space_onFinsupp _ _).1 hx
        obtain ⟨k, hk⟩ := not_forall.1 fun h => hs.2 (Finset.eq_univ_iff_forall.2 h)
        exact ⟨sum_eq_one_of_mem_space_onFinsupp hx, k, h k hk⟩
      · rintro ⟨⟨h0, h1⟩, k, hk⟩
        have hz : ∀ i ∉ ({k}ᶜ : Finset (Fin 4)), y i = 0 := fun i hi => by
          obtain rfl : i = k := by simpa using hi
          exact hk
        refine ⟨Finsupp.equivFunOnFinite.symm y, (mem_space_onFinsupp _ _).2
          ⟨{k}ᶜ, ⟨?_, fun h => ?_⟩, h0, ?_, hz⟩, rfl⟩
        · exact Finset.card_pos.1 (by rw [Finset.card_compl, Finset.card_singleton]; simp)
        · simpa using Finset.eq_univ_iff_forall.1 h k
        · exact (Finset.sum_subset (Finset.subset_univ _) fun i _ hi => hz i hi).trans h1
    have hface : ∀ k : Fin 4, Convex ℝ {y ∈ _root_.stdSimplex ℝ (Fin 4) | y k = 0} := fun k =>
      (convex_stdSimplex ℝ _).inter ((convex_singleton (0 : ℝ)).linear_preimage
        (LinearMap.proj k : (Fin 4 → ℝ) →ₗ[ℝ] ℝ))
    refine isPreconnected_of_forall_pair fun x hx y hy => ?_
    obtain ⟨hx, k, hk⟩ := (hmem x).1 hx
    obtain ⟨hy, l, hl⟩ := (hmem y).1 hy
    obtain ⟨j, hjk, hjl⟩ := (by decide : ∀ k l : Fin 4, ∃ j, j ≠ k ∧ j ≠ l) k l
    refine ⟨{y ∈ _root_.stdSimplex ℝ (Fin 4) | y k = 0} ∪
      {y ∈ _root_.stdSimplex ℝ (Fin 4) | y l = 0}, ?_, Or.inl ⟨hx, hk⟩, Or.inr ⟨hy, hl⟩,
      IsPreconnected.union (Pi.single j 1) ⟨single_mem_stdSimplex ℝ j, Pi.single_eq_of_ne hjk.symm 1⟩
        ⟨single_mem_stdSimplex ℝ j, Pi.single_eq_of_ne hjl.symm 1⟩ (hface k).isPreconnected
        (hface l).isPreconnected⟩
    rintro z (hz | hz)
    exacts [(hmem z).2 ⟨hz.1, _, hz.2⟩, (hmem z).2 ⟨hz.1, _, hz.2⟩]
  · have himage : (fun (y : Fin (2 + 1) →₀ ℝ) i => y i) '' (stdSimplex 2).space =
        _root_.stdSimplex ℝ (Fin 3) := by
      ext z
      constructor
      · rintro ⟨x, hx, rfl⟩
        exact sum_eq_one_of_mem_space_onFinsupp hx
      · rintro ⟨h0, h1⟩
        exact ⟨Finsupp.equivFunOnFinite.symm z, (mem_space_onFinsupp _ _).2
          ⟨Finset.univ, Finset.univ_nonempty, h0, h1, fun i hi => absurd (Finset.mem_univ i) hi⟩,
          rfl⟩
    exact himage ▸ (convex_stdSimplex ℝ _).isPreconnected

/-- A property of triangles of a combinatorial 2-sphere or 2-ball that passes from each triangle to
those with a common edge holds of all or of none. -/
private theorem forall_triangle {E : Type*} [DecidableEq E] [NormedAddCommGroup E]
    [NormedSpace ℝ E] {T : SimplicialComplex ℝ E}
    (h : T.IsCombinatorialSphere 2 ∨ T.IsCombinatorialBall 2) {G : Finset E → Prop}
    (hG : ∀ s ∈ T.faces, ∀ t ∈ T.faces, s.card = 3 → t.card = 3 → (s ∩ t).card = 2 → G s → G t)
    {s t : Finset E} (hs : s ∈ T.faces) (hsc : s.card = 3) (ht : t ∈ T.faces) (htc : t.card = 3)
    (hGs : G s) : G t := by
  have hT := isCombinatorialManifoldWithBoundary_of_sphere_or_ball h
  by_contra hGt
  have hclosed : ∀ P : Finset E → Prop,
      IsClosed (⋃ r ∈ {r ∈ T.faces | r.card = 3 ∧ P r}, convexHull ℝ (r : Set E)) := fun P =>
    (hT.1.subset (Set.sep_subset _ _)).isClosed_biUnion fun r _ =>
      (r.finite_toSet.isCompact_convexHull (𝕜 := ℝ)).isClosed
  have hmem : ∀ {P : Finset E → Prop} {r : Finset E}, r ∈ T.faces → r.card = 3 → P r →
      ∀ x ∈ convexHull ℝ (r : Set E),
        x ∈ ⋃ r ∈ {r ∈ T.faces | r.card = 3 ∧ P r}, convexHull ℝ (r : Set E) :=
    fun hr hc hP x hx => Set.mem_biUnion (show _ ∈ {r ∈ T.faces | r.card = 3 ∧ _} from
      ⟨hr, hc, hP⟩) hx
  have hne : ∀ {r : Finset E}, r ∈ T.faces → ∃ x ∈ T.space, x ∈ convexHull ℝ (r : Set E) :=
    fun hr => (T.nonempty_of_mem_faces hr).imp fun x hx =>
      ⟨T.convexHull_subset_space hr (subset_convexHull ℝ _ hx), subset_convexHull ℝ _ hx⟩
  obtain ⟨x, -, hxs, hxt⟩ := isPreconnected_closed_iff.1 (isPreconnected_space_sphere_or_ball h) _ _
    (hclosed G) (hclosed fun r => ¬ G r) (fun x hx => by
      obtain ⟨r, hr, hxr⟩ := mem_space_iff.1 hx
      obtain ⟨u, hu, hru, huc⟩ := exists_topSimplex hT hr
      have hxu := convexHull_mono (Finset.coe_subset.2 hru) hxr
      exact (em (G u)).imp (fun h => hmem hu huc h x hxu) fun h => hmem hu huc h x hxu)
    ((hne hs).imp fun x hx => ⟨hx.1, hmem hs hsc hGs x hx.2⟩)
    ((hne ht).imp fun x hx => ⟨hx.1, hmem ht htc hGt x hx.2⟩)
  obtain ⟨a, ⟨ha, hac, hGa⟩, hxa⟩ := Set.mem_iUnion₂.1 hxs
  obtain ⟨b, ⟨hb, hbc, hGb⟩, hxb⟩ := Set.mem_iUnion₂.1 hxt
  obtain ⟨v, hva, hvb⟩ := convexHull_nonempty_iff.1 ⟨x, T.inter_subset_convexHull ha hb ⟨hxa, hxb⟩⟩
  refine hGb ?_
  have hchain := reflTransGen_triangles hT (v := v) ⟨ha, hac, hva⟩ ⟨hb, hbc, hvb⟩
  clear hxb hxt hvb hbc hGb hb
  induction hchain with
  | refl => exact hGa
  | @tail c d _ hcd ih =>
    obtain ⟨⟨hc, hcc, hvc⟩, ⟨hd, hdc, hvd⟩, w, hvw, hwc, hwd⟩ := hcd
    by_cases he : c = d
    · exact he ▸ ih
    · refine hG c hc d hd hcc hdc (le_antisymm ?_ ?_) ih
      · by_contra hlt
        have hsub := Finset.eq_of_subset_of_card_le (Finset.inter_subset_left (s₁ := c) (s₂ := d))
          (by omega)
        exact he (Finset.eq_of_subset_of_card_le (hsub ▸ Finset.inter_subset_right) (by omega))
      · rw [← Finset.card_pair hvw]
        exact Finset.card_le_card (by simp [Finset.insert_subset_iff, hvc, hvd, hwc, hwd])

include hL in
/-- The link of a vertex is a sphere or a ball. -/
private theorem link_sphere_or_ball {T : SimplicialComplex ℝ (Fin m → ℝ)}
    (hT : IsBasisRealization T L) (hp : {p} ∈ L.faces) :
    (T.link {Pi.single p 1}).IsCombinatorialSphere 2 ∨
      (T.link {Pi.single p 1}).IsCombinatorialBall 2 :=
  ((hT.isCombinatorialManifoldWithBoundary_iff 3).2 hL).2 _ ((hT.single_mem_vertices_iff p).2 hp)

include hL in
/-- **The triangles of a link are connected through their edges.** -/
theorem mem_of_closed_of_link {R : Set (Finset (Fin m))}
    {a b : Finset (Fin m)} (ha : a.card = 3 ∧ p ∉ a ∧ insert p a ∈ L.faces)
    (hb : b.card = 3 ∧ p ∉ b ∧ insert p b ∈ L.faces) (haR : a ∈ R)
    (hR : ∀ s t : Finset (Fin m), s.card = 3 ∧ p ∉ s ∧ insert p s ∈ L.faces →
      t.card = 3 ∧ p ∉ t ∧ insert p t ∈ L.faces → (s ∩ t).card = 2 → s ∈ R → t ∈ R) :
    b ∈ R := by
  obtain ⟨T, hT⟩ := exists_realisation L
  have hp : {p} ∈ L.faces :=
    (L.isRelLowerSet_faces ha.2.2).2 (by simp) (Finset.singleton_nonempty p)
  have hlink := hT.link p
  have mem : ∀ s : Finset (Fin m), s.card = 3 ∧ p ∉ s ∧ insert p s ∈ L.faces →
      s.image (fun x => (Pi.single x 1 : Fin m → ℝ)) ∈ (T.link {Pi.single p 1}).faces :=
    fun s hs => (hlink.image_mem_faces_iff s).2
      ⟨Finset.card_pos.1 (by omega), Finset.disjoint_singleton_right.2 hs.2.1,
        by rw [Finset.union_comm, ← Finset.insert_eq]; exact hs.2.2⟩
  have hinj := Finset.image_injective (single_one_injective' (V := Fin m))
  obtain ⟨c, hc, he⟩ := forall_triangle (link_sphere_or_ball hL hT hp)
    (G := fun s => ∃ c ∈ R, c.image (fun x => (Pi.single x 1 : Fin m → ℝ)) = s)
    (fun s hs t ht hsc htc hst ⟨c, hc, hcs⟩ => by
      subst hcs
      rw [hlink] at hs ht
      obtain ⟨c', hc', hcc⟩ := hs
      obtain rfl := hinj hcc
      obtain ⟨d, hd, rfl⟩ := ht
      rw [Finset.card_image_of_injective _ single_one_injective'] at hsc htc
      rw [← Finset.image_inter _ _ single_one_injective',
        Finset.card_image_of_injective _ single_one_injective'] at hst
      have key : ∀ {s : Finset (Fin m)}, s ∈ (L.link {p}).faces → p ∉ s ∧ insert p s ∈ L.faces :=
        fun hs => ⟨Finset.disjoint_singleton_right.1 hs.2.1,
          by rw [Finset.insert_eq, Finset.union_comm]; exact hs.2.2⟩
      exact ⟨d, hR _ d ⟨hsc, key hc'⟩ ⟨htc, key hd⟩ hst hc, rfl⟩)
    (mem a ha) (by rw [Finset.card_image_of_injective _ single_one_injective', ha.1])
    (mem b hb) (by rw [Finset.card_image_of_injective _ single_one_injective', hb.1]) ⟨a, haR, rfl⟩
  exact hinj he ▸ hc

include hL in
/-- The link of a vertex of the boundary is a disc. -/
private theorem link_isCombinatorialBall {T : SimplicialComplex ℝ (Fin m → ℝ)}
    (hT : IsBasisRealization T L) (hQ : L.IsOrientation Q) (h : ![p, u, v, w] ∈ Q)
    (hfree : ∀ w', ![p, v, u, w'] ∉ Q) :
    (T.link {Pi.single p 1}).IsCombinatorialBall 2 := by
  obtain ⟨hpu, hpv, hpw, huv, huw, hvw⟩ := ne_of_mem_orientation hQ h
  have hp : {p} ∈ L.faces := mem_faces_of_subset_orientation hQ h (by simp) (by simp)
  refine (link_sphere_or_ball hL hT hp).resolve_left fun hsphere => ?_
  have hlink := hT.link p
  have mem : ∀ s : Finset (Fin m), s.Nonempty → p ∉ s → s ⊆ {p, u, v, w} →
      s ∈ (L.link {p}).faces := fun s hs hps hsub =>
    ⟨hs, Finset.disjoint_singleton_right.2 hps, mem_faces_of_subset_orientation hQ h
      (hs.mono Finset.subset_union_left) (Finset.union_subset hsub (by simp))⟩
  -- the side `{u, v}` would lie in one triangle of the sphere only
  refine not_free_of_isCombinatorialSphere hsphere
    (u := ({u, v} : Finset (Fin m)).image fun x => (Pi.single x 1 : Fin m → ℝ))
    (by rw [Finset.card_image_of_injective _ single_one_injective', Finset.card_pair huv])
    ⟨({u, v, w} : Finset (Fin m)).image fun x => (Pi.single x 1 : Fin m → ℝ),
      ⟨(hlink.image_mem_faces_iff _).2 (mem _ (by simp) (by simp [hpu, hpv, hpw])
          (by simp [Finset.subset_iff])),
        Finset.image_subset_image (by simp [Finset.subset_iff]),
        by rw [Finset.card_image_of_injective _ single_one_injective']; simp [huv, huw, hvw]⟩, ?_⟩
  rintro A ⟨hA, hsub, hAc⟩
  rw [hlink] at hA
  obtain ⟨c, ⟨-, hdis, hc⟩, rfl⟩ := hA
  rw [Finset.card_image_of_injective _ single_one_injective'] at hAc
  rw [Finset.image_subset_image_iff single_one_injective'] at hsub
  obtain ⟨w', hw', rfl⟩ := Finset.exists_eq_insert_iff.2
    ⟨hsub, by rw [Finset.card_pair huv, hAc]⟩
  have hset : insert w' ({u, v} : Finset (Fin m)) ∪ {p} = {p, u, v, w'} := by
    ext x; simp only [Finset.mem_union, Finset.mem_insert, Finset.mem_singleton]; tauto
  rw [hset] at hc
  have h4 : ({p, u, v, w'} : Finset (Fin m)).card = 4 := by
    rw [← hset, Finset.card_union_of_disjoint hdis, hAc, Finset.card_singleton]
  rcases mem_orientation_or hQ h4 hc with h' | h'
  · rw [← eq_of_mem_orientation hQ h h']
    ext x
    simp only [Finset.mem_image, Finset.mem_insert, Finset.mem_singleton]
    constructor <;> rintro ⟨y, hy, rfl⟩ <;> exact ⟨y, by tauto, rfl⟩
  · exact absurd h' (hfree w')

/-- The polyhedron of a combinatorial ball is contractible. -/
private theorem contractibleSpace_of_ball {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {T : SimplicialComplex ℝ E} {k : ℕ} (h : T.IsCombinatorialBall k) :
    ContractibleSpace T.space := by
  obtain ⟨e⟩ := h
  obtain ⟨f, hf, hinj, himg⟩ := exists_coordinates e
  have himage : f '' T.space = _root_.stdSimplex ℝ (Fin (k + 1)) := by
    rw [himg]
    ext z
    constructor
    · rintro ⟨x, hx, rfl⟩
      exact sum_eq_one_of_mem_space_onFinsupp hx
    · rintro ⟨h0, h1⟩
      exact ⟨Finsupp.equivFunOnFinite.symm z, (mem_space_onFinsupp _ _).2
        ⟨Finset.univ, Finset.univ_nonempty, h0, h1, fun i hi => absurd (Finset.mem_univ i) hi⟩,
        rfl⟩
  have : CompactSpace T.space := isCompact_iff_compactSpace.1
    (isCompact_space_of_finite_faces e.isPLMap_toFun.1)
  have : ContractibleSpace (_root_.stdSimplex ℝ (Fin (k + 1))) :=
    (convex_stdSimplex ℝ _).contractibleSpace ⟨_, single_mem_stdSimplex ℝ 0⟩
  have hbij : Set.BijOn f T.space (_root_.stdSimplex ℝ (Fin (k + 1))) :=
    ⟨fun x hx => himage ▸ Set.mem_image_of_mem f hx, hinj, himage.ge⟩
  exact (Continuous.homeoOfEquivCompactToT2 (f := hbij.equiv)
    (hf.domRestrict.subtype_mk _)).contractibleSpace

include hL in
/-- **The count of the link of a boundary vertex.**  At a vertex with a free dart the link has as
many vertices and triangles together as one more than edges. -/
theorem ncard_link_vertices_add_triangles (hQ : L.IsOrientation Q) (h : ![p, u, v, w] ∈ Q)
    (hfree : ∀ w', ![p, v, u, w'] ∉ Q) :
    {x : Fin m | x ≠ p ∧ ({p, x} : Finset (Fin m)) ∈ L.faces}.ncard +
        {t : Finset (Fin m) | t.card = 3 ∧ p ∉ t ∧ insert p t ∈ L.faces}.ncard =
      {e : Finset (Fin m) | e.card = 2 ∧ p ∉ e ∧ insert p e ∈ L.faces}.ncard + 1 := by
  classical
  obtain ⟨T, hT⟩ := exists_realisation L
  set T' := T.link {Pi.single p 1}
  have hfin : T'.faces.Finite := hT.finite_faces.subset fun _ h => h.1
  obtain ⟨N, -, hchi⟩ := exists_isHomologyFinite_and_eulerCharacteristic_space T' hfin
  have := contractibleSpace_of_ball (link_isCombinatorialBall hL hT hQ h hfree)
  rw [eulerCharacteristic_eq_one_of_contractibleSpace] at hchi
  -- the faces of the link
  set F := hfin.toFinset with hF
  set G : Finset (Finset (Fin m)) := Finset.univ.filter fun t => t ∈ (L.link {p}).faces
  have hFG : F = G.image fun t => t.image fun x => (Pi.single x 1 : Fin m → ℝ) := by
    ext A
    simp only [hF, Set.Finite.mem_toFinset, Finset.mem_image, G, Finset.mem_filter,
      Finset.mem_univ, true_and]
    rw [hT.link p]
    rfl
  rw [hFG, Finset.sum_image fun a _ b _ h => Finset.image_injective single_one_injective' h] at hchi
  simp_rw [Finset.card_image_of_injective _ single_one_injective'] at hchi
  have hle : ∀ t ∈ G, t.card ∈ ({1, 2, 3} : Finset ℕ) := fun t ht => by
    obtain ⟨hne, hdis, hf'⟩ := (Finset.mem_filter.1 ht).2
    have hc := hQ.2.2.2.2 _ hf'
    rw [Finset.card_union_of_disjoint hdis, Finset.card_singleton] at hc
    have := hne.card_pos
    simp only [Finset.mem_insert, Finset.mem_singleton]
    omega
  rw [← Finset.sum_fiberwise_of_maps_to hle] at hchi
  have hcount : ∀ k : ℕ, (∑ t ∈ G with t.card = k, (-1 : ℤ) ^ (t.card + 1)) =
      (-1) ^ (k + 1) * (G.filter fun t => t.card = k).card := fun k => by
    rw [Finset.sum_congr rfl fun t ht => by rw [(Finset.mem_filter.1 ht).2], Finset.sum_const,
      nsmul_eq_mul, mul_comm]
  have hset : ∀ k : ℕ, 0 < k → ({e : Finset (Fin m) | e.card = k ∧ p ∉ e ∧ insert p e ∈ L.faces}) =
      ↑(G.filter fun t => t.card = k) := fun k hk => by
    ext t
    simp only [Set.mem_ofPred_eq, Finset.coe_filter, G, Finset.mem_filter, Finset.mem_univ,
      true_and, mem_faces_link, Finset.disjoint_singleton_right,
      Finset.union_comm t, ← Finset.insert_eq]
    exact ⟨fun ⟨h1, h2, h3⟩ => ⟨⟨Finset.card_pos.1 (by omega), h2, h3⟩, h1⟩,
      fun ⟨⟨_, h2, h3⟩, h1⟩ => ⟨h1, h2, h3⟩⟩
  have hone : {x : Fin m | x ≠ p ∧ ({p, x} : Finset (Fin m)) ∈ L.faces}.ncard =
      (G.filter fun t => t.card = 1).card := by
    rw [← Set.ncard_coe_finset, ← hset 1 one_pos,
      ← Set.ncard_image_of_injective _ (Finset.singleton_injective (α := Fin m))]
    congr 1
    ext t
    simp only [Set.mem_image, Set.mem_ofPred_eq]
    constructor
    · rintro ⟨x, ⟨hx, hf'⟩, rfl⟩
      exact ⟨Finset.card_singleton x, by simpa using Ne.symm hx, hf'⟩
    · rintro ⟨h1, h2, h3⟩
      obtain ⟨x, rfl⟩ := Finset.card_eq_one.1 h1
      exact ⟨x, ⟨Ne.symm (by simpa using h2), h3⟩, rfl⟩
  rw [hone, hset 2 two_pos, hset 3 three_pos, Set.ncard_coe_finset, Set.ncard_coe_finset]
  simp [hcount] at hchi
  omega

end ShortProofs.TuraevViroExtended

end
