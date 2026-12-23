/-
The complexes of tetrahedra that are those of H-triangulations.
-/
import Canon.Lemmas.FurtherTheory.RelativeModular.StateSum.ToTetComplex

/-!
# Complexes of tetrahedra and H-triangulations

An H-triangulation of a pair `(M, L)` with a positive numbering of the vertices of its tetrahedra
is a `SpineCalculus.TetComplex`, a complex of tetrahedra with a link, on bare combinatorial data.
These complexes are more general. Up to isomorphism, those of the H-triangulations of `(M, L)` are
the complexes whose edges and vertices are the classes that the gluings make, with exactly two
edges of the link at each vertex, and whose glued tetrahedra are homeomorphic to `M`, positively
and with the edges of the link going onto `L`.

## Main definitions

In the namespace `Published3.Links.TetComplexes`:

* `TetComplexIso`: isomorphisms of complexes.
* `triangulationOf`: the triangulation of a space by the tetrahedra of a complex.
* `IsHTriangulationBy`: the conditions on a complex and a homeomorphism.

## Main results

* `exists_iso_toTetComplex_iff`: the complexes of the H-triangulations of `(M, L)`.
-/

open TuraevViro SpineCalculus
open scoped Manifold

noncomputable section

namespace Published3.Links.TetComplexes

/-- An isomorphism of complexes of tetrahedra with a link. -/
structure TetComplexIso (K K' : TetComplex) where
  /-- The tetrahedra. -/
  tet : K.Tet ≃ K'.Tet
  /-- The faces. -/
  face : K.Face ≃ K'.Face
  /-- The edges. -/
  edge : K.Edge ≃ K'.Edge
  /-- The vertices. -/
  vertex : K.Vertex ≃ K'.Vertex
  /-- The sides of the faces correspond. -/
  side_eq : ∀ f s, K'.side (face f, s) = (tet (K.side (f, s)).1, (K.side (f, s)).2)
  /-- So do the gluings, -/
  perm_eq : ∀ f, K'.perm (face f) = K.perm f
  /-- the vertices of the tetrahedra, -/
  vertex_eq : ∀ t a, K'.vertex (tet t) a = vertex (K.vertex t a)
  /-- their edges -/
  edge_eq : ∀ t a b, a ≠ b → K'.edge (tet t) a b = edge (K.edge t a b)
  /-- and the links. -/
  mem_link : ∀ e, edge e ∈ K'.link ↔ e ∈ K.link

variable {M : Type} [TopologicalSpace M]

section Relisting

variable {Tet Face Tet' Face' : Type} {side : Face × Bool ≃ Tet × Fin 4}
  {perm : Face → Equiv.Perm (Fin 4)} {I : Tet → Fin 4 → Prop}
  {side' : Face' × Bool ≃ Tet' × Fin 4} {perm' : Face' → Equiv.Perm (Fin 4)}
  {I' : Tet' → Fin 4 → Prop} (hI : ∀ t a, ¬I t a) (hI' : ∀ t a, ¬I' t a) (τ : Tet ≃ Tet')
  (φ : Face ≃ Face') (ρ : Tet → Equiv.Perm (Fin 4))

/-- The points of the tetrahedra after renaming them and relisting their vertices. -/
def relistPoints : (Σ t, TuraevViro.truncatedTetrahedron (I t)) ≃ₜ
    Σ t, TuraevViro.truncatedTetrahedron (I' t) where
  toFun p := ⟨τ p.1, fun a => p.2.1 ((ρ p.1).symm a),
    ⟨fun _ => p.2.2.1.1 _, (Equiv.sum_comp (ρ p.1).symm p.2.1).trans p.2.2.1.2⟩,
    fun a ha => absurd ha (hI' _ a)⟩
  invFun q := ⟨τ.symm q.1, fun a => q.2.1 (ρ (τ.symm q.1) a),
    ⟨fun _ => q.2.2.1.1 _, (Equiv.sum_comp (ρ (τ.symm q.1)) q.2.1).trans q.2.2.1.2⟩,
    fun a ha => absurd ha (hI _ a)⟩
  left_inv := by
    rintro ⟨t, x⟩
    exact Sigma.subtype_ext (by simp) (funext fun a => by simp)
  right_inv := by
    rintro ⟨t, x⟩
    exact Sigma.subtype_ext (by simp) (funext fun a => by simp)
  continuous_toFun := continuous_sigma fun t => by
    dsimp only
    refine continuous_sigmaMk.comp (Continuous.subtype_mk ?_ _)
    exact continuous_pi fun a => (continuous_apply _).comp continuous_subtype_val
  continuous_invFun := continuous_sigma fun t => by
    dsimp only
    refine (continuous_sigmaMk (i := τ.symm t)).comp (Continuous.subtype_mk ?_ _)
    exact continuous_pi fun a => (continuous_apply _).comp continuous_subtype_val

variable {φ} (hs : ∀ f s, side' (φ f, s) = (τ (side (f, s)).1, ρ (side (f, s)).1 (side (f, s)).2))
  (hp : ∀ f a, perm' (φ f) (ρ (side (f, false)).1 a) = ρ (side (f, true)).1 (perm f a))
include hs hp

/-- Relisting keeps the gluings. -/
theorem glueStep_relistPoints (p q : Σ t, TuraevViro.truncatedTetrahedron (I t)) :
    GlueStep side perm I p q ↔
      GlueStep side' perm' I' (relistPoints hI hI' τ ρ p) (relistPoints hI hI' τ ρ q) := by
  obtain ⟨t, x⟩ := p
  obtain ⟨t', x'⟩ := q
  refine φ.exists_congr fun f => ?_
  simp only [relistPoints, Homeomorph.homeomorph_mk_coe, Equiv.coe_fn_mk, hs, τ.injective.eq_iff]
  refine and_congr_right fun ht => ?_
  subst ht
  simp only [Equiv.symm_apply_apply]
  refine and_congr_right fun _ => and_congr_right fun ht => ?_
  subst ht
  have hp' : ∀ a, (perm' (φ f)).symm (ρ (side (f, true)).1 a) =
      ρ (side (f, false)).1 ((perm f).symm a) := fun a => by
    rw [Equiv.symm_apply_eq, hp, Equiv.apply_symm_apply]
  constructor <;> intro h <;> funext a
  · obtain ⟨a, rfl⟩ := (ρ (side (f, true)).1).surjective a
    simp [h, hp']
  · simpa [hp'] using congrFun h (ρ (side (f, true)).1 a)

/-- The glued spaces before and after relisting. -/
def relistHomeomorph : GluedSpace side perm I ≃ₜ GluedSpace side' perm' I' where
  toEquiv := Quot.congr (relistPoints hI hI' τ ρ).toEquiv (glueStep_relistPoints hI hI' τ ρ hs hp)
  continuous_toFun := continuous_quot_lift _
    (continuous_quot_mk.comp (relistPoints hI hI' τ ρ).continuous)
  continuous_invFun := continuous_quot_lift _
    (continuous_quot_mk.comp (relistPoints hI hI' τ ρ).symm.continuous)

end Relisting

section Corners

/-- A set of two numbers with one of them given. -/
theorem exists_eq_pair : ∀ s : Finset (Fin 4), s.card = 2 → ∀ b ∈ s, ∃ c, b ≠ c ∧ s = {b, c} := by
  decide

variable {T : GluedTetrahedra M} (hT : T.IsQuasiRegular)

/-- A point of a tetrahedron glued to a corner is a corner. -/
theorem exists_eq_cornerPoint {t t' : T.Tet} {a : Fin 4}
    {x : TuraevViro.truncatedTetrahedron (T.ideal t')}
    (h : T.tetrahedronMap t' x = cornerPoint hT t a) : ∃ b, (x : Fin 4 → ℝ) = Pi.single b 1 := by
  have hstep : ∀ p q, GlueStep T.side T.perm T.ideal p q →
      (∃ b, (p.2 : Fin 4 → ℝ) b = 1) = ∃ b, (q.2 : Fin 4 → ℝ) b = 1 := by
    rintro p q ⟨f, -, -, -, h4⟩
    refine propext ((T.perm f).exists_congr fun b => ?_)
    simp [h4]
  have h' := congrArg (Quot.lift (fun p => ∃ b, (p.2 : Fin 4 → ℝ) b = 1) hstep)
    (T.homeo.injective h)
  obtain ⟨b, hb⟩ := h'.mpr ⟨a, Pi.single_eq_same a _⟩
  refine ⟨b, funext fun c => ?_⟩
  rcases eq_or_ne c b with rfl | hc
  · rw [hb, Pi.single_eq_same]
  · rw [Pi.single_eq_of_ne hc]
    refine le_antisymm ?_ (x.2.1.1 c)
    have hs := Finset.sum_le_univ_sum_of_nonneg x.2.1.1 (s := {b, c})
    rw [Finset.sum_pair hc.symm, x.2.1.2, hb] at hs
    linarith

/-- A corner lies on an edge exactly when it is one of its ends. -/
theorem cornerPoint_mem_edgeSet_iff {t : T.Tet} {a : Fin 4} {e : T.Edge} :
    cornerPoint hT t a ∈ T.edgeSet e ↔ cornerPoint hT t a ∈ edgeEnds hT e := by
  constructor
  · rintro ⟨t', ⟨s, hs⟩, x, rfl, hx, h⟩
    obtain ⟨b, hb⟩ := exists_eq_cornerPoint hT h
    have hbs : b ∈ s := by
      by_contra hbs
      simpa [hb] using hx b hbs
    obtain ⟨c, hc, rfl⟩ := exists_eq_pair s hs b hbs
    have he : T.edge t' ⟨{b, c}, hs⟩ = edgeOf T t' b c := (edgeOf_eq hc).symm
    rw [he, edgeEnds_edgeOf hT hc, Sym2.mem_iff, ← h]
    exact Or.inl (congrArg (T.tetrahedronMap t') (Subtype.ext hb))
  · intro h
    obtain ⟨t', b, c, hbc, rfl⟩ := exists_edgeOf_eq e
    rw [edgeEnds_edgeOf hT hbc, Sym2.mem_iff] at h
    rw [edgeOf_eq hbc]
    rcases h with h | h
    · exact ⟨t', _, _, rfl, fun d hd => Pi.single_eq_of_ne (by rintro rfl; simp at hd) _, h.symm⟩
    · exact ⟨t', _, _, rfl, fun d hd => Pi.single_eq_of_ne (by rintro rfl; simp at hd) _, h.symm⟩

end Corners

section Triangulation

/-- The tetrahedra of a complex, glued. -/
abbrev complexSpace (K : TetComplex) : Type :=
  GluedSpace K.side K.perm fun _ _ => False

variable (K : TetComplex) (h : complexSpace K ≃ₜ M)

/-- The triangulation of a space by the tetrahedra of a complex. -/
@[reducible] def triangulationOf : GluedTetrahedra M where
  Tet := K.Tet
  Face := K.Face
  side := K.side
  perm := K.perm
  perm_apex := K.perm_apex
  ideal _ _ := False
  ideal_perm _ _ _ := Iff.rfl
  homeo := h

/-- The total weight of a point of a tetrahedron at each vertex of the complex. -/
def vertexWeight : complexSpace K → K.Vertex → ℝ :=
  open Classical in
  Quot.lift (fun p v => ∑ a, if K.vertex p.1 a = v then (p.2 : Fin 4 → ℝ) a else 0) <| by
    rintro ⟨t, x⟩ ⟨t', x'⟩ ⟨f, h1, h2, h3, h4⟩
    dsimp only at h1 h2 h3 h4
    subst h1 h3
    funext v
    refine (Finset.sum_congr rfl fun a _ => ?_).trans (Equiv.sum_comp (K.perm f) _)
    by_cases ha : a = (K.side (f, false)).2
    · simp [h4, ha, h2]
    · dsimp only
      rw [h4, K.vertex_perm f a ha]
      simp

/-- The weight at a vertex of the tetrahedron is the coordinate. -/
theorem vertexWeight_vertex (t : K.Tet) (x : TuraevViro.truncatedTetrahedron fun _ => False)
    (a : Fin 4) : vertexWeight K (Quot.mk _ ⟨t, x⟩) (K.vertex t a) = (x : Fin 4 → ℝ) a := by
  classical
  change ∑ b, (if K.vertex t b = K.vertex t a then (x : Fin 4 → ℝ) b else 0) = _
  simp [(K.vertex_injective t).eq_iff]

/-- The tetrahedra of a complex are embedded in the glued space. -/
theorem isQuasiRegular_triangulationOf : (triangulationOf K h).IsQuasiRegular := by
  refine ⟨fun _ _ => id, fun t x y hxy => Subtype.ext (funext fun a => ?_)⟩
  refine (vertexWeight_vertex K t x a).symm.trans (Eq.trans ?_ (vertexWeight_vertex K t y a))
  exact congrArg (fun z => vertexWeight K z _) (h.injective hxy)

/-- Two pairs of numbers with the same set agree up to order. -/
theorem eq_or_swap_of_pair_eq : ∀ {a b c d : Fin 4}, a ≠ b → ({a, b} : Finset (Fin 4)) = {c, d} →
    (a = c ∧ b = d) ∨ (a = d ∧ b = c) := by
  decide

/-- Two corners of tetrahedra at one point are one vertex of the complex. -/
theorem vertex_eq_of_cornerPoint_eq {t t' : K.Tet} {a a' : Fin 4}
    (ha : cornerPoint (isQuasiRegular_triangulationOf K h) t a =
      cornerPoint (isQuasiRegular_triangulationOf K h) t' a') :
    K.vertex t a = K.vertex t' a' := by
  classical
  by_contra hne
  have h1 := congrArg (fun z => vertexWeight K z (K.vertex t a)) (h.injective ha)
  refine one_ne_zero (((vertexWeight_vertex K t _ a).trans (Pi.single_eq_same a _)).symm.trans
    (h1.trans (Finset.sum_eq_zero fun b _ => ?_)))
  split_ifs with hb
  · exact Pi.single_eq_of_ne (by rintro rfl; exact hne hb.symm) _
  · rfl

/-- Glued edges of tetrahedra are one edge of the complex. -/
theorem edge_eq_of_edgeOf_eq {t t' : K.Tet} {a b a' b' : Fin 4} (hab : a ≠ b) (hab' : a' ≠ b')
    (he : edgeOf (triangulationOf K h) t a b = edgeOf (triangulationOf K h) t' a' b') :
    K.edge t a b = K.edge t' a' b' := by
  have hstep : ∀ p q, (triangulationOf K h).EdgeStep p q → ∀ e,
      (∃ a b, a ≠ b ∧ p.2.1 = {a, b} ∧ K.edge p.1 a b = e) =
        ∃ a b, a ≠ b ∧ q.2.1 = {a, b} ∧ K.edge q.1 a b = e := by
    rintro ⟨t, s⟩ ⟨t', s'⟩ ⟨f, h1, h2, h3, h4⟩ e
    dsimp only at h1 h2 h3 h4 ⊢
    subst h1 h3
    refine propext ((K.perm f).exists_congr fun a => (K.perm f).exists_congr fun b => ?_)
    rw [(K.perm f).injective.ne_iff, h4, show ({K.perm f a, K.perm f b} : Finset (Fin 4)) =
      Finset.image (K.perm f) {a, b} by simp [Finset.image_insert],
      (Finset.image_injective (K.perm f).injective).eq_iff]
    refine and_congr_right fun hab => and_congr_right fun hs => ?_
    rw [hs] at h2
    rw [K.edge_perm f a b hab (fun h => h2 (by simp [h])) fun h => h2 (by simp [h])]
  rw [edgeOf_eq hab, edgeOf_eq hab'] at he
  have h' := congrArg (Quot.lift (fun p e => ∃ a b, a ≠ b ∧ p.2.1 = {a, b} ∧ K.edge p.1 a b = e)
    fun p q hpq => funext (hstep p q hpq)) he
  obtain ⟨c, d, -, hcd, hc⟩ := (congrFun h' (K.edge t a b)).mp ⟨a, b, hab, rfl, rfl⟩
  rw [← hc]
  rcases eq_or_swap_of_pair_eq hab' hcd with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
  exacts [rfl, K.edge_symm _ _ _]

end Triangulation

variable [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M] [IsManifold (𝓡 3) 1 M]
  {L : Set M} {o : Manifold.Orientation (𝓡 3) M}

variable (o L) in
/-- The tetrahedra of the complex `K`, glued, are by the homeomorphism `h` an H-triangulation of
`(M, L)` with positive listings, whose edges and vertices are those of the complex. -/
structure IsHTriangulationBy (K : TetComplex) (h : complexSpace K ≃ₜ M) : Prop where
  /-- The vertices of every tetrahedron are listed positively. -/
  positive : (triangulationOf K h).IsPositiveNumbering o fun _ => 1
  /-- Two edges of tetrahedra are one edge of the complex only if the gluings make them one. -/
  edge_glued : ∀ t a b t' a' b', a ≠ b → a' ≠ b' → K.edge t a b = K.edge t' a' b' →
    edgeOf (triangulationOf K h) t a b = edgeOf (triangulationOf K h) t' a' b'
  /-- Two vertices of tetrahedra are one vertex of the complex only if they are one point. -/
  vertex_glued : ∀ t a t' a', K.vertex t a = K.vertex t' a' →
    cornerPoint (isQuasiRegular_triangulationOf K h) t a =
      cornerPoint (isQuasiRegular_triangulationOf K h) t' a'
  /-- Every vertex is a vertex of a tetrahedron. -/
  exists_vertex_eq : ∀ v, ∃ t a, K.vertex t a = v
  /-- It lies on exactly two edges of the link. -/
  two_edges : ∀ v, {e ∈ K.link | v ∈ K.ends e}.ncard = 2
  /-- The edges of the link make up `L`. -/
  link_eq : {p | ∃ (t : K.Tet) (a b : Fin 4) (x : TuraevViro.truncatedTetrahedron fun _ => False),
    a ≠ b ∧ K.edge t a b ∈ K.link ∧ (∀ c, c ≠ a → c ≠ b → (x : Fin 4 → ℝ) c = 0) ∧
      (triangulationOf K h).tetrahedronMap t x = p} = L

namespace IsHTriangulationBy

variable {K : TetComplex} {h : complexSpace K ≃ₜ M} (hK : IsHTriangulationBy L o K h)

include hK

/-- The edges of the complex are those of the triangulation. -/
theorem exists_edgeEquiv : ∃ E : K.Edge ≃ (triangulationOf K h).Edge,
    ∀ t a b, a ≠ b → E (K.edge t a b) = edgeOf (triangulationOf K h) t a b := by
  choose t a b hab he using K.exists_edge_eq
  have hE : ∀ t' a' b', a' ≠ b' → edgeOf (triangulationOf K h) (t (K.edge t' a' b'))
      (a (K.edge t' a' b')) (b (K.edge t' a' b')) = edgeOf (triangulationOf K h) t' a' b' :=
    fun t' a' b' hab' => hK.edge_glued _ _ _ _ _ _ (hab _) hab' (he _)
  refine ⟨Equiv.ofBijective (fun e => edgeOf (triangulationOf K h) (t e) (a e) (b e))
    ⟨fun e e' hee => ?_, fun e => ?_⟩, hE⟩
  · rw [← he e, ← he e']
    exact edge_eq_of_edgeOf_eq K h (hab e) (hab e') hee
  · obtain ⟨t', a', b', hab', rfl⟩ := exists_edgeOf_eq e
    exact ⟨_, hE t' a' b' hab'⟩

/-- A vertex of a tetrahedron is an end of an edge exactly when the corner is. -/
theorem vertex_mem_ends_iff {E : K.Edge ≃ (triangulationOf K h).Edge}
    (hE : ∀ t a b, a ≠ b → E (K.edge t a b) = edgeOf (triangulationOf K h) t a b) (t : K.Tet)
    (a : Fin 4) (e : K.Edge) : K.vertex t a ∈ K.ends e ↔
      cornerPoint (isQuasiRegular_triangulationOf K h) t a ∈
        edgeEnds (isQuasiRegular_triangulationOf K h) (E e) := by
  obtain ⟨t', b, c, hbc, rfl⟩ := K.exists_edge_eq e
  rw [hE t' b c hbc, edgeEnds_edgeOf _ hbc, K.ends_edge t' b c hbc, Sym2.mem_iff, Sym2.mem_iff]
  exact or_congr ⟨hK.vertex_glued _ _ _ _, vertex_eq_of_cornerPoint_eq K h⟩
    ⟨hK.vertex_glued _ _ _ _, vertex_eq_of_cornerPoint_eq K h⟩

/-- The complex is that of an H-triangulation. -/
theorem exists_iso_toTetComplex : ∃ (H : HTriangulation M L) (π : H.tri.Tet → Equiv.Perm (Fin 4))
    (hπ : H.tri.IsPositiveNumbering o π), Nonempty (TetComplexIso K (toTetComplex H hπ)) := by
  obtain ⟨E, hE⟩ := hK.exists_edgeEquiv
  have hT := isQuasiRegular_triangulationOf K h
  let H : HTriangulation M L :=
    { tri := triangulationOf K h
      quasiRegular := hT
      linkEdges := E '' K.link
      two_edges := fun t a x hx => by
        have hx' : (triangulationOf K h).tetrahedronMap t x = cornerPoint hT t a :=
          congrArg _ (Subtype.ext hx)
        rw [← hK.two_edges (K.vertex t a), ← Set.ncard_image_of_injective _ E.injective]
        congr 1
        ext e
        obtain ⟨e, rfl⟩ := E.surjective e
        rw [E.injective.mem_set_image]
        simp only [Set.mem_ofPred_eq, E.injective.mem_set_image, hx',
          cornerPoint_mem_edgeSet_iff, hK.vertex_mem_ends_iff hE]
      union_edges := by
        rw [← hK.link_eq]
        ext p
        simp only [Set.biUnion_image, Set.mem_iUnion]
        constructor
        · rintro ⟨e, he, t, ⟨s, hs⟩, x, hte, hx, hp⟩
          obtain ⟨a, b, hab, rfl⟩ := Finset.card_eq_two.1 hs
          have h1 : E (K.edge t a b) = E e := by
            rw [hE t a b hab, edgeOf_eq hab]
            exact hte
          exact ⟨t, a, b, x, hab, by rwa [E.injective h1],
            fun c hca hcb => hx c (by simp [hca, hcb]), hp⟩
        · rintro ⟨t, a, b, x, hab, he, hx, hp⟩
          refine ⟨_, he, t, _, x, ((hE t a b hab).trans (edgeOf_eq hab)).symm, fun c hc => ?_, hp⟩
          simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hc
          exact hx c hc.1 hc.2 }
  choose t a hta using hK.exists_vertex_eq
  have hV : ∀ t' a', cornerVertex H (t (K.vertex t' a')) (a (K.vertex t' a')) =
      cornerVertex H t' a' := fun t' a' =>
    Subtype.ext (hK.vertex_glued _ _ _ _ (hta _))
  refine ⟨H, fun _ => 1, hK.positive, ⟨
    { tet := Equiv.refl _
      face := Equiv.refl _
      edge := E
      vertex := Equiv.ofBijective (fun v => cornerVertex H (t v) (a v)) ⟨fun v v' hv => ?_, ?_⟩
      side_eq := fun _ _ => rfl
      perm_eq := fun _ => rfl
      vertex_eq := fun t' a' => (hV t' a').symm
      edge_eq := fun t a b hab => (hE t a b hab).symm
      mem_link := fun e => E.injective.mem_set_image }⟩⟩
  · rw [← hta v, ← hta v']
    exact vertex_eq_of_cornerPoint_eq K h (congrArg Subtype.val hv)
  · rintro ⟨_, ⟨t', a'⟩, rfl⟩
    exact ⟨K.vertex t' a', hV t' a'⟩

end IsHTriangulationBy

section OfTriangulation

variable {K : TetComplex} {H : HTriangulation M L} {π : H.tri.Tet → Equiv.Perm (Fin 4)}
  {hπ : H.tri.IsPositiveNumbering o π} (i : TetComplexIso K (toTetComplex H hπ))

/-- The sides of the faces of the triangulation, by those of the complex. -/
theorem side_eq (f : K.Face) (s : Bool) : H.tri.side (i.face f, s) =
    (i.tet (K.side (f, s)).1, π (i.tet (K.side (f, s)).1) (K.side (f, s)).2) := by
  have h := i.side_eq f s
  have h1 : (H.tri.side (i.face f, s)).1 = i.tet (K.side (f, s)).1 := congrArg Prod.fst h
  have h2 : (π (H.tri.side (i.face f, s)).1).symm (H.tri.side (i.face f, s)).2 =
    (K.side (f, s)).2 := congrArg Prod.snd h
  rw [Equiv.symm_apply_eq, h1] at h2
  exact Prod.ext h1 h2

/-- The gluings of the triangulation, by those of the complex. -/
theorem perm_eq (f : K.Face) (a : Fin 4) :
    H.tri.perm (i.face f) (π (i.tet (K.side (f, false)).1) a) =
      π (i.tet (K.side (f, true)).1) (K.perm f a) := by
  rw [← i.perm_eq f]
  simp [side_eq i, Equiv.Perm.mul_def]

/-- The homeomorphism from the glued tetrahedra of the complex. -/
def complexHomeomorph : complexSpace K ≃ₜ M :=
  (relistHomeomorph (fun _ _ => id) H.quasiRegular.1 i.tet (fun t => π (i.tet t)) (side_eq i)
    (perm_eq i)).trans H.tri.homeo

/-- The corners of the tetrahedra of the complex. -/
theorem cornerPoint_complexHomeomorph (t : K.Tet) (a : Fin 4) :
    cornerPoint (isQuasiRegular_triangulationOf K (complexHomeomorph i)) t a =
      cornerPoint H.quasiRegular (i.tet t) (π (i.tet t) a) := by
  refine congrArg (H.tri.tetrahedronMap (i.tet t)) (Subtype.ext (funext fun c => ?_))
  change (Pi.single a 1 : Fin 4 → ℝ) ((π (i.tet t)).symm c) = (Pi.single _ 1 : Fin 4 → ℝ) c
  simp [Pi.single_apply, Equiv.symm_apply_eq]

/-- The edges of the tetrahedra. -/
theorem edge_edge {t : K.Tet} {a b : Fin 4} (h : a ≠ b) : i.edge (K.edge t a b) =
    edgeOf H.tri (i.tet t) (π (i.tet t) a) (π (i.tet t) b) :=
  (i.edge_eq t a b h).symm

/-- Edges of tetrahedra that are one edge of the triangulation are one edge of the glued
tetrahedra of the complex. -/
theorem edgeOf_eq_of_edge_eq {t t' : K.Tet} {a b a' b' : Fin 4} (hab : a ≠ b) (hab' : a' ≠ b')
    (he : K.edge t a b = K.edge t' a' b') :
    edgeOf (triangulationOf K (complexHomeomorph i)) t a b =
      edgeOf (triangulationOf K (complexHomeomorph i)) t' a' b' := by
  let F : H.tri.Tet × TetEdge → (triangulationOf K (complexHomeomorph i)).Edge := fun p =>
    (triangulationOf K (complexHomeomorph i)).edge (i.tet.symm p.1)
      ⟨p.2.1.image (π p.1).symm, (Finset.card_image_of_injective _ (Equiv.injective _)).trans p.2.2⟩
  have hF : ∀ p q, H.tri.EdgeStep p q → F p = F q := by
    rintro ⟨t, s⟩ ⟨t', s'⟩ ⟨f, h1, h2, h3, h4⟩
    obtain ⟨f, rfl⟩ := i.face.surjective f
    dsimp only at h1 h2 h3 h4
    rw [side_eq i] at h1 h2 h3
    subst h1 h3
    refine Quot.sound ⟨f, by simp, ?_, by simp, ?_⟩
    · simpa [Equiv.symm_apply_eq] using h2
    · dsimp only
      rw [h4, Finset.image_image, Finset.image_image]
      refine Finset.image_congr fun c _ => ?_
      simp only [Function.comp_apply, Equiv.symm_apply_eq]
      rw [← perm_eq i, Equiv.apply_symm_apply]
  have hE : ∀ (t : K.Tet) (a b : Fin 4) (_ : a ≠ b),
      edgeOf (triangulationOf K (complexHomeomorph i)) t a b =
        Quot.lift F hF (i.edge (K.edge t a b)) := fun t a b h => by
    rw [edge_edge i h, edgeOf_eq ((π (i.tet t)).injective.ne h), edgeOf_eq h]
    refine congrArg (Quot.mk _) (Prod.ext (by simp) (Subtype.ext ?_))
    simp [Finset.image_insert]
  rw [hE _ _ _ hab, hE _ _ _ hab', he]

include i in
/-- Every vertex of the complex of an H-triangulation is a vertex of a tetrahedron. -/
theorem exists_vertex_eq (v : K.Vertex) : ∃ t a, K.vertex t a = v := by
  obtain ⟨⟨t, a⟩, h⟩ := (i.vertex v).2
  obtain ⟨t, rfl⟩ := i.tet.surjective t
  refine ⟨t, (π (i.tet t)).symm a, i.vertex.injective ?_⟩
  rw [← i.vertex_eq]
  exact Subtype.ext (by simpa [cornerVertex] using h)

/-- Vertices of tetrahedra are equal exactly when the corners are. -/
theorem vertex_eq_iff {t t' : K.Tet} {a a' : Fin 4} : K.vertex t a = K.vertex t' a' ↔
    cornerPoint H.quasiRegular (i.tet t) (π (i.tet t) a) =
      cornerPoint H.quasiRegular (i.tet t') (π (i.tet t') a') := by
  rw [← i.vertex.injective.eq_iff, ← i.vertex_eq, ← i.vertex_eq, Subtype.ext_iff]
  rfl

/-- The complex of an H-triangulation satisfies the conditions. -/
theorem isHTriangulationBy : IsHTriangulationBy L o K (complexHomeomorph i) where
  positive t := by
    obtain ⟨g, A, hg, h⟩ := hπ (i.tet t)
    exact ⟨g, A, fun y x hx => hg y _ fun j => by simpa using hx j, h⟩
  edge_glued t a b t' a' b' hab hab' := edgeOf_eq_of_edge_eq i hab hab'
  vertex_glued t a t' a' h := by
    rw [cornerPoint_complexHomeomorph, cornerPoint_complexHomeomorph]
    exact (vertex_eq_iff i).1 h
  exists_vertex_eq := exists_vertex_eq i
  two_edges v := by
    obtain ⟨t, a, rfl⟩ := exists_vertex_eq i v
    rw [← H.two_edges (i.tet t) (π (i.tet t) a)
      (simplexPoint H.quasiRegular _ ⟨_, single_mem_stdSimplex ℝ _⟩) rfl,
      ← Set.ncard_image_of_injective _ i.edge.injective]
    congr 1
    ext e
    obtain ⟨e, rfl⟩ := i.edge.surjective e
    rw [i.edge.injective.mem_set_image]
    refine and_congr (i.mem_link e).symm (Iff.trans ?_
      (cornerPoint_mem_edgeSet_iff H.quasiRegular).symm)
    obtain ⟨t', b, c, hbc, rfl⟩ := K.exists_edge_eq e
    rw [edge_edge i hbc, edgeEnds_edgeOf _ ((π _).injective.ne hbc), K.ends_edge t' b c hbc,
      Sym2.mem_iff, Sym2.mem_iff, vertex_eq_iff i, vertex_eq_iff i]
  link_eq := by
    refine Eq.trans (Set.ext fun p => ?_) H.union_edges
    simp only [Set.mem_iUnion]
    constructor
    · rintro ⟨t, a, b, x, hab, he, hx, rfl⟩
      refine ⟨_, (i.mem_link _).2 he, i.tet t, _, _,
        ((edge_edge i hab).trans (edgeOf_eq ((π _).injective.ne hab))).symm, fun c hc => ?_, rfl⟩
      simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hc
      exact hx _ (fun h => hc.1 (by simp [← h])) fun h => hc.2 (by simp [← h])
    · rintro ⟨e, he, t, ⟨s, hs⟩, x, rfl, hx, rfl⟩
      obtain ⟨t, rfl⟩ := i.tet.surjective t
      obtain ⟨a, b, hab, rfl⟩ := Finset.card_eq_two.1 hs
      obtain ⟨a, rfl⟩ := (π (i.tet t)).surjective a
      obtain ⟨b, rfl⟩ := (π (i.tet t)).surjective b
      have hab' : a ≠ b := fun h => hab (congrArg _ h)
      refine ⟨t, a, b, ⟨fun c => x.1 (π (i.tet t) c), ⟨fun _ => x.2.1.1 _,
        (Equiv.sum_comp (π (i.tet t)) x.1).trans x.2.1.2⟩, fun _ => False.elim⟩, hab',
        (i.mem_link _).1 ?_, fun c hca hcb => hx _ ?_, ?_⟩
      · rwa [edge_edge i hab', edgeOf_eq hab]
      · simp [hca, hcb]
      · exact congrArg (H.tri.tetrahedronMap (i.tet t)) (Subtype.ext (funext fun c => by simp))

end OfTriangulation

/-- **The complexes of H-triangulations.** A complex of tetrahedra is, up to isomorphism, that of
an H-triangulation of `(M, L)` with a positive numbering exactly when its glued tetrahedra are, by
some homeomorphism onto `M`, an H-triangulation with the edges and vertices of the complex. -/
theorem exists_iso_toTetComplex_iff (K : TetComplex) :
    (∃ (H : HTriangulation M L) (π : H.tri.Tet → Equiv.Perm (Fin 4))
      (hπ : H.tri.IsPositiveNumbering o π), Nonempty (TetComplexIso K (toTetComplex H hπ))) ↔
      ∃ h : complexSpace K ≃ₜ M, IsHTriangulationBy L o K h :=
  ⟨fun ⟨_, _, _, ⟨i⟩⟩ => ⟨_, isHTriangulationBy i⟩, fun ⟨_, hK⟩ => hK.exists_iso_toTetComplex⟩

end Published3.Links.TetComplexes

end
