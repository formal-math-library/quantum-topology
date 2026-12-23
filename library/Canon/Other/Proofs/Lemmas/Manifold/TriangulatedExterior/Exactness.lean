import Canon.Other.Proofs.Lemmas.Combinatorics.NormalPattern.Lift
import Canon.Other.Proofs.Lemmas.Knot.Exterior.Abelianization
import Canon.Other.Proofs.Lemmas.Manifold.PL.DoubleCover
import Canon.Other.Proofs.Lemmas.Manifold.TriangulatedExterior.Realization
import Mathlib.Topology.Homotopy.Lifting

/-!
# Exactness of the tetrahedra of a triangulated knot exterior

An edge function mod 2 that is even on the triangles and zero on the boundary defines a double
cover with a section over the boundary. When the group of the space is carried by the boundary the
cover has a section, whose sheets at the vertices give a primitive. In the exterior of a knot a
homomorphism that kills the boundary torus kills the meridian, so it is trivial.

## Main results

* `Canon.Triangulation.isExact_tetraComplex_of_boundary`
* `Canon.IsTube.isExact_tetraComplex`
-/

noncomputable section

open Set Finset Topology
open scoped unitInterval

/-- A covering whose monodromy fixes a point of the fibre at one point has a section through it. -/
theorem IsCoveringMap.exists_section_of_monodromy_eq {E X : Type*} [TopologicalSpace E]
    [TopologicalSpace X] [PathConnectedSpace X] [LocallyPathConnectedSpace X] {p : E → X}
    (cov : IsCoveringMap p) {x₀ : X} (e : p ⁻¹' {x₀}) (h : ∀ γ, cov.monodromy γ e = e) :
    ∃ sect : C(X, E), sect x₀ = e ∧ p ∘ sect = id := by
  have he : p e = ContinuousMap.id X x₀ := e.2
  have le : (FundamentalGroup.map (ContinuousMap.id X) x₀).range ≤
      (FundamentalGroup.mapOfEq ⟨p, cov.continuous⟩ he).range := by
    rintro - ⟨γ, rfl⟩
    induction γ using Path.Homotopic.Quotient.ind with
    | mk δ =>
      have h0 : δ.toContinuousMap 0 = p e := δ.source.trans he.symm
      have h1 : cov.liftPath δ.toContinuousMap e h0 1 = e :=
        congrArg Subtype.val (h (Path.Homotopic.Quotient.mk δ))
      refine ⟨FundamentalGroup.fromPath ⟦⟨cov.liftPath δ.toContinuousMap e h0,
        cov.liftPath_zero .., h1⟩⟧, ?_⟩
      rw [FundamentalGroup.mapOfEq_apply]
      exact congrArg Path.Homotopic.Quotient.mk
        (Path.ext (funext fun t => congrFun (cov.liftPath_lifts _ _ h0) t))
  obtain ⟨sect, hsect, -⟩ := cov.existsUnique_continuousMap_lifts_of_range_le he le
  exact ⟨sect, hsect.1, hsect.2⟩

namespace Canon

namespace Triangulation

variable {M : Type*} [TopologicalSpace M] (T : Triangulation M)

/-- An edge function read on the ends of an edge. -/
private def pairValue (m : Finset (Fin T.numVertices) → ZMod 2) (u v : Fin T.numVertices) :
    ZMod 2 :=
  if u = v then 0 else m {u, v}

/-- An edge function read on the unit vectors of the ends of an edge. -/
private def vectorValue (m : Finset (Fin T.numVertices) → ZMod 2)
    (x y : Fin T.numVertices → ℝ) : ZMod 2 :=
  ∑ u, ∑ v, if x = unitVertex u ∧ y = unitVertex v then T.pairValue m u v else 0

private theorem vectorValue_unitVertex (m : Finset (Fin T.numVertices) → ZMod 2)
    (u v : Fin T.numVertices) :
    T.vectorValue m (unitVertex u) (unitVertex v) = T.pairValue m u v := by
  simp only [vectorValue, unitVertex.injective.eq_iff, ite_and]
  simp

variable {T}

/-- An edge function that is even on the triangles is a cocycle on the geometric complex, when
every face lies in a tetrahedron. -/
private theorem isEdgeCocycle_vectorValue
    (hcov : ∀ s ∈ T.complex.faces, ∃ t ∈ T.tetraComplex.tets, s ⊆ t)
    {m : Finset (Fin T.numVertices) → ZMod 2}
    (hm : ∀ F ∈ T.tetraComplex.triangles, ∑ e ∈ F.powersetCard 2, m e = 0) :
    IsEdgeCocycle T.geometricComplex (T.vectorValue m) := by
  rintro _ ⟨s, hs, rfl⟩ _ hx _ hy _ hz
  obtain ⟨u, hu, rfl⟩ := Finset.mem_map.1 hx
  obtain ⟨v, hv, rfl⟩ := Finset.mem_map.1 hy
  obtain ⟨w, hw, rfl⟩ := Finset.mem_map.1 hz
  simp only [vectorValue_unitVertex, pairValue]
  have two : ∀ a : ZMod 2, a + a = 0 := by decide
  rcases eq_or_ne u v with rfl | huv
  · simp
  rcases eq_or_ne v w with rfl | hvw
  · simp [huv]
  rcases eq_or_ne u w with rfl | huw
  · simp [huv, hvw, Finset.pair_comm v u, two]
  simp only [if_neg huv, if_neg hvw, if_neg huw]
  obtain ⟨t, ht, hst⟩ := hcov s hs
  have hF : ({u, v, w} : Finset (Fin T.numVertices)) ∈ T.tetraComplex.triangles :=
    T.tetraComplex.mem_triangles.2 ⟨t, ht, by
      simp [Finset.insert_subset_iff, hst hu, hst hv, hst hw],
      Finset.card_eq_three.2 ⟨u, v, w, huv, huw, hvw, rfl⟩⟩
  have hrim : ({u, v, w} : Finset (Fin T.numVertices)).powersetCard 2 =
      {{u, v}, {u, w}, {v, w}} := by
    ext e
    simp only [mem_powersetCard, Finset.mem_insert, Finset.mem_singleton]
    constructor
    · rintro ⟨he, he2⟩
      obtain ⟨p, q, hpq, rfl⟩ := card_eq_two.1 he2
      simp only [Finset.insert_subset_iff, Finset.singleton_subset_iff, Finset.mem_insert,
        Finset.mem_singleton] at he
      rcases he with ⟨rfl | rfl | rfl, rfl | rfl | rfl⟩ <;>
        first | exact absurd rfl hpq | simp [Finset.pair_comm]
    · rintro (rfl | rfl | rfl) <;> simp [Finset.insert_subset_iff, huv, huw, hvw]
  have h := hm _ hF
  rw [hrim, Finset.sum_insert, Finset.sum_pair] at h
  · linear_combination h - two (m {u, w})
  · intro e
    have : u ∈ ({v, w} : Finset (Fin T.numVertices)) := e ▸ by simp
    simp [huv, huw] at this
  · simp only [Finset.mem_insert, Finset.mem_singleton, not_or]
    exact ⟨fun e => by
      have : v ∈ ({u, w} : Finset (Fin T.numVertices)) := e ▸ by simp
      simp [huv.symm, hvw] at this, fun e => by
      have : u ∈ ({v, w} : Finset (Fin T.numVertices)) := e ▸ by simp
      simp [huv, huw] at this⟩

variable (T)

/-- The vertices as vectors. -/
private def vertexVectors : Finset (Fin T.numVertices → ℝ) := Finset.univ.map unitVertex

private theorem subset_vertexVectors : ∀ s ∈ T.geometricComplex.faces, s ⊆ T.vertexVectors := by
  rintro _ ⟨s, -, rfl⟩
  exact Finset.map_subset_map.2 (Finset.subset_univ s)

/-- The point over `x` with every vertex in the sheet zero. -/
private def sheetPoint (x : Fin T.numVertices → ℝ) :
    (Fin T.numVertices → ℝ) × (T.vertexVectors × ZMod 2 → ℝ) :=
  ∑ v, x v • DoubleCover.liftVertex T.vertexVectors (unitVertex v) 0

/-- Over a boundary triangle the sheet zero lies in the cover of an edge function that is zero on
the boundary. -/
private theorem sheetPoint_mem {m : Finset (Fin T.numVertices) → ZMod 2}
    (hbd : ∀ e ∈ T.tetraComplex.edges, T.tetraComplex.IsBoundaryEdge e → m e = 0)
    (hc : IsEdgeCocycle T.geometricComplex (T.vectorValue m)) {F : Finset (Fin T.numVertices)}
    (hF : T.tetraComplex.IsBoundaryTriangle F) {x : Fin T.numVertices → ℝ}
    (hx : x ∈ closedSimplex F) :
    T.sheetPoint x ∈ (DoubleCover.complex T.vertexVectors hc T.subset_vertexVectors).space ∧
      (T.sheetPoint x).1 = x := by
  classical
  have hFf : F.map unitVertex ∈ T.geometricComplex.faces := by
    obtain ⟨t, ht, hFt, hF3⟩ := T.tetraComplex.mem_triangles.1 hF.1
    exact ⟨F, (T.complex.isRelLowerSet_faces (Finset.mem_filter.1 ht).2.1).2 hFt
      (Finset.card_pos.1 (by omega)), rfl⟩
  obtain ⟨v₀, hv₀⟩ : F.Nonempty := Finset.card_pos.1 (by
    obtain ⟨-, -, -, hF3⟩ := T.tetraComplex.mem_triangles.1 hF.1
    omega)
  let w : (Fin T.numVertices → ℝ) → ℝ := fun y => ∑ v, y v * x v
  have hw : ∀ u, w (unitVertex u) = x u := fun u => by simp [w, unitVertex_apply]
  have hsum : ∀ {N : Type} [AddCommGroup N] [Module ℝ N] (φ : Fin T.numVertices → N),
      ∑ v, x v • φ v = ∑ v ∈ F, x v • φ v := fun φ =>
    (Finset.sum_subset (Finset.subset_univ F) fun v _ hv => by simp [hx.2 v hv]).symm
  have hfst : (T.sheetPoint x).1 = x := by
    funext u
    simp [sheetPoint, Prod.fst_sum, DoubleCover.liftVertex, unitVertex_apply]
  refine ⟨?_, hfst⟩
  have heq : T.sheetPoint x = ∑ y ∈ F.map unitVertex,
      w y • DoubleCover.liftVertex T.vertexVectors y (0 + T.vectorValue m (unitVertex v₀) y) := by
    rw [Finset.sum_map]
    refine (hsum fun v => DoubleCover.liftVertex T.vertexVectors (unitVertex v) 0).trans
      (Finset.sum_congr rfl fun u hu => ?_)
    rw [hw, T.vectorValue_unitVertex, pairValue]
    split_ifs with h
    · simp
    · rw [hbd, add_zero]
      · exact T.tetraComplex.mem_edges.2 (by
          obtain ⟨t, ht, hFt, -⟩ := T.tetraComplex.mem_triangles.1 hF.1
          exact ⟨t, ht, Finset.insert_subset (hFt hv₀) (Finset.singleton_subset_iff.2 (hFt hu)),
            Finset.card_pair h⟩)
      · exact ⟨F, Finset.mem_filter.2 ⟨hF.1,
          Finset.insert_subset hv₀ (Finset.singleton_subset_iff.2 hu)⟩, hF⟩
  rw [heq]
  refine DoubleCover.sum_mem_space hc T.subset_vertexVectors hFf (Finset.mem_map_of_mem _ hv₀) 0
    (fun y hy => ?_) ?_
  · obtain ⟨u, -, rfl⟩ := Finset.mem_map.1 hy
    exact (hw u).symm ▸ hx.1.1 u
  · rw [Finset.sum_map]
    simp only [hw]
    exact (Finset.sum_subset (Finset.subset_univ F) fun v _ hv => hx.2 v hv).trans hx.1.2

/-- The sheets that a section of the cover takes at the vertices are a primitive of the edge
function. -/
private theorem exists_primitive_of_section {m : Finset (Fin T.numVertices) → ZMod 2}
    (hc : IsEdgeCocycle T.geometricComplex (T.vectorValue m)) :
    ∀ τ : C(T.geometricComplex.space,
      (Fin T.numVertices → ℝ) × (T.vertexVectors × ZMod 2 → ℝ)),
    (∀ y, τ y ∈ (DoubleCover.complex T.vertexVectors hc T.subset_vertexVectors).space ∧
      (τ y).1 = y.1) →
    ∃ f : Fin T.numVertices → ZMod 2, ∀ e ∈ T.tetraComplex.edges, m e = ∑ v ∈ e, f v := by
  classical
  set V := T.vertexVectors
  have hV := T.subset_vertexVectors
  have hK := T.finite_faces_geometricComplex
  set W := DoubleCover.complex V hc hV
  intro τ hτ
  have hsing : ∀ v : Fin T.numVertices, {unitVertex v} ∈ T.geometricComplex.faces := fun v =>
    ⟨{v}, T.complex.singleton_mem v, by simp⟩
  have hvert : ∀ v : Fin T.numVertices, unitVertex v ∈ T.geometricComplex.space := fun v =>
    Geometry.SimplicialComplex.mem_space_iff.2 ⟨_, hsing v, by simp⟩
  have hliftmem : ∀ v i, DoubleCover.liftVertex V (unitVertex v) i ∈ W.space := fun v i => by
    have h := DoubleCover.sum_mem_space hc hV (hsing v) (Finset.mem_singleton_self _) i
      (w := fun _ => (1 : ℝ)) (fun _ _ => zero_le_one) (by simp)
    simpa [hc.self_eq_zero (hsing v) (Finset.mem_singleton_self _)] using h
  have hex : ∀ v, ∃ i,
      τ ⟨unitVertex v, hvert v⟩ = DoubleCover.liftVertex V (unitVertex v) i := by
    intro v
    have hfst : (DoubleCover.liftVertex V (unitVertex v) 0).1 = (τ ⟨_, hvert v⟩).1 :=
      (hτ ⟨_, hvert v⟩).2.symm
    rcases DoubleCover.eq_or_eq_deck hc hV (hliftmem v 0) (hτ ⟨_, hvert v⟩).1
      hfst with h | h
    · exact ⟨0, h⟩
    · exact ⟨0 + 1, by rw [h, DoubleCover.deck_liftVertex]⟩
  choose f hf using hex
  refine ⟨f, fun ed hed => ?_⟩
  obtain ⟨t, ht, hsub, hcard⟩ := T.tetraComplex.mem_edges.1 hed
  obtain ⟨u, v, huv, rfl⟩ := Finset.card_eq_two.1 hcard
  have hface : ({u, v} : Finset (Fin T.numVertices)).map unitVertex ∈ T.geometricComplex.faces :=
    ⟨_, (T.complex.isRelLowerSet_faces (Finset.mem_filter.1 ht).2.1).2 hsub ⟨u, by simp⟩, rfl⟩
  have hne : unitVertex u ≠ unitVertex v := unitVertex.injective.ne huv
  let g : ℝ → (Fin T.numVertices → ℝ) × (V × ZMod 2 → ℝ) := fun r =>
    (1 - r) • DoubleCover.liftVertex V (unitVertex u) (f u) +
      r • DoubleCover.liftVertex V (unitVertex v) (f u + m {u, v})
  have hg : ∀ r ∈ Set.Icc (0 : ℝ) 1, g r ∈ W.space := fun r hr => by
    have h := DoubleCover.sum_mem_space hc hV hface
      (v := unitVertex u) (Finset.mem_map_of_mem _ (by simp)) (f u)
      (w := fun y => if y = unitVertex u then 1 - r else r)
      (fun y _ => by split_ifs <;> linarith [hr.1, hr.2]) (by simp [huv, hne.symm])
    simpa [g, T.vectorValue_unitVertex, pairValue, huv, hne.symm] using h
  have hfst : ∀ r, (g r).1 = (1 - r) • unitVertex u + r • unitVertex v := fun r => by
    simp [g, DoubleCover.liftVertex]
  let path : Set.Icc (0 : ℝ) 1 → T.geometricComplex.space := fun r =>
    ⟨(g r.1).1, DoubleCover.mapsTo_fst hc hV (hg r.1 r.2)⟩
  let q : ℝ → (Fin T.numVertices → ℝ) × (V × ZMod 2 → ℝ) := fun r =>
    τ (path (Set.projIcc 0 1 zero_le_one r))
  have hgc : Continuous g := by fun_prop
  have hqc : Continuous q := by
    have : Continuous path := (continuous_fst.comp (hgc.comp continuous_subtype_val)).subtype_mk _
    exact τ.continuous.comp (this.comp continuous_projIcc)
  have hq : ∀ r (hr : r ∈ Set.Icc (0 : ℝ) 1), q r = τ (path ⟨r, hr⟩) := fun r hr => by
    simp only [q, Set.projIcc_of_mem zero_le_one hr]
  have hend : ∀ w (y : T.geometricComplex.space), y.1 = unitVertex w →
      τ y = DoubleCover.liftVertex V (unitVertex w) (f w) := fun w y hy => by
    rw [← hf w]
    exact congrArg τ (Subtype.ext hy)
  have heq := DoubleCover.eqOn_of_fst_eq hc hV hK (isPreconnected_Icc (a := (0 : ℝ)) (b := 1))
    hgc.continuousOn hqc.continuousOn hg (fun r _ => (hτ _).1)
    (fun r hr => by rw [hq r hr, (hτ _).2]) (left_mem_Icc.2 zero_le_one)
    (by rw [hq 0 (left_mem_Icc.2 zero_le_one), hend u _ (by simp [path, hfst])]; simp [g])
  have h1 := heq (right_mem_Icc.2 zero_le_one)
  rw [hq 1 (right_mem_Icc.2 zero_le_one), hend v _ (by simp [path, hfst])] at h1
  simp only [g, sub_self, zero_smul, one_smul, zero_add] at h1
  have := (DoubleCover.liftVertex_inj (Finset.mem_map_of_mem _ (Finset.mem_univ v)) h1).2
  rw [Finset.sum_pair huv]
  have two : ∀ a : ZMod 2, a + a = 0 := by decide
  linear_combination this - two (f u)

/-- The tetrahedra of a connected triangulated space are exact when a homomorphism of the group
that kills the loops of a part lying in boundary triangles is trivial. -/
theorem isExact_tetraComplex_of_boundary [PathConnectedSpace M] [LocallyPathConnectedSpace M]
    (hcov : ∀ s ∈ T.complex.faces, ∃ t ∈ T.tetraComplex.tets, s ⊆ t)
    {A : Type*} [TopologicalSpace A] (B : C(A, M)) (a₀ : A)
    (hB : ∀ a, ∃ F, T.tetraComplex.IsBoundaryTriangle F ∧
      (T.spaceHomeo.symm (B a)).1 ∈ closedSimplex F)
    (hgen : ∀ (G : Type) [Group G] (ψ : FundamentalGroup M (B a₀) →* G),
      (∀ γ, ψ (FundamentalGroup.map B a₀ γ) = 1) → ψ = 1) :
    T.tetraComplex.IsExact := by
  classical
  intro m hm hbd
  set K := T.geometricComplex
  set V := T.vertexVectors
  set c := T.vectorValue m
  have hc : IsEdgeCocycle K c := isEdgeCocycle_vectorValue hcov hm
  have hV := T.subset_vertexVectors
  have hK := T.finite_faces_geometricComplex
  set W := DoubleCover.complex V hc hV
  let p : W.space → M :=
    T.spaceHomeo ∘ (DoubleCover.mapsTo_fst hc hV).restrict Prod.fst W.space K.space
  have cov : IsCoveringMap p :=
    (DoubleCover.isCoveringMap_restrict hc hV hK).homeomorph_comp T.spaceHomeo
  -- the section over the boundary
  let x : C(A, Fin T.numVertices → ℝ) :=
    ⟨fun a => (T.spaceHomeo.symm (B a)).1, by fun_prop⟩
  have hlift : ∀ a, T.sheetPoint (x a) ∈ W.space ∧ (T.sheetPoint (x a)).1 = x a := fun a =>
    let ⟨F, hF, hxF⟩ := hB a
    T.sheetPoint_mem hbd hc hF hxF
  let s : C(A, W.space) := ⟨fun a => ⟨T.sheetPoint (x a), (hlift a).1⟩,
    (continuous_finsetSum _ fun v _ =>
      ((continuous_apply v).comp x.continuous).smul continuous_const).subtype_mk _⟩
  have hps : ∀ a, p (s a) = B a := fun a => by
    rw [show B a = T.spaceHomeo (T.spaceHomeo.symm (B a)) by simp]
    exact congrArg T.spaceHomeo (Subtype.ext (hlift a).2)
  let e : p ⁻¹' {B a₀} := ⟨s a₀, hps a₀⟩
  have hfix : ∀ γ, cov.monodromyPerm (B a₀) (FundamentalGroup.map B a₀ γ) e = e := by
    intro γ
    induction γ using Path.Homotopic.Quotient.ind with
    | mk δ =>
      refine Subtype.ext ?_
      have h0 : (δ.map B.continuous).toContinuousMap 0 = p e.1 := by simp [e, hps]
      show cov.liftPath (δ.map B.continuous).toContinuousMap e.1 h0 1 = e.1
      rw [← ((cov.eq_liftPath_iff' (Γ := s.comp δ.toContinuousMap) h0).2
        ⟨funext fun t => hps (δ t), by simp [e]⟩)]
      simp [e]
  have htwo : ∀ γ, cov.monodromyPerm (B a₀) γ e = e → cov.monodromyPerm (B a₀) γ = 1 := by
    intro γ hγ
    refine Equiv.ext fun y => ?_
    by_contra hy
    have hne : y ≠ e := fun h => hy (by rw [h]; exact hγ)
    have hne' : cov.monodromyPerm (B a₀) γ y ≠ e := fun h =>
      hne ((cov.monodromyPerm (B a₀) γ).injective (h.trans hγ.symm))
    have key : ∀ z : p ⁻¹' {B a₀}, z ≠ e → z.1.1 = DoubleCover.deck V e.1.1 := fun z hz =>
      (DoubleCover.eq_or_eq_deck hc hV e.1.2 z.1.2
        (congrArg Subtype.val (T.spaceHomeo.injective (e.2.trans z.2.symm)))).resolve_left
          fun h => hz (Subtype.ext (Subtype.ext h))
    exact hy (Subtype.ext (Subtype.ext ((key _ hne').trans (key _ hne).symm)))
  have hperm := hgen _ (cov.monodromyPerm (B a₀)) fun γ => htwo _ (hfix γ)
  obtain ⟨sect, -, hsect⟩ := cov.exists_section_of_monodromy_eq e fun γ =>
    congrArg (fun π : Equiv.Perm (p ⁻¹' {B a₀}) => π e) (DFunLike.congr_fun hperm γ)
  -- the sheets at the vertices
  let τ : K.space → (Fin T.numVertices → ℝ) × (V × ZMod 2 → ℝ) := fun y => (sect (T.spaceHomeo y)).1
  have hτ : ∀ y, τ y ∈ W.space ∧ (τ y).1 = y.1 := fun y =>
    ⟨(sect _).2, congrArg Subtype.val (T.spaceHomeo.injective (congrFun hsect (T.spaceHomeo y)))⟩
  exact T.exists_primitive_of_section hc ⟨τ, continuous_subtype_val.comp
    (sect.continuous.comp T.spaceHomeo.continuous)⟩ hτ

end Triangulation

/-- The tetrahedra of a triangulated exterior of a tube in the sphere are exact, when every face
lies in a tetrahedron and the boundary torus in the boundary triangles. -/
theorem IsTube.isExact_tetraComplex {τ : SolidTorus → SphereThree} (hτ : IsTube τ)
    (T : Triangulation (knotExterior τ))
    (hcov : ∀ s ∈ T.complex.faces, ∃ t ∈ T.tetraComplex.tets, s ⊆ t)
    (hbd : ∀ p : Torus, ∃ F, T.tetraComplex.IsBoundaryTriangle F ∧
      (T.spaceHomeo.symm (hτ.isTubeFamily.boundaryTorus () p)).1 ∈ closedSimplex F) :
    T.tetraComplex.IsExact := by
  have : LocallyPathConnectedSpace SphereThree :=
    ChartedSpace.locallyPathConnectedSpace (EuclideanSpace ℝ (Fin 3)) SphereThree
  have : SimplyConnectedSpace SphereThree := simplyConnectedSpace_sphere (by simp)
  have := hτ.pathConnectedSpace_knotExterior
  have := hτ.locallyPathConnectedSpace_knotExterior
  let B : C(Torus, knotExterior τ) := ⟨_, hτ.continuous_boundaryTorus⟩
  refine T.isExact_tetraComplex_of_boundary hcov B (1, 1) hbd fun G _ ψ hψ => ?_
  obtain ⟨r, hra, -⟩ := hτ.exists_exteriorRetraction
  let ψ' := ψ.comp (FundamentalGroup.mapOfEq r (hra (B (1, 1))))
  have hback : ∀ γ, FundamentalGroup.mapOfEq r (hra (B (1, 1)))
      (FundamentalGroup.map (knotExteriorToCompl τ) (B (1, 1)) γ) = γ := fun γ => by
    induction γ using Quotient.inductionOn with | _ l
    refine (FundamentalGroup.mapOfEq_apply _ _ _).trans ?_
    exact congrArg Path.Homotopic.Quotient.mk (Path.ext (funext fun t => hra (l t)))
  have h1 : ψ' = 1 := hτ.eq_one_of_meridian (EuclideanSpace ℝ (Fin 3)) ψ' <| by
    refine Eq.trans (congrArg ψ ?_) (hψ (torusBaseClass 1 0))
    refine Eq.trans (congrArg _ ?_) (hback _)
    rw [IsTube.slopeLoopClass, FundamentalGroup.mapOfEq_apply]
    generalize torusBaseClass 1 0 = γ
    induction γ using Quotient.inductionOn with | _ l
    rfl
  refine MonoidHom.ext fun γ => ?_
  rw [← hback γ]
  exact DFunLike.congr_fun h1 _

end Canon
