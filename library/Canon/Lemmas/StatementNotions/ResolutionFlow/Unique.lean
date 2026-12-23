/-
Covers of the cube flow category are determined by their edges and faces.
-/
import Canon.Lemmas.StatementNotions.ResolutionFlow.Cover

/-!
# Covers of the cube flow category are determined by their edges and faces

A topological category that covers the cube flow category, so that factorisations lift, is
determined by its objects, by the pairs of objects that have a morphism along an edge of the cube,
and by the pairs of composites along a two-dimensional face that lie in one component.  For the
flow category of a functor to the Burnside category this is Lemma 4.5 of Lawson, Lipshitz and
Sarkar, *Khovanov homotopy type, Burnside category, and products*.

## Main definitions

* `StatementNotions.ResolutionFlow.component f`: the component of a morphism.
* `StatementNotions.ResolutionFlow.Match 𝓕 𝓕' R f f'`: the morphisms `f` and `f'` of two covers lie
  over one point, and their components correspond to each other.

## Main results

* `StatementNotions.ResolutionFlow.exists_homeomorph`: the spaces of morphisms between matching
  objects are homeomorphic.
* `StatementNotions.ResolutionFlow.exists_functor`: a bijection of the objects that keeps the
  vertices, the edges and the faces extends to an isomorphism over the cube flow category.
-/

universe u

open CategoryTheory Burnside StatementNotions.FlowCategory

namespace StatementNotions.ResolutionFlow

variable {n : ℕ} {C C' C'' : Type*} [Category C] [∀ x y : C, TopologicalSpace (x ⟶ y)]
  [Category C'] [∀ x y : C', TopologicalSpace (x ⟶ y)] [Category C'']
  [∀ x y : C'', TopologicalSpace (x ⟶ y)] {𝓕 : C ⥤ CubeFlowCategory.{u} n}
  {𝓕' : C' ⥤ CubeFlowCategory.{u} n} {𝓕'' : C'' ⥤ CubeFlowCategory.{u} n} {R : C → C' → Prop}

/-- The vertex of an object of a category over the cube flow category. -/
abbrev vertexOf (𝓕 : C ⥤ CubeFlowCategory.{u} n) (x : C) : Cube n :=
  (𝓕.obj x).vertex

/-- The component of a morphism, as a morphism of the category of components. -/
abbrev component {x y : C} (f : x ⟶ y) :
    (Quotient.functor (joined C)).obj x ⟶ (Quotient.functor (joined C)).obj y :=
  (Quotient.functor (joined C)).map f

/-- Every morphism of the category of components is the component of a morphism. -/
theorem component_surjective {x y : Quotient (joined C)} (f : x ⟶ y) :
    ∃ g : x.as ⟶ y.as, component g = f :=
  (Quotient.functor (joined C)).map_surjective f

/-- The component of a composite is the composite of the components. -/
theorem component_comp {x y z : C} (f : x ⟶ y) (g : y ⟶ z) :
    component (f ≫ g) = component f ≫ component g :=
  (Quotient.functor (joined C)).map_comp f g

section Components

variable [IsTopologicalCategory C]

/-- Two morphisms have the same component if they are joined. -/
theorem component_eq_iff {x y : C} {f g : x ⟶ y} : component f = component g ↔ joined C f g :=
  Quotient.functor_map_eq_iff _ f g

/-- The components of the spaces of morphisms of a cubical cover have unique factorisations. -/
theorem IsCubicalCover.isFactorising (h : IsCubicalCover 𝓕)
    (hs : ∀ {x y}, Cube.IsEdge (vertexOf 𝓕 x) (vertexOf 𝓕 y) → Subsingleton (x ⟶ y)) :
    IsFactorising fun x : Quotient (joined C) => vertexOf 𝓕 x.as where
  nonempty_hom {x y} f := by
    obtain ⟨f, rfl⟩ := component_surjective f
    exact ⟨(𝓕.map f).1.1⟩
  exists_comp {x y} f w p q := by
    obtain ⟨f, rfl⟩ := component_surjective f
    obtain ⟨f', hf, e⟩ := h.exists_joined f
      (cubeCenter (Y := FlowCategory.mk w PUnit.unit) p ≫ cubeCenter q)
    obtain ⟨z, k, l, hz, rfl⟩ := h.exists_comp f' _ _ e.symm
    exact ⟨⟨z⟩, component k, component l, congrArg vertex hz,
      (component_comp k l).symm.trans (component_eq_iff.2 hf).symm⟩
  comp_inj {x y z w} k l k' l' hzw e := by
    obtain ⟨k, rfl⟩ := component_surjective k
    obtain ⟨l, rfl⟩ := component_surjective l
    obtain ⟨k', rfl⟩ := component_surjective k'
    obtain ⟨l', rfl⟩ := component_surjective l'
    have ho : 𝓕.obj z.as = 𝓕.obj w.as := cube_ext hzw
    obtain ⟨k₁, hk, ek⟩ := h.exists_joined k (cubeCenter (𝓕.map k).1.1)
    obtain ⟨l₁, hl, el⟩ := h.exists_joined l (cubeCenter (𝓕.map l).1.1)
    obtain ⟨k₂, hk', ek'⟩ := h.exists_joined k' (cubeCenter (𝓕.map k').1.1)
    obtain ⟨l₂, hl', el'⟩ := h.exists_joined l' (cubeCenter (𝓕.map l').1.1)
    rw [component_eq_iff.2 hk, component_eq_iff.2 hl, component_eq_iff.2 hk',
      component_eq_iff.2 hl'] at e ⊢
    have key : ∀ {X Y Z W : CubeFlowCategory.{u} n} (p : X.vertex ⟶ Z.vertex)
        (q : Z.vertex ⟶ Y.vertex) (p' : X.vertex ⟶ W.vertex) (q' : W.vertex ⟶ Y.vertex), Z = W →
          cubeCenter p ≫ cubeCenter q = cubeCenter p' ≫ cubeCenter q' := by
      rintro X Y Z _ p q p' q' rfl
      rfl
    have e' : k₁ ≫ l₁ = k₂ ≫ l₂ := by
      refine h.eq_of_joined (component_eq_iff.1 ?_) ?_
      · exact (component_comp k₁ l₁).trans (e.trans (component_comp k₂ l₂).symm)
      · rw [𝓕.map_comp, 𝓕.map_comp, ek, el, ek', el']
        exact key _ _ _ _ ho
    obtain ⟨z⟩ := z
    obtain ⟨w⟩ := w
    obtain ⟨hz, e₂⟩ := Sigma.mk.inj (h.comp_inj k₁ l₁ k₂ l₂ ho e')
    obtain rfl : z = w := hz
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj (eq_of_heq e₂)
    rfl
  subsingleton {x y} e := by
    have := hs e
    exact (Quotient.functor (joined C)).map_surjective.subsingleton

/-- A matching of the objects of two cubical covers is one for the categories of components. -/
theorem IsMatching.component [IsTopologicalCategory C']
    (h : IsMatching (joined C) (joined C') (vertexOf 𝓕) (vertexOf 𝓕') R) :
    IsMatching (fun _ _ => Eq) (fun _ _ => Eq) (fun x : Quotient (joined C) => vertexOf 𝓕 x.as)
      (fun x : Quotient (joined C') => vertexOf 𝓕' x.as) fun x x' => R x.as x'.as where
  vertex_eq := h.vertex_eq
  left_unique hx hy := congrArg CategoryTheory.Quotient.mk (h.left_unique hx hy)
  right_unique hx hy := congrArg CategoryTheory.Quotient.mk (h.right_unique hx hy)
  exists_right hx hy k l := by
    obtain ⟨k, -⟩ := component_surjective k
    obtain ⟨l, -⟩ := component_surjective l
    obtain ⟨z, hz⟩ := h.exists_right hx hy k l
    exact ⟨⟨z⟩, hz⟩
  exists_left hx hy k l := by
    obtain ⟨k, -⟩ := component_surjective k
    obtain ⟨l, -⟩ := component_surjective l
    obtain ⟨z, hz⟩ := h.exists_left hx hy k l
    exact ⟨⟨z⟩, hz⟩
  nonempty_iff {x y x' y'} hx hy e := by
    refine Iff.trans ⟨?_, ?_⟩ ((h.nonempty_iff hx hy e).trans ⟨?_, ?_⟩)
    · exact fun ⟨f⟩ => ⟨(component_surjective f).choose⟩
    · exact fun ⟨f⟩ => ⟨ResolutionFlow.component f⟩
    · exact fun ⟨f⟩ => ⟨ResolutionFlow.component f⟩
    · exact fun ⟨f⟩ => ⟨(component_surjective f).choose⟩
  comp_iff hx hz hw hy h₁ h₂ h₃ h₄ hne k l m p k' l' m' p' := by
    obtain ⟨k, rfl⟩ := component_surjective k
    obtain ⟨l, rfl⟩ := component_surjective l
    obtain ⟨m, rfl⟩ := component_surjective m
    obtain ⟨p, rfl⟩ := component_surjective p
    obtain ⟨k', rfl⟩ := component_surjective k'
    obtain ⟨l', rfl⟩ := component_surjective l'
    obtain ⟨m', rfl⟩ := component_surjective m'
    obtain ⟨p', rfl⟩ := component_surjective p'
    refine Iff.trans ?_ ((h.comp_iff hx hz hw hy h₁ h₂ h₃ h₄ hne k l m p k' l' m' p').trans ?_)
    · rw [← component_eq_iff, component_comp, component_comp]
    · rw [← component_eq_iff, component_comp, component_comp]

end Components

/-- The spaces of morphisms of the cube flow category depend on the vertices only. -/
theorem exists_transport {X X' Y Y' : CubeFlowCategory.{u} n} (hX : X.vertex = X'.vertex)
    (hY : Y.vertex = Y'.vertex) : ∃ t : (X ⟶ Y) ≃ₜ (X' ⟶ Y'), ∀ f, (t f).2.1 = f.2.1 := by
  obtain rfl := cube_ext hX
  obtain rfl := cube_ext hY
  exact ⟨.refl _, fun _ => rfl⟩

/-- The point of a composite in the cube flow category depends on the points of the factors only. -/
theorem comp_point_eq {X Y Z X' Y' Z' : CubeFlowCategory.{u} n} (hX : X.vertex = X'.vertex)
    (hY : Y.vertex = Y'.vertex) (hZ : Z.vertex = Z'.vertex) {f : X ⟶ Y} {g : Y ⟶ Z} {f' : X' ⟶ Y'}
    {g' : Y' ⟶ Z'} (hf : f.2.1 = f'.2.1) (hg : g.2.1 = g'.2.1) :
    (f ≫ g).2.1 = (f' ≫ g').2.1 := by
  obtain rfl := cube_ext hX
  obtain rfl := cube_ext hY
  obtain rfl := cube_ext hZ
  rw [cubeHom_ext hf, cubeHom_ext hg]

/-- Two morphisms of two cubical covers **match** if they lie over the same point of a permutohedron
and their components correspond to each other. -/
def Match (𝓕 : C ⥤ CubeFlowCategory.{u} n) (𝓕' : C' ⥤ CubeFlowCategory.{u} n) (R : C → C' → Prop)
    {x y : C} {x' y' : C'} (f : x ⟶ y) (f' : x' ⟶ y') : Prop :=
  (𝓕.map f).2.1 = (𝓕'.map f').2.1 ∧
    Corresponds (fun x : Quotient (joined C) => vertexOf 𝓕 x.as)
      (fun (x : Quotient (joined C)) (x' : Quotient (joined C')) => R x.as x'.as) (component f)
      (component f')

namespace Match

variable {x y z : C} {x' y' z' : C'}

/-- Identities match. -/
theorem id (hR : ∀ x x', R x x' → vertexOf 𝓕 x = vertexOf 𝓕' x') (hx : R x x') :
    Match 𝓕 𝓕' R (𝟙 x) (𝟙 x') := by
  refine ⟨?_, .id hx⟩
  rw [𝓕.map_id, 𝓕'.map_id, cube_ext (hR _ _ hx)]

/-- Composites of matching morphisms match. -/
theorem comp (hR : ∀ x x', R x x' → vertexOf 𝓕 x = vertexOf 𝓕' x') {f : x ⟶ y} {f' : x' ⟶ y'}
    {g : y ⟶ z} {g' : y' ⟶ z'} (hf : Match 𝓕 𝓕' R f f') (hg : Match 𝓕 𝓕' R g g') :
    Match 𝓕 𝓕' R (f ≫ g) (f' ≫ g') := by
  refine ⟨?_, ?_⟩
  · rw [𝓕.map_comp, 𝓕'.map_comp]
    exact comp_point_eq (hR _ _ hf.2.source) (hR _ _ hg.2.source) (hR _ _ hg.2.target) hf.1 hg.1
  · rw [component_comp, component_comp]
    exact hf.2.trans hg.2

/-- Morphisms that match along a relation do so along a weaker one. -/
theorem mono {Q : C → C' → Prop} (h : ∀ x x', R x x' → Q x x') {f : x ⟶ y} {f' : x' ⟶ y'}
    (hf : Match 𝓕 𝓕' R f f') : Match 𝓕 𝓕' Q f f' :=
  ⟨hf.1, hf.2.mono fun _ _ => h _ _⟩

/-- The relation is symmetric. -/
theorem symm (hR : ∀ x x', R x x' → vertexOf 𝓕 x = vertexOf 𝓕' x') {f : x ⟶ y} {f' : x' ⟶ y'}
    (h : Match 𝓕 𝓕' R f f') : Match 𝓕' 𝓕 (fun x' x => R x x') f' f :=
  ⟨h.1.symm, h.2.symm (π' := fun x : Quotient (joined C') => vertexOf 𝓕' x.as) fun x x' =>
    hR x.as x'.as⟩

end Match

section Homeomorph

variable [IsTopologicalCategory C] [IsTopologicalCategory C'] (h : IsCubicalCover 𝓕)
  (h' : IsCubicalCover 𝓕')
  (hs : ∀ {x y}, Cube.IsEdge (vertexOf 𝓕 x) (vertexOf 𝓕 y) → Subsingleton (x ⟶ y))
  (hs' : ∀ {x y}, Cube.IsEdge (vertexOf 𝓕' x) (vertexOf 𝓕' y) → Subsingleton (x ⟶ y))
  (hR : IsMatching (joined C) (joined C') (vertexOf 𝓕) (vertexOf 𝓕') R)

include h h' hs hs' hR

/-- Every morphism of a cubical cover between objects with partners matches exactly one morphism
between the partners. -/
theorem existsUnique_match {x y : C} {x' y' : C'} (hx : R x x') (hy : R y y') (f : x ⟶ y) :
    ∃! f' : x' ⟶ y', Match 𝓕 𝓕' R f f' := by
  obtain ⟨κ, hκ, hκ'⟩ := existsUnique_corresponds (h.isFactorising hs) (h'.isFactorising hs')
    hR.component (x := ⟨x⟩) (y := ⟨y⟩) (x' := ⟨x'⟩) (y' := ⟨y'⟩) hx hy (component f)
  obtain ⟨f₀, rfl⟩ := component_surjective κ
  obtain ⟨t, ht⟩ := exists_transport (hR.vertex_eq hx) (hR.vertex_eq hy)
  obtain ⟨f', hf', e⟩ := h'.exists_joined f₀ (t (𝓕.map f))
  refine ⟨f', ⟨by rw [e, ht], component_eq_iff.2 hf' ▸ hκ⟩, fun f'' hf'' => ?_⟩
  refine h'.eq_of_joined (component_eq_iff.1 ((hκ' _ hf''.2).trans (component_eq_iff.2 hf')))
    (cubeHom_ext ?_)
  rw [← hf''.1, e, ht]

/-- The matching morphism depends continuously on a morphism. -/
theorem continuous_of_match {x y : C} {x' y' : C'} (Φ : (x ⟶ y) → (x' ⟶ y'))
    (hΦ : ∀ f, Match 𝓕 𝓕' R f (Φ f)) : Continuous Φ := by
  refine continuous_iff_continuousAt.2 fun f => ?_
  have hx := (hΦ f).2.source
  have hy := (hΦ f).2.target
  obtain ⟨-, -, -, -, ho⟩ := h.exists_section f
  obtain ⟨σ, -, hσ, hr, -⟩ := h'.exists_section (Φ f)
  obtain ⟨t, ht⟩ := exists_transport (hR.vertex_eq hx) (hR.vertex_eq hy)
  refine ((σ.continuous.comp (t.continuous.comp (h.isCoveringMap x y).continuous)).continuousAt
    (x := f)).congr ?_
  filter_upwards [ho.mem_nhds mem_connectedComponent] with f₁ hf₁
  refine (existsUnique_match h h' hs hs' hR hx hy f₁).unique ⟨?_, ?_⟩ (hΦ f₁)
  · change _ = (𝓕'.map (σ (t (𝓕.map f₁)))).2.1
    rw [hσ, ht]
  · change Corresponds _ _ (component f₁) (component (σ (t (𝓕.map f₁))))
    rw [← component_eq_iff.2 (show joined C f f₁ from hf₁),
      ← component_eq_iff.2 (show joined C' (Φ f) (σ (t (𝓕.map f₁))) from hr.subset ⟨_, rfl⟩)]
    exact (hΦ f).2

/-- The spaces of morphisms between matching objects are homeomorphic. -/
theorem exists_homeomorph {x y : C} {x' y' : C'} (hx : R x x') (hy : R y y') :
    ∃ e : (x ⟶ y) ≃ₜ (x' ⟶ y'), ∀ f, Match 𝓕 𝓕' R f (e f) := by
  choose Φ hΦ using fun f : x ⟶ y => (existsUnique_match h h' hs hs' hR hx hy f).exists
  choose Ψ hΨ using fun f : x' ⟶ y' =>
    (existsUnique_match h' h hs' hs hR.symm hx hy f).exists
  exact ⟨⟨⟨Φ, Ψ, fun f => (existsUnique_match h' h hs' hs hR.symm hx hy _).unique (hΨ _)
      ((hΦ f).symm fun _ _ => hR.vertex_eq), fun f =>
        (existsUnique_match h h' hs hs' hR hx hy _).unique (hΦ _)
          ((hΨ f).symm fun _ _ => hR.symm.vertex_eq)⟩,
    continuous_of_match h h' hs hs' hR Φ hΦ, continuous_of_match h' h hs' hs hR.symm Ψ hΨ⟩, hΦ⟩

end Homeomorph

/-- Morphisms of two cubical covers that match one morphism of a third one match each other. -/
theorem Match.trans_left [IsTopologicalCategory C] [IsTopologicalCategory C'']
    (h : IsCubicalCover 𝓕) (h'' : IsCubicalCover 𝓕'')
    (hs : ∀ {x y}, Cube.IsEdge (vertexOf 𝓕 x) (vertexOf 𝓕 y) → Subsingleton (x ⟶ y))
    (hs'' : ∀ {x y}, Cube.IsEdge (vertexOf 𝓕'' x) (vertexOf 𝓕'' y) → Subsingleton (x ⟶ y))
    {Q : C → C'' → Prop} {T : C' → C'' → Prop}
    (hR : ∀ x x', R x x' → vertexOf 𝓕 x = vertexOf 𝓕' x')
    (hQ : IsMatching (joined C) (joined C'') (vertexOf 𝓕) (vertexOf 𝓕'') Q)
    (hT : ∀ x x' x'', R x x' → Q x x'' → T x' x'') {x y : C} {x' y' : C'} {x'' y'' : C''}
    {f : x ⟶ y} {f' : x' ⟶ y'} {f'' : x'' ⟶ y''} (r : Match 𝓕 𝓕' R f f')
    (q : Match 𝓕 𝓕'' Q f f'') : Match 𝓕' 𝓕'' T f' f'' :=
  ⟨r.1.symm.trans q.1, r.2.trans_left (π' := fun x : Quotient (joined C') => vertexOf 𝓕' x.as)
    (h.isFactorising hs) (h''.isFactorising hs'') (fun _ _ => hR _ _) hQ.component
    (fun _ _ _ => hT _ _ _) q.2⟩

/-- **Covers of the cube flow category are determined by their edges and faces**: a bijection `b` of
the objects of two cubical covers that keeps the vertices, the edges and the faces extends to an
isomorphism of topological categories over the cube flow category. -/
theorem exists_functor [IsTopologicalCategory C] [IsTopologicalCategory C'] (h : IsCubicalCover 𝓕)
    (h' : IsCubicalCover 𝓕')
    (hs : ∀ {x y}, Cube.IsEdge (vertexOf 𝓕 x) (vertexOf 𝓕 y) → Subsingleton (x ⟶ y))
    (hs' : ∀ {x y}, Cube.IsEdge (vertexOf 𝓕' x) (vertexOf 𝓕' y) → Subsingleton (x ⟶ y)) (b : C ≃ C')
    (hb : IsMatching (joined C) (joined C') (vertexOf 𝓕) (vertexOf 𝓕') fun x x' => b x = x') :
    ∃ Φ : C ⥤ C', (∀ x, Φ.obj x = b x) ∧ (∀ x y : C, IsHomeomorph fun f : x ⟶ y => Φ.map f) ∧
      Φ ⋙ 𝓕' = 𝓕 := by
  choose e he using fun x y : C => exists_homeomorph h h' hs hs' hb (rfl : b x = b x)
    (rfl : b y = b y)
  have hu {x y : C} (f : x ⟶ y) := existsUnique_match h h' hs hs' hb rfl rfl f
  refine ⟨⟨b, fun {x y} => e x y, fun x => (hu (𝟙 x)).unique (he _ _ _)
    (.id (fun _ _ => hb.vertex_eq) rfl), fun f g => (hu (f ≫ g)).unique (he _ _ _)
      (.comp (fun _ _ => hb.vertex_eq) (he _ _ _) (he _ _ _))⟩, fun _ => rfl,
    fun x y => (e x y).isHomeomorph, ?_⟩
  have key : ∀ {X Y X' Y' : CubeFlowCategory.{u} n} (F : X ⟶ Y) (F' : X' ⟶ Y'), X = X' → Y = Y' →
      F.2.1 = F'.2.1 → HEq F F' := by
    rintro X Y _ _ F F' rfl rfl e
    rw [cubeHom_ext e]
  have ho (x : C) : 𝓕'.obj (b x) = 𝓕.obj x := cube_ext (hb.vertex_eq rfl).symm
  exact Functor.hext ho fun x y f => key _ _ (ho x) (ho y) (he _ _ f).1.symm

end StatementNotions.ResolutionFlow
