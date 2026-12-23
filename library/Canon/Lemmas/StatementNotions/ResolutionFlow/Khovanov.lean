/-
The Khovanov flow category of a diagram is unique.
-/
import Canon.Lemmas.Khovanov.BurnsideExists
import Canon.Lemmas.StatementNotions.KhovanovFlow.Source
import Canon.Lemmas.StatementNotions.ResolutionFlow.Unique

/-!
# The Khovanov flow category of a diagram is unique

Two Khovanov flow categories of one planar diagram, in the sense of Lipshitz and Sarkar, are
isomorphic over the cube flow category.

## Main results

* `StatementNotions.exists_khovanovFlow_iso`: the isomorphism.
-/

universe u

open CategoryTheory Burnside Diagram KhovanovB StatementNotions.FlowCategory

namespace StatementNotions

open ResolutionFlow

section Cover

variable {n : ℕ} {C : Type u} [Category.{u} C] [∀ x y : C, TopologicalSpace (x ⟶ y)]
  {P : C ⥤ CubeFlowCategory.{u} n}

/-- A cubical flow category covers the cube flow category. -/
theorem IsCubicalFlowCategory.isCubicalCover (h : IsCubicalFlowCategory P) : IsCubicalCover P where
  isCoveringMap := h.isCoveringMap
  exists_comp f w g k e := by
    obtain ⟨⟨z, p, q⟩, ⟨hz, e⟩, -⟩ := h.existsUnique_comp f g k e
    exact ⟨z, p, q, hz, e⟩
  comp_inj k l k' l' hzw e :=
    (h.existsUnique_comp (k ≫ l) (P.map k) (P.map l) (P.map_comp k l).symm).unique
      (y₁ := ⟨_, k, l⟩) (y₂ := ⟨_, k', l'⟩) ⟨rfl, rfl⟩ ⟨hzw.symm, e.symm⟩

/-- The composition of a cubical flow category is continuous. -/
theorem IsCubicalFlowCategory.isTopologicalCategory (h : IsCubicalFlowCategory P) :
    IsTopologicalCategory C :=
  ⟨h.continuous_comp⟩

end Cover

section Khovanov

variable {D : PD} {o : D.Orientation} {J : Set ℤ}

/-- A chain of generators along one side of a face is the end of at most one interval. -/
theorem isFlowInterval_unique (hD : D.IsPlanar) {s : D.State} {a b : D.Crossing}
    (ha : s a = false) (hb : s b = false) {w : D.Circle s → Bool}
    {x : D.Circle (Function.update s a true) → Bool}
    {y y' : D.Circle (Function.update s b true) → Bool} {z : EnhancedState D}
    (hz : z.state = Function.update (Function.update s a true) b true)
    (h : Published3.IsFlowInterval D s a b w x y z)
    (h' : Published3.IsFlowInterval D s a b w x y' z) : y = y' := by
  obtain ⟨t, l⟩ := z
  obtain ⟨hab, -, ⟨h₁, h₂⟩, h₃⟩ := h
  obtain ⟨-, -, ⟨k₁, k₂⟩, k₃⟩ := h'
  refine mid_eq_of_incidence hD hab ha hb (hz.trans (Function.update_comm hab true true s)) h₁ k₁ h₂
    k₂ fun hl => ?_
  have hi : D.smooth s (a, if D.isOver (a, 0) then (1 : ZMod 4) else 0) =
      (a, (if D.isOver (a, 0) then (1 : ZMod 4) else 0) + 1) :=
    (LadybugFace.smooth_eq_succ_iff s a _).2 ((D.isOver_under a).trans ha.symm)
  exact ⟨_, (h₃ hl _ _ ⟨_, hi, rfl, rfl⟩).symm.trans (k₃ hl _ _ ⟨_, hi, rfl, rfl⟩)⟩

variable {C : Type} [Category.{0} C] [∀ x y : C, TopologicalSpace (x ⟶ y)]
  {P : C ⥤ CubeFlowCategory.{0} D.numCrossings} {e : C ≃ KhovanovGenerator D o J}

/-- The vertex of an object is the state of its generator. -/
theorem IsKhovanovFlowCategory.vertexOf_eq (h : IsKhovanovFlowCategory D o J P e) (x : C) :
    vertexOf P x = ⟨(e x).1.state⟩ :=
  h.vertex_eq x

/-- There is at most one morphism along an edge, and there is one if the differential has a
coefficient. -/
theorem IsKhovanovFlowCategory.hom_of_isEdge (h : IsKhovanovFlowCategory D o J P e) {x y : C}
    (hxy : Cube.IsEdge (vertexOf P x) (vertexOf P y)) : Subsingleton (x ⟶ y) ∧
      (Nonempty (x ⟶ y) ↔ differentialCoeff D (e x).1 (e y).1 ≠ 0) := by
  obtain ⟨c, hc, hx⟩ := hxy
  rw [h.vertexOf_eq y] at hc hx
  exact h.hom_edge hc (congrArg Cube.vertex ((h.vertexOf_eq x).symm.trans hx))

/-- A generator is a labelling of the circles of its state. -/
theorem exists_eq_mk {E : EnhancedState D} {s : D.State} (h : E.state = s) :
    ∃ l : D.Circle s → Bool, E = ⟨s, l⟩ := by
  subst h
  exact ⟨E.label, rfl⟩

/-- Two composites along the two sides of a face lie in one component if and only if they are the
two ends of an interval by the rule of the source. -/
theorem IsKhovanovFlowCategory.joined_iff (hD : D.IsPlanar) (h : IsKhovanovFlowCategory D o J P e)
    {s : D.State} {a b : D.Crossing} (hab : a ≠ b) (ha : s a = false) (hb : s b = false)
    {r : D.Circle s → Bool} {l : D.Circle (Function.update s a true) → Bool}
    {l' : D.Circle (Function.update s b true) → Bool} {x z w y : C}
    (hx : (e x).1.state = Function.update (Function.update s a true) b true)
    (hz : (e z).1 = ⟨_, l⟩) (hw : (e w).1 = ⟨_, l'⟩) (hy : (e y).1 = ⟨s, r⟩) (f : x ⟶ z)
    (g : z ⟶ y) (f' : x ⟶ w) (g' : w ⟶ y) :
    joined C (f ≫ g) (f' ≫ g') ↔ Published3.IsFlowInterval D s a b r l l' (e x).1 := by
  refine ⟨fun H => h.isFlowInterval hab ha hb hx hz hw hy f g f' g' (connectedComponent_eq H),
    fun H => ?_⟩
  obtain ⟨k, hk, ek⟩ := h.isCubicalCover.exists_joined (f ≫ g) (P.map f' ≫ P.map g')
  obtain ⟨t, f₁, g₁, ht, rfl⟩ := h.isCubicalCover.exists_comp k _ _ ek.symm
  have hs : (e t).1.state = Function.update s b true := by
    have : vertexOf P t = vertexOf P w := congrArg vertex ht
    rw [h.vertexOf_eq t, h.vertexOf_eq w, hw] at this
    exact congrArg Cube.vertex this
  obtain ⟨q, hq⟩ := exists_eq_mk hs
  obtain rfl := isFlowInterval_unique hD ha hb hx H
    (h.isFlowInterval hab ha hb hx hz hq hy f g f₁ g₁ (connectedComponent_eq hk))
  obtain rfl : t = w := e.injective (Subtype.ext (hq.trans hw.symm))
  have h₁ : Cube.IsEdge (vertexOf P t) (vertexOf P y) :=
    ⟨b, by rw [h.vertexOf_eq, hy]; exact hb, by rw [h.vertexOf_eq, h.vertexOf_eq, hq, hy]⟩
  have h₂ : Cube.IsEdge (vertexOf P x) (vertexOf P t) := by
    refine ⟨a, ?_, ?_⟩
    · rw [h.vertexOf_eq, hq]
      exact (Function.update_of_ne hab _ _).trans ha
    · rw [h.vertexOf_eq, h.vertexOf_eq, hq, hx, Function.update_comm hab]
  have := (h.hom_of_isEdge h₁).1
  have := (h.hom_of_isEdge h₂).1
  rwa [Subsingleton.elim f' f₁, Subsingleton.elim g' g₁]

/-- Two objects over the two sides of a face lie over states that arise from one state by changing
one crossing each. -/
theorem IsKhovanovFlowCategory.exists_face (h : IsKhovanovFlowCategory D o J P e) {x z w y : C}
    (hxz : Cube.IsEdge (vertexOf P x) (vertexOf P z))
    (hzy : Cube.IsEdge (vertexOf P z) (vertexOf P y))
    (hxw : Cube.IsEdge (vertexOf P x) (vertexOf P w))
    (hwy : Cube.IsEdge (vertexOf P w) (vertexOf P y)) (hzw : vertexOf P z ≠ vertexOf P w) :
    ∃ a b, a ≠ b ∧ (e y).1.state a = false ∧ (e y).1.state b = false ∧
      (e z).1.state = Function.update (e y).1.state a true ∧
      (e w).1.state = Function.update (e y).1.state b true ∧
      (e x).1.state = Function.update (Function.update (e y).1.state a true) b true := by
  obtain ⟨a, ha, hz⟩ := hzy
  obtain ⟨b, hb, hw⟩ := hwy
  obtain ⟨c, -, hc⟩ := hxz
  obtain ⟨d, -, hd⟩ := hxw
  rw [h.vertexOf_eq y] at ha hb hz hw
  rw [h.vertexOf_eq z] at hz hc hzw
  rw [h.vertexOf_eq w] at hw hd hzw
  rw [h.vertexOf_eq x] at hc hd
  replace hz := congrArg Cube.vertex hz
  replace hw := congrArg Cube.vertex hw
  replace hc := congrArg Cube.vertex hc
  replace hd := congrArg Cube.vertex hd
  dsimp only at ha hb hz hw hc hd
  have hab : a ≠ b := by
    rintro rfl
    exact hzw (congrArg Cube.mk (hz.trans hw.symm))
  have hbc : b = c := by
    by_contra hbc
    have h₁ := congrFun hc b
    have h₂ := congrFun hd b
    rw [Function.update_of_ne hbc, hz, Function.update_of_ne hab.symm, hb] at h₁
    rw [Function.update_apply, hw, Function.update_self, ite_self] at h₂
    exact Bool.false_ne_true (h₁.symm.trans h₂)
  exact ⟨a, b, hab, ha, hb, hz, hw, by rw [hc, hz, hbc]⟩

variable {C' : Type} [Category.{0} C'] [∀ x y : C', TopologicalSpace (x ⟶ y)]
  {P' : C' ⥤ CubeFlowCategory.{0} D.numCrossings} {e' : C' ≃ KhovanovGenerator D o J}

/-- **The Khovanov flow category of a planar diagram is unique**: two Khovanov flow categories of an
oriented diagram are isomorphic, as topological categories over the cube flow category, by an
isomorphism that keeps the generators. -/
theorem exists_khovanovFlow_iso (hD : D.IsPlanar) (h : IsKhovanovFlowCategory D o J P e)
    (h' : IsKhovanovFlowCategory D o J P' e') :
    ∃ Φ : C ⥤ C', (∀ x, e' (Φ.obj x) = e x) ∧ (∀ x y : C, IsHomeomorph fun f : x ⟶ y => Φ.map f) ∧
      Φ ⋙ P' = P := by
  have := h.isTopologicalCategory
  have := h'.isTopologicalCategory
  have he {x : C} {x' : C'} (hx : e.trans e'.symm x = x') : e' x' = e x :=
    hx ▸ e'.apply_symm_apply _
  have hv {x : C} {x' : C'} (hx : e.trans e'.symm x = x') : vertexOf P x = vertexOf P' x' := by
    rw [h.vertexOf_eq, h'.vertexOf_eq, he hx]
  obtain ⟨Φ, h₁, h₂, h₃⟩ := exists_functor h.isCubicalCover h'.isCubicalCover
    (fun hxy => (h.hom_of_isEdge hxy).1) (fun hxy => (h'.hom_of_isEdge hxy).1) (e.trans e'.symm)
    { vertex_eq := hv
      left_unique := fun hx hy => (e.trans e'.symm).injective (hx.trans hy.symm)
      right_unique := fun hx hy => hx.symm.trans hy
      exists_right := fun _ _ _ _ => ⟨_, rfl⟩
      exists_left := fun {_ _ _ _ z} _ _ _ _ => (e.trans e'.symm).surjective z
      nonempty_iff := fun hx hy hxy => by
        rw [(h.hom_of_isEdge hxy).2, (h'.hom_of_isEdge (by rwa [← hv hx, ← hv hy])).2, he hx, he hy]
      comp_iff := fun {x z w y x' z' w' y'} hx hz hw hy h₁ h₂ h₃ h₄ hne k l m p k' l' m' p' => by
        obtain ⟨a, b, hab, ha, hb, hsz, hsw, hsx⟩ := h.exists_face h₁ h₂ h₃ h₄ hne
        obtain ⟨r, hr⟩ := exists_eq_mk hsz
        obtain ⟨t, ht⟩ := exists_eq_mk hsw
        rw [h.joined_iff hD hab ha hb hsx hr ht rfl, h'.joined_iff hD hab ha hb (he hx ▸ hsx)
          (he hz ▸ hr) (he hw ▸ ht) (congrArg Subtype.val (he hy)), he hx] }
  exact ⟨Φ, fun x => he (h₁ x).symm, h₂, h₃⟩

end Khovanov

end StatementNotions
