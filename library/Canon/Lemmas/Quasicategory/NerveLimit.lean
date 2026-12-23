import Canon.AlgebraicTopology.Quasicategory.Stable.Stabilization
import Canon.Lemmas.Quasicategory.ChainColimit

/-!
# Limits and colimits in the nerve of a preorder

In the nerve `N(P)` of a preorder `P`, a cone over a diagram `q : K ⟶ N(P)` is determined by
its apex, a lower bound of the vertices of the diagram, and it is a limit cone exactly when its
apex is a greatest lower bound of them.  Dually a cocone is determined by its apex, an upper
bound, and is a colimit cocone exactly when its apex is a least upper bound.

## Main results

* `SSet.NerveLimit.switch`: the homotopy between two maps into `N(P)` that are in order on
  vertices.
* `SSet.NerveLimit.exists_coneApex_eq_iff`, `SSet.NerveLimit.exists_coconeApex_eq_iff`: the
  apexes of the cones and of the cocones on a diagram in `N(P)`.
* `SSet.NerveLimit.isLimitCone_iff_isGLB`, `SSet.NerveLimit.isColimitCocone_iff_isLUB`: limit
  cones are the greatest lower bounds, colimit cocones the least upper bounds.
* `SSet.NerveLimit.isHomTerminal_nerve_iff`: the terminal vertices of `N(P)` are the greatest
  elements of `P`.
-/

universe u

open CategoryTheory MonoidalCategory CartesianMonoidalCategory MonoidalClosed Limits Simplicial
  Opposite

namespace SSet

namespace NerveLimit

open InitialVertex

section Separated

/-- Maps into `X` are determined by their values on vertices. -/
def VertexSeparated (X : SSet.{u}) : Prop :=
  ∀ ⦃A : SSet.{u}⦄ (F G : A ⟶ X), (∀ a : A _⦋0⦌, F.app _ a = G.app _ a) → F = G

/-- The nerve of a preorder is separated by vertices. -/
lemma vertexSeparated_nerve (P : Type u) [Preorder P] : VertexSeparated (nerve P) :=
  fun _ _ _ h ↦ nerve_hom_ext_of_vertices h

variable {X : SSet.{u}}

/-- A simplicial set embedded in one separated by vertices is separated by vertices. -/
lemma VertexSeparated.of_mono (hX : VertexSeparated X) {Y : SSet.{u}} (m : Y ⟶ X) [Mono m] :
    VertexSeparated Y := fun A F G h ↦ by
  rw [← cancel_mono m]
  exact hX _ _ fun a ↦ congrArg (m.app _) (h a)

/-- Maps into a function complex `(X^A)^K`, for `X` separated by vertices, agreeing on all
vertices are equal. -/
lemma VertexSeparated.hom_ext_ihom_ihom (hX : VertexSeparated X) {T K A : SSet.{u}}
    {f g : T ⟶ (ihom K).obj ((ihom A).obj X)}
    (h : ∀ (a : A _⦋0⦌) (k : K _⦋0⦌) (t : T _⦋0⦌), ev₂ f a k t = ev₂ g a k t) : f = g := by
  apply uncurry_injective
  apply uncurry_injective
  refine hX _ _ ?_
  rintro ⟨a, k, t⟩
  rw [uncurry_uncurry_app, uncurry_uncurry_app]
  exact h a k t

/-- A map into `(X^{Δ[1]})^K`, for `X` separated by vertices, is determined by its restrictions
to the two vertices of `Δ[1]`. -/
lemma VertexSeparated.mono_lift_evVertex (hX : VertexSeparated X) (K : SSet.{u}) :
    Mono (lift ((ihom K).map (X.evVertex 0)) ((ihom K).map (X.evVertex 1))) := by
  refine ⟨fun {T} φ ψ h ↦ hX.hom_ext_ihom_ihom fun a k t ↦ ?_⟩
  obtain ⟨i, rfl⟩ := stdSimplex.obj₀Equiv.symm.surjective a
  have h0 : φ ≫ (ihom K).map (X.evVertex 0) = ψ ≫ (ihom K).map (X.evVertex 0) := by
    simpa only [Category.assoc, lift_fst] using congrArg (· ≫ fst _ _) h
  have h1 : φ ≫ (ihom K).map (X.evVertex 1) = ψ ≫ (ihom K).map (X.evVertex 1) := by
    simpa only [Category.assoc, lift_snd] using congrArg (· ≫ snd _ _) h
  have h' : φ ≫ (ihom K).map (X.evVertex i) = ψ ≫ (ihom K).map (X.evVertex i) := by
    fin_cases i
    · exact h0
    · exact h1
  exact (ev₂_comp_evVertex X φ i (stdSimplex.obj₀Equiv.symm 0) k t).symm.trans
    ((congrArg (fun χ ↦ ev₂ χ (stdSimplex.obj₀Equiv.symm 0) k t) h').trans
      (ev₂_comp_evVertex X ψ i (stdSimplex.obj₀Equiv.symm 0) k t))

/-- The apex map of the cocones on a diagram in a simplicial set separated by vertices is a
monomorphism. -/
lemma VertexSeparated.mono_coconeSpace_snd (hX : VertexSeparated X) {K : SSet.{u}} (q : K ⟶ X) :
    Mono (pullback.snd _ _ : coconeSpace q ⟶ X) := by
  have := hX.mono_lift_evVertex K
  infer_instance

/-- The apex map of the cones over a diagram in a simplicial set separated by vertices is a
monomorphism. -/
lemma VertexSeparated.mono_coneSpace_snd (hX : VertexSeparated X) {K : SSet.{u}} (q : K ⟶ X) :
    Mono (pullback.snd _ _ : coneSpace q ⟶ X) := by
  have := hX.mono_lift_evVertex K
  infer_instance

/-- The space of cocones on a diagram in a simplicial set separated by vertices is separated by
vertices. -/
lemma vertexSeparated_coconeSpace (hX : VertexSeparated X) {K : SSet.{u}} (q : K ⟶ X) :
    VertexSeparated (coconeSpace q) := by
  have := hX.mono_coconeSpace_snd q
  exact hX.of_mono (pullback.snd _ _ : coconeSpace q ⟶ X)

/-- The space of cones over a diagram in a simplicial set separated by vertices is separated by
vertices. -/
lemma vertexSeparated_coneSpace (hX : VertexSeparated X) {K : SSet.{u}} (q : K ⟶ X) :
    VertexSeparated (coneSpace q) := by
  have := hX.mono_coneSpace_snd q
  exact hX.of_mono (pullback.snd _ _ : coneSpace q ⟶ X)

/-- A cocone on a diagram in a simplicial set separated by vertices is determined by its
apex. -/
lemma VertexSeparated.coconeApex_injective (hX : VertexSeparated X) {K : SSet.{u}} (q : K ⟶ X) :
    Function.Injective (coconeApex : (coconeSpace q) _⦋0⦌ → X _⦋0⦌) := by
  have := hX.mono_coconeSpace_snd q
  exact app_injective_of_mono (pullback.snd _ _ : coconeSpace q ⟶ X)

/-- A cone over a diagram in a simplicial set separated by vertices is determined by its
apex. -/
lemma VertexSeparated.coneApex_injective (hX : VertexSeparated X) {K : SSet.{u}} (q : K ⟶ X) :
    Function.Injective (coneApex : (coneSpace q) _⦋0⦌ → X _⦋0⦌) := by
  have := hX.mono_coneSpace_snd q
  exact app_injective_of_mono (pullback.snd _ _ : coneSpace q ⟶ X)

/-- In a simplicial set separated by vertices, the mapping space between the ends of an edge is
a point: its map to the point is a trivial fibration. -/
lemma VertexSeparated.trivialFibrations_toUnit_homSpace (hX : VertexSeparated X) {x y : X _⦋0⦌}
    (E : (Δ[1] : SSet.{u}) ⟶ X) (h0 : E.app _ (V 0) = x) (h1 : E.app _ (V 1) = y) :
    trivialFibrations (toUnit (homSpace X x y)) :=
  trivialFibrations_toUnit_of_isTerminal_obj
    (isTerminalHomSpaceOfVertexSeparated (fun F G h ↦ hX F G h) E h0 h1)

end Separated

section Legs

variable {K X : SSet.{u}}

/-- A vertex of the arrow complex of `X` is a map `Δ[1] ⟶ X` with the same two ends. -/
lemma exists_hom_of_arrow (g : ((ihom Δ[1]).obj X) _⦋0⦌) :
    ∃ k : (Δ[1] : SSet.{u}) ⟶ X,
      ∀ i : Fin 2, k.app _ (V i) = ((ihom.ev Δ[1]).app X).app _ (V i, g) := by
  refine ⟨lift (𝟙 Δ[1]) (stdSimplex.isTerminalObj₀.from Δ[1]) ≫ uncurry (yonedaEquiv.symm g),
    fun i ↦ ?_⟩
  have h2 : (uncurry (yonedaEquiv.symm g)).app (op ⦋0⦌)
      ((V i, (stdSimplex.isTerminalObj₀.from Δ[1]).app _ (V i)) :
        (Δ[1] : SSet.{u}) _⦋0⦌ × (Δ[0] : SSet.{u}) _⦋0⦌) =
        ((ihom.ev Δ[1]).app X).app _ (V i, (yonedaEquiv.symm g).app _
          ((stdSimplex.isTerminalObj₀.from Δ[1]).app _ (V i))) := by
    rw [uncurry_eq]
    rfl
  exact h2.trans (congrArg (fun t ↦ ((ihom.ev Δ[1]).app X).app (op ⦋0⦌)
    (V i, t)) (InitialVertex.yonedaEquiv_symm_app g _))

/-- The legs of a cone start at its apex. -/
lemma ev₂_coneLegs_zero (q : K ⟶ X) (w : (coneSpace q) _⦋0⦌) (k : K _⦋0⦌) :
    ev₂ (pullback.fst _ _ : coneSpace q ⟶ (ihom K).obj ((ihom Δ[1]).obj X)) (V 0) k w =
      coneApex w := by
  have h := pullback.condition (f := lift ((ihom K).map (X.evVertex 0))
    ((ihom K).map (X.evVertex 1))) (g := lift (curry (snd K X ≫ X.toEHomStdSimplexZero))
      (const (diagramVertex (q ≫ X.toEHomStdSimplexZero)))) =≫ fst _ _
  simp only [Category.assoc, lift_fst] at h
  exact (ev₂_comp_evVertex X (pullback.fst _ _ : coneSpace q ⟶ _) 0 (stdSimplex.obj₀Equiv.symm 0)
    k w).symm.trans ((congrArg (fun χ ↦ ev₂ χ (stdSimplex.obj₀Equiv.symm 0) k w) h).trans
      (ev₂_curry_snd_toEHom K X _ k _))

/-- The legs of a cone end at the vertices of the diagram. -/
lemma ev₂_coneLegs_one (q : K ⟶ X) (w : (coneSpace q) _⦋0⦌) (k : K _⦋0⦌) :
    ev₂ (pullback.fst _ _ : coneSpace q ⟶ (ihom K).obj ((ihom Δ[1]).obj X)) (V 1) k w =
      q.app _ k := by
  have h := pullback.condition (f := lift ((ihom K).map (X.evVertex 0))
    ((ihom K).map (X.evVertex 1))) (g := lift (curry (snd K X ≫ X.toEHomStdSimplexZero))
      (const (diagramVertex (q ≫ X.toEHomStdSimplexZero)))) =≫ snd _ _
  simp only [Category.assoc, lift_snd] at h
  exact (ev₂_comp_evVertex X (pullback.fst _ _ : coneSpace q ⟶ _) 1 (stdSimplex.obj₀Equiv.symm 0)
    k w).symm.trans ((congrArg (fun χ ↦ ev₂ χ (stdSimplex.obj₀Equiv.symm 0) k w) h).trans
      (ev₂_const_diagramVertex q _ k _))

end Legs

section Nerve

variable {P : Type u} [Preorder P]

/-- The element at the place `i` of the chain that a map into the nerve of a preorder assigns to
a simplex is the element assigned to the vertex `i` of the simplex. -/
lemma obj_app {Z : SSet.{u}} (f : Z ⟶ nerve P) {m : ℕ} (z : Z _⦋m⦌) (i : Fin (m + 1)) :
    (f.app _ z).obj i = nerveEquiv (f.app _ (Z.map (SimplexCategory.const ⦋0⦌ ⦋m⦌ i).op z)) :=
  (congrArg (fun τ : ComposableArrows P 0 ↦ τ.obj 0)
    (ConcreteCategory.congr_hom (f.naturality (SimplexCategory.const ⦋0⦌ ⦋m⦌ i).op) z)).symm

/-- The map `Δ[1] × Z ⟶ N(P)` that is `f` on `{0} × Z` and `g` on `{1} × Z`, for two maps
`f` and `g` into the nerve of a preorder with `f ≤ g` on the vertices of `Z`. -/
def switch {Z : SSet.{u}} (f g : Z ⟶ nerve P)
    (h : ∀ z : Z _⦋0⦌, nerveEquiv (f.app _ z) ≤ nerveEquiv (g.app _ z)) :
    (Δ[1] ⊗ Z : SSet.{u}) ⟶ nerve P where
  app m := ↾fun x ↦ Monotone.functor (f := fun i ↦
      if (stdSimplex.objEquiv x.1).toOrderHom i = 0 then (f.app _ x.2).obj i
      else (g.app _ x.2).obj i) (fun i j hij ↦ by
    by_cases hj : (stdSimplex.objEquiv x.1).toOrderHom j = 0
    · have hi : (stdSimplex.objEquiv x.1).toOrderHom i = 0 :=
        le_antisymm (hj ▸ (stdSimplex.objEquiv x.1).toOrderHom.monotone hij) (Fin.zero_le _)
      simp only [hi, hj, if_true]
      exact (f.app _ x.2).monotone hij
    · simp only [hj, if_false]
      split_ifs
      · refine ((f.app _ x.2).monotone hij).trans ?_
        rw [obj_app f, obj_app g]
        exact h _
      · exact (g.app _ x.2).monotone hij)
  naturality m m' θ := by
    ext x i
    have hf := congrArg (fun τ : ComposableArrows P _ ↦ τ.obj i)
      (ConcreteCategory.congr_hom (f.naturality θ) x.2)
    have hg := congrArg (fun τ : ComposableArrows P _ ↦ τ.obj i)
      (ConcreteCategory.congr_hom (g.naturality θ) x.2)
    change (if _ then (f.app _ (Z.map θ x.2)).obj i else (g.app _ (Z.map θ x.2)).obj i) = _
    erw [hf, hg]
    rfl

variable {Z : SSet.{u}} (f g : Z ⟶ nerve P)
  (h : ∀ z : Z _⦋0⦌, nerveEquiv (f.app _ z) ≤ nerveEquiv (g.app _ z))

lemma switch_zero (z : Z _⦋0⦌) : (switch f g h).app _ (V 0, z) = f.app _ z := by
  refine ComposableArrows.ext (F := (switch f g h).app _ (V 0, z)) (G := f.app _ z)
    (fun i ↦ ?_) (fun _ _ ↦ Subsingleton.elim _ _)
  fin_cases i
  rfl

lemma switch_one (z : Z _⦋0⦌) : (switch f g h).app _ (V 1, z) = g.app _ z := by
  refine ComposableArrows.ext (F := (switch f g h).app _ (V 1, z)) (G := g.app _ z)
    (fun i ↦ ?_) (fun _ _ ↦ Subsingleton.elim _ _)
  fin_cases i
  rfl

/-- The two ends of a map `Δ[1] ⟶ N(P)` are in order. -/
lemma le_of_hom (E : (Δ[1] : SSet.{u}) ⟶ nerve P) :
    nerveEquiv (E.app _ (V 0)) ≤ nerveEquiv (E.app _ (V 1)) := by
  have h := (E.app (op ⦋1⦌) (stdSimplex.objEquiv.symm (𝟙 ⦋1⦌))).monotone
    (show (0 : Fin 2) ≤ 1 by decide)
  rwa [obj_app, obj_app] at h

/-- The two ends of an arrow of `N(P)` are in order. -/
lemma arrow_le (g : ((ihom Δ[1]).obj (nerve P)) _⦋0⦌) :
    nerveEquiv (((ihom.ev Δ[1]).app (nerve P)).app _ (V 0, g)) ≤
      nerveEquiv (((ihom.ev Δ[1]).app (nerve P)).app _ (V 1, g)) := by
  obtain ⟨k, hk⟩ := exists_hom_of_arrow g
  have h := le_of_hom k
  rwa [hk 0, hk 1] at h

/-- The map `Δ[1] ⟶ N(P)` from `a` to `b`, for `a ≤ b`. -/
noncomputable def edgeMap {a b : P} (h : a ≤ b) : (Δ[1] : SSet.{u}) ⟶ nerve P :=
  yonedaEquiv.symm (nerve.edgeMk (homOfLE h)).edge

lemma edgeMap_zero {a b : P} (h : a ≤ b) : (edgeMap h).app _ (V 0) = nerveEquiv.symm a :=
  Edge.yonedaEquiv_symm_app_zero _

lemma edgeMap_one {a b : P} (h : a ≤ b) : (edgeMap h).app _ (V 1) = nerveEquiv.symm b :=
  Edge.yonedaEquiv_symm_app_one _

/-- A map between nerves of preorders is monotone on vertices. -/
lemma monotone_app {Q : Type u} [Preorder Q] (F : nerve P ⟶ nerve Q) {a b : P} (h : a ≤ b) :
    nerveEquiv (F.app (op ⦋0⦌) (nerveEquiv.symm a)) ≤
      nerveEquiv (F.app (op ⦋0⦌) (nerveEquiv.symm b)) := by
  have h' := le_of_hom (edgeMap h ≫ F)
  rwa [NatTrans.comp_app_apply, NatTrans.comp_app_apply, edgeMap_zero, edgeMap_one] at h'

variable {K : SSet.{u}}

/-- The apex of a cone in `N(P)` lies below every vertex of the diagram. -/
lemma coneApex_le (q : K ⟶ nerve P) (w : (coneSpace q) _⦋0⦌) (k : K _⦋0⦌) :
    nerveEquiv (coneApex w) ≤ nerveEquiv (q.app _ k) := by
  have h : nerveEquiv (ev₂ (pullback.fst _ _ : coneSpace q ⟶
      (ihom K).obj ((ihom Δ[1]).obj (nerve P))) (V 0) k w) ≤
        nerveEquiv (ev₂ (pullback.fst _ _ : coneSpace q ⟶
          (ihom K).obj ((ihom Δ[1]).obj (nerve P))) (V 1) k w) := arrow_le _
  rwa [ev₂_coneLegs_zero, ev₂_coneLegs_one] at h

/-- The apex of a cocone in `N(P)` lies above every vertex of the diagram. -/
lemma le_coconeApex (q : K ⟶ nerve P) (w : (coconeSpace q) _⦋0⦌) (k : K _⦋0⦌) :
    nerveEquiv (q.app _ k) ≤ nerveEquiv (coconeApex w) := by
  have h : nerveEquiv (ev₂ (pullback.fst _ _ : coconeSpace q ⟶
      (ihom K).obj ((ihom Δ[1]).obj (nerve P))) (V 0) k w) ≤
        nerveEquiv (ev₂ (pullback.fst _ _ : coconeSpace q ⟶
          (ihom K).obj ((ihom Δ[1]).obj (nerve P))) (V 1) k w) := arrow_le _
  rwa [ChainColimit.ev₂_legs_zero, ChainColimit.ev₂_legs_one] at h

section Lift

variable {Y : SSet.{u}} (q : K ⟶ nerve P) (a : Y ⟶ nerve P)

section Cone

variable (ha : ∀ (y : Y _⦋0⦌) (k : K _⦋0⦌), nerveEquiv (a.app _ y) ≤ nerveEquiv (q.app _ k))

/-- The family of arrows from the vertices `a y`, all below the diagram `q`, to the vertices of
the diagram. -/
noncomputable def coneLegsOf : Y ⟶ (ihom K).obj ((ihom Δ[1]).obj (nerve P)) :=
  curry (curry (switch (snd K Y ≫ a) (fst K Y ≫ q) fun z ↦ ha z.2 z.1))

lemma ev₂_coneLegsOf (t : (Δ[1] : SSet.{u}) _⦋0⦌) (k : K _⦋0⦌) (y : Y _⦋0⦌) :
    ev₂ (coneLegsOf q a ha) t k y =
      (switch (snd K Y ≫ a) (fst K Y ≫ q) fun z ↦ ha z.2 z.1).app _ (t, (k, y)) :=
  (congrArg (fun z ↦ ((ihom.ev Δ[1]).app (nerve P)).app (op ⦋0⦌) (t, z))
    (ev_curry (curry (switch (snd K Y ≫ a) (fst K Y ≫ q) fun z ↦ ha z.2 z.1)) k y)).trans
    (ev_curry (switch (snd K Y ≫ a) (fst K Y ≫ q) fun z ↦ ha z.2 z.1) t (k, y))

lemma coneLegsOf_condition :
    coneLegsOf q a ha ≫ lift ((ihom K).map ((nerve P).evVertex 0))
        ((ihom K).map ((nerve P).evVertex 1)) =
      a ≫ lift (curry (snd K (nerve P) ≫ (nerve P).toEHomStdSimplexZero))
        (const (diagramVertex (q ≫ (nerve P).toEHomStdSimplexZero))) := by
  apply CartesianMonoidalCategory.hom_ext
  · rw [Category.assoc, lift_fst, Category.assoc, lift_fst]
    refine (vertexSeparated_nerve P).hom_ext_ihom_ihom fun p k y ↦ ?_
    refine (ev₂_comp_evVertex _ (coneLegsOf q a ha) 0 p k y).trans
      ((ev₂_coneLegsOf q a ha _ k y).trans ((switch_zero _ _ _ _).trans ?_))
    exact (ev₂_curry_snd_toEHom K _ p k (a.app _ y)).symm
  · rw [Category.assoc, lift_snd, Category.assoc, lift_snd]
    refine (vertexSeparated_nerve P).hom_ext_ihom_ihom fun p k y ↦ ?_
    refine (ev₂_comp_evVertex _ (coneLegsOf q a ha) 1 p k y).trans
      ((ev₂_coneLegsOf q a ha _ k y).trans ((switch_one _ _ _ _).trans ?_))
    exact (ev₂_const_diagramVertex q p k (a.app _ y)).symm

/-- The family of cones over `q` with apexes the vertices `a y`, all below the diagram. -/
noncomputable def coneLift : Y ⟶ coneSpace q :=
  pullback.lift (coneLegsOf q a ha) a (coneLegsOf_condition q a ha)

lemma coneLift_snd : coneLift q a ha ≫ pullback.snd _ _ = a :=
  pullback.lift_snd _ _ _

lemma coneApex_coneLift (y : Y _⦋0⦌) : coneApex ((coneLift q a ha).app _ y) = a.app _ y :=
  congrArg (fun e ↦ e.app (op ⦋0⦌) y) (coneLift_snd q a ha)

end Cone

section Cocone

variable (ha : ∀ (y : Y _⦋0⦌) (k : K _⦋0⦌), nerveEquiv (q.app _ k) ≤ nerveEquiv (a.app _ y))

/-- The family of arrows from the vertices of the diagram `q` to the vertices `a y`, all above
the diagram. -/
noncomputable def coconeLegsOf : Y ⟶ (ihom K).obj ((ihom Δ[1]).obj (nerve P)) :=
  curry (curry (switch (fst K Y ≫ q) (snd K Y ≫ a) fun z ↦ ha z.2 z.1))

lemma ev₂_coconeLegsOf (t : (Δ[1] : SSet.{u}) _⦋0⦌) (k : K _⦋0⦌) (y : Y _⦋0⦌) :
    ev₂ (coconeLegsOf q a ha) t k y =
      (switch (fst K Y ≫ q) (snd K Y ≫ a) fun z ↦ ha z.2 z.1).app _ (t, (k, y)) :=
  (congrArg (fun z ↦ ((ihom.ev Δ[1]).app (nerve P)).app (op ⦋0⦌) (t, z))
    (ev_curry (curry (switch (fst K Y ≫ q) (snd K Y ≫ a) fun z ↦ ha z.2 z.1)) k y)).trans
    (ev_curry (switch (fst K Y ≫ q) (snd K Y ≫ a) fun z ↦ ha z.2 z.1) t (k, y))

lemma coconeLegsOf_condition :
    coconeLegsOf q a ha ≫ lift ((ihom K).map ((nerve P).evVertex 0))
        ((ihom K).map ((nerve P).evVertex 1)) =
      a ≫ lift (const (diagramVertex (q ≫ (nerve P).toEHomStdSimplexZero)))
        (curry (snd K (nerve P) ≫ (nerve P).toEHomStdSimplexZero)) := by
  apply CartesianMonoidalCategory.hom_ext
  · rw [Category.assoc, lift_fst, Category.assoc, lift_fst]
    refine (vertexSeparated_nerve P).hom_ext_ihom_ihom fun p k y ↦ ?_
    refine (ev₂_comp_evVertex _ (coconeLegsOf q a ha) 0 p k y).trans
      ((ev₂_coconeLegsOf q a ha _ k y).trans ((switch_zero _ _ _ _).trans ?_))
    exact (ev₂_const_diagramVertex q p k (a.app _ y)).symm
  · rw [Category.assoc, lift_snd, Category.assoc, lift_snd]
    refine (vertexSeparated_nerve P).hom_ext_ihom_ihom fun p k y ↦ ?_
    refine (ev₂_comp_evVertex _ (coconeLegsOf q a ha) 1 p k y).trans
      ((ev₂_coconeLegsOf q a ha _ k y).trans ((switch_one _ _ _ _).trans ?_))
    exact (ev₂_curry_snd_toEHom K _ p k (a.app _ y)).symm

/-- The family of cocones on `q` with apexes the vertices `a y`, all above the diagram. -/
noncomputable def coconeLift : Y ⟶ coconeSpace q :=
  pullback.lift (coconeLegsOf q a ha) a (coconeLegsOf_condition q a ha)

lemma coconeLift_snd : coconeLift q a ha ≫ pullback.snd _ _ = a :=
  pullback.lift_snd _ _ _

lemma coconeApex_coconeLift (y : Y _⦋0⦌) :
    coconeApex ((coconeLift q a ha).app _ y) = a.app _ y :=
  congrArg (fun e ↦ e.app (op ⦋0⦌) y) (coconeLift_snd q a ha)

end Cocone

end Lift

/-- The apexes of the cones over a diagram in `N(P)` are the vertices below all vertices of the
diagram. -/
theorem exists_coneApex_eq_iff (q : K ⟶ nerve P) (x : (nerve P) _⦋0⦌) :
    (∃ w : (coneSpace q) _⦋0⦌, coneApex w = x) ↔
      ∀ k : K _⦋0⦌, nerveEquiv x ≤ nerveEquiv (q.app _ k) := by
  constructor
  · rintro ⟨w, rfl⟩ k
    exact coneApex_le q w k
  · intro h
    have ha : ∀ (y : (Δ[0] : SSet.{u}) _⦋0⦌) (k : K _⦋0⦌),
        nerveEquiv ((const x : (Δ[0] : SSet.{u}) ⟶ nerve P).app _ y) ≤
          nerveEquiv (q.app _ k) := fun y k ↦ by
      rw [const_app_zero]
      exact h k
    exact ⟨(coneLift q (const x) ha).app _ (stdSimplex.obj₀Equiv.symm 0),
      (coneApex_coneLift q (const x) ha _).trans (const_app_zero _ _)⟩

/-- The apexes of the cocones on a diagram in `N(P)` are the vertices above all vertices of the
diagram. -/
theorem exists_coconeApex_eq_iff (q : K ⟶ nerve P) (x : (nerve P) _⦋0⦌) :
    (∃ w : (coconeSpace q) _⦋0⦌, coconeApex w = x) ↔
      ∀ k : K _⦋0⦌, nerveEquiv (q.app _ k) ≤ nerveEquiv x := by
  constructor
  · rintro ⟨w, rfl⟩ k
    exact le_coconeApex q w k
  · intro h
    have ha : ∀ (y : (Δ[0] : SSet.{u}) _⦋0⦌) (k : K _⦋0⦌), nerveEquiv (q.app _ k) ≤
        nerveEquiv ((const x : (Δ[0] : SSet.{u}) ⟶ nerve P).app _ y) := fun y k ↦ by
      rw [const_app_zero]
      exact h k
    exact ⟨(coconeLift q (const x) ha).app _ (stdSimplex.obj₀Equiv.symm 0),
      (coconeApex_coconeLift q (const x) ha _).trans (const_app_zero _ _)⟩

/-- The two ends of an edge of `N(P)` are in order. -/
lemma edge_le {x y : (nerve P) _⦋0⦌} (e : Edge x y) : nerveEquiv x ≤ nerveEquiv y :=
  leOfHom (nerve.homEquiv e)

/-- Between two cones over a diagram in `N(P)` with apexes in order, the mapping space is a
point. -/
lemma trivialFibrations_toUnit_homSpace_coneSpace (q : K ⟶ nerve P) {w c : (coneSpace q) _⦋0⦌}
    (h : nerveEquiv (coneApex w) ≤ nerveEquiv (coneApex c)) :
    trivialFibrations (toUnit (homSpace (coneSpace q) w c)) := by
  have hsep := vertexSeparated_nerve P
  have ha : ∀ (t : (Δ[1] : SSet.{u}) _⦋0⦌) (k : K _⦋0⦌),
      nerveEquiv ((edgeMap h).app _ t) ≤ nerveEquiv (q.app _ k) := fun t k ↦ by
    obtain ⟨i, rfl⟩ := stdSimplex.obj₀Equiv.symm.surjective t
    fin_cases i
    · exact (congrArg nerveEquiv (edgeMap_zero h)).le.trans
        ((Equiv.apply_symm_apply _ _).le.trans (coneApex_le q w k))
    · exact (congrArg nerveEquiv (edgeMap_one h)).le.trans
        ((Equiv.apply_symm_apply _ _).le.trans (coneApex_le q c k))
  refine (vertexSeparated_coneSpace hsep q).trivialFibrations_toUnit_homSpace
    (coneLift q (edgeMap h) ha) (hsep.coneApex_injective q ?_) (hsep.coneApex_injective q ?_)
  · exact (coneApex_coneLift q (edgeMap h) ha _).trans
      ((edgeMap_zero h).trans (Equiv.symm_apply_apply _ _))
  · exact (coneApex_coneLift q (edgeMap h) ha _).trans
      ((edgeMap_one h).trans (Equiv.symm_apply_apply _ _))

/-- Between two cocones on a diagram in `N(P)` with apexes in order, the mapping space is a
point. -/
lemma trivialFibrations_toUnit_homSpace_coconeSpace (q : K ⟶ nerve P)
    {c w : (coconeSpace q) _⦋0⦌} (h : nerveEquiv (coconeApex c) ≤ nerveEquiv (coconeApex w)) :
    trivialFibrations (toUnit (homSpace (coconeSpace q) c w)) := by
  have hsep := vertexSeparated_nerve P
  have ha : ∀ (t : (Δ[1] : SSet.{u}) _⦋0⦌) (k : K _⦋0⦌),
      nerveEquiv (q.app _ k) ≤ nerveEquiv ((edgeMap h).app _ t) := fun t k ↦ by
    obtain ⟨i, rfl⟩ := stdSimplex.obj₀Equiv.symm.surjective t
    fin_cases i
    · exact (le_coconeApex q c k).trans ((Equiv.apply_symm_apply _ _).ge.trans
        (congrArg nerveEquiv (edgeMap_zero h)).ge)
    · exact (le_coconeApex q w k).trans ((Equiv.apply_symm_apply _ _).ge.trans
        (congrArg nerveEquiv (edgeMap_one h)).ge)
  refine (vertexSeparated_coconeSpace hsep q).trivialFibrations_toUnit_homSpace
    (coconeLift q (edgeMap h) ha) (hsep.coconeApex_injective q ?_)
    (hsep.coconeApex_injective q ?_)
  · exact (coconeApex_coconeLift q (edgeMap h) ha _).trans
      ((edgeMap_zero h).trans (Equiv.symm_apply_apply _ _))
  · exact (coconeApex_coconeLift q (edgeMap h) ha _).trans
      ((edgeMap_one h).trans (Equiv.symm_apply_apply _ _))

/-- In the nerve of a preorder, a cone is a limit cone exactly when its apex is a greatest lower
bound of the vertices of the diagram. -/
theorem isLimitCone_iff_isGLB (q : K ⟶ nerve P) (c : (coneSpace q) _⦋0⦌) :
    IsLimitCone c ↔
      IsGLB (Set.range fun k : K _⦋0⦌ ↦ nerveEquiv (q.app _ k)) (nerveEquiv (coneApex c)) := by
  constructor
  · intro hc
    refine ⟨?_, fun b hb ↦ ?_⟩
    · rintro _ ⟨k, rfl⟩
      exact coneApex_le q c k
    · obtain ⟨w, hw⟩ := (exists_coneApex_eq_iff q (nerveEquiv.symm b)).2 fun k ↦ by
        rw [Equiv.apply_symm_apply]
        exact hb ⟨k, rfl⟩
      obtain ⟨v⟩ := nonempty_hom_of_trivialFibrations_toUnit (hc w)
      obtain ⟨e⟩ := nonempty_edge_of_homSpace _ _ _ v
      have hwc := edge_le (e.map (pullback.snd _ _ : coneSpace q ⟶ nerve P))
      have hw' : (pullback.snd _ _ : coneSpace q ⟶ nerve P).app _ w = nerveEquiv.symm b := hw
      rwa [hw', Equiv.apply_symm_apply] at hwc
  · intro h w
    refine trivialFibrations_toUnit_homSpace_coneSpace q (h.2 ?_)
    rintro _ ⟨k, rfl⟩
    exact coneApex_le q w k

/-- In the nerve of a preorder, a cocone is a colimit cocone exactly when its apex is a least
upper bound of the vertices of the diagram. -/
theorem isColimitCocone_iff_isLUB (q : K ⟶ nerve P) (c : (coconeSpace q) _⦋0⦌) :
    IsColimitCocone c ↔
      IsLUB (Set.range fun k : K _⦋0⦌ ↦ nerveEquiv (q.app _ k))
        (nerveEquiv (coconeApex c)) := by
  constructor
  · intro hc
    refine ⟨?_, fun b hb ↦ ?_⟩
    · rintro _ ⟨k, rfl⟩
      exact le_coconeApex q c k
    · obtain ⟨w, hw⟩ := (exists_coconeApex_eq_iff q (nerveEquiv.symm b)).2 fun k ↦ by
        rw [Equiv.apply_symm_apply]
        exact hb ⟨k, rfl⟩
      obtain ⟨v⟩ := nonempty_hom_of_trivialFibrations_toUnit (hc w)
      obtain ⟨e⟩ := nonempty_edge_of_homSpace _ _ _ v
      have hcw := edge_le (e.map (pullback.snd _ _ : coconeSpace q ⟶ nerve P))
      have hw' : (pullback.snd _ _ : coconeSpace q ⟶ nerve P).app _ w = nerveEquiv.symm b := hw
      rwa [hw', Equiv.apply_symm_apply] at hcw
  · intro h w
    refine trivialFibrations_toUnit_homSpace_coconeSpace q (h.2 ?_)
    rintro _ ⟨k, rfl⟩
    exact le_coconeApex q w k

/-- The terminal vertices of the nerve of a preorder are its greatest elements. -/
theorem isHomTerminal_nerve_iff (a : P) :
    IsHomTerminal (nerve P) (nerveEquiv.symm a) ↔ ∀ b : P, b ≤ a := by
  constructor
  · intro h b
    exact (trivialFibrations_toUnit_homSpace_nerve_iff b a).1 (h (nerveEquiv.symm b))
  · intro h w
    obtain ⟨b, rfl⟩ := nerveEquiv.symm.surjective w
    exact (trivialFibrations_toUnit_homSpace_nerve_iff b a).2 (h b)

end Nerve

section FunctionComplex

/-- The vertices of the map `Δ[1] × K ⟶ X` of a family of arrows of `X` indexed by `K` are
the ends of the arrows. -/
lemma legs_app {K X : SSet.{u}} (v : ((ihom K).obj ((ihom Δ[1]).obj X)) _⦋0⦌)
    (t : (Δ[1] : SSet.{u}) _⦋0⦌) (k : K _⦋0⦌) :
    ((Δ[1] ◁ (lift (𝟙 K) (stdSimplex.isTerminalObj₀.from K) ≫ uncurry (yonedaEquiv.symm v) :
        K ⟶ (ihom Δ[1]).obj X)) ≫ (ihom.ev Δ[1]).app X).app _ (t, k) =
      ((ihom.ev Δ[1]).app X).app _ (t, ((ihom.ev K).app ((ihom Δ[1]).obj X)).app _ (k, v)) := by
  have h2 : (uncurry (yonedaEquiv.symm v)).app (op ⦋0⦌)
      ((k, (stdSimplex.isTerminalObj₀.from K).app _ k) :
        K _⦋0⦌ × (Δ[0] : SSet.{u}) _⦋0⦌) =
        ((ihom.ev K).app ((ihom Δ[1]).obj X)).app _ (k, (yonedaEquiv.symm v).app _
          ((stdSimplex.isTerminalObj₀.from K).app _ k)) := by
    rw [uncurry_eq]
    rfl
  exact congrArg (fun z ↦ ((ihom.ev Δ[1]).app X).app (op ⦋0⦌) (t, z))
    (h2.trans (congrArg (fun z ↦ ((ihom.ev K).app ((ihom Δ[1]).obj X)).app (op ⦋0⦌) (k, z))
      (InitialVertex.yonedaEquiv_symm_app v _)))

/-- A vertex lies in a full subcomplex exactly when it satisfies the defining condition. -/
lemma mem_fullSubcomplex_zero {Y : SSet.{u}} {S : Y _⦋0⦌ → Prop} {v : Y _⦋0⦌} :
    v ∈ (fullSubcomplex Y S).obj (op ⦋0⦌) ↔ S v := by
  constructor
  · intro h
    have h' := h (𝟙 _)
    rwa [op_id, Functor.map_id_apply] at h'
  · intro h f
    have hf : f = 𝟙 _ := by
      ext i : 3
      exact Subsingleton.elim (α := Fin 1) _ _
    rw [hf, op_id, Functor.map_id_apply]
    exact h

/-- The value at a vertex of the evaluation map of a function complex. -/
lemma evalAt_app {K C : SSet.{u}} (k : K _⦋0⦌) (F : ((ihom K).obj C) _⦋0⦌) :
    (evalAt C k).app _ F = ((ihom.ev K).app C).app _ (k, F) :=
  congrArg (fun z ↦ ((ihom.ev K).app C).app (op ⦋0⦌) (z, F)) (const_app_zero k F)

/-- The vertices of the map of a vertex of a function complex are its values. -/
lemma homOfVertex_app {C D : SSet.{u}} (F : ((ihom C).obj D) _⦋0⦌) (c : C _⦋0⦌) :
    (homOfVertex F).app _ c = ((ihom.ev C).app D).app _ (c, F) := by
  have h2 : (uncurry (yonedaEquiv.symm F)).app (op ⦋0⦌)
      ((c, (stdSimplex.isTerminalObj₀.from C).app _ c) :
        C _⦋0⦌ × (Δ[0] : SSet.{u}) _⦋0⦌) =
        ((ihom.ev C).app D).app _ (c, (yonedaEquiv.symm F).app _
          ((stdSimplex.isTerminalObj₀.from C).app _ c)) := by
    rw [uncurry_eq]
    rfl
  exact h2.trans (congrArg (fun z ↦ ((ihom.ev C).app D).app (op ⦋0⦌) (c, z))
    (InitialVertex.yonedaEquiv_symm_app F _))

/-- The map of the vertex of a diagram is the diagram. -/
lemma homOfVertex_diagramVertex {C D : SSet.{u}} (q : C ⟶ D) :
    homOfVertex (diagramVertex q) = q := by
  rw [homOfVertex, diagramVertex, Equiv.symm_apply_apply, uncurry_curry, lift_fst_assoc,
    Category.id_comp]

end FunctionComplex

end NerveLimit

end SSet
