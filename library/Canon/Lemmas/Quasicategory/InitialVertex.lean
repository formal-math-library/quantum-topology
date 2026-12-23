import Canon.AlgebraicTopology.Quasicategory.Colimit
import Mathlib.AlgebraicTopology.SimplicialSet.Op

/-!
# Initial vertices of contractible simplicial sets embedded in a simplex

Maps into `Δ[n]`, and into function complexes over a simplicial set embedded in `Δ[n]`, are
determined by their values on vertices.  So mapping spaces of a simplicial set `X` embedded in
`Δ[n]` are points or empty, and the space of cocones on a diagram in `X` embeds in `X` through
the apex.  If moreover `X` has a contraction `Δ[1] ⊗ X ⟶ X` from the constant map at a vertex
`z` to the identity, then `z` is initial and is the apex of a colimit cocone on every diagram
taking all vertices to `z`.  This applies to `Δ[1]` with `z = 0` and to its opposite.

## Main results

* `SSet.InitialVertex.trivialFibrations_toUnit_homSpace`: in a simplicial set embedded in
  `Δ[n]`, the mapping space between the ends of an edge is a point.
* `SSet.InitialVertex.isHomInitial_of_contraction`: the centre of a contraction is initial.
* `SSet.InitialVertex.isColimitCocone_of_apex`: over a diagram taking every vertex to the
  centre `z`, the cocone with apex `z` is a colimit cocone, and
  `SSet.InitialVertex.exists_isColimitCocone_apex`: there is one.
* `SSet.InitialVertex.isHomInitial_stdSimplex_one_zero`,
  `SSet.InitialVertex.exists_isColimitCocone_apex_zero`: the case of the vertex `0` of `Δ[1]`.
* `SSet.InitialVertex.isHomInitial_op_stdSimplex_one`,
  `SSet.InitialVertex.exists_isColimitCocone_op_stdSimplex_one`: the case of the opposite
  of `Δ[1]`.
* `SSet.InitialVertex.mapsToColimit_const`: the constant map at the centre of a contraction
  carries every cocone to a colimit cocone, with the cases
  `SSet.InitialVertex.mapsToColimit_const_zero` of the vertex `0` of `Δ[1]` (the inclusion of
  that vertex preserves colimits; it does not preserve the terminal vertex) and
  `SSet.InitialVertex.mapsToColimit_const_opZero` of the opposite of `Δ[1]`.
-/

universe u

open CategoryTheory SimplicialCategory MonoidalCategory CartesianMonoidalCategory MonoidalClosed
  Limits Simplicial Opposite

namespace SSet

namespace InitialVertex

/-- The `i`-th vertex of the image of a simplex under a map to `Δ[n]`. -/
lemma stdSimplex_app_apply {K : SSet.{u}} {n d : ℕ} (g : K ⟶ Δ[n]) (σ : K _⦋d⦌)
    (i : Fin (d + 1)) :
    g.app _ σ i = g.app _ (K.map (SimplexCategory.const ⦋0⦌ ⦋d⦌ i).op σ) 0 := by
  rw [NatTrans.naturality_apply]
  rfl

/-- Maps to `Δ[n]` agreeing on vertices are equal. -/
lemma hom_ext_stdSimplex {K : SSet.{u}} {n : ℕ} {g g' : K ⟶ Δ[n]}
    (h : ∀ x : K _⦋0⦌, g.app _ x = g'.app _ x) : g = g' := by
  ext ⟨m⟩ σ
  induction m using SimplexCategory.rec with
  | _ d =>
    refine stdSimplex.ext _ _ fun i ↦ (stdSimplex_app_apply g σ i).trans ?_
    rw [h]
    exact (stdSimplex_app_apply g' σ i).symm

/-- A constant map takes every vertex to its value. -/
lemma const_app_zero {X Y : SSet.{u}} (y : Y _⦋0⦌) (x : X _⦋0⦌) :
    (const y : X ⟶ Y).app (op ⦋0⦌) x = y := by
  change Y.map ((SimplexCategory.const ⦋0⦌ ⦋0⦌ 0).op) y = y
  rw [Subsingleton.elim (SimplexCategory.const ⦋0⦌ ⦋0⦌ 0) (𝟙 _), op_id, Y.map_id]
  rfl

/-- The projection of `homSpace X x y` to `X^{Δ¹}`. -/
noncomputable def homSpaceFst (X : SSet.{u}) (x y : X _⦋0⦌) :
    homSpace X x y ⟶ (ihom Δ[1]).obj X :=
  pullback.fst _ _

lemma homSpaceFst_condition (X : SSet.{u}) (x y : X _⦋0⦌) :
    homSpaceFst X x y ≫ lift (lift (const (stdSimplex.obj₀Equiv.symm 0)) (𝟙 _) ≫
      (ihom.ev Δ[1]).app X) (lift (const (stdSimplex.obj₀Equiv.symm 1)) (𝟙 _) ≫
        (ihom.ev Δ[1]).app X) =
      (pullback.snd _ _ : homSpace X x y ⟶ Δ[0]) ≫ lift (const (X := Δ[0]) x) (const y) :=
  pullback.condition

/-- A vertex of `homSpace X x y` is a map `Δ¹ ⟶ X` (a vertex of `X^{Δ¹}`) from `x` to `y`. -/
lemma homSpace_ev {X : SSet.{u}} {x y : X _⦋0⦌} (v : (homSpace X x y) _⦋0⦌) :
    ((ihom.ev Δ[1]).app X).app _ (show Δ[1] _⦋0⦌ × ((ihom Δ[1]).obj X) _⦋0⦌ from
        (stdSimplex.obj₀Equiv.symm 0, (homSpaceFst X x y).app _ v)) = x ∧
      ((ihom.ev Δ[1]).app X).app _ (show Δ[1] _⦋0⦌ × ((ihom Δ[1]).obj X) _⦋0⦌ from
        (stdSimplex.obj₀Equiv.symm 1, (homSpaceFst X x y).app _ v)) = y := by
  have h := congrArg (fun k ↦ k.app (op ⦋0⦌) v) (homSpaceFst_condition X x y)
  refine ⟨?_, ?_⟩
  · refine Eq.trans ?_ ((congrArg Prod.fst h).trans
      (const_app_zero (X := Δ[0]) x (stdSimplex.obj₀Equiv.symm 0)))
    rw [← const_app_zero (stdSimplex.obj₀Equiv.symm 0) ((homSpaceFst X x y).app _ v)]
    rfl
  · refine Eq.trans ?_ ((congrArg Prod.snd h).trans
      (const_app_zero (X := Δ[0]) y (stdSimplex.obj₀Equiv.symm 0)))
    rw [← const_app_zero (stdSimplex.obj₀Equiv.symm 1) ((homSpaceFst X x y).app _ v)]
    rfl

/-- Maps into a mapping space of a simplicial set embedded in `Δ[n]` are equal. -/
lemma homSpace_hom_ext {X Y : SSet.{u}} {n : ℕ} (m : X ⟶ Δ[n]) [Mono m] {x y : X _⦋0⦌}
    (f f' : Y ⟶ homSpace X x y) : f = f' := by
  refine pullback.hom_ext ?_ (stdSimplex.isTerminalObj₀.hom_ext _ _)
  apply uncurry_injective
  rw [← cancel_mono m]
  apply hom_ext_stdSimplex
  rintro ⟨t, z⟩
  obtain ⟨j, rfl⟩ := stdSimplex.obj₀Equiv.symm.surjective t
  rw [uncurry_eq, uncurry_eq]
  fin_cases j
  · change m.app _ (((ihom.ev Δ[1]).app X).app _ (stdSimplex.obj₀Equiv.symm 0,
      (homSpaceFst X x y).app _ (f.app _ z))) = m.app _ (((ihom.ev Δ[1]).app X).app _
        (stdSimplex.obj₀Equiv.symm 0, (homSpaceFst X x y).app _ (f'.app _ z)))
    rw [(homSpace_ev _).1, (homSpace_ev _).1]
  · change m.app _ (((ihom.ev Δ[1]).app X).app _ (stdSimplex.obj₀Equiv.symm 1,
      (homSpaceFst X x y).app _ (f.app _ z))) = m.app _ (((ihom.ev Δ[1]).app X).app _
        (stdSimplex.obj₀Equiv.symm 1, (homSpaceFst X x y).app _ (f'.app _ z)))
    rw [(homSpace_ev _).2, (homSpace_ev _).2]

/-- A map `Δ[1] ⊗ Y ⟶ X` from `x` to `y` gives a map into `homSpace X x y`. -/
noncomputable def homSpaceLift {X Y : SSet.{u}} {x y : X _⦋0⦌} (k : Δ[1] ⊗ Y ⟶ X)
    (h0 : lift (const (stdSimplex.obj₀Equiv.symm 0)) (𝟙 Y) ≫ k = const x)
    (h1 : lift (const (stdSimplex.obj₀Equiv.symm 1)) (𝟙 Y) ≫ k = const y) :
    Y ⟶ homSpace X x y :=
  pullback.lift (curry k) (stdSimplex.isTerminalObj₀.from Y) (by
    apply CartesianMonoidalCategory.hom_ext
    · rw [Category.assoc, lift_fst, Category.assoc, lift_fst, comp_const, ← Category.assoc,
        comp_lift, comp_const, Category.comp_id, ← Category.id_comp (curry k),
        ← lift_whiskerLeft, Category.assoc, ← uncurry_eq, uncurry_curry, h0]
    · rw [Category.assoc, lift_snd, Category.assoc, lift_snd, comp_const, ← Category.assoc,
        comp_lift, comp_const, Category.comp_id, ← Category.id_comp (curry k),
        ← lift_whiskerLeft, Category.assoc, ← uncurry_eq, uncurry_curry, h1])

/-- In a simplicial set embedded in `Δ[n]`, the mapping space between the ends of an edge is
a point: its map to the point is a trivial fibration. -/
theorem trivialFibrations_toUnit_homSpace {Q : SSet.{u}} {n : ℕ} (m : Q ⟶ Δ[n]) [Mono m]
    {a b : Q _⦋0⦌} (k : Δ[1] ⟶ Q) (h0 : k.app _ (stdSimplex.obj₀Equiv.symm 0) = a)
    (h1 : k.app _ (stdSimplex.obj₀Equiv.symm 1) = b) :
    trivialFibrations (toUnit (homSpace Q a b)) := by
  have : IsIso (toUnit (homSpace Q a b)) :=
    ⟨⟨homSpaceLift (fst _ _ ≫ k)
      (by rw [lift_fst_assoc, const_comp, h0])
      (by rw [lift_fst_assoc, const_comp, h1]),
      homSpace_hom_ext m _ _, toUnit_unique _ _⟩⟩
  exact MorphismProperty.rlp_of_isIso _ _

/-- The vertex `i` of `Δ[1]`. -/
abbrev V (i : Fin 2) : (Δ[1] : SSet.{u}) _⦋0⦌ := stdSimplex.obj₀Equiv.symm i

/-- Evaluation of a map into an iterated function complex at a pair of vertices. -/
lemma uncurry_uncurry_app {T K A X : SSet.{u}} (f : T ⟶ (ihom K).obj ((ihom A).obj X))
    (a : A _⦋0⦌) (k : K _⦋0⦌) (t : T _⦋0⦌) :
    (uncurry (uncurry f)).app (op ⦋0⦌) (a, (k, t)) =
      ((ihom.ev A).app X).app _ (a, ((ihom.ev K).app _).app _ (k, f.app _ t)) := by
  rw [uncurry_eq, uncurry_eq]
  rfl

/-- Maps into a function complex `(X^A)^K`, for `X` embedded in `Δ[n]`, agreeing on all vertices
are equal. -/
lemma hom_ext_ihom_ihom {T K A X : SSet.{u}} {n : ℕ} (m : X ⟶ Δ[n]) [Mono m]
    {f g : T ⟶ (ihom K).obj ((ihom A).obj X)}
    (h : ∀ (a : A _⦋0⦌) (k : K _⦋0⦌) (t : T _⦋0⦌),
      ((ihom.ev A).app X).app _ (a, ((ihom.ev K).app _).app _ (k, f.app _ t)) =
        ((ihom.ev A).app X).app _ (a, ((ihom.ev K).app _).app _ (k, g.app _ t))) : f = g := by
  apply uncurry_injective
  apply uncurry_injective
  rw [← cancel_mono m]
  apply hom_ext_stdSimplex
  rintro ⟨a, k, t⟩
  change m.app _ ((uncurry (uncurry f)).app (op ⦋0⦌) (a, (k, t))) =
    m.app _ ((uncurry (uncurry g)).app (op ⦋0⦌) (a, (k, t)))
  rw [uncurry_uncurry_app, uncurry_uncurry_app]
  exact congrArg _ (h a k t)

/-- Evaluating at the vertex of `Δ[0]` after restricting along the vertex `i` of `Δ[1]` is
evaluating at `i`. -/
lemma ev_evVertex (X : SSet.{u}) (i : Fin 2) (a : (Δ[0] : SSet.{u}) _⦋0⦌)
    (g : ((ihom Δ[1]).obj X) _⦋0⦌) :
    ((ihom.ev Δ[0]).app X).app _ (a, (X.evVertex i).app _ g) =
      ((ihom.ev Δ[1]).app X).app _ (V i, g) := by
  have h : ((ihom.ev Δ[0]).app X).app _ (a, (X.evVertex i).app _ g) =
      ((ihom.ev Δ[1]).app X).app _
        ((const (V i) : (Δ[0] : SSet.{u}) ⟶ Δ[1]).app _ a, g) := rfl
  rw [const_app_zero] at h
  exact h

/-- Evaluation commutes with post-composition. -/
lemma ev_ihom_map (K : SSet.{u}) {X Y : SSet.{u}} (e : X ⟶ Y) (k : K _⦋0⦌)
    (f : ((ihom K).obj X) _⦋0⦌) :
    ((ihom.ev K).app Y).app _ (k, ((ihom K).map e).app _ f) =
      e.app _ (((ihom.ev K).app X).app _ (k, f)) :=
  congrArg (fun w ↦ w.app (op ⦋0⦌) (k, f)) (ihom.ev_naturality K e)

/-- A map into `(X^{Δ[1]})^K`, for `X` embedded in `Δ[n]`, is determined by its restrictions to
the two vertices of `Δ[1]`. -/
lemma mono_lift_evVertex {X : SSet.{u}} {n : ℕ} (m : X ⟶ Δ[n]) [Mono m] (K : SSet.{u}) :
    Mono (lift ((ihom K).map (X.evVertex 0)) ((ihom K).map (X.evVertex 1))) := by
  refine ⟨fun {T} φ ψ h ↦ hom_ext_ihom_ihom m fun a k t ↦ ?_⟩
  obtain ⟨i, rfl⟩ := stdSimplex.obj₀Equiv.symm.surjective a
  have h0 : φ ≫ (ihom K).map (X.evVertex 0) = ψ ≫ (ihom K).map (X.evVertex 0) := by
    simpa only [Category.assoc, lift_fst] using congrArg (· ≫ fst _ _) h
  have h1 : φ ≫ (ihom K).map (X.evVertex 1) = ψ ≫ (ihom K).map (X.evVertex 1) := by
    simpa only [Category.assoc, lift_snd] using congrArg (· ≫ snd _ _) h
  have h' : φ ≫ (ihom K).map (X.evVertex i) = ψ ≫ (ihom K).map (X.evVertex i) := by
    fin_cases i
    · exact h0
    · exact h1
  have key : ∀ χ : T ⟶ (ihom K).obj ((ihom Δ[1]).obj X),
      ((ihom.ev Δ[1]).app X).app _ (V i, ((ihom.ev K).app _).app _
        (k, χ.app _ t)) = ((ihom.ev Δ[0]).app X).app _
          ((stdSimplex.obj₀Equiv.symm 0 : (Δ[0] : SSet.{u}) _⦋0⦌), ((ihom.ev K).app _).app _
            (k, (χ ≫ (ihom K).map (X.evVertex i)).app (op ⦋0⦌) t)) := by
    intro χ
    refine (ev_evVertex _ i (stdSimplex.obj₀Equiv.symm 0) _).symm.trans ?_
    exact congrArg (fun z ↦ ((ihom.ev Δ[0]).app X).app (op ⦋0⦌)
      ((stdSimplex.obj₀Equiv.symm 0 : (Δ[0] : SSet.{u}) _⦋0⦌), z))
        (ev_ihom_map K (X.evVertex i) k (χ.app _ t)).symm
  exact (key φ).trans ((congrArg (fun χ' : T ⟶ (ihom K).obj ((ihom Δ[0]).obj X) ↦
    ((ihom.ev Δ[0]).app X).app _
      ((stdSimplex.obj₀Equiv.symm 0 : (Δ[0] : SSet.{u}) _⦋0⦌), ((ihom.ev K).app _).app _
        (k, χ'.app (op ⦋0⦌) t))) h').trans (key ψ).symm)

/-- Evaluating a curried map. -/
lemma ev_curry {A X Y : SSet.{u}} (g : A ⊗ Y ⟶ X) (a : A _⦋0⦌) (y : Y _⦋0⦌) :
    ((ihom.ev A).app X).app _ (a, (curry g).app _ y) = g.app _ (a, y) :=
  (congrArg (fun w ↦ w.app (op ⦋0⦌) (a, y)) (uncurry_eq (curry g))).symm.trans
    (congrArg (fun w ↦ w.app (op ⦋0⦌) (a, y)) (uncurry_curry g))

/-- Evaluating the constant function at a vertex. -/
lemma ev_toEHom (X : SSet.{u}) (a : (Δ[0] : SSet.{u}) _⦋0⦌) (y : X _⦋0⦌) :
    ((ihom.ev Δ[0]).app X).app _ (a, X.toEHomStdSimplexZero.app _ y) = y :=
  ev_curry (snd Δ[0] X) a y

/-- Evaluating the vertex of a diagram at a vertex. -/
lemma ev_diagramVertex {K Y : SSet.{u}} (r : K ⟶ Y) (k : K _⦋0⦌) :
    ((ihom.ev K).app Y).app _ (k, diagramVertex r) = r.app _ k := by
  have h : diagramVertex r = (curry (fst K Δ[0] ≫ r)).app _ (yonedaEquiv (𝟙 Δ[0])) := by
    rw [diagramVertex, ← yonedaEquiv_comp, Category.id_comp]
  rw [h, ev_curry]
  rfl

/-- The value at a pair of vertices of a map into an iterated function complex. -/
noncomputable abbrev ev₂ {T K A X : SSet.{u}} (f : T ⟶ (ihom K).obj ((ihom A).obj X))
    (a : A _⦋0⦌) (k : K _⦋0⦌) (t : T _⦋0⦌) : X _⦋0⦌ :=
  ((ihom.ev A).app X).app _ (a, ((ihom.ev K).app _).app _ (k, f.app _ t))

lemma ev₂_comp_evVertex {T K : SSet.{u}} (X : SSet.{u})
    (χ : T ⟶ (ihom K).obj ((ihom Δ[1]).obj X)) (i : Fin 2) (a : (Δ[0] : SSet.{u}) _⦋0⦌)
    (k : K _⦋0⦌) (t : T _⦋0⦌) :
    ev₂ (χ ≫ (ihom K).map (X.evVertex i)) a k t = ev₂ χ (V i) k t :=
  (congrArg (fun z ↦ ((ihom.ev Δ[0]).app X).app (op ⦋0⦌) (a, z))
    (ev_ihom_map K (X.evVertex i) k (χ.app _ t))).trans (ev_evVertex X i a _)

lemma ev₂_const_diagramVertex {T K X : SSet.{u}} (q : K ⟶ X) (a : (Δ[0] : SSet.{u}) _⦋0⦌)
    (k : K _⦋0⦌) (t : T _⦋0⦌) :
    ev₂ (const (diagramVertex (q ≫ X.toEHomStdSimplexZero)) :
      T ⟶ (ihom K).obj ((ihom Δ[0]).obj X)) a k t = q.app _ k := by
  have h1 : (const (diagramVertex (q ≫ X.toEHomStdSimplexZero)) :
      T ⟶ (ihom K).obj ((ihom Δ[0]).obj X)).app _ t =
        diagramVertex (q ≫ X.toEHomStdSimplexZero) := const_app_zero _ _
  have h2 : ((ihom.ev K).app ((ihom Δ[0]).obj X)).app _
      (k, diagramVertex (q ≫ X.toEHomStdSimplexZero)) =
        X.toEHomStdSimplexZero.app _ (q.app _ k) := ev_diagramVertex _ k
  exact (congrArg (fun z ↦ ((ihom.ev Δ[0]).app X).app (op ⦋0⦌) (a, z))
    ((congrArg (fun z ↦ ((ihom.ev K).app ((ihom Δ[0]).obj X)).app (op ⦋0⦌) (k, z)) h1).trans
      h2)).trans (ev_toEHom X a _)

lemma ev₂_curry_snd_toEHom (K X : SSet.{u}) (a : (Δ[0] : SSet.{u}) _⦋0⦌) (k : K _⦋0⦌)
    (x : X _⦋0⦌) :
    ev₂ (curry (snd K X ≫ X.toEHomStdSimplexZero)) a k x = x :=
  (congrArg (fun z ↦ ((ihom.ev Δ[0]).app X).app (op ⦋0⦌) (a, z))
    (ev_curry (snd K X ≫ X.toEHomStdSimplexZero) k x)).trans (ev_toEHom X a x)

/-- A monomorphism of simplicial sets is injective on vertices. -/
lemma app_injective_of_mono {X Y : SSet.{u}} (m : X ⟶ Y) [Mono m] :
    Function.Injective (m.app (op ⦋0⦌)) := fun a b h ↦ by
  refine yonedaEquiv.symm.injective ((cancel_mono m).1 (yonedaEquiv.injective ?_))
  rw [yonedaEquiv_comp, yonedaEquiv_comp, Equiv.apply_symm_apply, Equiv.apply_symm_apply]
  exact h

section Contraction

variable {X : SSet.{u}} {z : X _⦋0⦌} {H : Δ[1] ⊗ X ⟶ X}

/-- The edge of a homotopy `H : Δ[1] ⊗ X ⟶ X` over a vertex `w`, as a map `Δ[1] ⟶ X`. -/
noncomputable def edgeOver (H : Δ[1] ⊗ X ⟶ X) (w : X _⦋0⦌) : (Δ[1] : SSet.{u}) ⟶ X :=
  lift (𝟙 _) (const w) ≫ H

lemma edgeOver_app (H : Δ[1] ⊗ X ⟶ X) (w : X _⦋0⦌) (i : Fin 2) :
    (edgeOver H w).app _ (V i) = H.app _ (V i, w) :=
  congrArg (fun t ↦ H.app (op ⦋0⦌) (V i, t)) (const_app_zero w (V i))

/-- The centre `z` of a contraction of a simplicial set embedded in `Δ[n]` (a homotopy from the
constant map at `z` to the identity) is initial: its mapping spaces to all vertices are
points. -/
theorem isHomInitial_of_contraction {n : ℕ} (m : X ⟶ Δ[n]) [Mono m]
    (h0 : ∀ w : X _⦋0⦌, H.app _ (V 0, w) = z)
    (h1 : ∀ w : X _⦋0⦌, H.app _ (V 1, w) = w) : IsHomInitial X z := fun w ↦
  trivialFibrations_toUnit_homSpace m (edgeOver H w) ((edgeOver_app H w 0).trans (h0 w))
    ((edgeOver_app H w 1).trans (h1 w))

/-- The cocones with legs the edges of a homotopy `H`, one for each apex. -/
noncomputable def coconeOfApex (K : SSet.{u}) (H : Δ[1] ⊗ X ⟶ X) :
    X ⟶ (ihom K).obj ((ihom Δ[1]).obj X) :=
  curry (curry (lift (fst _ _) (snd _ _ ≫ snd _ _) ≫ H))

lemma ev₂_coconeOfApex (K : SSet.{u}) (H : Δ[1] ⊗ X ⟶ X) (a : (Δ[1] : SSet.{u}) _⦋0⦌)
    (k : K _⦋0⦌) (x : X _⦋0⦌) : ev₂ (coconeOfApex K H) a k x = H.app _ (a, x) :=
  (congrArg (fun t ↦ ((ihom.ev Δ[1]).app X).app (op ⦋0⦌) (a, t))
    (ev_curry (curry (lift (fst _ _) (snd _ _ ≫ snd _ _) ≫ H)) k x)).trans
    ((ev_curry (lift (fst _ _) (snd _ _ ≫ snd _ _) ≫ H) a (k, x)).trans rfl)

/-- `coconeOfApex` lands in the cocones on a diagram taking every vertex to the centre of the
contraction. -/
lemma coconeOfApex_condition {n : ℕ} (m : X ⟶ Δ[n]) [Mono m]
    (h0 : ∀ w : X _⦋0⦌, H.app _ (V 0, w) = z)
    (h1 : ∀ w : X _⦋0⦌, H.app _ (V 1, w) = w) {K : SSet.{u}} (q : K ⟶ X)
    (hq : ∀ k : K _⦋0⦌, q.app _ k = z) :
    coconeOfApex K H ≫ lift ((ihom K).map (X.evVertex 0)) ((ihom K).map (X.evVertex 1)) =
      𝟙 _ ≫ lift (const (diagramVertex (q ≫ X.toEHomStdSimplexZero)))
        (curry (snd K X ≫ X.toEHomStdSimplexZero)) := by
  rw [Category.id_comp]
  apply CartesianMonoidalCategory.hom_ext
  · rw [Category.assoc, lift_fst, lift_fst]
    refine hom_ext_ihom_ihom m fun a k x ↦ ?_
    exact (ev₂_comp_evVertex _ (coconeOfApex K H) 0 a k x).trans ((ev₂_coconeOfApex K H _ k x).trans
      ((h0 x).trans ((hq k).symm.trans (ev₂_const_diagramVertex q a k x).symm)))
  · rw [Category.assoc, lift_snd, lift_snd]
    refine hom_ext_ihom_ihom m fun a k x ↦ ?_
    exact (ev₂_comp_evVertex _ (coconeOfApex K H) 1 a k x).trans ((ev₂_coconeOfApex K H _ k x).trans
      ((h1 x).trans (ev₂_curry_snd_toEHom K _ a k x).symm))

/-- The section of the apex map of the cocones on a diagram taking every vertex to the centre
of the contraction. -/
noncomputable def coconeSection {n : ℕ} (m : X ⟶ Δ[n]) [Mono m]
    (h0 : ∀ w : X _⦋0⦌, H.app _ (V 0, w) = z)
    (h1 : ∀ w : X _⦋0⦌, H.app _ (V 1, w) = w) {K : SSet.{u}} (q : K ⟶ X)
    (hq : ∀ k : K _⦋0⦌, q.app _ k = z) : X ⟶ coconeSpace q :=
  pullback.lift (coconeOfApex K H) (𝟙 _) (coconeOfApex_condition m h0 h1 q hq)

lemma coconeSection_snd {n : ℕ} (m : X ⟶ Δ[n]) [Mono m]
    (h0 : ∀ w : X _⦋0⦌, H.app _ (V 0, w) = z)
    (h1 : ∀ w : X _⦋0⦌, H.app _ (V 1, w) = w) {K : SSet.{u}} (q : K ⟶ X)
    (hq : ∀ k : K _⦋0⦌, q.app _ k = z) :
    coconeSection m h0 h1 q hq ≫ pullback.snd _ _ = 𝟙 _ :=
  pullback.lift_snd _ _ _

/-- Over a diagram taking every vertex to the centre `z` of a contraction of a simplicial set
embedded in `Δ[n]`, the cocone with apex `z` is a colimit cocone. -/
theorem isColimitCocone_of_apex {n : ℕ} (m : X ⟶ Δ[n]) [Mono m]
    (h0 : ∀ w : X _⦋0⦌, H.app _ (V 0, w) = z)
    (h1 : ∀ w : X _⦋0⦌, H.app _ (V 1, w) = w) {K : SSet.{u}} {q : K ⟶ X}
    (hq : ∀ k : K _⦋0⦌, q.app _ k = z) (c : (coconeSpace q) _⦋0⦌) (hc : coconeApex c = z) :
    IsColimitCocone c := fun w ↦ by
  have := mono_lift_evVertex m K
  have hm : ∀ t : X _⦋0⦌,
      (pullback.snd _ _ : coconeSpace q ⟶ X).app _ ((coconeSection m h0 h1 q hq).app _ t) = t :=
    fun t ↦ congrArg (fun e ↦ e.app (op ⦋0⦌) t) (coconeSection_snd m h0 h1 q hq)
  refine trivialFibrations_toUnit_homSpace ((pullback.snd _ _ : coconeSpace q ⟶ X) ≫ m)
    (edgeOver H (coconeApex w) ≫ coconeSection m h0 h1 q hq) ?_ ?_
  · apply app_injective_of_mono (pullback.snd _ _ : coconeSpace q ⟶ X)
    exact (hm _).trans (((edgeOver_app H _ 0).trans (h0 _)).trans hc.symm)
  · apply app_injective_of_mono (pullback.snd _ _ : coconeSpace q ⟶ X)
    exact (hm _).trans ((edgeOver_app H _ 1).trans (h1 _))

/-- Over a diagram taking every vertex to the centre `z` of a contraction of a simplicial set
embedded in `Δ[n]`, there is a colimit cocone with apex `z`. -/
theorem exists_isColimitCocone_apex {n : ℕ} (m : X ⟶ Δ[n]) [Mono m]
    (h0 : ∀ w : X _⦋0⦌, H.app _ (V 0, w) = z)
    (h1 : ∀ w : X _⦋0⦌, H.app _ (V 1, w) = w) {K : SSet.{u}} {q : K ⟶ X}
    (hq : ∀ k : K _⦋0⦌, q.app _ k = z) :
    ∃ c : (coconeSpace q) _⦋0⦌, IsColimitCocone c ∧ coconeApex c = z := by
  have hc : coconeApex ((coconeSection m h0 h1 q hq).app _ z) = z :=
    congrArg (fun e ↦ e.app (op ⦋0⦌) z) (coconeSection_snd m h0 h1 q hq)
  exact ⟨_, isColimitCocone_of_apex m h0 h1 hq _ hc, hc⟩

end Contraction

/-- `(i, x) ↦ min i x` on `Δ[1] × Δ[1]`: the homotopy from the constant map at `0` to the
identity. -/
def minMap : (Δ[1] ⊗ Δ[1] : SSet.{u}) ⟶ Δ[1] where
  app _ := ↾fun x ↦ stdSimplex.objEquiv.symm (SimplexCategory.Hom.mk
    ⟨fun i ↦ min ((stdSimplex.objEquiv x.1).toOrderHom i) ((stdSimplex.objEquiv x.2).toOrderHom i),
      fun _ _ hij ↦ min_le_min ((stdSimplex.objEquiv x.1).toOrderHom.monotone hij)
        ((stdSimplex.objEquiv x.2).toOrderHom.monotone hij)⟩)
  naturality _ _ _ := rfl

lemma minMap_zero (w : (Δ[1] : SSet.{u}) _⦋0⦌) : minMap.app _ (V 0, w) = V 0 := by
  ext i
  fin_cases i
  exact min_eq_left (Fin.zero_le _)

lemma minMap_one (w : (Δ[1] : SSet.{u}) _⦋0⦌) : minMap.app _ (V 1, w) = w := by
  ext i
  fin_cases i
  exact min_eq_right (Fin.le_last _)

/-- The vertex `0` of `Δ[1]` is initial: its mapping spaces to all vertices are points. -/
theorem isHomInitial_stdSimplex_one_zero : IsHomInitial (Δ[1] : SSet.{u}) (V 0) :=
  isHomInitial_of_contraction (𝟙 _) minMap_zero minMap_one

/-- Over a diagram in `Δ[1]` taking every vertex to `0`, the cocone with apex `0` is a colimit
cocone. -/
theorem isColimitCocone_of_apex_zero {K : SSet.{u}} {q : K ⟶ Δ[1]}
    (hq : ∀ k : K _⦋0⦌, q.app _ k = V 0) (c : (coconeSpace q) _⦋0⦌) (hc : coconeApex c = V 0) :
    IsColimitCocone c :=
  isColimitCocone_of_apex (𝟙 _) minMap_zero minMap_one hq c hc

/-- Over a diagram in `Δ[1]` taking every vertex to `0` there is a colimit cocone with
apex `0`. -/
theorem exists_isColimitCocone_apex_zero {K : SSet.{u}} {q : K ⟶ Δ[1]}
    (hq : ∀ k : K _⦋0⦌, q.app _ k = V 0) :
    ∃ c : (coconeSpace q) _⦋0⦌, IsColimitCocone c ∧ coconeApex c = V 0 :=
  exists_isColimitCocone_apex (𝟙 _) minMap_zero minMap_one hq

section Opposite

/-- The contraction of the opposite of `Δ[1]` to the vertex reversed to `0`. -/
noncomputable def opContraction :
    (Δ[1] ⊗ (Δ[1] : SSet.{u}).op : SSet.{u}) ⟶ (Δ[1] : SSet.{u}).op :=
  (Δ[1] ◁ (stdSimplex.opIso.{u} ⦋1⦌).hom) ≫ minMap ≫ (stdSimplex.opIso.{u} ⦋1⦌).inv

/-- The vertex of the opposite of `Δ[1]` reversed to `0`. -/
noncomputable def opZero : ((Δ[1] : SSet.{u}).op) _⦋0⦌ :=
  (stdSimplex.opIso.{u} ⦋1⦌).inv.app _ (V 0)

lemma opContraction_zero (w : ((Δ[1] : SSet.{u}).op) _⦋0⦌) :
    opContraction.app _ (V 0, w) = opZero :=
  congrArg ((stdSimplex.opIso.{u} ⦋1⦌).inv.app (op ⦋0⦌)) (minMap_zero _)

lemma opContraction_one (w : ((Δ[1] : SSet.{u}).op) _⦋0⦌) :
    opContraction.app _ (V 1, w) = w :=
  (congrArg ((stdSimplex.opIso.{u} ⦋1⦌).inv.app (op ⦋0⦌)) (minMap_one _)).trans
    (congrArg (fun e ↦ e.app (op ⦋0⦌) w) (stdSimplex.opIso.{u} ⦋1⦌).hom_inv_id)

/-- The opposite of `Δ[1]` has an initial vertex. -/
theorem isHomInitial_op_stdSimplex_one : IsHomInitial (Δ[1] : SSet.{u}).op opZero :=
  isHomInitial_of_contraction (stdSimplex.opIso.{u} ⦋1⦌).hom opContraction_zero opContraction_one

/-- Over a diagram in the opposite of `Δ[1]` taking every vertex to the initial vertex there is
a colimit cocone with that apex. -/
theorem exists_isColimitCocone_op_stdSimplex_one {K : SSet.{u}} {q : K ⟶ (Δ[1] : SSet.{u}).op}
    (hq : ∀ k : K _⦋0⦌, q.app _ k = opZero) :
    ∃ c : (coconeSpace q) _⦋0⦌, IsColimitCocone c ∧ coconeApex c = opZero :=
  exists_isColimitCocone_apex (stdSimplex.opIso.{u} ⦋1⦌).hom opContraction_zero
    opContraction_one hq

end Opposite

/-- The map `Δ[0] ⟶ Y` of a vertex takes the vertex of `Δ[0]` to it. -/
lemma yonedaEquiv_symm_app {Y : SSet.{u}} (y : Y _⦋0⦌) (t : (Δ[0] : SSet.{u}) _⦋0⦌) :
    (yonedaEquiv.symm y).app _ t = y := by
  rw [yonedaEquiv_symm_zero]
  exact const_app_zero y t

/-- The constant map at the centre `z` of a contraction of a simplicial set `X` embedded in
`Δ[n]` carries every cocone to a colimit cocone: the image cocone has apex `z` over the constant
diagram at `z`. -/
theorem mapsToColimit_const {X : SSet.{u}} {z : X _⦋0⦌} {H : Δ[1] ⊗ X ⟶ X} {n : ℕ}
    (m : X ⟶ Δ[n]) [Mono m] (h0 : ∀ w : X _⦋0⦌, H.app _ (V 0, w) = z)
    (h1 : ∀ w : X _⦋0⦌, H.app _ (V 1, w) = w) {W K : SSet.{u}} {p : K ⟶ W}
    (c : (coconeSpace p) _⦋0⦌) : MapsToColimit (const z : W ⟶ X) c := by
  have hq : ∀ k : K _⦋0⦌, (p ≫ (const z : W ⟶ X)).app _ k = z := fun k ↦ const_app_zero _ _
  have hlegs : ∀ (i : Fin 2) (k : K _⦋0⦌) (t : (Δ[0] : SSet.{u}) _⦋0⦌),
      ev₂ (yonedaEquiv.symm (((ihom K).map ((ihom Δ[1]).map (const z : W ⟶ X))).app _
        (coconeLegs c))) (V i) k t = z := by
    intro i k t
    refine (congrArg (fun y ↦ ((ihom.ev Δ[1]).app X).app (op ⦋0⦌) (V i, y))
      ((congrArg (fun y ↦ ((ihom.ev K).app ((ihom Δ[1]).obj X)).app (op ⦋0⦌)
        (k, y)) (yonedaEquiv_symm_app _ t)).trans (ev_ihom_map K _ k (coconeLegs c)))).trans ?_
    exact (ev_ihom_map Δ[1] (const z : W ⟶ X) (V i) _).trans (const_app_zero _ _)
  have cond : yonedaEquiv.symm (((ihom K).map ((ihom Δ[1]).map (const z : W ⟶ X))).app _
      (coconeLegs c)) ≫ lift ((ihom K).map (X.evVertex 0)) ((ihom K).map (X.evVertex 1)) =
      yonedaEquiv.symm z ≫
        lift (const (diagramVertex ((p ≫ (const z : W ⟶ X)) ≫ X.toEHomStdSimplexZero)))
          (curry (snd K X ≫ X.toEHomStdSimplexZero)) := by
    apply CartesianMonoidalCategory.hom_ext
    · rw [Category.assoc, lift_fst, Category.assoc, lift_fst, comp_const]
      refine hom_ext_ihom_ihom m fun a k t ↦ ?_
      exact (ev₂_comp_evVertex _ _ 0 a k t).trans ((hlegs 0 k t).trans
        ((hq k).symm.trans (ev₂_const_diagramVertex _ a k t).symm))
    · rw [Category.assoc, lift_snd, Category.assoc, lift_snd]
      refine hom_ext_ihom_ihom m fun a k t ↦ ?_
      exact (ev₂_comp_evVertex _ _ 1 a k t).trans ((hlegs 1 k t).trans
        ((yonedaEquiv_symm_app z t).symm.trans
          (ev₂_curry_snd_toEHom K _ a k ((yonedaEquiv.symm z).app _ t)).symm))
  have hapex : coconeApex (yonedaEquiv (pullback.lift _ _ cond)) = z :=
    (yonedaEquiv_comp (pullback.lift _ _ cond) (pullback.snd _ _)).symm.trans
      ((congrArg yonedaEquiv (pullback.lift_snd _ _ cond)).trans (Equiv.apply_symm_apply _ _))
  exact ⟨yonedaEquiv (pullback.lift _ _ cond), hapex.trans (const_app_zero _ _).symm,
    (yonedaEquiv_comp (pullback.lift _ _ cond) (pullback.fst _ _)).symm.trans
      ((congrArg yonedaEquiv (pullback.lift_fst _ _ cond)).trans (Equiv.apply_symm_apply _ _)),
    isColimitCocone_of_apex m h0 h1 hq _ hapex⟩

/-- The constant map at the initial vertex `0` of `Δ[1]` carries every cocone to a colimit
cocone; so the inclusion of that vertex preserves colimits. -/
theorem mapsToColimit_const_zero {W K : SSet.{u}} {p : K ⟶ W} (c : (coconeSpace p) _⦋0⦌) :
    MapsToColimit (const (V 0) : W ⟶ Δ[1]) c :=
  mapsToColimit_const (𝟙 _) minMap_zero minMap_one c

/-- The constant map at the initial vertex of the opposite of `Δ[1]` carries every cocone to a
colimit cocone. -/
theorem mapsToColimit_const_opZero {W K : SSet.{u}} {p : K ⟶ W} (c : (coconeSpace p) _⦋0⦌) :
    MapsToColimit (const opZero : W ⟶ (Δ[1] : SSet.{u}).op) c :=
  mapsToColimit_const (stdSimplex.opIso.{u} ⦋1⦌).hom opContraction_zero opContraction_one c

/-- The initial vertex of the opposite of `Δ[1]` is the vertex `1` of `Δ[1]`. -/
theorem opZero_eq : (opZero : ((Δ[1] : SSet.{u}).op) _⦋0⦌) = opObjEquiv.symm (V 1) := by
  refine opObjEquiv.injective (stdSimplex.ext _ _ fun i ↦ ?_)
  fin_cases i
  rfl

end InitialVertex

end SSet
