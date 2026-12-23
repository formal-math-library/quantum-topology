import Canon.AlgebraicTopology.Quasicategory.Comma
import Canon.Lemmas.InfinityCat.NerveSlice
import Canon.Lemmas.InfinityCat.SupSquare
import Canon.Lemmas.InfinityCat.NerveAssociated
import Canon.Lemmas.Quasicategory.InitialVertex
import Canon.Lemmas.SSet.CoconeSpaceNerve
import Canon.Lemmas.SSet.DiscreteBase
import Canon.Lemmas.SSet.HomSpaceNerveWeak
import Mathlib.CategoryTheory.Comma.Over.Basic

/-!
# The arrows out of an object into a diagram in the nerve of a category

For an object `x` of a category `D` and a map `q : F ⟶ nerve D`, the comma object `x ↓ q` is the
simplicial set of elements of the morphisms from `x` to the values of `q`: a map `W ⟶ x ↓ q` is
a map `b : W ⟶ F` with a family of morphisms `x ⟶ q (b w)` natural along the edges of `W`.

Let `K` be a simplicial set in which finite diagrams are null homotopic, and `q` a map on
`Δ[1] ⊗ K` that is constant at `a` over the vertex `1`.  If every morphism `x ⟶ a` factors
through a value over the vertex `0` and two factorisations through one value become equal along
an edge, then the part of `x ↓ q` over `{0} × K` is weakly equivalent to all of it.  For the
legs of a colimit cocone these are the conditions that `Hom(x, -)` carries it to a colimit.

## Main results

* `SSet.CommaNerveCat.exists_lift`, `SSet.CommaNerveCat.hom_ext`: maps to the comma object.
* `SSet.CommaNerveCat.isWeakEquivalence_fst`: the criterion.
-/

universe v u

open CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonoidalClosed Simplicial
  Opposite InfinityCat SSet.InitialVertex

namespace SSet.CommaNerveCat

section Cylinder

universe w

variable {K : SSet.{w}}

/-- The infimum with the vertex `0` is the vertex `0`. -/
theorem lift_const_zero_minMap {Y : SSet.{u}} (f : Y ⟶ Δ[1]) :
    lift f (const (stdSimplex.obj₀Equiv.symm 0)) ≫ minMap =
      const (stdSimplex.obj₀Equiv.symm 0) := by
  ext m y
  induction m using Opposite.rec with | op m => ?_
  induction m using SimplexCategory.rec with | _ d => ?_
  apply SSet.stdSimplex.ext
  intro i
  change min ((f.app (op ⦋d⦌) y) i) (0 : Fin 2) = 0
  exact min_eq_right (Fin.zero_le _)

/-- The infimum with the vertex `1` changes nothing. -/
theorem lift_const_one_minMap {Y : SSet.{u}} (f : Y ⟶ Δ[1]) :
    lift f (const (stdSimplex.obj₀Equiv.symm 1)) ≫ minMap = f := by
  ext m y
  induction m using Opposite.rec with | op m => ?_
  induction m using SimplexCategory.rec with | _ d => ?_
  apply SSet.stdSimplex.ext
  intro i
  change min ((f.app (op ⦋d⦌) y) i) (1 : Fin 2) = (f.app (op ⦋d⦌) y) i
  exact min_eq_left (Fin.le_last _)

/-- The edge of a homotopy to a constant map at a vertex of its source. -/
noncomputable def toVertex {R : SSet.{w}} {j : R ⟶ K} {v₀ : K _⦋0⦌} (H : R ⊗ Δ[1] ⟶ K)
    (h₀ : ι₀ ≫ H = j) (h₁ : ι₁ ≫ H = const v₀) (r : R _⦋0⦌) : Edge (j.app _ r) v₀ :=
  (componentEdge H h₀ h₁ r).ofEq rfl (InitialVertex.const_app_zero v₀ r)

/-- Pushing `Δ[1] ⊗ K` to the end over the vertex `1`. -/
noncomputable def toEnd : ((Δ[1] : SSet.{w}) ⊗ K) ⊗ Δ[1] ⟶ Δ[1] ⊗ K :=
  lift (lift (fst _ _ ≫ fst _ _) (snd _ _) ≫ supSquare) (fst _ _ ≫ snd _ _)

/-- Pushing to the end starts at the identity. -/
theorem ι₀_toEnd : ι₀ ≫ toEnd (K := K) = 𝟙 _ := by
  refine CartesianMonoidalCategory.hom_ext _ _ ?_ (by ext; rfl)
  have e : ι₀ ≫ lift (fst _ _ ≫ fst _ _) (snd _ _) =
      lift (fst (Δ[1] : SSet.{w}) K) (const (stdSimplex.obj₀Equiv.symm 0)) :=
    CartesianMonoidalCategory.hom_ext _ _ (by ext; rfl) (by ext; rfl)
  simp only [toEnd, Category.assoc, lift_fst, reassoc_of% e, lift_const_zero_supSquare,
    Category.id_comp]

/-- Pushing to the end arrives over the vertex `1`. -/
theorem ι₁_toEnd : ι₁ ≫ toEnd (K := K) =
    snd _ _ ≫ lift (const (stdSimplex.obj₀Equiv.symm 1)) (𝟙 K) := by
  refine CartesianMonoidalCategory.hom_ext _ _ ?_ (by
    rw [toEnd, Category.assoc, lift_snd, Category.assoc, lift_snd, Category.comp_id]; rfl)
  have e : ι₁ ≫ lift (fst _ _ ≫ fst _ _) (snd _ _) =
      lift (fst (Δ[1] : SSet.{w}) K) (const (stdSimplex.obj₀Equiv.symm 1)) :=
    CartesianMonoidalCategory.hom_ext _ _ (by ext; rfl) (by ext; rfl)
  simp only [toEnd, Category.assoc, lift_fst, reassoc_of% e, lift_const_one_supSquare]
  ext
  rfl

end Cylinder

variable {D : Type (max u v)} [Category.{v} D] (x : D) {F : SSet.{max u v}} (q : F ⟶ nerve D)

/-- The comma object `x ↓ q`. -/
noncomputable abbrev arrows : SSet.{max u v} :=
  comma (const (nerveEquiv.symm x) : (Δ[0] : SSet.{max u v}) ⟶ nerve D) q

/-- The projection of `x ↓ q` to the source of `q`. -/
noncomputable abbrev base : arrows x q ⟶ F :=
  comma.toProd _ _ ≫ snd _ _

/-- The arrows of `x ↓ q`, as one homotopy. -/
noncomputable def path : arrows x q ⊗ Δ[1] ⟶ nerve D :=
  (β_ _ _).hom ≫ uncurry (comma.toArrow _ _)

/-- The two ends of the arrows. -/
theorem whiskerRight_uncurry_toArrow (i : Fin 2) :
    (const (stdSimplex.obj₀Equiv.symm i) : (Δ[0] : SSet.{max u v}) ⟶ Δ[1]) ▷ arrows x q ≫
      uncurry (comma.toArrow _ _) =
      snd _ _ ≫ if i = 0 then const (nerveEquiv.symm x) else base x q ≫ q := by
  have h := pullback.condition (f := lift ((nerve D).evVertex 0) ((nerve D).evVertex 1))
    (g := ((const (nerveEquiv.symm x) : (Δ[0] : SSet.{max u v}) ⟶ nerve D) ≫
      (nerve D).toEHomStdSimplexZero) ⊗ₘ (q ≫ (nerve D).toEHomStdSimplexZero))
  have key : ∀ (j : Fin 2) (g : arrows x q ⟶ nerve D),
      comma.toArrow _ _ ≫ (nerve D).evVertex j = g ≫ (nerve D).toEHomStdSimplexZero →
      (const (stdSimplex.obj₀Equiv.symm j) : (Δ[0] : SSet.{max u v}) ⟶ Δ[1]) ▷ arrows x q ≫
        uncurry (comma.toArrow _ _) = snd _ _ ≫ g := by
    intro j g hg
    conv_lhs at hg => rw [← curry_uncurry (comma.toArrow (const (nerveEquiv.symm x)) q)]
    erw [curry_comp_eHomWhiskerRight] at hg
    rw [comp_toEHomStdSimplexZero] at hg
    exact curry_injective hg
  fin_cases i
  · simp only [Fin.zero_eta, ↓reduceIte]
    have h0 := h =≫ fst _ _
    simp only [Category.assoc, lift_fst, tensorHom_fst] at h0
    exact key 0 _ (h0.trans (by
      erw [← Category.assoc, ← Category.assoc, comp_const]))
  · have h1 := h =≫ snd _ _
    simp only [Category.assoc, lift_snd, tensorHom_snd] at h1
    exact key 1 _ (h1.trans (by simp only [base, Category.assoc]; rfl))

/-- The arrows start at `x`. -/
theorem ι₀_path : ι₀ ≫ path x q = const (nerveEquiv.symm x) := by
  have e : ι₀ ≫ (β_ (arrows x q) (Δ[1] : SSet.{max u v})).hom =
      lift (stdSimplex.isTerminalObj₀.from _) (𝟙 _) ≫
        (const (stdSimplex.obj₀Equiv.symm 0) : (Δ[0] : SSet.{max u v}) ⟶ Δ[1]) ▷ _ :=
    by ext n y <;> rfl
  rw [path, reassoc_of% e, whiskerRight_uncurry_toArrow]
  simp

/-- The arrows end in the diagram. -/
theorem ι₁_path : ι₁ ≫ path x q = base x q ≫ q := by
  have e : ι₁ ≫ (β_ (arrows x q) (Δ[1] : SSet.{max u v})).hom =
      lift (stdSimplex.isTerminalObj₀.from _) (𝟙 _) ≫
        (const (stdSimplex.obj₀Equiv.symm 1) : (Δ[0] : SSet.{max u v}) ⟶ Δ[1]) ▷ _ :=
    by ext n y <;> rfl
  rw [path, reassoc_of% e, whiskerRight_uncurry_toArrow]
  simp

/-- The edge of `nerve D` of a vertex of `x ↓ q`. -/
noncomputable def edge (w : (arrows x q) _⦋0⦌) : (nerve D) _⦋1⦌ :=
  (path x q).app _ (((arrows x q).σ 0 w, yonedaEquiv (𝟙 (Δ[1] : SSet.{max u v}))) :
    (arrows x q ⊗ Δ[1]) _⦋1⦌)

/-- The morphism of a vertex of `x ↓ q`. -/
noncomputable def elt (w : (arrows x q) _⦋0⦌) :
    x ⟶ nerveEquiv (q.app _ ((base x q).app _ w)) :=
  nerve.homEquiv (componentEdge (path x q) (ι₀_path x q) (ι₁_path x q) w)

/-- The morphism of a vertex has the edge of the vertex. -/
theorem mk₁_elt (w : (arrows x q) _⦋0⦌) : ComposableArrows.mk₁ (elt x q w) = edge x q w :=
  (nerve.mk₁_homEquiv_apply _).trans (ComposableArrows.mk₁_hom _)

/-- The morphisms of the vertices are natural along edges. -/
theorem elt_comp {w w' : (arrows x q) _⦋0⦌} (e : Edge w w') :
    elt x q w ≫ nerve.homEquiv ((e.map (base x q)).map q) = elt x q w' := by
  have h := homEquiv_map_comp_componentEdge (path x q) (ι₀_path x q) (ι₁_path x q) e
  have h1 : nerve.homEquiv (e.map (const (nerveEquiv.symm x) : arrows x q ⟶ nerve D)) = 𝟙 x :=
    mk₁_injective ((mk₁_homEquiv_map _ e).trans (const_app_one_eq_mk₁_id x e.edge))
  rw [h1] at h
  exact h.symm.trans (Category.id_comp _)

variable {W : SSet.{max u v}} (b : W ⟶ F)
  (φ : ∀ w : W _⦋0⦌, x ⟶ nerveEquiv (q.app _ (b.app _ w)))
  (hφ : ∀ {w w' : W _⦋0⦌} (e : Edge w w'), φ w ≫ nerve.homEquiv ((e.map b).map q) = φ w')

include hφ in
/-- A map to the source of `q` with a natural family of morphisms lifts to `x ↓ q`. -/
theorem exists_lift : ∃ L : W ⟶ arrows x q, L ≫ base x q = b ∧
    ∀ w, edge x q (L.app _ w) = ComposableArrows.mk₁ (φ w) := by
  have hid : ∀ w : W _⦋0⦌, nerve.homEquiv (((Edge.id w).map b).map q) = 𝟙 _ := fun w =>
    (congrArg nerve.homEquiv ((Edge.map_id w b).symm ▸ Edge.map_id (b.app _ w) q)).trans
      (nerve.homEquiv_id _)
  let P : W ⟶ nerve (Under x) :=
    nerveLift (fun w => Under.mk (φ w))
      (fun e => Under.homMk (nerve.homEquiv ((e.map b).map q)) (hφ e))
      (fun w => Under.UnderMorphism.ext (hid w))
      (fun h => Under.UnderMorphism.ext (nerve.homEquiv_comp ((h.map b).map q)))
  have hP0 : ∀ w, P.app _ w = nerveEquiv.symm (Under.mk (φ w)) := fun w =>
    nerveLift_app_zero _ _ _
      (fun h => Under.UnderMorphism.ext (nerve.homEquiv_comp ((h.map b).map q))) w
  have hPf : P ≫ nerveMap (Under.forget x) = b ≫ q := by
    refine hom_ext_of_app_one fun e => ?_
    have h₁ : P.app (op ⦋1⦌) (Edge.mk' e).edge = ComposableArrows.mk₁
        (Under.homMk (U := Under.mk (φ _)) (V := Under.mk (φ _))
          (nerve.homEquiv (((Edge.mk' e).map b).map q)) (hφ (Edge.mk' e))) :=
      nerveLift_app_edge _ _ _
        (fun h => Under.UnderMorphism.ext (nerve.homEquiv_comp ((h.map b).map q))) (Edge.mk' e)
    exact ((congrArg ((nerveMap (Under.forget x)).app (op ⦋1⦌)) h₁).trans
      (nerveMap_app_mk₁ (Under.forget x) _)).trans (mk₁_homEquiv_map q ((Edge.mk' e).map b))
  let θ : (Functor.const (Under x)).obj x ⟶ Under.forget x :=
    { app := fun o => o.hom
      naturality := fun _ _ f => (Category.id_comp _).trans (Under.w f).symm }
  let H : W ⊗ Δ[1] ⟶ nerve D := (P ▷ Δ[1]) ≫ InfinityCat.nerveHomotopy θ
  have hH₀ : ι₀ ≫ H = const (nerveEquiv.symm x) := by
    rw [ι₀_comp_assoc, InfinityCat.ι₀_nerveHomotopy, nerveMap_const]
    exact comp_const _ _
  have hH₁ : ι₁ ≫ H = b ≫ q := by
    rw [ι₁_comp_assoc, InfinityCat.ι₁_nerveHomotopy, hPf]
  have hends : ∀ i : Fin 2,
      (const (stdSimplex.obj₀Equiv.symm i) : (Δ[0] : SSet.{max u v}) ⟶ Δ[1]) ▷ W ≫
        (β_ _ _).hom ≫ H = snd _ _ ≫ if i = 0 then const (nerveEquiv.symm x) else b ≫ q := by
    intro i
    fin_cases i
    · have e : (const (stdSimplex.obj₀Equiv.symm 0) : (Δ[0] : SSet.{max u v}) ⟶ Δ[1]) ▷ W ≫
          (β_ _ _).hom = snd _ _ ≫ ι₀ :=
        CartesianMonoidalCategory.hom_ext _ _ (by simp) (by simp)
      exact (Category.assoc _ _ _).symm.trans ((congrArg (· ≫ H) e).trans
        ((Category.assoc _ _ _).trans (congrArg (snd _ _ ≫ ·) hH₀)))
    · have e : (const (stdSimplex.obj₀Equiv.symm 1) : (Δ[0] : SSet.{max u v}) ⟶ Δ[1]) ▷ W ≫
          (β_ _ _).hom = snd _ _ ≫ ι₁ :=
        CartesianMonoidalCategory.hom_ext _ _ (by simp) (by simp)
      exact (Category.assoc _ _ _).symm.trans ((congrArg (· ≫ H) e).trans
        ((Category.assoc _ _ _).trans (congrArg (snd _ _ ≫ ·) hH₁)))
  let L : W ⟶ arrows x q :=
    pullback.lift (curry ((β_ _ _).hom ≫ H)) (lift (stdSimplex.isTerminalObj₀.from W) b) (by
      apply CartesianMonoidalCategory.hom_ext
      · simp only [Category.assoc, tensorHom_fst, lift_fst_assoc]
        erw [curry_comp_eHomWhiskerRight, ← Category.assoc, hends 0, ← Category.assoc]
        erw [comp_const, comp_toEHomStdSimplexZero]
        rfl
      · simp only [Category.assoc, tensorHom_snd, lift_snd_assoc]
        erw [curry_comp_eHomWhiskerRight, ← Category.assoc, hends 1, ← Category.assoc]
        erw [comp_toEHomStdSimplexZero, ← curry_natural_left, whiskerLeft_snd_assoc]
        rfl)
  have hL : (L ▷ Δ[1]) ≫ path x q = H := by
    rw [path, ← Category.assoc, BraidedCategory.braiding_naturality_left, Category.assoc]
    erw [← uncurry_natural_left, pullback.lift_fst, uncurry_curry,
      SymmetricCategory.symmetry_assoc]
  refine ⟨L, ?_, fun w => ?_⟩
  · change L ≫ comma.toProd _ _ ≫ snd _ _ = b
    erw [reassoc_of% (pullback.lift_snd _ _ _)]
    exact lift_snd _ _
  · have e : (L ▷ Δ[1]).app _ ((W.σ 0 w, yonedaEquiv (𝟙 (Δ[1] : SSet.{max u v}))) :
        (W ⊗ Δ[1]) _⦋1⦌) = ((arrows x q).σ 0 (L.app _ w), yonedaEquiv (𝟙 Δ[1])) :=
      Prod.ext (σ_naturality_apply L (n := 0) 0 w) rfl
    refine ((congrArg ((path x q).app _) e).symm.trans
      (congrArg (fun χ : W ⊗ Δ[1] ⟶ nerve D => χ.app (op ⦋1⦌) _) hL)).trans ?_
    have e' : (P ▷ Δ[1]).app _ ((W.σ 0 w, yonedaEquiv (𝟙 (Δ[1] : SSet.{max u v}))) :
        (W ⊗ Δ[1]) _⦋1⦌) = ((nerve (Under x)).σ 0 (nerveEquiv.symm (Under.mk (φ w))),
          yonedaEquiv (𝟙 Δ[1])) :=
      Prod.ext ((σ_naturality_apply P (n := 0) 0 w).trans (congrArg _ (hP0 w))) rfl
    refine (congrArg ((InfinityCat.nerveHomotopy θ).app _) e').trans ?_
    exact (component_eq_app_σ (InfinityCat.nerveHomotopy θ) _).symm.trans
      (InfinityCat.component_nerveHomotopy θ (Under.mk (φ w)))

omit b in
/-- Two maps to `x ↓ q` over the same map to the source of `q` are equal when they have the same
edge at every vertex. -/
theorem hom_ext {L L' : W ⟶ arrows x q} (hb : L ≫ base x q = L' ≫ base x q)
    (he : ∀ w, edge x q (L.app _ w) = edge x q (L'.app _ w)) : L = L' := by
  refine pullback.hom_ext ?_ (CartesianMonoidalCategory.hom_ext _ _
    (stdSimplex.isTerminalObj₀.hom_ext _ _)
    ((Category.assoc _ _ _).trans (hb.trans (Category.assoc _ _ _).symm)))
  refine uncurry_injective ?_
  have key : (L ▷ Δ[1]) ≫ path x q = (L' ▷ Δ[1]) ≫ path x q := by
    refine cylinder_hom_ext ?_ ?_ fun w => ?_
    · rw [ι₀_comp_assoc, ι₀_comp_assoc, ι₀_path]
      exact (comp_const _ _).trans (comp_const _ _).symm
    · rw [ι₁_comp_assoc, ι₁_comp_assoc, ι₁_path]
      exact (Category.assoc _ _ _).symm.trans ((congrArg (· ≫ q) hb).trans (Category.assoc _ _ _))
    · have e : ∀ M : W ⟶ arrows x q, (M ▷ Δ[1]).app _
          ((W.σ 0 w, yonedaEquiv (𝟙 (Δ[1] : SSet.{max u v}))) : (W ⊗ Δ[1]) _⦋1⦌) =
            ((arrows x q).σ 0 (M.app _ w), yonedaEquiv (𝟙 Δ[1])) := fun M =>
        Prod.ext (σ_naturality_apply M (n := 0) 0 w) rfl
      exact (congrArg ((path x q).app _) (e L)).trans
        ((he w).trans (congrArg ((path x q).app _) (e L')).symm)
  rw [path, ← Category.assoc, ← Category.assoc, BraidedCategory.braiding_naturality_left,
    BraidedCategory.braiding_naturality_left, Category.assoc, Category.assoc,
    cancel_epi] at key
  erw [← uncurry_natural_left, ← uncurry_natural_left] at key
  exact key

section Calculus

/-- Composites have the same edge when their two parts do. -/
theorem mk₁_comp_congr {A A' B B' : D} {g : x ⟶ A} {g' : x ⟶ A'} {c : A ⟶ B} {c' : A' ⟶ B'}
    (hg : ComposableArrows.mk₁ g = ComposableArrows.mk₁ g')
    (hc : ComposableArrows.mk₁ c = ComposableArrows.mk₁ c') :
    ComposableArrows.mk₁ (g ≫ c) = ComposableArrows.mk₁ (g' ≫ c') := by
  obtain rfl : A = A' := congrArg (fun e : ComposableArrows D 1 => e.obj 1) hg
  obtain rfl : B = B' := congrArg (fun e : ComposableArrows D 1 => e.obj 1) hc
  rw [mk₁_injective hg, mk₁_injective hc]

/-- Composing with an arrow whose edge is degenerate does not change the edge. -/
theorem mk₁_comp_eq_self {A B : D} (g : x ⟶ A) (c : A ⟶ B)
    (hc : ComposableArrows.mk₁ c = ComposableArrows.mk₁ (𝟙 A)) :
    ComposableArrows.mk₁ (g ≫ c) = ComposableArrows.mk₁ g := by
  rw [mk₁_comp_congr x (g := g) rfl hc, Category.comp_id]

omit x in
/-- The identification of two equal objects has a degenerate edge. -/
theorem mk₁_eqToHom {A B : D} (h : A = B) :
    ComposableArrows.mk₁ (eqToHom h) = ComposableArrows.mk₁ (𝟙 A) := by
  subst h
  rfl

/-- The morphism of an edge under a map to a nerve has that edge. -/
theorem mk₁_homEquiv_map' {X : SSet.{max u v}} {G : X ⟶ F} {y y' : X _⦋0⦌} (e : Edge y y') :
    ComposableArrows.mk₁ (nerve.homEquiv ((e.map G).map q)) = q.app _ (G.app _ e.edge) :=
  mk₁_homEquiv_map q (e.map G)

omit x in
/-- A degenerate edge gives an identity. -/
theorem app_σ {z : F _⦋0⦌} :
    q.app _ (F.σ 0 z) = ComposableArrows.mk₁ (𝟙 (nerveEquiv (q.app _ z))) :=
  (σ_naturality_apply q (n := 0) 0 z).trans
    ((congrArg ((nerve D).σ 0) (Equiv.symm_apply_apply nerveEquiv _).symm).trans
      (σ_zero_nerveEquiv_symm _))

/-- A compatible family to `a` composed with the morphism of a vertex only depends on the edge of
the vertex. -/
theorem elt_comp_eq {a : D} (t : ∀ z : F _⦋0⦌, nerveEquiv (q.app _ z) ⟶ a)
    {w : (arrows x q) _⦋0⦌} {z : F _⦋0⦌} {g : x ⟶ nerveEquiv (q.app _ z)}
    (hz : (base x q).app _ w = z) (hg : edge x q w = ComposableArrows.mk₁ g) :
    elt x q w ≫ t ((base x q).app _ w) = g ≫ t z := by
  subst hz
  rw [mk₁_injective ((mk₁_elt x q w).trans hg)]

end Calculus

section Nullhomotopy

variable {S : SSet.{max u v}} (s : S ⟶ arrows x q) {v₀ : F _⦋0⦌} (M : S ⊗ Δ[1] ⟶ F)
  (h₀ : ι₀ ≫ M = s ≫ base x q) (h₁ : ι₁ ≫ M = const v₀) (ψ : x ⟶ nerveEquiv (q.app _ v₀))

/-- A homotopy in the source of `q` to a constant map lifts to `x ↓ q` when it carries all the
morphisms to one morphism `ψ`. -/
theorem exists_nullhomotopy
    (hψ : ∀ z, ComposableArrows.mk₁
      (elt x q (s.app _ z) ≫ nerve.homEquiv ((componentEdge M h₀ h₁ z).map q)) =
        ComposableArrows.mk₁ ψ) :
    ∃ (w : (arrows x q) _⦋0⦌) (L : S ⊗ Δ[1] ⟶ arrows x q),
      (base x q).app _ w = v₀ ∧ edge x q w = ComposableArrows.mk₁ ψ ∧
        L ≫ base x q = M ∧ ι₀ ≫ L = s ∧ ι₁ ≫ L = const w := by
  let m : (S ⊗ Δ[1]) ⊗ Δ[1] ⟶ Δ[1] := lift (fst _ _ ≫ snd _ _) (snd _ _) ≫ minMap
  let P : (S ⊗ Δ[1]) ⊗ Δ[1] ⟶ S ⊗ Δ[1] := lift (fst _ _ ≫ fst _ _) m
  have hP₀ : ι₀ ≫ P = fst S Δ[1] ≫ ι₀ := by
    refine CartesianMonoidalCategory.hom_ext _ _ (by
      rw [Category.assoc, lift_fst, Category.assoc, ι₀_fst, ι₀_fst_assoc, Category.comp_id]) ?_
    have e : ι₀ ≫ lift (fst _ _ ≫ snd _ _) (snd _ _) =
        lift (snd S Δ[1]) (const (stdSimplex.obj₀Equiv.symm 0)) :=
      CartesianMonoidalCategory.hom_ext _ _ (by ext; rfl) (by ext; rfl)
    simp only [Category.assoc, P, lift_snd, m, reassoc_of% e, lift_const_zero_minMap]
    ext
    rfl
  have hP₁ : ι₁ ≫ P = 𝟙 _ := by
    refine CartesianMonoidalCategory.hom_ext _ _ (by ext; rfl) ?_
    have e : ι₁ ≫ lift (fst _ _ ≫ snd _ _) (snd _ _) =
        lift (snd S Δ[1]) (const (stdSimplex.obj₀Equiv.symm 1)) :=
      CartesianMonoidalCategory.hom_ext _ _ (by ext; rfl) (by ext; rfl)
    simp only [Category.assoc, P, lift_snd, m, reassoc_of% e, lift_const_one_minMap,
      Category.id_comp]
  let N : (S ⊗ Δ[1]) ⊗ Δ[1] ⟶ nerve D := P ≫ M ≫ q
  have hN₀ : ι₀ ≫ N = (fst S Δ[1] ≫ s) ≫ base x q ≫ q := by
    rw [reassoc_of% hP₀, reassoc_of% h₀]
    simp only [Category.assoc]
  have hN₁ : ι₁ ≫ N = M ≫ q := by rw [reassoc_of% hP₁]
  let c (w : (S ⊗ Δ[1] : SSet.{max u v}) _⦋0⦌) :
      nerveEquiv (q.app _ ((base x q).app _ (s.app _ w.1))) ⟶
        nerveEquiv (q.app _ (M.app _ w)) :=
    nerve.homEquiv (componentEdge N hN₀ hN₁ w)
  let φ (w : (S ⊗ Δ[1] : SSet.{max u v}) _⦋0⦌) : x ⟶ nerveEquiv (q.app _ (M.app _ w)) :=
    elt x q (s.app _ w.1) ≫ c w
  have hφ : ∀ {w w' : (S ⊗ Δ[1] : SSet.{max u v}) _⦋0⦌} (e : Edge w w'),
      φ w ≫ nerve.homEquiv ((e.map M).map q) = φ w' := fun {w w'} e => by
    have h := homEquiv_map_comp_componentEdge N hN₀ hN₁ e
    have h' := elt_comp x q (e.map (fst S Δ[1] ≫ s))
    exact ((Category.assoc _ _ _).trans (congrArg (elt x q (s.app _ w.1) ≫ ·) h.symm)).trans
      ((Category.assoc _ _ _).symm.trans (congrArg (· ≫ c w') h'))
  obtain ⟨L, hLb, hLe⟩ := exists_lift x q M φ hφ
  obtain ⟨L₀, hL₀b, hL₀e⟩ := exists_lift x q (const v₀ : Δ[0] ⟶ F)
    (fun w => ψ ≫ eqToHom (by rw [InitialVertex.const_app_zero]))
    (fun {w w'} e => by
      refine mk₁_injective (Eq.trans ?_ (mk₁_comp_eq_self x ψ _ (mk₁_eqToHom _)).symm)
      refine (mk₁_comp_eq_self x _ _ ?_).trans (mk₁_comp_eq_self x ψ _ (mk₁_eqToHom _))
      refine ((mk₁_homEquiv_map' q e).trans ?_).trans (app_σ q)
      refine congrArg (q.app _) ?_
      rw [InitialVertex.const_app_zero]
      exact congrArg (fun φ : (⦋1⦌ : SimplexCategory) ⟶ ⦋0⦌ => F.map φ.op v₀)
        (Subsingleton.elim _ _))
  let w₀ := L₀.app _ (stdSimplex.obj₀Equiv.symm 0)
  have hw₀ : (base x q).app _ w₀ = v₀ :=
    (congrArg (fun χ : (Δ[0] : SSet.{max u v}) ⟶ F => χ.app (op ⦋0⦌) _) hL₀b).trans
      (InitialVertex.const_app_zero _ _)
  have hw₀' : edge x q w₀ = ComposableArrows.mk₁ ψ := by
    exact (hL₀e _).trans (mk₁_comp_eq_self x _ _ (mk₁_eqToHom _))
  have hc : ∀ w, ComposableArrows.mk₁ (c w) = N.app _ (((S ⊗ Δ[1]).σ 0 w,
      yonedaEquiv (𝟙 (Δ[1] : SSet.{max u v}))) : ((S ⊗ Δ[1]) ⊗ Δ[1]) _⦋1⦌) := fun w =>
    (nerve.mk₁_homEquiv_apply _).trans (ComposableArrows.mk₁_hom _)
  refine ⟨w₀, L, hw₀, hw₀', hLb, ?_, ?_⟩
  · refine hom_ext x q (by rw [Category.assoc, hLb, h₀]) fun z => ?_
    refine (hLe _).trans ((mk₁_comp_eq_self x _ _ ?_).trans ?_)
    · refine (hc _).trans (Eq.trans ?_ (app_σ q))
      change q.app _ (M.app _ _) = _
      have e : P.app _ (((S ⊗ Δ[1]).σ 0 (ι₀.app _ z), yonedaEquiv (𝟙 (Δ[1] : SSet.{max u v}))) :
          ((S ⊗ Δ[1]) ⊗ Δ[1]) _⦋1⦌) = ι₀.app _ (S.σ 0 z) := by
        refine Prod.ext rfl (stdSimplex.objEquiv.injective ?_)
        ext i
        fin_cases i <;> rfl
      refine congrArg (q.app _) ((congrArg (M.app _) e).trans ?_)
      exact (congrArg (fun χ : S ⟶ F => χ.app (op ⦋1⦌) (S.σ 0 z)) h₀).trans
        (σ_naturality_apply (s ≫ base x q) (n := 0) 0 z)
    · exact mk₁_elt x q _
  · refine hom_ext x q ?_ fun z => ?_
    · rw [Category.assoc, hLb, h₁, const_comp]
      exact congrArg const hw₀.symm
    · refine (hLe _).trans ?_
      rw [InitialVertex.const_app_zero, hw₀']
      refine Eq.trans (mk₁_comp_congr x rfl ?_) (hψ z)
      refine (hc _).trans (Eq.trans ?_ (mk₁_homEquiv_map q _).symm)
      change q.app _ (M.app _ _) = q.app _ _
      have e : P.app _ (((S ⊗ Δ[1]).σ 0 (ι₁.app _ z), yonedaEquiv (𝟙 (Δ[1] : SSet.{max u v}))) :
          ((S ⊗ Δ[1]) ⊗ Δ[1]) _⦋1⦌) = (S.σ 0 z, yonedaEquiv (𝟙 (Δ[1] : SSet.{max u v}))) := by
        refine Prod.ext rfl (stdSimplex.objEquiv.injective ?_)
        ext i
        fin_cases i <;> rfl
      exact congrArg (fun y => q.app _ (M.app (op ⦋1⦌) y)) e

end Nullhomotopy

section Criterion

variable {K : SSet.{max u v}}

omit x in
/-- The morphisms to the vertex of a homotopy to a constant map are natural. -/
theorem comp_toVertex (p : K ⟶ nerve D) {R : SSet.{max u v}} {j : R ⟶ K} {v₀ : K _⦋0⦌}
    (H : R ⊗ Δ[1] ⟶ K) (h₀ : ι₀ ≫ H = j) (h₁ : ι₁ ≫ H = const v₀) {r r' : R _⦋0⦌}
    (e : Edge r r') :
    nerve.homEquiv ((e.map j).map p) ≫ nerve.homEquiv ((toVertex H h₀ h₁ r').map p) =
      nerve.homEquiv ((toVertex H h₀ h₁ r).map p) := by
  have h₁' : ι₁ ≫ H ≫ p = const (nerveEquiv.symm (nerveEquiv (p.app _ v₀))) := by
    rw [reassoc_of% h₁, const_comp]
    exact congrArg const (Equiv.symm_apply_apply nerveEquiv _).symm
  have h := homEquiv_map_comp_componentEdge (H ≫ p) (q₀ := j ≫ p)
    (by rw [reassoc_of% h₀]) h₁' e
  have hid : nerve.homEquiv (e.map (const (nerveEquiv.symm (nerveEquiv (p.app _ v₀))) :
      R ⟶ nerve D)) = 𝟙 (nerveEquiv (p.app _ v₀)) :=
    mk₁_injective ((mk₁_homEquiv_map _ e).trans (const_app_one_eq_mk₁_id _ e.edge))
  rw [hid] at h
  have hcomp : ∀ r, nerve.homEquiv (componentEdge (H ≫ p) (q₀ := j ≫ p)
      (by rw [reassoc_of% h₀]) h₁' r) = nerve.homEquiv ((toVertex H h₀ h₁ r).map p) := fun r =>
    mk₁_injective (((nerve.mk₁_homEquiv_apply _).trans (ComposableArrows.mk₁_hom _)).trans
      (mk₁_homEquiv_map p (toVertex H h₀ h₁ r)).symm)
  rw [← hcomp, ← hcomp]
  exact h.trans (Category.comp_id _)

variable (q : (Δ[1] : SSet.{max u v}) ⊗ K ⟶ nerve D) {a : D}

variable (h1 : lift (const (stdSimplex.obj₀Equiv.symm 1)) (𝟙 K) ≫ q = const (nerveEquiv.symm a))

include h1 in
/-- The morphisms from the values of `q` to `a`: compatible with the edges, equal to `α` over the
vertex `0` and identities over the vertex `1`. -/
theorem exists_total
    (α : ∀ k : K _⦋0⦌,
      nerveEquiv ((lift (const (stdSimplex.obj₀Equiv.symm 0)) (𝟙 K) ≫ q).app _ k) ⟶ a)
    (hα : ∀ k : K _⦋0⦌, q.app _ ((yonedaEquiv (𝟙 (Δ[1] : SSet.{max u v})), K.σ 0 k) :
      (Δ[1] ⊗ K : SSet.{max u v}) _⦋1⦌) = ComposableArrows.mk₁ (α k)) :
    ∃ t : ∀ z : (Δ[1] ⊗ K : SSet.{max u v}) _⦋0⦌, nerveEquiv (q.app _ z) ⟶ a,
      (∀ {z z'} (e : Edge z z'), nerve.homEquiv (e.map q) ≫ t z' = t z) ∧
      (∀ k, t (stdSimplex.obj₀Equiv.symm 0, k) = α k) ∧
      ∀ z, z.1 = stdSimplex.obj₀Equiv.symm 1 →
        ComposableArrows.mk₁ (t z) = ComposableArrows.mk₁ (𝟙 (nerveEquiv (q.app _ z))) := by
  have hT₀ : ι₀ ≫ toEnd ≫ q = q := by rw [reassoc_of% ι₀_toEnd]
  have hT₁ : ι₁ ≫ toEnd ≫ q = const (nerveEquiv.symm a) := by
    rw [reassoc_of% ι₁_toEnd, h1]
    exact comp_const _ _
  let t (z : (Δ[1] ⊗ K : SSet.{max u v}) _⦋0⦌) : nerveEquiv (q.app _ z) ⟶ a :=
    nerve.homEquiv (componentEdge (toEnd ≫ q) hT₀ hT₁ z)
  have ht : ∀ {z z' : (Δ[1] ⊗ K : SSet.{max u v}) _⦋0⦌} (e : Edge z z'),
      nerve.homEquiv (e.map q) ≫ t z' = t z := fun {z z'} e => by
    have h := homEquiv_map_comp_componentEdge (toEnd ≫ q) hT₀ hT₁ e
    have hid : nerve.homEquiv (e.map (const (nerveEquiv.symm a) : _ ⟶ nerve D)) = 𝟙 a :=
      mk₁_injective ((mk₁_homEquiv_map _ e).trans (const_app_one_eq_mk₁_id a e.edge))
    rw [hid] at h
    exact h.trans (Category.comp_id _)
  have ht_app : ∀ z, ComposableArrows.mk₁ (t z) = q.app _ (toEnd.app _
      ((((Δ[1] : SSet.{max u v}) ⊗ K).σ 0 z, yonedaEquiv (𝟙 (Δ[1] : SSet.{max u v}))) :
        (((Δ[1] : SSet.{max u v}) ⊗ K) ⊗ Δ[1]) _⦋1⦌)) := fun z =>
    (nerve.mk₁_homEquiv_apply _).trans (ComposableArrows.mk₁_hom _)
  have htα : ∀ k, t (stdSimplex.obj₀Equiv.symm 0, k) = α k := fun k =>
    mk₁_injective ((ht_app _).trans ((congrArg (q.app _) (Prod.ext
      (stdSimplex.objEquiv.injective (by ext i; fin_cases i <;> rfl)) rfl)).trans (hα k)))
  have ht1 : ∀ z : (Δ[1] ⊗ K : SSet.{max u v}) _⦋0⦌, z.1 = stdSimplex.obj₀Equiv.symm 1 →
      ComposableArrows.mk₁ (t z) =
        ComposableArrows.mk₁ (𝟙 (nerveEquiv (q.app _ z))) := by
    rintro ⟨τ, k⟩ (rfl : τ = _)
    refine ((ht_app _).trans (congrArg (q.app _) ?_)).trans (app_σ q)
    exact Prod.ext (stdSimplex.objEquiv.injective (by ext i; fin_cases i <;> rfl)) rfl
  exact ⟨t, fun e => ht e, htα, ht1⟩

omit K in
/-- A compatible family from the values of `q` to `a` gives the function of the components of
`x ↓ q` that composes the morphism of a vertex with the family. -/
theorem exists_component {F : SSet.{max u v}} (q : F ⟶ nerve D) {a : D}
    (t : ∀ z : F _⦋0⦌, nerveEquiv (q.app _ z) ⟶ a)
    (ht : ∀ {z z'} (e : Edge z z'), nerve.homEquiv (e.map q) ≫ t z' = t z) :
    ∃ π : arrows x q ⟶ HigherCat.discrete.obj (ULift.{max u v} (x ⟶ a)),
      ∀ w, π.app _ w = ULift.up (elt x q w ≫ t ((base x q).app _ w)) := by
  let π : arrows x q ⟶ HigherCat.discrete.obj (ULift.{max u v} (x ⟶ a)) :=
    HigherCat.discreteHomEquiv.symm (π₀.lift
      (fun w => ULift.up (elt x q w ≫ t ((base x q).app _ w))) fun w w' e => by
        refine congrArg ULift.up ?_
        rw [← elt_comp x q e, Category.assoc]
        exact congrArg (elt x q w ≫ ·) (ht (e.map (base x q))).symm)
  refine ⟨π, fun w => ?_⟩
  rw [← HigherCat.discreteHomEquiv_mk, Equiv.apply_symm_apply]
  rfl

include h1 in
/-- Let every finite diagram in `K` be null homotopic and let `q` be constant at `a` over the
vertex `1`, with morphisms `α` over the vertex `0`.  If every morphism from `x` to `a` factors
through some `α k` and two factorisations through one `α k` become equal along an edge out of
`k`, then the elements over `{0} × K` are weakly equivalent to all of `x ↓ q`. -/
theorem isWeakEquivalence_fst
    (hK : ∀ (S : SSet.{max u v}) [S.Finite] (s : S ⟶ K), ∃ (v₀ : K _⦋0⦌) (H : S ⊗ Δ[1] ⟶ K),
      ι₀ ≫ H = s ∧ ι₁ ≫ H = const v₀)
    (p : K ⟶ nerve D) (hp : lift (const (stdSimplex.obj₀Equiv.symm 0)) (𝟙 K) ≫ q = p)
    (α : ∀ k : K _⦋0⦌, nerveEquiv (p.app _ k) ⟶ a)
    (hα : ∀ k : K _⦋0⦌, q.app _ ((yonedaEquiv (𝟙 (Δ[1] : SSet.{max u v})), K.σ 0 k) :
      (Δ[1] ⊗ K : SSet.{max u v}) _⦋1⦌) = ComposableArrows.mk₁ (α k))
    (hsurj : ∀ f : x ⟶ a, ∃ (k : K _⦋0⦌) (g : x ⟶ nerveEquiv (p.app _ k)), g ≫ α k = f)
    (hinj : ∀ (k : K _⦋0⦌) (g g' : x ⟶ nerveEquiv (p.app _ k)), g ≫ α k = g' ≫ α k →
      ∃ (k' : K _⦋0⦌) (e : Edge k k'),
        g ≫ nerve.homEquiv (e.map p) = g' ≫ nerve.homEquiv (e.map p)) :
    IsWeakEquivalence (pullback.fst
      (comma.toProd (const (nerveEquiv.symm x) : (Δ[0] : SSet.{max u v}) ⟶ nerve D) q)
      (Δ[0] ◁ lift (const (stdSimplex.obj₀Equiv.symm 0)) (𝟙 K))) := by
  classical
  subst hp
  set T := comma.toProd (const (nerveEquiv.symm x) : (Δ[0] : SSet.{max u v}) ⟶ nerve D) q
  set j : (Δ[0] : SSet.{max u v}) ⊗ K ⟶ Δ[0] ⊗ (Δ[1] ⊗ K) :=
    Δ[0] ◁ lift (const (stdSimplex.obj₀Equiv.symm 0)) (𝟙 K)
  let p := lift (const (stdSimplex.obj₀Equiv.symm 0)) (𝟙 K) ≫ q
  obtain ⟨t, ht, htα, ht1⟩ := exists_total q h1 α hα
  have hα' : ∀ {k k' : K _⦋0⦌} (e : Edge k k'),
      nerve.homEquiv (e.map p) ≫ α k' = α k := fun {k k'} e => by
    rw [← htα, ← htα]
    exact ht (e.map (lift (const (stdSimplex.obj₀Equiv.symm 0)) (𝟙 K)))
  obtain ⟨π, hπ⟩ := exists_component x q t ht
  refine isWeakEquivalence_of_finite_nullhomotopic_fibres (pullback.fst T j) π ?_ ?_
  · intro i S _ s hs
    obtain ⟨k₀, g₀, hg₀⟩ := hsurj i.down
    let sK : S ⟶ K := s ≫ pullback.snd T j ≫ snd _ _
    let s' : S ⟶ arrows x q := s ≫ pullback.fst T j
    have hb : s' ≫ base x q = sK ≫ lift (const (stdSimplex.obj₀Equiv.symm 0)) (𝟙 K) := by
      change (s ≫ pullback.fst T j) ≫ T ≫ snd _ _ = _
      simp only [Category.assoc, sK]
      rw [pullback.condition_assoc]
      simp only [j, whiskerLeft_snd]
    have hb0 : ∀ z, (base x q).app _ (s'.app _ z) =
        (stdSimplex.obj₀Equiv.symm 0, sK.app _ z) := fun z =>
      (congrArg (fun χ : S ⟶ Δ[1] ⊗ K => χ.app (op ⦋0⦌) z) hb).trans
        (Prod.ext (show (const (stdSimplex.obj₀Equiv.symm 0) : K ⟶ Δ[1]).app _ (sK.app _ z) = _
          from InitialVertex.const_app_zero _ _) rfl)
    have hg : ∀ z : S _⦋0⦌, ∃ g : x ⟶ nerveEquiv (p.app _ (sK.app _ z)),
        edge x q (s'.app _ z) = ComposableArrows.mk₁ g := fun z => by
      refine exists_eq_mk₁ _ ?_ ?_
      · exact (componentEdge (path x q) (ι₀_path x q) (ι₁_path x q) _).src_eq.trans
          (InitialVertex.const_app_zero _ _)
      · exact ((componentEdge (path x q) (ι₀_path x q) (ι₁_path x q) _).tgt_eq.trans
          (congrArg (fun z => q.app (op ⦋0⦌) z) (hb0 z))).trans
            (Equiv.symm_apply_apply nerveEquiv _).symm
    choose g hg using hg
    have hf : ∀ z, g z ≫ α (sK.app _ z) = i.down := fun z => by
      rw [← htα]
      refine (elt_comp_eq x q t (hb0 z) (hg z)).symm.trans ?_
      exact congrArg ULift.down ((hπ _).symm.trans (hs z))
    -- a common vertex
    let R₀ : K.Subcomplex := ⨆ b : ULift.{max u v} Bool,
      cond b.down (Subcomplex.range sK) (Subcomplex.range (const k₀ : Δ[0] ⟶ K))
    have : SSet.Finite (R₀ : SSet.{max u v}) := (finite_iSup_iff _).2 (by
      rintro ⟨_ | _⟩ <;> dsimp only [cond] <;> infer_instance)
    obtain ⟨v₁, H₀, hH₀, hH₀'⟩ := hK R₀ R₀.ι
    have hle : Subcomplex.range sK ≤ R₀ :=
      le_iSup (fun b : ULift.{max u v} Bool => cond b.down (Subcomplex.range sK)
        (Subcomplex.range (const k₀ : Δ[0] ⟶ K))) ⟨true⟩
    have hmem : ∀ z : S _⦋0⦌, sK.app (op ⦋0⦌) z ∈ R₀.obj (op ⦋0⦌) := fun z => hle _ ⟨z, rfl⟩
    have hmem₀ : k₀ ∈ R₀.obj _ :=
      le_iSup (fun b : ULift.{max u v} Bool => cond b.down (Subcomplex.range sK)
        (Subcomplex.range (const k₀ : Δ[0] ⟶ K))) ⟨false⟩ _
          ⟨stdSimplex.obj₀Equiv.symm 0, InitialVertex.const_app_zero k₀ _⟩
    let η (z : S _⦋0⦌) : Edge (sK.app _ z) v₁ := toVertex H₀ hH₀ hH₀' ⟨_, hmem z⟩
    let η₀ : Edge k₀ v₁ := toVertex H₀ hH₀ hH₀' ⟨_, hmem₀⟩
    -- equalise the morphisms at the common vertex
    choose k' e he using fun z => hinj v₁ (g z ≫ nerve.homEquiv ((η z).map p))
      (g₀ ≫ nerve.homEquiv (η₀.map p)) (by
        rw [Category.assoc, Category.assoc, hα', hα', hf, hg₀])
    let R₁ : K.Subcomplex := ⨆ b : Option (S _⦋0⦌),
      b.elim (Subcomplex.range H₀) fun z => Subcomplex.range (yonedaEquiv.symm (e z).edge)
    have : SSet.Finite (R₁ : SSet.{max u v}) := (finite_iSup_iff _).2 (by
      rintro (_ | z) <;> dsimp only [Option.elim] <;> infer_instance)
    obtain ⟨v₂, H₁, hH₁, hH₁'⟩ := hK R₁ R₁.ι
    have hmemH : ∀ {n : SimplexCategoryᵒᵖ} (y : ((R₀ : SSet.{max u v}) ⊗ Δ[1]).obj n),
        H₀.app n y ∈ R₁.obj n := fun y =>
      le_iSup (fun b : Option (S _⦋0⦌) => b.elim (Subcomplex.range H₀)
        fun z => Subcomplex.range (yonedaEquiv.symm (e z).edge)) none _ ⟨y, rfl⟩
    have hle₁ : Subcomplex.range sK ≤ R₁ := by
      rintro n _ ⟨y, rfl⟩
      have h := hmemH (ι₀.app n (⟨_, hle n ⟨y, rfl⟩⟩ : (R₀ : SSet.{max u v}).obj n))
      rwa [show H₀.app n (ι₀.app n (⟨_, hle n ⟨y, rfl⟩⟩ : (R₀ : SSet.{max u v}).obj n)) =
        sK.app n y from congrArg (fun χ : (R₀ : SSet.{max u v}) ⟶ K => χ.app n _) hH₀] at h
    have hmem' : ∀ z : S _⦋0⦌, sK.app (op ⦋0⦌) z ∈ R₁.obj (op ⦋0⦌) := fun z => hle₁ _ ⟨z, rfl⟩
    let ζ (k : K _⦋0⦌) (hk : k ∈ R₁.obj _) :
        nerveEquiv (p.app _ k) ⟶ nerveEquiv (p.app _ v₂) :=
      nerve.homEquiv ((toVertex H₁ hH₁ hH₁' ⟨k, hk⟩).map p)
    have hζ : ∀ {k l : K _⦋0⦌} (ε : Edge k l) (hε : ε.edge ∈ R₁.obj _) (hk : k ∈ R₁.obj _)
        (hl : l ∈ R₁.obj _), nerve.homEquiv (ε.map p) ≫ ζ l hl = ζ k hk := fun ε hε hk hl =>
      comp_toVertex p H₁ hH₁ hH₁' (r := ⟨_, hk⟩) (r' := ⟨_, hl⟩)
        (Edge.mk ⟨ε.edge, hε⟩ (Subtype.ext ε.src_eq) (Subtype.ext ε.tgt_eq))
    have hη : ∀ (r : (R₀ : SSet.{max u v}) _⦋0⦌),
        (toVertex H₀ hH₀ hH₀' r).edge ∈ R₁.obj _ := fun r => hmemH _
    have htgt : ∀ {k l : K _⦋0⦌} (ε : Edge k l), ε.edge ∈ R₁.obj (op ⦋1⦌) →
        l ∈ R₁.obj (op ⦋0⦌) := fun {k l} ε hε => by
      have h : K.map (SimplexCategory.δ (0 : Fin 2)).op ε.edge ∈ R₁.obj (op ⦋0⦌) := R₁.map _ hε
      rwa [show K.map (SimplexCategory.δ (0 : Fin 2)).op ε.edge = l from ε.tgt_eq] at h
    have hv₁ : v₁ ∈ R₁.obj (op ⦋0⦌) := htgt _ (hη ⟨_, hmem₀⟩)
    let ψ : x ⟶ nerveEquiv (p.app _ v₂) := (g₀ ≫ nerve.homEquiv (η₀.map p)) ≫ ζ v₁ hv₁
    have hgψ : ∀ z, g z ≫ ζ _ (hmem' z) = ψ := fun z => by
      have he₁ : (e z).edge ∈ R₁.obj _ :=
        le_iSup (fun b : Option (S _⦋0⦌) => b.elim (Subcomplex.range H₀)
          fun z => Subcomplex.range (yonedaEquiv.symm (e z).edge)) (some z) _
            ⟨stdSimplex.objEquiv.symm (𝟙 _), yonedaEquiv_symm_app_id _⟩
      have hk' : k' z ∈ R₁.obj (op ⦋0⦌) := htgt _ he₁
      have h := he z
      dsimp only [ψ]
      rw [← hζ (η z) (hη _) (hmem' z) hv₁, ← hζ (e z) he₁ hv₁ hk']
      simp only [← Category.assoc]
      rw [h]
    let M : S ⊗ Δ[1] ⟶ K :=
      (Subfunctor.lift sK hle₁ : S ⟶ (R₁ : SSet.{max u v})) ▷ Δ[1] ≫ H₁
    have hM₀ : ι₀ ≫ M = sK := by
      rw [ι₀_comp_assoc, hH₁]
      rfl
    have hM₁ : ι₁ ≫ M = const v₂ := by rw [ι₁_comp_assoc, hH₁', comp_const]
    let M' : S ⊗ Δ[1] ⟶ Δ[1] ⊗ K := M ≫ lift (const (stdSimplex.obj₀Equiv.symm 0)) (𝟙 K)
    have hM'₀ : ι₀ ≫ M' = s' ≫ base x q := by rw [reassoc_of% hM₀, hb]
    have hM'₁ : ι₁ ≫ M' = const ((stdSimplex.obj₀Equiv.symm 0, v₂) :
        (Δ[1] ⊗ K : SSet.{max u v}) _⦋0⦌) := by
      rw [reassoc_of% hM₁, const_comp]
      exact congrArg const (Prod.ext (show (const (stdSimplex.obj₀Equiv.symm 0) : K ⟶ Δ[1]).app _
        v₂ = _ from InitialVertex.const_app_zero _ _) rfl)
    obtain ⟨w, L, hw, hw', hLM, hL₀, hL₁⟩ := exists_nullhomotopy x q s' M' hM'₀ hM'₁ ψ fun z => by
      rw [← hgψ z]
      refine mk₁_comp_congr x ((mk₁_elt x q _).trans (hg z)) ?_
      refine (mk₁_homEquiv_map q _).trans (Eq.trans ?_ (mk₁_homEquiv_map p _).symm)
      exact congrArg (fun y => p.app (op ⦋1⦌) (H₁.app (op ⦋1⦌) y))
        (show (((Subfunctor.lift sK hle₁ : S ⟶ (R₁ : SSet.{max u v})).app _ (S.σ 0 z),
            yonedaEquiv (𝟙 (Δ[1] : SSet.{max u v}))) :
              ((R₁ : SSet.{max u v}) ⊗ Δ[1]) _⦋1⦌) =
            ((R₁ : SSet.{max u v}).σ 0 ((Subfunctor.lift sK hle₁ : S ⟶ _).app _ z),
              yonedaEquiv (𝟙 (Δ[1] : SSet.{max u v}))) from
          Prod.ext (σ_naturality_apply (Subfunctor.lift sK hle₁ : S ⟶ (R₁ : SSet.{max u v}))
            (n := 0) 0 z) rfl)
    have hLT : L ≫ T = lift (stdSimplex.isTerminalObj₀.from _) M ≫ j := by
      refine CartesianMonoidalCategory.hom_ext _ _ (stdSimplex.isTerminalObj₀.hom_ext _ _) ?_
      rw [Category.assoc, Category.assoc]
      refine hLM.trans ?_
      simp only [j, whiskerLeft_snd, lift_snd_assoc, M']
    have hv : (const w : (Δ[0] : SSet.{max u v}) ⟶ arrows x q) ≫ T =
        lift (stdSimplex.isTerminalObj₀.from _) (const v₂) ≫ j := by
      refine CartesianMonoidalCategory.hom_ext _ _ (stdSimplex.isTerminalObj₀.hom_ext _ _) ?_
      rw [Category.assoc, Category.assoc]
      simp only [j, whiskerLeft_snd, lift_snd_assoc]
      refine (const_comp _ _).trans (Eq.trans ?_ (const_comp _ _).symm)
      exact congrArg const (hw.trans (Prod.ext
        (show (const (stdSimplex.obj₀Equiv.symm 0) : K ⟶ Δ[1]).app _ v₂ = _ from
          InitialVertex.const_app_zero _ _).symm rfl))
    let P := pullback.lift (const w) (lift (stdSimplex.isTerminalObj₀.from _) (const v₂)) hv
    have hP : (pullback.fst T j).app _ (P.app _ (stdSimplex.obj₀Equiv.symm 0)) = w :=
      (congrArg (fun χ : (Δ[0] : SSet.{max u v}) ⟶ arrows x q => χ.app (op ⦋0⦌) _)
        (pullback.lift_fst _ _ hv)).trans (InitialVertex.const_app_zero _ _)
    have hP' : (const (P.app _ (stdSimplex.obj₀Equiv.symm 0)) : S ⟶ pullback T j) =
        stdSimplex.isTerminalObj₀.from S ≫ P := by
      refine NatTrans.ext (funext fun n => ConcreteCategory.hom_ext _ _ fun y => ?_)
      refine (NatTrans.naturality_apply P _ _).symm.trans (congrArg (P.app n) ?_)
      exact stdSimplex.objEquiv.injective (by ext : 3; exact Subsingleton.elim (α := Fin 1) _ _)
    refine ⟨P.app _ (stdSimplex.obj₀Equiv.symm 0),
      pullback.lift L (lift (stdSimplex.isTerminalObj₀.from _) M) hLT, ?_, ?_, ?_⟩
    · rw [hP, hπ]
      refine ULift.ext _ _ ((elt_comp_eq x q t hw hw').trans ?_)
      rw [htα]
      exact (Category.assoc _ _ _).trans ((congrArg _ (hα' _)).trans
        ((Category.assoc _ _ _).trans ((congrArg _ (hα' _)).trans hg₀)))
    · refine pullback.hom_ext ?_ (CartesianMonoidalCategory.hom_ext _ _
        (stdSimplex.isTerminalObj₀.hom_ext _ _) ?_)
      · rw [Category.assoc, pullback.lift_fst, hL₀]
      · rw [Category.assoc, Category.assoc, pullback.lift_snd_assoc, lift_snd, hM₀]
        simp only [sK, Category.assoc]
    · rw [hP']
      refine pullback.hom_ext ?_ (CartesianMonoidalCategory.hom_ext _ _
        (stdSimplex.isTerminalObj₀.hom_ext _ _) ?_)
      · rw [Category.assoc, Category.assoc, pullback.lift_fst, pullback.lift_fst, hL₁]
        exact (comp_const _ _).symm
      · rw [Category.assoc, Category.assoc, Category.assoc, Category.assoc, pullback.lift_snd_assoc,
          pullback.lift_snd_assoc, lift_snd, lift_snd, hM₁]
        exact (comp_const _ _).symm
  · intro i S _ s hs
    let sK : S ⟶ K := s ≫ base x q ≫ snd _ _
    obtain ⟨v₀, H, hH₀, hH₁⟩ := hK S sK
    let M : S ⊗ Δ[1] ⟶ Δ[1] ⊗ K :=
      lift (lift (fst S Δ[1] ≫ s ≫ base x q ≫ fst _ _) (snd S Δ[1]) ≫ supSquare) H
    have hM₀ : ι₀ ≫ M = s ≫ base x q := by
      refine CartesianMonoidalCategory.hom_ext _ _ ?_ ?_
      · have e : ι₀ ≫ lift (fst S Δ[1] ≫ s ≫ base x q ≫ fst _ _) (snd S Δ[1]) =
            lift (s ≫ base x q ≫ fst _ _) (const (stdSimplex.obj₀Equiv.symm 0)) :=
          CartesianMonoidalCategory.hom_ext _ _ (by ext; rfl) (by ext; rfl)
        simp only [M, Category.assoc, lift_fst, reassoc_of% e, lift_const_zero_supSquare]
      · simp only [M, Category.assoc, lift_snd, hH₀, sK]
    have hM₁ : ι₁ ≫ M = const ((stdSimplex.obj₀Equiv.symm 1, v₀) :
        (Δ[1] ⊗ K : SSet.{max u v}) _⦋0⦌) := by
      refine CartesianMonoidalCategory.hom_ext _ _ ?_ ?_
      · have e : ι₁ ≫ lift (fst S Δ[1] ≫ s ≫ base x q ≫ fst _ _) (snd S Δ[1]) =
            lift (s ≫ base x q ≫ fst _ _) (const (stdSimplex.obj₀Equiv.symm 1)) :=
          CartesianMonoidalCategory.hom_ext _ _ (by ext; rfl) (by ext; rfl)
        simp only [M, Category.assoc, lift_fst, reassoc_of% e, lift_const_one_supSquare]
        ext
        rfl
      · simp only [M, Category.assoc, lift_snd, hH₁]
        ext
        rfl
    have hqa : a = nerveEquiv (q.app _ ((stdSimplex.obj₀Equiv.symm 1, v₀) :
        (Δ[1] ⊗ K : SSet.{max u v}) _⦋0⦌)) := by
      have e := congrArg (fun χ : K ⟶ nerve D => nerveEquiv (χ.app (op ⦋0⦌) v₀)) h1
      refine Eq.trans ?_ (e.symm.trans (congrArg (fun z => nerveEquiv (q.app (op ⦋0⦌) z))
        (Prod.ext (show (const (stdSimplex.obj₀Equiv.symm 1) : K ⟶ Δ[1]).app _ v₀ = _ from
          InitialVertex.const_app_zero _ _) rfl)))
      exact (congrArg nerveEquiv (InitialVertex.const_app_zero (Y := nerve D)
        (nerveEquiv.symm a) v₀)).trans (Equiv.apply_symm_apply _ _) |>.symm
    obtain ⟨w, L, hw, hw', -, hL₀, hL₁⟩ := exists_nullhomotopy x q s M hM₀ hM₁
      (i.down ≫ eqToHom hqa) fun z => by
        refine Eq.trans ?_ (mk₁_comp_eq_self x _ _ (mk₁_eqToHom hqa)).symm
        refine (mk₁_comp_eq_self x _ _ (ht1 _ ?_)).symm.trans ?_
        · exact congrArg Prod.fst (InitialVertex.const_app_zero (X := S)
            (Y := (Δ[1] ⊗ K : SSet.{max u v})) _ z)
        · refine congrArg ComposableArrows.mk₁ ?_
          refine (Category.assoc _ _ _).trans ?_
          exact (congrArg (elt x q (s.app _ z) ≫ ·) (ht _)).trans
            (congrArg ULift.down ((hπ _).symm.trans (hs z)))
    refine ⟨w, L, ?_, hL₀, hL₁⟩
    rw [hπ]
    refine ULift.ext _ _ ((elt_comp_eq x q t hw hw').trans (mk₁_injective ?_))
    exact (mk₁_comp_eq_self x _ _ (ht1 _ rfl)).trans (mk₁_comp_eq_self x _ _ (mk₁_eqToHom hqa))

include h1 in
/-- Conversely, if the elements over `{0} × K` are weakly equivalent to all of `x ↓ q` and `K`
has a vertex, every morphism from `x` to `a` factors through a morphism over `{0} × K`. -/
theorem exists_factor_of_isWeakEquivalence (k₀ : K _⦋0⦌)
    (p : K ⟶ nerve D) (hp : lift (const (stdSimplex.obj₀Equiv.symm 0)) (𝟙 K) ≫ q = p)
    (α : ∀ k : K _⦋0⦌, nerveEquiv (p.app _ k) ⟶ a)
    (hα : ∀ k : K _⦋0⦌, q.app _ ((yonedaEquiv (𝟙 (Δ[1] : SSet.{max u v})), K.σ 0 k) :
      (Δ[1] ⊗ K : SSet.{max u v}) _⦋1⦌) = ComposableArrows.mk₁ (α k))
    (hw : IsWeakEquivalence (pullback.fst
      (comma.toProd (const (nerveEquiv.symm x) : (Δ[0] : SSet.{max u v}) ⟶ nerve D) q)
      (Δ[0] ◁ lift (const (stdSimplex.obj₀Equiv.symm 0)) (𝟙 K)))) (f : x ⟶ a) :
    ∃ (k : K _⦋0⦌) (g : x ⟶ nerveEquiv (p.app _ k)), g ≫ α k = f := by
  subst hp
  by_contra hno
  set T := comma.toProd (const (nerveEquiv.symm x) : (Δ[0] : SSet.{max u v}) ⟶ nerve D) q
  set j : (Δ[0] : SSet.{max u v}) ⊗ K ⟶ Δ[0] ⊗ (Δ[1] ⊗ K) :=
    Δ[0] ◁ lift (const (stdSimplex.obj₀Equiv.symm 0)) (𝟙 K)
  obtain ⟨t, ht, htα, ht1⟩ := exists_total q h1 α hα
  obtain ⟨π, hπ⟩ := exists_component x q t ht
  -- the vertex over `(1, k₀)` with the morphism `f`
  have hqa : a = nerveEquiv (q.app _ ((stdSimplex.obj₀Equiv.symm 1, k₀) :
      (Δ[1] ⊗ K : SSet.{max u v}) _⦋0⦌)) := by
    have e := congrArg (fun χ : K ⟶ nerve D => nerveEquiv (χ.app (op ⦋0⦌) k₀)) h1
    refine Eq.trans ?_ (e.symm.trans (congrArg (fun z => nerveEquiv (q.app (op ⦋0⦌) z))
      (Prod.ext (show (const (stdSimplex.obj₀Equiv.symm 1) : K ⟶ Δ[1]).app _ k₀ = _ from
        InitialVertex.const_app_zero _ _) rfl)))
    exact ((congrArg nerveEquiv (InitialVertex.const_app_zero (Y := nerve D)
      (nerveEquiv.symm a) k₀)).trans (Equiv.apply_symm_apply _ _)).symm
  let E : SSet.{max u v} := ((⊥ : (Δ[0] : SSet.{max u v}).Subcomplex) : SSet.{max u v})
  have hE : IsEmpty (E _⦋0⦌) := ⟨fun y => y.2.elim⟩
  have hE' : IsEmpty ((E ⊗ Δ[1] : SSet.{max u v}) _⦋0⦌) := ⟨fun y => hE.elim y.1⟩
  obtain ⟨w, -, hw₀, hw', -⟩ := exists_nullhomotopy x q (fromOfIsEmptyVertices hE _)
    (fromOfIsEmptyVertices hE' _) (hom_ext_of_isEmpty_vertices hE _ _)
    (hom_ext_of_isEmpty_vertices hE _ _) (f ≫ eqToHom hqa) fun z => hE.elim z
  have hwf : π.app _ w = ULift.up f := by
    rw [hπ]
    refine ULift.ext _ _ ((elt_comp_eq x q t hw₀ hw').trans (mk₁_injective ?_))
    exact (mk₁_comp_eq_self x _ _ (ht1 _ rfl)).trans (mk₁_comp_eq_self x _ _ (mk₁_eqToHom hqa))
  -- both indicator functions of `f` vanish over `{0} × K`
  let π₁ := π ≫ HigherCat.discrete.map
    (↾fun i => (ULift.up (i = ULift.up f) : ULift.{max u v} Prop))
  let π₂ := π ≫ HigherCat.discrete.map (↾fun _ => (ULift.up False : ULift.{max u v} Prop))
  have he : pullback.fst T j ≫ π₁ = pullback.fst T j ≫ π₂ := by
    refine HigherCat.discreteHomEquiv.injective (funext fun c => ?_)
    induction c with | _ y
    refine congrArg ULift.up (eq_false fun hy => ?_)
    have hy' := congrArg ULift.down ((hπ _).symm.trans hy)
    set z := (pullback.fst T j).app _ y
    obtain ⟨k, hk⟩ : ∃ k, (base x q).app _ z = (stdSimplex.obj₀Equiv.symm 0, k) := by
      refine ⟨((pullback.snd T j).app _ y).2, ?_⟩
      refine (congrArg (fun χ : pullback T j ⟶ Δ[0] ⊗ (Δ[1] ⊗ K) => (χ.app (op ⦋0⦌) y).2)
        pullback.condition).trans (Prod.ext ?_ rfl)
      exact show (const (stdSimplex.obj₀Equiv.symm 0) : K ⟶ Δ[1]).app _ _ = _ from
        InitialVertex.const_app_zero _ _
    obtain ⟨g, hg⟩ : ∃ g : x ⟶ nerveEquiv (q.app _ (stdSimplex.obj₀Equiv.symm 0, k)),
        edge x q z = ComposableArrows.mk₁ g :=
      exists_eq_mk₁ _ ((componentEdge (path x q) (ι₀_path x q) (ι₁_path x q) z).src_eq.trans
        (InitialVertex.const_app_zero _ _))
        (((componentEdge (path x q) (ι₀_path x q) (ι₁_path x q) z).tgt_eq.trans
          (congrArg (fun z => q.app (op ⦋0⦌) z) hk)).trans
            (Equiv.symm_apply_apply nerveEquiv _).symm)
    exact hno ⟨k, g, by rw [← htα]; exact (elt_comp_eq x q t hk hg).symm.trans hy'⟩
  have := HigherCat.discrete_kanComplex (ULift.{max u v} Prop)
  have h := congrArg (fun χ => χ.app (op ⦋0⦌) w)
    (eq_of_eqvGen_homotopy_discrete ((hw _).2 π₁ π₂ (he ▸ Relation.EqvGen.refl _)))
  have h' : (π.app _ w = ULift.up f) = False := congrArg ULift.down h
  exact h'.mp hwf

end Criterion

end SSet.CommaNerveCat
