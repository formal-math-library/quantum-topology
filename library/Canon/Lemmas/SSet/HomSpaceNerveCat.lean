import Canon.Lemmas.InfinityCat.Boundary
import Canon.Lemmas.SSet.HomSpaceNerve
import Mathlib.AlgebraicTopology.SimplicialSet.StdSimplexOne
import Mathlib.AlgebraicTopology.SimplicialSet.StrictSegal

/-!
# Mapping spaces of the nerve of a category

For vertices `x`, `y` of a simplicial set `X`, a map `Z ⟶ Map(x, y)` is the same as a map
`Δ¹ ⊗ Z ⟶ X` that is constant at `x` on `{0} × Z` and at `y` on `{1} × Z`
(`SSet.homSpaceCylinder`, `SSet.exists_homSpaceCylinder_eq`). An edge of `Map(x, y)` is a square
in `X` with degenerate sides at `x` and `y`; its two triangles compare the edges at its ends
(`SSet.exists_compStruct_of_homSpace_edge`).

For objects `x`, `y` of a category `D`, the mapping space `Map(x, y)` of the nerve of `D` is the
discrete simplicial set on the morphisms from `x` to `y`. The file proves this in the form in
which initial, terminal and zero vertices use it: the map from `Map(x, y)` to `Δ⁰` is a trivial
fibration exactly when there is exactly one morphism from `x` to `y`. The version for preorders
is in `Canon.Lemmas.SSet.HomSpaceNerve`.

## Main results

* `SSet.nerve_hom_ext_of_edges`: maps into the nerve of a category are determined by their
  values on edges.
* `SSet.nonempty_edge_of_trivialFibrations_toUnit`: a simplicial set whose map to `Δ⁰` is a
  trivial fibration has an edge between any two vertices.
* `SSet.isTerminalHomSpaceNerveOfUnique`: `Map(x, y)` is a point when there is exactly one
  morphism from `x` to `y`.
* `SSet.subsingleton_hom_of_trivialFibrations_toUnit_homSpace_nerve`: if `Map(x, y) ⟶ Δ⁰` is a
  trivial fibration, two morphisms from `x` to `y` are equal.
* `SSet.trivialFibrations_toUnit_homSpace_nerve_iff_unique`: the criterion.
-/

universe v u

namespace SSet

open CategoryTheory MonoidalCategory CartesianMonoidalCategory MonoidalClosed Limits Simplicial
open Opposite

section General

variable (X : SSet.{u}) (x y : X _⦋0⦌)

/-- The map from the mapping space `Map(x, y)` to the simplicial set `Fun(Δ¹, X)` of edges. -/
noncomputable def homSpacePaths : homSpace X x y ⟶ (ihom Δ[1]).obj X :=
  pullback.fst _ _

variable {X x y} {Z : SSet.{u}}

/-- Maps into `Map(x, y)` are determined by their composites to `Fun(Δ¹, X)`. -/
theorem homSpacePaths_hom_ext {k k' : Z ⟶ homSpace X x y}
    (h : k ≫ homSpacePaths X x y = k' ≫ homSpacePaths X x y) : k = k' :=
  pullback.hom_ext h (stdSimplex.isTerminalObj₀.hom_ext _ _)

/-- The map `Δ¹ ⊗ Z ⟶ X` of a map `Z ⟶ Map(x, y)`. -/
noncomputable def homSpaceCylinder (k : Z ⟶ homSpace X x y) : Δ[1] ⊗ Z ⟶ X :=
  uncurry (k ≫ homSpacePaths X x y)

theorem homSpaceCylinder_injective :
    Function.Injective (homSpaceCylinder : (Z ⟶ homSpace X x y) → _) := fun _ _ h =>
  homSpacePaths_hom_ext (uncurry_injective h)

theorem homSpaceCylinder_comp {Z' : SSet.{u}} (j : Z' ⟶ Z) (k : Z ⟶ homSpace X x y) :
    homSpaceCylinder (j ≫ k) = (Δ[1] ◁ j) ≫ homSpaceCylinder k := by
  unfold homSpaceCylinder
  rw [Category.assoc, uncurry_natural_left]

theorem homSpacePaths_ev_zero :
    homSpacePaths X x y ≫ lift (const (stdSimplex.obj₀Equiv.symm 0)) (𝟙 _) ≫
      (ihom.ev Δ[1]).app X = const x := by
  have h := pullback.condition
    (f := lift (lift (const (stdSimplex.obj₀Equiv.symm 0)) (𝟙 _) ≫ (ihom.ev Δ[1]).app X)
      (lift (const (stdSimplex.obj₀Equiv.symm 1)) (𝟙 _) ≫ (ihom.ev Δ[1]).app X))
    (g := lift (const (X := Δ[0]) x) (const y)) =≫ fst _ _
  rw [Category.assoc, Category.assoc, lift_fst, lift_fst, comp_const] at h
  exact h

theorem homSpacePaths_ev_one :
    homSpacePaths X x y ≫ lift (const (stdSimplex.obj₀Equiv.symm 1)) (𝟙 _) ≫
      (ihom.ev Δ[1]).app X = const y := by
  have h := pullback.condition
    (f := lift (lift (const (stdSimplex.obj₀Equiv.symm 0)) (𝟙 _) ≫ (ihom.ev Δ[1]).app X)
      (lift (const (stdSimplex.obj₀Equiv.symm 1)) (𝟙 _) ≫ (ihom.ev Δ[1]).app X))
    (g := lift (const (X := Δ[0]) x) (const y)) =≫ snd _ _
  rw [Category.assoc, Category.assoc, lift_snd, lift_snd, comp_const] at h
  exact h

/-- Restricting the uncurried form of `g : Z ⟶ Fun(Δ¹, X)` to the end `{v} × Z`. -/
theorem lift_const_uncurry (v : (Δ[1] : SSet.{u}) _⦋0⦌) (g : Z ⟶ (ihom Δ[1]).obj X) :
    lift (const v) (𝟙 Z) ≫ uncurry g = g ≫ lift (const v) (𝟙 _) ≫ (ihom.ev Δ[1]).app X := by
  rw [uncurry_eq, ← Category.assoc, ← Category.assoc]
  congr 1

/-- The cylinder of a map to `Map(x, y)` is constant at `x` on the end `{0} × Z`. -/
theorem lift_const_zero_homSpaceCylinder (k : Z ⟶ homSpace X x y) :
    lift (const (stdSimplex.obj₀Equiv.symm 0)) (𝟙 Z) ≫ homSpaceCylinder k = const x := by
  rw [homSpaceCylinder, lift_const_uncurry, Category.assoc, homSpacePaths_ev_zero, comp_const]

/-- The cylinder of a map to `Map(x, y)` is constant at `y` on the end `{1} × Z`. -/
theorem lift_const_one_homSpaceCylinder (k : Z ⟶ homSpace X x y) :
    lift (const (stdSimplex.obj₀Equiv.symm 1)) (𝟙 Z) ≫ homSpaceCylinder k = const y := by
  rw [homSpaceCylinder, lift_const_uncurry, Category.assoc, homSpacePaths_ev_one, comp_const]

/-- A map `Δ¹ ⊗ Z ⟶ X` that is constant at `x` on `{0} × Z` and at `y` on `{1} × Z` is the
cylinder of a map `Z ⟶ Map(x, y)`. -/
theorem exists_homSpaceCylinder_eq (h : Δ[1] ⊗ Z ⟶ X)
    (h0 : lift (const (stdSimplex.obj₀Equiv.symm 0)) (𝟙 Z) ≫ h = const x)
    (h1 : lift (const (stdSimplex.obj₀Equiv.symm 1)) (𝟙 Z) ≫ h = const y) :
    ∃ k : Z ⟶ homSpace X x y, homSpaceCylinder k = h := by
  refine ⟨pullback.lift (curry h) (stdSimplex.isTerminalObj₀.from Z) ?_, ?_⟩
  · apply CartesianMonoidalCategory.hom_ext
    · rw [Category.assoc, lift_fst, Category.assoc, lift_fst, comp_const,
        ← lift_const_uncurry, uncurry_curry, h0]
    · rw [Category.assoc, lift_snd, Category.assoc, lift_snd, comp_const,
        ← lift_const_uncurry, uncurry_curry, h1]
  · exact (congrArg uncurry (pullback.lift_fst _ _ _)).trans (uncurry_curry _)

/-- A constant map sends every edge to the degenerate edge at its value. -/
theorem const_app_edge (x : X _⦋0⦌) (z : Z _⦋1⦌) :
    (const x : Z ⟶ X).app (op ⦋1⦌) z = (Edge.id x).edge :=
  congrArg (fun φ : ⦋1⦌ ⟶ ⦋0⦌ => X.map φ.op x) (by ext i : 3; exact Subsingleton.elim (α := Fin 1) _ _)

/-- The cylinder of a map to `Map(x, y)` on an edge over the degenerate edge at `0`. -/
theorem homSpaceCylinder_app_zero (k : Z ⟶ homSpace X x y) (z : Z _⦋1⦌) :
    (homSpaceCylinder k).app (op ⦋1⦌) (stdSimplex.objMk₁ 2, z) = (Edge.id x).edge := by
  have h := congrArg (fun φ : Z ⟶ X => φ.app (op ⦋1⦌) z) (lift_const_zero_homSpaceCylinder k)
  rw [const_app_edge] at h
  refine Eq.trans (congrArg (fun t => (homSpaceCylinder k).app (op ⦋1⦌) (t, z)) ?_) h
  apply stdSimplex.ext
  intro i
  fin_cases i <;> rfl

/-- The cylinder of a map to `Map(x, y)` on an edge over the degenerate edge at `1`. -/
theorem homSpaceCylinder_app_one (k : Z ⟶ homSpace X x y) (z : Z _⦋1⦌) :
    (homSpaceCylinder k).app (op ⦋1⦌) (stdSimplex.objMk₁ 0, z) = (Edge.id y).edge := by
  have h := congrArg (fun φ : Z ⟶ X => φ.app (op ⦋1⦌) z) (lift_const_one_homSpaceCylinder k)
  rw [const_app_edge] at h
  refine Eq.trans (congrArg (fun t => (homSpaceCylinder k).app (op ⦋1⦌) (t, z)) ?_) h
  apply stdSimplex.ext
  intro i
  fin_cases i <;> rfl

/-- The cylinder of a map to `Map(x, y)` sends the vertices over `0` to `x` and those over `1`
to `y`. -/
theorem homSpaceCylinder_app_vertex (k : Z ⟶ homSpace X x y) (i : Fin 2) (z : Z _⦋0⦌) :
    (homSpaceCylinder k).app (op ⦋0⦌) (stdSimplex.obj₀Equiv.symm i, z) = if i = 0 then x else y := by
  fin_cases i
  · have h := congrArg (fun φ : Z ⟶ X => φ.app (op ⦋0⦌) z) (lift_const_zero_homSpaceCylinder k)
    exact h.trans (const_app_vertex x z)
  · have h := congrArg (fun φ : Z ⟶ X => φ.app (op ⦋0⦌) z) (lift_const_one_homSpaceCylinder k)
    exact h.trans (const_app_vertex y z)

/-- The two ends of the image, under the cylinder of a map to `Map(x, y)`, of an edge over the
nondegenerate edge of `Δ¹`: it runs from `x` to `y`. -/
theorem homSpaceCylinder_app_objMk₁_one_vertex (k : Z ⟶ homSpace X x y) (z : Z _⦋1⦌) (j : Fin 2) :
    X.map (SimplexCategory.const ⦋0⦌ ⦋1⦌ j).op
        ((homSpaceCylinder k).app (op ⦋1⦌) (stdSimplex.objMk₁ 1, z)) = if j = 0 then x else y := by
  have nat := NatTrans.naturality_apply (homSpaceCylinder k) (SimplexCategory.const ⦋0⦌ ⦋1⦌ j).op
    (show (Δ[1] ⊗ Z : SSet.{u}) _⦋1⦌ from (stdSimplex.objMk₁ 1, z))
  refine nat.symm.trans (Eq.trans ?_ (homSpaceCylinder_app_vertex k j
    (Z.map (SimplexCategory.const ⦋0⦌ ⦋1⦌ j).op z)))
  refine congrArg (fun t => (homSpaceCylinder k).app (op ⦋0⦌)
    (t, Z.map (SimplexCategory.const ⦋0⦌ ⦋1⦌ j).op z)) ?_
  apply stdSimplex.ext
  intro i
  fin_cases i; fin_cases j <;> rfl

/-- Naturality of a map out of a product, on a pair of simplices. -/
theorem app_pair_naturality {A B : SSet.{u}} (H : A ⊗ B ⟶ X) {n m : SimplexCategoryᵒᵖ}
    (φ : n ⟶ m) (a : A.obj n) (b : B.obj n) :
    X.map φ (H.app n (a, b)) = H.app m (A.map φ a, B.map φ b) :=
  (NatTrans.naturality_apply H φ (show (A ⊗ B : SSet.{u}).obj n from (a, b))).symm

/-- An edge of `Map(x, y)` gives a square in `X`: the edges of `X` at its two ends have the same
composite with the degenerate edges at `x` and at `y`, namely the diagonal of the square. -/
theorem exists_compStruct_of_homSpace_edge (d : (Δ[1] : SSet.{u}) ⟶ homSpace X x y)
    (E₀ E₁ : Edge x y)
    (h₀ : E₀.edge = (homSpaceCylinder d).app (op ⦋1⦌) (stdSimplex.objMk₁ 1, stdSimplex.objMk₁ 2))
    (h₁ : E₁.edge = (homSpaceCylinder d).app (op ⦋1⦌) (stdSimplex.objMk₁ 1, stdSimplex.objMk₁ 0)) :
    ∃ Dg : Edge x y, Nonempty (Edge.CompStruct (Edge.id x) E₁ Dg) ∧
      Nonempty (Edge.CompStruct E₀ (Edge.id y) Dg) := by
  have face : ∀ (i : Fin 3) (t e : (Δ[1] : SSet.{u}) _⦋2⦌),
      X.δ i ((homSpaceCylinder d).app (op ⦋2⦌) (t, e)) =
        (homSpaceCylinder d).app (op ⦋1⦌) ((Δ[1] : SSet.{u}).δ i t, (Δ[1] : SSet.{u}).δ i e) :=
    fun i t e => app_pair_naturality (homSpaceCylinder d) (SimplexCategory.δ i).op t e
  have face₁ : ∀ (i : Fin 2) (t e : (Δ[1] : SSet.{u}) _⦋1⦌),
      X.δ i ((homSpaceCylinder d).app (op ⦋1⦌) (t, e)) =
        (homSpaceCylinder d).app (op ⦋0⦌) ((Δ[1] : SSet.{u}).δ i t, (Δ[1] : SSet.{u}).δ i e) :=
    fun i t e => app_pair_naturality (homSpaceCylinder d) (SimplexCategory.δ i).op t e
  have P0 : (Δ[1] : SSet.{u}).δ 0 (stdSimplex.objMk₁ 2 : (Δ[1] : SSet.{u}) _⦋2⦌) =
      stdSimplex.objMk₁ 1 := stdSimplex.ext _ _ fun i => by fin_cases i <;> rfl
  have P1 : (Δ[1] : SSet.{u}).δ 1 (stdSimplex.objMk₁ 2 : (Δ[1] : SSet.{u}) _⦋2⦌) =
      stdSimplex.objMk₁ 1 := stdSimplex.ext _ _ fun i => by fin_cases i <;> rfl
  have P2 : (Δ[1] : SSet.{u}).δ 2 (stdSimplex.objMk₁ 2 : (Δ[1] : SSet.{u}) _⦋2⦌) =
      stdSimplex.objMk₁ 2 := stdSimplex.ext _ _ fun i => by fin_cases i <;> rfl
  have Q0 : (Δ[1] : SSet.{u}).δ 0 (stdSimplex.objMk₁ 1 : (Δ[1] : SSet.{u}) _⦋2⦌) =
      stdSimplex.objMk₁ 0 := stdSimplex.ext _ _ fun i => by fin_cases i <;> rfl
  have Q1 : (Δ[1] : SSet.{u}).δ 1 (stdSimplex.objMk₁ 1 : (Δ[1] : SSet.{u}) _⦋2⦌) =
      stdSimplex.objMk₁ 1 := stdSimplex.ext _ _ fun i => by fin_cases i <;> rfl
  have Q2 : (Δ[1] : SSet.{u}).δ 2 (stdSimplex.objMk₁ 1 : (Δ[1] : SSet.{u}) _⦋2⦌) =
      stdSimplex.objMk₁ 1 := stdSimplex.ext _ _ fun i => by fin_cases i <;> rfl
  have I0 : (Δ[1] : SSet.{u}).δ 0 (stdSimplex.objMk₁ 1 : (Δ[1] : SSet.{u}) _⦋1⦌) =
      stdSimplex.obj₀Equiv.symm 1 := stdSimplex.ext _ _ fun i => by fin_cases i; rfl
  have I1 : (Δ[1] : SSet.{u}).δ 1 (stdSimplex.objMk₁ 1 : (Δ[1] : SSet.{u}) _⦋1⦌) =
      stdSimplex.obj₀Equiv.symm 0 := stdSimplex.ext _ _ fun i => by fin_cases i; rfl
  refine ⟨Edge.mk ((homSpaceCylinder d).app (op ⦋1⦌) (stdSimplex.objMk₁ 1, stdSimplex.objMk₁ 1))
    ?_ ?_, ⟨Edge.CompStruct.mk ((homSpaceCylinder d).app (op ⦋2⦌)
      (stdSimplex.objMk₁ 2, stdSimplex.objMk₁ 1)) ?_ ?_ ?_⟩,
    ⟨Edge.CompStruct.mk ((homSpaceCylinder d).app (op ⦋2⦌)
      (stdSimplex.objMk₁ 1, stdSimplex.objMk₁ 2)) ?_ ?_ ?_⟩⟩
  · rw [face₁, I1]
    exact homSpaceCylinder_app_vertex d 0 _
  · rw [face₁, I0]
    exact homSpaceCylinder_app_vertex d 1 _
  · rw [face, P2, Q2]
    exact homSpaceCylinder_app_zero d _
  · rw [face, P0, Q0, h₁]
  · rw [face, P1, Q1]
    rfl
  · rw [face, Q2, P2, h₀]
  · rw [face, Q0, P0]
    exact homSpaceCylinder_app_one d _
  · rw [face, Q1, P1]
    rfl

/-- A simplicial set whose map to `Δ⁰` is a trivial fibration has an edge between any two of
its vertices. -/
theorem nonempty_edge_of_trivialFibrations_toUnit {K : SSet.{u}}
    (h : trivialFibrations (toUnit K)) (a b : K _⦋0⦌) : Nonempty (Edge a b) := by
  obtain ⟨σ, ha, hb⟩ := InfinityCat.exists_boundary_one a b
  obtain ⟨τ, hτ⟩ := (trivialFibrations_toUnit_iff_boundary K).1 h 1 σ
  have := (InfinityCat.boundary_one_extension_iff σ).1 ⟨τ, hτ⟩
  rwa [ha, hb] at this

/-- The cylinder of an edge `d` of `Map(x, y)`, over the end `v` of `d`, is the cylinder of the
vertex `k` of `d` at `v`. -/
theorem homSpaceCylinder_app_of_const_comp (d : (Δ[1] : SSet.{u}) ⟶ homSpace X x y)
    (k : (Δ[0] : SSet.{u}) ⟶ homSpace X x y) (v : (Δ[1] : SSet.{u}) _⦋0⦌) (hk : const v ≫ d = k)
    (E : (Δ[1] : SSet.{u}) ⟶ X) (hE : homSpaceCylinder k = fst _ _ ≫ E)
    (t : (Δ[1] : SSet.{u}) _⦋1⦌) :
    (homSpaceCylinder d).app (op ⦋1⦌)
      (t, (Δ[1] : SSet.{u}).map (SimplexCategory.const ⦋1⦌ ⦋0⦌ 0).op v) = E.app _ t := by
  have h := congrArg (fun φ : (Δ[1] ⊗ Δ[0] : SSet.{u}) ⟶ X => φ.app (op ⦋1⦌)
    (t, (Δ[0] : SSet.{u}).map (SimplexCategory.const ⦋1⦌ ⦋0⦌ 0).op (stdSimplex.obj₀Equiv.symm 0)))
    ((homSpaceCylinder_comp (const v) d).symm.trans ((congrArg homSpaceCylinder hk).trans hE))
  exact h

end General

section Nerve

variable {D : Type u} [Category.{v} D]

/-- Maps into the nerve of a category that agree on edges are equal: a simplex of the nerve is
determined by its spine. -/
theorem nerve_hom_ext_of_edges {Z : SSet.{max u v}} {f g : Z ⟶ nerve D}
    (h : ∀ z : Z _⦋1⦌, f.app _ z = g.app _ z) : f = g := by
  have h0 : ∀ z : Z _⦋0⦌, f.app _ z = g.app _ z := fun z => by
    have e := congrArg ((nerve D).map (SimplexCategory.const ⦋0⦌ ⦋1⦌ 0).op)
      (h (Z.map (SimplexCategory.const ⦋1⦌ ⦋0⦌ 0).op z))
    simp only [← NatTrans.naturality_apply, ← Functor.map_comp_apply, ← op_comp] at e
    rwa [show SimplexCategory.const ⦋0⦌ ⦋1⦌ 0 ≫ SimplexCategory.const ⦋1⦌ ⦋0⦌ 0 = 𝟙 _ from
      Subsingleton.elim _ _, op_id, Functor.map_id_apply] at e
  ext ⟨⟨n⟩⟩ : 3
  funext σ
  change f.app _ σ = g.app _ σ
  apply (Nerve.strictSegal D).spineInjective
  refine Path.ext (funext fun i => ?_) (funext fun i => ?_)
  · change ((nerve D).spine n _).vertex i = ((nerve D).spine n _).vertex i
    rw [spine_vertex, spine_vertex]
    have := h0 (Z.map (SimplexCategory.const ⦋0⦌ ⦋n⦌ i).op σ)
    simpa only [NatTrans.naturality_apply] using this
  · change ((nerve D).spine n _).arrow i = ((nerve D).spine n _).arrow i
    rw [spine_arrow, spine_arrow]
    have := h (Z.map (SimplexCategory.mkOfSucc i).op σ)
    simpa only [NatTrans.naturality_apply] using this

/-- Two edges of the nerve of a category from `x` to `y` are equal when there is at most one
morphism from `x` to `y`. -/
theorem nerve_edge_eq_of_subsingleton {x y : D} [Subsingleton (x ⟶ y)] {σ τ : (nerve D) _⦋1⦌}
    (hσ : ∀ j : Fin 2, (nerve D).map (SimplexCategory.const ⦋0⦌ ⦋1⦌ j).op σ =
      if j = 0 then nerveEquiv.symm x else nerveEquiv.symm y)
    (hτ : ∀ j : Fin 2, (nerve D).map (SimplexCategory.const ⦋0⦌ ⦋1⦌ j).op τ =
      if j = 0 then nerveEquiv.symm x else nerveEquiv.symm y) : σ = τ := by
  have hσ0 : ComposableArrows.left σ = x := congrArg (fun ρ : ComposableArrows D 0 => ρ.obj 0) (hσ 0)
  have hσ1 : ComposableArrows.right σ = y :=
    congrArg (fun ρ : ComposableArrows D 0 => ρ.obj 0) (hσ 1)
  have hτ0 : ComposableArrows.left τ = x := congrArg (fun ρ : ComposableArrows D 0 => ρ.obj 0) (hτ 0)
  have hτ1 : ComposableArrows.right τ = y :=
    congrArg (fun ρ : ComposableArrows D 0 => ρ.obj 0) (hτ 1)
  have : Subsingleton (ComposableArrows.left σ ⟶ ComposableArrows.right σ) := by
    rw [hσ0, hσ1]; infer_instance
  exact ComposableArrows.ext₁ (hσ0.trans hτ0.symm) (hσ1.trans hτ1.symm) (Subsingleton.elim _ _)

/-- In the nerve of a category, a map into `Map(x, y)` is unique when there is at most one
morphism from `x` to `y`. -/
theorem homSpace_nerve_hom_subsingleton {x y : D} [Subsingleton (x ⟶ y)] {Z : SSet.{max u v}}
    (k k' : Z ⟶ homSpace (nerve D) (nerveEquiv.symm x) (nerveEquiv.symm y)) : k = k' := by
  apply homSpaceCylinder_injective
  apply nerve_hom_ext_of_edges
  rintro ⟨t, e⟩
  obtain ⟨i, rfl⟩ := stdSimplex.objMk₁_surjective t
  fin_cases i
  · exact (homSpaceCylinder_app_one k e).trans (homSpaceCylinder_app_one k' e).symm
  · exact nerve_edge_eq_of_subsingleton (x := x) (y := y)
      (fun j => homSpaceCylinder_app_objMk₁_one_vertex k e j)
      (fun j => homSpaceCylinder_app_objMk₁_one_vertex k' e j)
  · exact (homSpaceCylinder_app_zero k e).trans (homSpaceCylinder_app_zero k' e).symm

/-- In the nerve of a category, the mapping space `Map(x, y)` is a point when there is exactly
one morphism from `x` to `y`. -/
noncomputable def isTerminalHomSpaceNerveOfUnique {x y : D} [Unique (x ⟶ y)] :
    IsTerminal (homSpace (nerve D) (nerveEquiv.symm x) (nerveEquiv.symm y)) :=
  IsTerminal.ofUniqueHom (fun Z => (exists_homSpaceCylinder_eq
      (fst _ Z ≫ yonedaEquiv.symm (nerve.edgeMk (default : x ⟶ y)).edge)
      (by rw [lift_fst_assoc, const_comp]; exact congrArg const (Edge.yonedaEquiv_symm_app_zero _))
      (by rw [lift_fst_assoc, const_comp]; exact congrArg const (Edge.yonedaEquiv_symm_app_one _))).choose)
    (fun _ _ => homSpace_nerve_hom_subsingleton _ _)

/-- In the nerve of a category, if the map from `Map(x, y)` to `Δ⁰` is a trivial fibration, then
any two morphisms from `x` to `y` are equal: an edge of `Map(x, y)` joining them is a commutative
square with identity sides. -/
theorem subsingleton_hom_of_trivialFibrations_toUnit_homSpace_nerve {x y : D}
    (h : trivialFibrations
      (toUnit (homSpace (nerve D) (nerveEquiv.symm x) (nerveEquiv.symm y)))) :
    Subsingleton (x ⟶ y) := by
  refine ⟨fun f g => ?_⟩
  have hv : ∀ φ : x ⟶ y, ∃ k : (Δ[0] : SSet.{max u v}) ⟶
      homSpace (nerve D) (nerveEquiv.symm x) (nerveEquiv.symm y),
      homSpaceCylinder k = fst _ _ ≫ yonedaEquiv.symm (nerve.edgeMk φ).edge := fun φ =>
    exists_homSpaceCylinder_eq _
      (by rw [lift_fst_assoc, const_comp]; exact congrArg const (Edge.yonedaEquiv_symm_app_zero _))
      (by rw [lift_fst_assoc, const_comp]; exact congrArg const (Edge.yonedaEquiv_symm_app_one _))
  obtain ⟨kf, hkf⟩ := hv f
  obtain ⟨kg, hkg⟩ := hv g
  obtain ⟨e⟩ := nonempty_edge_of_trivialFibrations_toUnit h (yonedaEquiv kf) (yonedaEquiv kg)
  have hd0 : const (stdSimplex.obj₀Equiv.symm 0) ≫ yonedaEquiv.symm e.edge = kf := by
    rw [const_comp]
    exact (congrArg const (Edge.yonedaEquiv_symm_app_zero e)).trans
      ((yonedaEquiv_symm_zero _).symm.trans (Equiv.symm_apply_apply _ _))
  have hd1 : const (stdSimplex.obj₀Equiv.symm 1) ≫ yonedaEquiv.symm e.edge = kg := by
    rw [const_comp]
    exact (congrArg const (Edge.yonedaEquiv_symm_app_one e)).trans
      ((yonedaEquiv_symm_zero _).symm.trans (Equiv.symm_apply_apply _ _))
  have hI : (stdSimplex.objMk₁ 1 : (Δ[1] : SSet.{max u v}) _⦋1⦌) = yonedaEquiv (𝟙 _) :=
    stdSimplex.ext _ _ fun i => by fin_cases i <;> rfl
  have hE : ∀ φ : x ⟶ y, (yonedaEquiv.symm (nerve.edgeMk φ).edge).app _
      (stdSimplex.objMk₁ 1 : (Δ[1] : SSet.{max u v}) _⦋1⦌) = (nerve.edgeMk φ).edge := fun φ => by
    rw [hI]; exact yonedaEquiv_symm_app_id _
  have h₀ := homSpaceCylinder_app_of_const_comp _ kf _ hd0 _ hkf (stdSimplex.objMk₁ 1)
  have h₁ := homSpaceCylinder_app_of_const_comp _ kg _ hd1 _ hkg (stdSimplex.objMk₁ 1)
  rw [hE] at h₀ h₁
  obtain ⟨Dg, ⟨cA⟩, ⟨cB⟩⟩ := exists_compStruct_of_homSpace_edge (yonedaEquiv.symm e.edge)
    (nerve.edgeMk f) (nerve.edgeMk g)
    (h₀.symm.trans (congrArg (fun t => (homSpaceCylinder (yonedaEquiv.symm e.edge)).app (op ⦋1⦌)
      (stdSimplex.objMk₁ 1, t)) (stdSimplex.ext _ _ fun i => by fin_cases i <;> rfl)))
    (h₁.symm.trans (congrArg (fun t => (homSpaceCylinder (yonedaEquiv.symm e.edge)).app (op ⦋1⦌)
      (stdSimplex.objMk₁ 1, t)) (stdSimplex.ext _ _ fun i => by fin_cases i <;> rfl)))
  have eA := nerve.homEquiv_comp cA
  have eB := nerve.homEquiv_comp cB
  rw [nerve.homEquiv_id, nerve.homEquiv_edgeMk] at eA eB
  exact ((Category.comp_id f).symm.trans eB).trans (eA.symm.trans (Category.id_comp g))

/-- In the nerve of a category `D`, the map from the mapping space `Map(x, y)` to `Δ⁰` is a
trivial fibration exactly when there is exactly one morphism from `x` to `y`. -/
theorem trivialFibrations_toUnit_homSpace_nerve_iff_unique (x y : D) :
    trivialFibrations (toUnit (homSpace (nerve D) (nerveEquiv.symm x) (nerveEquiv.symm y))) ↔
      Nonempty (Unique (x ⟶ y)) := by
  constructor
  · intro h
    obtain ⟨v⟩ := nonempty_hom_of_trivialFibrations_toUnit h
    obtain ⟨e⟩ := nonempty_edge_of_homSpace _ _ _ v
    have := subsingleton_hom_of_trivialFibrations_toUnit_homSpace_nerve h
    exact ⟨⟨⟨nerve.homEquiv e⟩, fun _ => Subsingleton.elim _ _⟩⟩
  · rintro ⟨_⟩
    exact trivialFibrations_toUnit_of_isTerminal_obj isTerminalHomSpaceNerveOfUnique

end Nerve

end SSet
