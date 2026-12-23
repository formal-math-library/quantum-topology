import Canon.Models.ChaoticNerve.Basic

universe u

noncomputable section

namespace SSet.ChaoticNerve

open CategoryTheory MonoidalCategory CartesianMonoidalCategory MonoidalClosed Limits Simplicial
  Opposite

/-- The endpoint `j` of an edge `e : Δ[1] ⟶ K`. -/
def endpt {K : SSet.{u}} (e : Δ[1] ⟶ K) (j : Fin 2) : K _⦋0⦌ :=
  e.app _ (stdSimplex.obj₀Equiv.symm j)

/-- H1: the nerve of a codiscrete category is chaotic. -/
def H_chaotic : Prop := ∀ S : Type u, IsChaotic (chaotic S)

/-- A product of chaotic simplicial sets is chaotic. -/
def H_tensor : Prop := ∀ A B : SSet.{u}, IsChaotic A → IsChaotic B → IsChaotic (A ⊗ B)

/-- H2: `Y^A` is chaotic when `Y` is. -/
def H_ihom : Prop := ∀ A Y : SSet.{u}, IsChaotic Y → IsChaotic ((ihom A).obj Y)

/-- H3: a pullback of chaotic simplicial sets is chaotic. -/
def H_pullback : Prop := ∀ {A B C : SSet.{u}} (f : A ⟶ C) (g : B ⟶ C),
  IsChaotic A → IsChaotic B → IsChaotic C → IsChaotic (pullback f g)

/-- H4: every vertex of a chaotic simplicial set is a zero object. -/
def H_zero : Prop := ∀ Y : SSet.{u}, IsChaotic Y → ∀ v : Y _⦋0⦌, IsZeroVertex Y v

/-- H5: every cocone in a chaotic simplicial set is a colimit cocone. -/
def H_coconeInitial : Prop := ∀ {K Y : SSet.{u}} (p : K ⟶ Y), IsChaotic Y →
  ∀ c : (coconeSpace p) _⦋0⦌, IsColimitCocone c

/-- H6: in a chaotic simplicial set there is a cocone under every diagram, with any apex. -/
def H_coconeApex : Prop := ∀ {K Y : SSet.{u}} (p : K ⟶ Y), IsChaotic Y →
  ∀ y : Y _⦋0⦌, ∃ c : (coconeSpace p) _⦋0⦌, coconeApex c = y

/-- Every cone in a chaotic simplicial set is a limit cone (dual of H5). -/
def H_coneTerminal : Prop := ∀ {K Y : SSet.{u}} (p : K ⟶ Y), IsChaotic Y →
  ∀ c : (coneSpace p) _⦋0⦌, IsLimitCone c

/-- In a chaotic simplicial set there is a cone over every diagram, with any apex (dual of H6). -/
def H_coneApex : Prop := ∀ {K Y : SSet.{u}} (p : K ⟶ Y), IsChaotic Y →
  ∀ y : Y _⦋0⦌, ∃ c : (coneSpace p) _⦋0⦌, coneApex c = y

/-- H7: every map into a chaotic simplicial set sends every cocone to a colimit. -/
def H_maps : Prop := ∀ {K X Y : SSet.{u}} (F : X ⟶ Y) (p : K ⟶ X) (c : (coconeSpace p) _⦋0⦌),
  IsChaotic Y → MapsToColimit F c

/-- The vertices of the two triangles of the naturality square of a cocone `c` along `e`, in any
simplicial set: triangle `0` is `(p e₀, apex, apex)`, triangle `1` is `(p e₀, p e₁, apex)`. -/
def H_coconeSquareVtx : Prop := ∀ {K X : SSet.{u}} {p : K ⟶ X} (c : (coconeSpace p) _⦋0⦌)
  (e : Δ[1] ⟶ K),
  (vtx (n := op ⦋2⦌) 0 (squareTriangle (coconeSquare c e) 0) = p.app _ (endpt e 0) ∧
    vtx (n := op ⦋2⦌) 1 (squareTriangle (coconeSquare c e) 0) = coconeApex c ∧
    vtx (n := op ⦋2⦌) 2 (squareTriangle (coconeSquare c e) 0) = coconeApex c) ∧
  (vtx (n := op ⦋2⦌) 0 (squareTriangle (coconeSquare c e) 1) = p.app _ (endpt e 0) ∧
    vtx (n := op ⦋2⦌) 1 (squareTriangle (coconeSquare c e) 1) = p.app _ (endpt e 1) ∧
    vtx (n := op ⦋2⦌) 2 (squareTriangle (coconeSquare c e) 1) = coconeApex c)

/-- The vertices of the two triangles of the naturality square of a cone `c` along `e`, in any
simplicial set: triangle `0` is `(apex, p e₀, p e₁)`, triangle `1` is `(apex, apex, p e₁)`. -/
def H_coneSquareVtx : Prop := ∀ {K X : SSet.{u}} {p : K ⟶ X} (c : (coneSpace p) _⦋0⦌)
  (e : Δ[1] ⟶ K),
  (vtx (n := op ⦋2⦌) 0 (squareTriangle (coneSquare c e) 0) = coneApex c ∧
    vtx (n := op ⦋2⦌) 1 (squareTriangle (coneSquare c e) 0) = p.app _ (endpt e 0) ∧
    vtx (n := op ⦋2⦌) 2 (squareTriangle (coneSquare c e) 0) = p.app _ (endpt e 1)) ∧
  (vtx (n := op ⦋2⦌) 0 (squareTriangle (coneSquare c e) 1) = coneApex c ∧
    vtx (n := op ⦋2⦌) 1 (squareTriangle (coneSquare c e) 1) = coneApex c ∧
    vtx (n := op ⦋2⦌) 2 (squareTriangle (coneSquare c e) 1) = p.app _ (endpt e 1))

/-- H8: every square in a chaotic simplicial set is a pullback square. -/
def H_pullbackSq : Prop := ∀ {Y : SSet.{u}}, IsChaotic Y →
  ∀ ⦃x'' x y'' y : Y _⦋0⦌⦄ ⦃f'' : Edge x'' y''⦄ ⦃g : Edge y'' y⦄ ⦃g'' : Edge x'' x⦄ ⦃f : Edge x y⦄
    ⦃h : Edge x'' y⦄ (τ₁ : Edge.CompStruct f'' g h) (τ₂ : Edge.CompStruct g'' f h),
    IsPullbackSquare τ₁ τ₂

/-- H9: every square in a chaotic simplicial set is a pushout square. -/
def H_pushoutSq : Prop := ∀ {Y : SSet.{u}}, IsChaotic Y →
  ∀ ⦃x'' x y'' y : Y _⦋0⦌⦄ ⦃f'' : Edge x'' y''⦄ ⦃g : Edge y'' y⦄ ⦃g'' : Edge x'' x⦄ ⦃f : Edge x y⦄
    ⦃h : Edge x'' y⦄ (τ₁ : Edge.CompStruct f'' g h) (τ₂ : Edge.CompStruct g'' f h),
    IsPushoutSquare τ₁ τ₂

/-- H10: the core of a chaotic simplicial set is all of it. -/
def H_core : Prop := ∀ Z : SSet.{u}, IsChaotic Z → coherentCore Z = ⊤

/-- H11: in a chaotic simplicial set, the edge with given endpoints is unique. The edge itself is
built directly, for the chaotic nerve and its exponentials, in `ihomEdge` (`Edge.lean`); no edge is
taken from an existence statement. -/
def H_edge : Prop := ∀ Z : SSet.{u}, IsChaotic Z → ∀ σ τ : Z _⦋1⦌,
  Z.δ 1 σ = Z.δ 1 τ → Z.δ 0 σ = Z.δ 0 τ → σ = τ

/-- TARGET 1a: `N(Codiscrete S)`, `S` inhabited, is a stable ∞-category (a model of the zero
category which is not terminal when `S` has two points). -/
theorem isStableCategory_chaotic (h1 : H_chaotic.{u}) (h4 : H_zero.{u}) (h8 : H_pullbackSq.{u})
    (h9 : H_pushoutSq.{u}) {S : Type u} (s : S) : IsStableCategory (chaotic S) where
  quasicategory := inferInstance
  exists_zero := ⟨pt s, h4 _ (h1 S) _⟩
  exists_fiber := fun ⦃x _⦄ f => ⟨x, x, .id x, f, .id x, f, .idComp f, .idComp f,
    h4 _ (h1 S) _, h8 (h1 S) _ _⟩
  exists_cofiber := fun ⦃x'' x⦄ g'' => ⟨x'', x, .id x'', g'', .id x, g'', .idComp g'',
    .compId g'', h4 _ (h1 S) _, h9 (h1 S) _ _⟩
  pullback_iff_pushout := fun ⦃_ _ _ _⦄ ⦃_ _ _ _ _⦄ τ₁ τ₂ _ =>
    iff_of_true (h8 (h1 S) τ₁ τ₂) (h9 (h1 S) τ₁ τ₂)

/-- H1 holds. -/
theorem h_chaotic : H_chaotic.{u} := isChaotic_chaotic

end SSet.ChaoticNerve
