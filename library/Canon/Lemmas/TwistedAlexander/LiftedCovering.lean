/-
The lifted singular simplices of a pointed space are the singular simplices of its simply
connected covering space, compatibly with the deck transformations.
-/
import Canon.Lemmas.TwistedAlexander.LiftedChains
import Mathlib.Topology.Homotopy.Lifting
import Mathlib.Topology.Algebra.Module.LocallyConvex

/-!
# Lifted simplices and simply connected covering spaces

`Canon.Lemmas.TwistedAlexander.LiftedChains` takes the pairs of a singular simplex `σ` of `X`
and a path class from the base point to the vertex `0` of `σ` as the singular simplices of the
universal cover of `X`, without a topology on the cover.  This file shows that the construction
gives what it should whenever `X` has a universal covering space.

Let `p : E → X` be a covering map with `E` simply connected, and `e₀ : E`.

* `LiftedSimplex.ofSingular hp e₀ τ` is the lifted simplex `(p ∘ τ, [p ∘ γ])` of a singular
  simplex `τ` of `E`, where `γ` is a path of `E` from `e₀` to the vertex `0` of `τ`; its class
  `imageClass hp e₀ e` does not depend on `γ` (`imageClass_eq`).
* `singularEquivLiftedSimplex cov e₀ n` is the resulting bijection from the singular
  `n`-simplices of `E` onto the lifted `n`-simplices of `(X, p e₀)`; it commutes with the
  simplicial operators (`singularEquivLiftedSimplex_map`), so that the singular simplicial set
  of `E` is isomorphic to the simplicial set of lifted simplices
  (`singularIsoLiftedSimplices`).
* If `φ` is a continuous self-map of `E` over `X`, then the lifted simplex of `φ ∘ τ` is the
  image of the lifted simplex of `τ` under the deck transformation of the loop class
  `fibreClass hp e₀ (φ e₀)`, the class of the image of a path from `φ e₀` to `e₀`
  (`LiftedSimplex.ofSingular_comp`).
* If `p` is a quotient covering map for the action of a group `G` on `E`
  (`IsQuotientCoveringMap`), then `g ↦ fibreClass _ e₀ (g • e₀)` is an isomorphism
  `deckEquiv hq e₀ : G ≃* FundamentalGroup X (p e₀)`, and the bijection above is equivariant
  along it (`LiftedSimplex.ofSingular_smul`).

With Mathlib's product of the fundamental group, `g * h` is the class of `h` followed by `g`;
the loop class of a deck transformation `φ` is the class of the image of a path from `φ e₀`
to `e₀` (not from `e₀` to `φ e₀`), which makes `deckEquiv` a homomorphism for that product.
-/

universe u

open CategoryTheory Simplicial Opposite

noncomputable section

namespace AlgebraicTopology

variable {E X : Type u} [TopologicalSpace E] [TopologicalSpace X] {p : E → X}

/-! ### Transport of path classes -/

/-- The image of a path class under a map that agrees pointwise with another map is the
transport of its image under the other map. -/
lemma quotient_map_eq_cast {A : Type*} [TopologicalSpace A] (f g : C(A, X))
    (h : ∀ a, f a = g a) {a b : A} (c : Path.Homotopic.Quotient a b) :
    c.map f = (c.map g).cast (h a) (h b) := by
  obtain rfl : f = g := ContinuousMap.ext h
  exact (Path.Homotopic.Quotient.cast_rfl_rfl _).symm

/-- Transporting the second of two composable path classes along an equality of the middle
point is the same as transporting the first one. -/
lemma quotient_trans_cast {x y y' z z' : X} (a : Path.Homotopic.Quotient x y')
    (b : Path.Homotopic.Quotient y z) (hy : y' = y) (hz : z' = z) :
    a.trans (b.cast hy hz) = ((a.cast rfl hy.symm).trans b).cast rfl hz := by
  subst hy hz
  simp

/-- The inverse of a transported path class is the transport of the inverse. -/
lemma quotient_symm_cast {x y x' y' : X} (c : Path.Homotopic.Quotient x y) (hx : x' = x)
    (hy : y' = y) : (c.cast hx hy).symm = c.symm.cast hy hx := by
  subst hx hy
  simp

/-- A simplicial operator acts on a singular simplex by composition with its affine map. -/
lemma toSSetObjEquiv_obj_map {n m : SimplexCategoryᵒᵖ} (f : n ⟶ m)
    (τ : (TopCat.toSSet.obj (TopCat.of E)).obj n) :
    (TopCat.of E).toSSetObjEquiv m ((TopCat.toSSet.obj (TopCat.of E)).map f τ) =
      ((TopCat.of E).toSSetObjEquiv n τ).comp
        ⟨stdSimplex.map f.unop.toOrderHom, stdSimplex.continuous_map _⟩ :=
  rfl

variable [SimplyConnectedSpace E]

/-! ### The image of the path class between two points of a simply connected space -/

/-- The path class of `X` from `p e₀` to `p e` that is the image under `p` of the paths of the
simply connected space `E` from `e₀` to `e`.  Any path of `E` from `e₀` to `e` may be used
(`imageClass_eq`). -/
def imageClass (hp : Continuous p) (e₀ e : E) : Path.Homotopic.Quotient (p e₀) (p e) :=
  (Path.Homotopic.Quotient.mk (PathConnectedSpace.somePath e₀ e)).map ⟨p, hp⟩

/-- `imageClass hp e₀ e` is the image of every path class of `E` from `e₀` to `e`. -/
lemma imageClass_eq (hp : Continuous p) {e₀ e : E} (c : Path.Homotopic.Quotient e₀ e) :
    imageClass hp e₀ e = c.map ⟨p, hp⟩ :=
  congrArg (fun c => Path.Homotopic.Quotient.map c ⟨p, hp⟩) (Subsingleton.elim _ _)

/-- The image of the path class from a point to itself is the constant class. -/
lemma imageClass_self (hp : Continuous p) (e : E) :
    imageClass hp e e = Path.Homotopic.Quotient.refl (p e) := by
  rw [imageClass_eq hp (Path.Homotopic.Quotient.refl e)]
  rfl

/-- The images of the path classes from `e₀` to `e₁` and from `e₁` to `e₂` concatenate to the
image of the path class from `e₀` to `e₂`. -/
lemma imageClass_trans (hp : Continuous p) (e₀ e₁ e₂ : E) :
    (imageClass hp e₀ e₁).trans (imageClass hp e₁ e₂) = imageClass hp e₀ e₂ := by
  rw [imageClass_eq hp (Path.Homotopic.Quotient.mk (PathConnectedSpace.somePath e₀ e₁)),
    imageClass_eq hp (Path.Homotopic.Quotient.mk (PathConnectedSpace.somePath e₁ e₂)),
    imageClass_eq hp (Path.Homotopic.Quotient.mk
      ((PathConnectedSpace.somePath e₀ e₁).trans (PathConnectedSpace.somePath e₁ e₂))),
    ← Path.Homotopic.Quotient.mk_map, ← Path.Homotopic.Quotient.mk_map,
    ← Path.Homotopic.Quotient.mk_map, ← Path.Homotopic.Quotient.mk_trans]
  congr 1
  exact (Path.map_trans _ _ _).symm

/-- The inverse of the image of the path class from `e₀` to `e` is the image of the path class
from `e` to `e₀`. -/
lemma imageClass_symm (hp : Continuous p) (e₀ e : E) :
    (imageClass hp e₀ e).symm = imageClass hp e e₀ := by
  rw [imageClass_eq hp (Path.Homotopic.Quotient.mk (PathConnectedSpace.somePath e e₀).symm),
    imageClass_eq hp (Path.Homotopic.Quotient.mk (PathConnectedSpace.somePath e e₀)),
    ← Path.Homotopic.Quotient.mk_map, ← Path.Homotopic.Quotient.mk_map,
    ← Path.Homotopic.Quotient.mk_symm]
  congr 1
  ext t
  simp

/-- `imageClass` transported along an equality of starting points. -/
lemma imageClass_congr (hp : Continuous p) {a a' : E} (h : a = a') (b : E) :
    imageClass hp a b = (imageClass hp a' b).cast (congrArg p h) rfl := by
  subst h
  exact (Path.Homotopic.Quotient.cast_rfl_rfl _).symm

/-- A continuous self-map of `E` over `X` preserves the images of the path classes of `E`. -/
lemma imageClass_apply_apply (hp : Continuous p) (φ : C(E, E)) (hφ : ∀ e, p (φ e) = p e)
    (a b : E) : imageClass hp (φ a) (φ b) = (imageClass hp a b).cast (hφ a) (hφ b) := by
  rw [imageClass_eq hp ((Path.Homotopic.Quotient.mk (PathConnectedSpace.somePath a b)).map φ),
    ← Path.Homotopic.Quotient.map_comp]
  exact quotient_map_eq_cast ((⟨p, hp⟩ : C(E, X)).comp φ) ⟨p, hp⟩ hφ _

/-- A path class of `X` from `p e₀` to `p e` whose lift at `e₀` ends at `e` is the image of the
path class of `E` from `e₀` to `e`. -/
lemma imageClass_eq_of_monodromy (cov : IsCoveringMap p) (e₀ e : E)
    (c : Path.Homotopic.Quotient (p e₀) (p e)) (h : (cov.monodromy c ⟨e₀, rfl⟩ : E) = e) :
    imageClass cov.continuous e₀ e = c := by
  rw [imageClass_eq cov.continuous ((cov.liftPathQuotient c ⟨e₀, rfl⟩).cast rfl h.symm),
    Path.Homotopic.Quotient.map_cast, cov.map_liftPathQuotient]
  exact (Path.Homotopic.Quotient.cast_cast c _ _ _ _).trans
    (Path.Homotopic.Quotient.cast_rfl_rfl c)

/-! ### Singular simplices of the covering space as lifted simplices -/

namespace LiftedSimplex

/-- The lifted simplex of a singular simplex `τ` of the simply connected space `E` over `X`: the
simplex `p ∘ τ` of `X` together with the image of the path class of `E` from `e₀` to the vertex
`0` of `τ`. -/
def ofSingular (hp : Continuous p) (e₀ : E) {n : SimplexCategoryᵒᵖ}
    (τ : C(stdSimplex ℝ (Fin (n.unop.len + 1)), E)) : LiftedSimplex X (p e₀) n :=
  ⟨((TopCat.of X).toSSetObjEquiv n).symm ((⟨p, hp⟩ : C(E, X)).comp τ),
    imageClass hp e₀ (τ (stdSimplex.vertex 0))⟩

/-- The simplex of `X` under the lifted simplex of `τ` is `p ∘ τ`. -/
lemma ofSingular_simplex (hp : Continuous p) (e₀ : E) {n : SimplexCategoryᵒᵖ}
    (τ : C(stdSimplex ℝ (Fin (n.unop.len + 1)), E)) :
    (ofSingular hp e₀ τ).simplex =
      ((TopCat.of X).toSSetObjEquiv n).symm ((⟨p, hp⟩ : C(E, X)).comp τ) :=
  rfl

/-- The path class of the lifted simplex of `τ` is the image of the path class of `E` from `e₀`
to the vertex `0` of `τ`. -/
lemma ofSingular_lift (hp : Continuous p) (e₀ : E) {n : SimplexCategoryᵒᵖ}
    (τ : C(stdSimplex ℝ (Fin (n.unop.len + 1)), E)) :
    (ofSingular hp e₀ τ).lift = imageClass hp e₀ (τ (stdSimplex.vertex 0)) :=
  rfl

/-- The simplicial operators on lifted simplices are the simplicial operators on the singular
simplices of `E`. -/
lemma map_ofSingular (hp : Continuous p) (e₀ : E) {n m : SimplexCategoryᵒᵖ}
    (f : n ⟶ m) (τ : C(stdSimplex ℝ (Fin (n.unop.len + 1)), E)) :
    map f (ofSingular hp e₀ τ) =
      ofSingular hp e₀
        (τ.comp ⟨stdSimplex.map f.unop.toOrderHom, stdSimplex.continuous_map _⟩) := by
  refine ext' rfl ?_
  change (imageClass hp e₀ (τ (stdSimplex.vertex 0))).trans
      (edgeClass ((⟨p, hp⟩ : C(E, X)).comp τ) (stdSimplex.vertex 0)
        (stdSimplex.map f.unop.toOrderHom (stdSimplex.vertex 0))) =
    (imageClass hp e₀ (τ (stdSimplex.map f.unop.toOrderHom (stdSimplex.vertex 0)))).cast rfl rfl
  rw [Path.Homotopic.Quotient.cast_rfl_rfl,
    edgeClass_eq _ (PathConnectedSpace.somePath (stdSimplex.vertex 0)
      (stdSimplex.map f.unop.toOrderHom (stdSimplex.vertex 0))),
    ← imageClass_trans hp e₀ (τ (stdSimplex.vertex 0))
      (τ (stdSimplex.map f.unop.toOrderHom (stdSimplex.vertex 0)))]
  congr 1
  rw [imageClass_eq hp (Path.Homotopic.Quotient.mk ((PathConnectedSpace.somePath
    (stdSimplex.vertex 0) (stdSimplex.map f.unop.toOrderHom (stdSimplex.vertex 0))).map
      τ.continuous))]
  rfl

/-- The point of `E` at which a lifted simplex of `(X, p e₀)` starts: the end point of the lift
to `E`, starting at `e₀`, of its path class. -/
def startPoint (cov : IsCoveringMap p) (e₀ : E) {n : SimplexCategoryᵒᵖ}
    (s : LiftedSimplex X (p e₀) n) : E :=
  (cov.monodromy s.lift ⟨e₀, rfl⟩ : E)

/-- The lifted simplex of `τ` starts at the vertex `0` of `τ`. -/
lemma startPoint_ofSingular (cov : IsCoveringMap p) (e₀ : E) {n : SimplexCategoryᵒᵖ}
    (τ : C(stdSimplex ℝ (Fin (n.unop.len + 1)), E)) :
    (ofSingular cov.continuous e₀ τ).startPoint cov e₀ = τ (stdSimplex.vertex 0) :=
  congrArg Subtype.val (cov.monodromy_map
    (Path.Homotopic.Quotient.mk (PathConnectedSpace.somePath e₀ (τ (stdSimplex.vertex 0)))))

/-- Singular simplices of a simply connected covering space with the same lifted simplex are
equal. -/
theorem ofSingular_injective (cov : IsCoveringMap p) (e₀ : E) (n : SimplexCategoryᵒᵖ) :
    Function.Injective (ofSingular (n := n) cov.continuous e₀) := by
  intro τ τ' h
  have : ContractibleSpace (stdSimplex ℝ (Fin (n.unop.len + 1))) :=
    (convex_stdSimplex ℝ (Fin (n.unop.len + 1))).contractibleSpace ⟨_, single_mem_stdSimplex ℝ 0⟩
  have h0 : τ (stdSimplex.vertex 0) = τ' (stdSimplex.vertex 0) := by
    rw [← startPoint_ofSingular cov e₀ τ, ← startPoint_ofSingular cov e₀ τ', h]
  have hp : (⟨p, cov.continuous⟩ : C(E, X)).comp τ = (⟨p, cov.continuous⟩ : C(E, X)).comp τ' :=
    ((TopCat.of X).toSSetObjEquiv n).symm.injective (congrArg LiftedSimplex.simplex h)
  exact DFunLike.coe_injective (cov.eq_of_comp_eq τ.continuous τ'.continuous
    (congrArg DFunLike.coe hp) (stdSimplex.vertex 0) h0)

/-- Every lifted simplex of `(X, p e₀)` is the lifted simplex of a singular simplex of the
simply connected covering space `E`. -/
theorem ofSingular_surjective (cov : IsCoveringMap p) (e₀ : E) (n : SimplexCategoryᵒᵖ) :
    Function.Surjective (ofSingular (n := n) cov.continuous e₀) := by
  rintro ⟨σ, c⟩
  have : ContractibleSpace (stdSimplex ℝ (Fin (n.unop.len + 1))) :=
    (convex_stdSimplex ℝ (Fin (n.unop.len + 1))).contractibleSpace ⟨_, single_mem_stdSimplex ℝ 0⟩
  have : LocallyPathConnectedSpace (stdSimplex ℝ (Fin (n.unop.len + 1))) :=
    (convex_stdSimplex ℝ (Fin (n.unop.len + 1))).locallyPathConnectedSpace
  obtain ⟨F, ⟨hF0, hF⟩, -⟩ := cov.existsUnique_continuousMap_lifts
    ((TopCat.of X).toSSetObjEquiv n σ) (stdSimplex.vertex 0) (cov.monodromy c ⟨e₀, rfl⟩ : E)
    (cov.monodromy c ⟨e₀, rfl⟩).2
  refine ⟨F, ?_⟩
  have hσ : σ =
      ((TopCat.of X).toSSetObjEquiv n).symm ((⟨p, cov.continuous⟩ : C(E, X)).comp F) := by
    rw [Equiv.eq_symm_apply]
    exact (ContinuousMap.ext fun z => congrFun hF z).symm
  subst hσ
  exact congrArg (Sigma.mk _)
    (imageClass_eq_of_monodromy cov e₀ (F (stdSimplex.vertex 0)) c hF0.symm)

end LiftedSimplex

/-- **The singular simplices of a simply connected covering space of `X` are the lifted
simplices of `X`.**  For a covering map `p : E → X` with `E` simply connected, the bijection
from the singular `n`-simplices of `E` onto the lifted `n`-simplices of `(X, p e₀)` that sends
`τ` to `p ∘ τ` with the image of the path class from `e₀` to the vertex `0` of `τ`. -/
def singularEquivLiftedSimplex (cov : IsCoveringMap p) (e₀ : E) (n : SimplexCategoryᵒᵖ) :
    (TopCat.toSSet.obj (TopCat.of E)).obj n ≃ LiftedSimplex X (p e₀) n :=
  ((TopCat.of E).toSSetObjEquiv n).trans (Equiv.ofBijective _
    ⟨LiftedSimplex.ofSingular_injective cov e₀ n, LiftedSimplex.ofSingular_surjective cov e₀ n⟩)

/-- The value of `singularEquivLiftedSimplex`. -/
lemma singularEquivLiftedSimplex_apply (cov : IsCoveringMap p) (e₀ : E) (n : SimplexCategoryᵒᵖ)
    (τ : (TopCat.toSSet.obj (TopCat.of E)).obj n) :
    singularEquivLiftedSimplex cov e₀ n τ =
      LiftedSimplex.ofSingular cov.continuous e₀ ((TopCat.of E).toSSetObjEquiv n τ) :=
  rfl

/-- The bijections `singularEquivLiftedSimplex` commute with the simplicial operators. -/
lemma singularEquivLiftedSimplex_map (cov : IsCoveringMap p) (e₀ : E) {n m : SimplexCategoryᵒᵖ}
    (f : n ⟶ m) (τ : (TopCat.toSSet.obj (TopCat.of E)).obj n) :
    singularEquivLiftedSimplex cov e₀ m ((TopCat.toSSet.obj (TopCat.of E)).map f τ) =
      LiftedSimplex.map f (singularEquivLiftedSimplex cov e₀ n τ) := by
  rw [singularEquivLiftedSimplex_apply, singularEquivLiftedSimplex_apply,
    LiftedSimplex.map_ofSingular, toSSetObjEquiv_obj_map]

/-- **The singular simplicial set of a simply connected covering space of `X` is the simplicial
set of lifted simplices of `X`**, the simplicial set under `liftedSimplicesAction`. -/
def singularIsoLiftedSimplices (cov : IsCoveringMap p) (e₀ : E) :
    TopCat.toSSet.obj (TopCat.of E) ≅
      ((SimplicialObject.whiskering _ _).obj
        (Action.forget (Type u) (FundamentalGroup X (p e₀)))).obj
          (liftedSimplicesAction X (p e₀)) :=
  NatIso.ofComponents (fun n => (singularEquivLiftedSimplex cov e₀ n).toIso) (fun f =>
    ConcreteCategory.hom_ext _ _ fun τ => singularEquivLiftedSimplex_map cov e₀ f τ)

/-! ### Deck transformations -/

/-- The loop class at `p e₀` of the image under `p` of the paths of `E` from a point `e₁` of
the fibre of `e₀` to `e₀`. -/
def fibreClass (hp : Continuous p) (e₀ e₁ : E) (h : p e₁ = p e₀) : FundamentalGroup X (p e₀) :=
  FundamentalGroup.fromPath ((imageClass hp e₁ e₀).cast h.symm rfl)

/-- The inverse of `fibreClass hp e₀ e₁` is the class of the image of the paths from `e₀` to
`e₁`. -/
lemma fibreClass_inv (hp : Continuous p) (e₀ e₁ : E) (h : p e₁ = p e₀) :
    (fibreClass hp e₀ e₁ h)⁻¹ =
      FundamentalGroup.fromPath ((imageClass hp e₀ e₁).cast rfl h.symm) := by
  change ((imageClass hp e₁ e₀).cast h.symm rfl).symm = _
  rw [quotient_symm_cast, imageClass_symm]

/-- The lift at `e₁` of the loop class `fibreClass hp e₀ e₁` ends at `e₀`. -/
lemma monodromy_fibreClass (cov : IsCoveringMap p) (e₀ e₁ : E) (h : p e₁ = p e₀) :
    cov.monodromy (FundamentalGroup.toPath (fibreClass cov.continuous e₀ e₁ h)) ⟨e₁, h⟩ =
      ⟨e₀, rfl⟩ := by
  refine cov.monodromy_eq_of_map_eq
    (Path.Homotopic.Quotient.mk (PathConnectedSpace.somePath e₁ e₀)) ?_
  exact ((Path.Homotopic.Quotient.cast_cast _ _ _ _ _).trans
    (Path.Homotopic.Quotient.cast_rfl_rfl _)).symm

/-- **Deck transformations act on lifted simplices through the fundamental group.**  Let `φ` be
a continuous self-map of the simply connected space `E` over `X`.  Then the lifted simplex of
`φ ∘ τ` is the image of the lifted simplex of `τ` under the deck transformation of the loop
class `fibreClass hp e₀ (φ e₀)`, the class of the image of the paths from `φ e₀` to `e₀`. -/
theorem LiftedSimplex.ofSingular_comp (hp : Continuous p) (e₀ : E) (φ : C(E, E))
    (hφ : ∀ e, p (φ e) = p e) {n : SimplexCategoryᵒᵖ}
    (τ : C(stdSimplex ℝ (Fin (n.unop.len + 1)), E)) :
    LiftedSimplex.ofSingular hp e₀ (φ.comp τ) =
      fibreClass hp e₀ (φ e₀) (hφ e₀) • LiftedSimplex.ofSingular hp e₀ τ := by
  have hσ : (⟨p, hp⟩ : C(E, X)).comp (φ.comp τ) = (⟨p, hp⟩ : C(E, X)).comp τ :=
    ContinuousMap.ext fun z => hφ (τ z)
  refine LiftedSimplex.ext' (congrArg ((TopCat.of X).toSSetObjEquiv n).symm hσ) ?_
  change imageClass hp e₀ (φ (τ (stdSimplex.vertex 0))) =
    (((imageClass hp (φ e₀) e₀).cast (hφ e₀).symm rfl).symm.trans
      (imageClass hp e₀ (τ (stdSimplex.vertex 0)))).cast rfl _
  rw [← imageClass_trans hp e₀ (φ e₀) (φ (τ (stdSimplex.vertex 0))),
    imageClass_apply_apply hp φ hφ, quotient_trans_cast, quotient_symm_cast, imageClass_symm]

section Quotient

variable {G : Type*} [Group G] [MulAction G E]

/-- For a quotient covering map `p : E → X` for the action of `G` on the simply connected space
`E`, the lift at `e₀` of the loop class `fibreClass _ e₀ (g • e₀)` ends at `g⁻¹ • e₀`. -/
lemma monodromy_fibreClass_smul (hq : IsQuotientCoveringMap p G) (e₀ : E) (g : G) :
    hq.isCoveringMap.monodromy (FundamentalGroup.toPath
        (fibreClass hq.continuous e₀ (g • e₀) (hq.map_smul g))) ⟨e₀, rfl⟩ =
      ⟨g⁻¹ • e₀, hq.map_smul g⁻¹⟩ := by
  refine hq.isCoveringMap.monodromy_eq_of_map_eq
    (Path.Homotopic.Quotient.mk (PathConnectedSpace.somePath e₀ (g⁻¹ • e₀))) ?_
  have key : imageClass hq.continuous (g⁻¹ • g • e₀) (g⁻¹ • e₀) =
      (imageClass hq.continuous (g • e₀) e₀).cast (hq.map_smul g⁻¹) (hq.map_smul g⁻¹) :=
    imageClass_apply_apply hq.continuous
      ⟨(g⁻¹ • ·), hq.toContinuousConstSMul.continuous_const_smul g⁻¹⟩
      (fun e => hq.map_smul g⁻¹) (g • e₀) e₀
  change imageClass hq.continuous e₀ (g⁻¹ • e₀) = _
  rw [imageClass_congr hq.continuous (inv_smul_smul g e₀).symm, key]
  exact (Path.Homotopic.Quotient.cast_cast _ _ _ _ _).trans
    (Path.Homotopic.Quotient.cast_cast _ _ _ _ _).symm

/-- **The deck group of a simply connected covering space is the fundamental group.**  For a
quotient covering map `p : E → X` for the action of a group `G` on the simply connected space
`E`, the isomorphism from `G` to the fundamental group of `X` at `p e₀` that sends `g` to the
class of the image of the paths from `g • e₀` to `e₀` (`deckEquiv_apply`): Mathlib's
`IsQuotientCoveringMap.fundamentalGroupEquiv` composed with the inversion of `G`. -/
def deckEquiv (hq : IsQuotientCoveringMap p G) (e₀ : E) : G ≃* FundamentalGroup X (p e₀) :=
  (MulEquiv.inv' G).trans (hq.fundamentalGroupEquiv ⟨e₀, rfl⟩).symm

/-- The value of `deckEquiv`: the class of the image of the paths from `g • e₀` to `e₀`. -/
lemma deckEquiv_apply (hq : IsQuotientCoveringMap p G) (e₀ : E) (g : G) :
    deckEquiv hq e₀ g = fibreClass hq.continuous e₀ (g • e₀) (hq.map_smul g) := by
  change (hq.fundamentalGroupEquiv ⟨e₀, rfl⟩).symm (MulOpposite.op g⁻¹) = _
  rw [MulEquiv.symm_apply_eq]
  refine (hq.fundamentalGroupToMulOpposite_apply_eq_Iff.2 ?_).symm
  exact congrArg Subtype.val (monodromy_fibreClass_smul hq e₀ g).symm

/-- **The bijection between the singular simplices of a simply connected covering space and
the lifted simplices is equivariant**: the translate `g • τ` of a singular simplex of `E` goes
to the image of the lifted simplex of `τ` under the deck transformation of `deckEquiv hq e₀ g`.
-/
theorem LiftedSimplex.ofSingular_smul (hq : IsQuotientCoveringMap p G) (e₀ : E) (g : G)
    {n : SimplexCategoryᵒᵖ} (τ : C(stdSimplex ℝ (Fin (n.unop.len + 1)), E)) :
    LiftedSimplex.ofSingular hq.continuous e₀
        ((⟨(g • ·), hq.toContinuousConstSMul.continuous_const_smul g⟩ : C(E, E)).comp τ) =
      deckEquiv hq e₀ g • LiftedSimplex.ofSingular hq.continuous e₀ τ := by
  rw [deckEquiv_apply]
  exact LiftedSimplex.ofSingular_comp hq.continuous e₀ _ (fun e => hq.map_smul g) τ

end Quotient

end AlgebraicTopology
