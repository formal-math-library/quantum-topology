/-
The simplicial group of piecewise-linear homeomorphisms that fix the boundary.
-/
import Canon.StatementNotions.PLHomeoGroup.Algebra
import Mathlib.Algebra.Category.Grp.Basic

/-!
# The simplicial group of homeomorphisms

The inverses of a piecewise-linear family of homeomorphisms form a piecewise-linear family.  So the
simplicial monoid of the homeomorphisms of a manifold that fix the boundary is a simplicial group.

## Main definitions

* `PLBlob.homeoSimplices.toHomeomorph σ t`: the homeomorphism at the parameter `t`.
* `PLBlob.homeoGroup X`: the simplicial group of homeomorphisms that fix the boundary.
* `PLBlob.homeoGroup.member f t`: the homeomorphism at the parameter `t` of a simplex of this group.
* `PLBlob.homeoGroup.vertexEquiv X`: the vertices are the homeomorphisms that fix the boundary.
-/

open CategoryTheory Function Opposite Simplicial

noncomputable section

namespace PLBlob

/-- A member of a piecewise-linear family is piecewise linear. -/
theorem IsPLFamily.isPL {U V W : Type*} [NormedAddCommGroup U] [NormedSpace ℝ U]
    [NormedAddCommGroup V] [NormedSpace ℝ V] [NormedAddCommGroup W] [NormedSpace ℝ W] {T : Set U}
    {P : Set V} {Q : Set W} {f : T → P → Q} (hf : IsPLFamily f) (t : T) : IsPL (f t) := by
  have h : IsPL fun _ : P => t := isPL_of_affine continuous_const (.const ℝ _ t.1) fun _ => rfl
  have hf : IsPL fun z : (T ×ˢ P : Set (U × V)) => f ⟨z.1.1, z.2.1⟩ ⟨z.1.2, z.2.2⟩ := hf
  exact hf.comp (h.prodMk isPL_id)

variable {k : ℕ} {X Y : Manifold (k + 1)} {j : SimplexCategoryᵒᵖ}

/-- **Inverses of families.**  The inverses of a piecewise-linear family of homeomorphisms over a
standard simplex form a piecewise-linear family. -/
theorem IsPLFamily.inverse {n : ℕ} {f : stdSimplex ℝ (Fin (n + 1)) → X → Y} (hf : IsPLFamily f)
    {g : stdSimplex ℝ (Fin (n + 1)) → Y → X} (hgf : ∀ t, LeftInverse (g t) (f t))
    (hfg : ∀ t, RightInverse (g t) (f t)) : IsPLFamily g :=
  isPL_of_comp X.isCompact X.isLocallyCube (isPL_prod_fst.prodMk hf)
    (fun w => ⟨⟨(w.1.1, g ⟨w.1.1, w.2.1⟩ ⟨w.1.2, w.2.2⟩), w.2.1, Subtype.prop _⟩,
      Subtype.ext (Prod.ext rfl (congrArg Subtype.val (hfg _ _)))⟩)
    ((isPL_iff_val fun _ => congrArg Subtype.val (hgf _ _)).2 isPL_prod_snd)

namespace homeoSimplices

variable {φ : PLHomeo X.boundary.carrier Y.boundary.carrier}

theorem eval_map {i : SimplexCategoryᵒᵖ} (θ : i ⟶ j) (σ : (homeoSimplices X Y φ).obj i) (t) :
    eval ((homeoSimplices X Y φ : SSet).map θ σ) t =
      eval σ (stdSimplex.map θ.unop.toOrderHom t) := rfl

/-- The homeomorphism at the parameter `t`. -/
def toHomeomorph (σ : (homeoSimplices X Y φ).obj j) (t : stdSimplex ℝ (Fin (j.unop.len + 1))) :
    X ≃ₜ Y :=
  ((isPLFamily_eval σ).isPL t).continuous.homeoOfEquivCompactToT2
    (f := .ofBijective _ (bijective_eval σ t))

theorem isPLFamily_symm (σ : (homeoSimplices X Y φ).obj j) :
    IsPLFamily fun t => (toHomeomorph σ t).symm :=
  (isPLFamily_eval σ).inverse (fun t => (toHomeomorph σ t).symm_apply_apply)
    fun t => (toHomeomorph σ t).apply_symm_apply

/-- Simplices of homeomorphisms that fix the boundary are inverted for each parameter. -/
instance : Group ((homeoSimplices X X 1).obj j) where
  inv σ := mk (fun t => (toHomeomorph σ t).symm) (isPLFamily_symm σ)
    (fun t => (toHomeomorph σ t).symm.bijective)
    fun t x => (toHomeomorph σ t).symm_apply_eq.2 (eval_incl σ t x).symm
  inv_mul_cancel σ := ext <| funext fun t => funext (toHomeomorph σ t).symm_apply_apply

end homeoSimplices

variable (X) in
/-- The **simplicial group** of the homeomorphisms of `X` that fix the boundary. -/
def homeoGroup : SimplicialObject GrpCat.{0} where
  obj j := .of ((homeoSimplices X X 1).obj j)
  map θ := GrpCat.ofHom ((homeoMonoid X).map θ).hom
  map_id _ := GrpCat.hom_ext <| congrArg MonCat.Hom.hom ((homeoMonoid X).map_id _)
  map_comp _ _ := GrpCat.hom_ext <| congrArg MonCat.Hom.hom ((homeoMonoid X).map_comp _ _)

namespace homeoGroup

/-- The homeomorphism at the parameter `t`. -/
def member (f : (homeoGroup X).obj j) : stdSimplex ℝ (Fin (j.unop.len + 1)) → X ≃ₜ X :=
  homeoSimplices.toHomeomorph f

theorem isPLFamily_member (f : (homeoGroup X).obj j) : IsPLFamily fun t => member f t :=
  homeoSimplices.isPLFamily_eval f

theorem isPLFamily_member_symm (f : (homeoGroup X).obj j) : IsPLFamily fun t => (member f t).symm :=
  homeoSimplices.isPLFamily_symm f

theorem member_of_mem_range (f : (homeoGroup X).obj j) (t) {x : X} (hx : x ∈ Set.range X.incl) :
    member f t x = x := by
  obtain ⟨x, rfl⟩ := hx
  exact homeoSimplices.eval_incl f t x

theorem ext {f g : (homeoGroup X).obj j} (h : ∀ t x, member f t x = member g t x) : f = g :=
  homeoSimplices.ext <| funext fun t => funext (h t)

theorem member_mul (f g : (homeoGroup X).obj j) (t) (x : X) :
    member (f * g) t x = member f t (member g t x) := rfl

theorem member_inv (f : (homeoGroup X).obj j) (t) : member f⁻¹ t = (member f t).symm :=
  Homeomorph.ext fun _ => rfl

/-- A vertex, as a piecewise-linear homeomorphism. -/
def toHomeo (f : (homeoGroup X) _⦋0⦌) : X.Homeo X where
  toHomeomorph := member f default
  isPL_toFun := (isPLFamily_member f).isPL _
  isPL_invFun := (isPLFamily_member_symm f).isPL _

theorem boundary_toHomeo (f : (homeoGroup X) _⦋0⦌) : (toHomeo f).boundary = .refl _ :=
  PLHomeo.ext fun x => X.incl_injective (member_of_mem_range f _ ⟨x, rfl⟩)

variable (X) in
/-- The vertices are the piecewise-linear homeomorphisms that fix the boundary. -/
def vertexEquiv : (homeoGroup X) _⦋0⦌ ≃* fixingSubgroup (PLHomeo X.carrier X.carrier)
    (Subtype.val ⁻¹' X.boundary.carrier : Set X.carrier) where
  toFun f := ⟨toHomeo f, fun x => member_of_mem_range f default ⟨⟨x.1.1, x.2⟩, rfl⟩⟩
  invFun f := homeoSimplices.mk (fun _ => f.1) f.1.isPL.isPLFamily
    (fun _ => EquivLike.bijective f.1) fun _ => Manifold.apply_incl_of_fixes f.2
  left_inv f := ext fun _ x => congrArg (member f · x) (Subsingleton.elim _ _)
  right_inv _ := Subtype.ext (PLHomeo.ext fun _ => rfl)
  map_mul' _ _ := Subtype.ext (PLHomeo.ext fun _ => rfl)

end homeoGroup

end PLBlob

end
