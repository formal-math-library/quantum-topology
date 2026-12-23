import Canon.HigherFusion.FusionTwo.Classification.Superspace
import Canon.Lemmas.HigherCat.EquivariantHomotopy
import Mathlib.Algebra.Category.Grp.Colimits
import Mathlib.Algebra.Category.Grp.Preadditive
import Mathlib.AlgebraicTopology.SimplicialSet.Homology.HomotopyInvariance
import Mathlib.AlgebraicTopology.SimplicialSet.PiZero

/-!
# Values of cocycles on cycles under maps of superspaces

A map of superspaces has an underlying map of simplicial sets, and homotopic maps of superspaces
have homotopic underlying maps.  So the value of a cocycle of the target on the image of a cycle of
the source depends on the homotopy class of the map alone.
-/

open CategoryTheory MonoidalCategory Simplicial Opposite HigherFusion HigherCat

namespace StatementNotions

variable {X Y : Superspace.{0}} [SSet.KanComplex Y.X]

/-- The map of simplicial sets underlying an equivariant map. -/
def underlying (a : (Superspace.mapSpace X Y) _⦋0⦌) : X.X ⟶ Y.X where
  app c := ↾fun x => a.1.app c (c.unop.const ⦋0⦌ 0).op (fun _ => oneApp BZTwo.X c, x)
  naturality c d θ := by
    ext x
    refine Eq.trans ?_ (ihom_app_map a.1 (c.unop.const ⦋0⦌ 0).op θ (fun _ => oneApp BZTwo.X c, x))
    exact congrArg (fun q => a.1.app d (d.unop.const ⦋0⦌ 0).op (q, X.X.map θ x))
      (funext fun _ => (map_oneApp BZTwo.X θ).symm)

/-- Equivariant maps joined by an edge are homotopic as maps of simplicial sets. -/
noncomputable def underlyingHomotopy {a b : (Superspace.mapSpace X Y) _⦋0⦌} (e : SSet.Edge a b) :
    SSet.Homotopy (underlying a) (underlying b) where
  h := {
    app := fun c => ↾fun p => e.edge.1.app c (SSet.stdSimplex.objEquiv p.2).op
      (fun _ => oneApp BZTwo.X c, p.1)
    naturality := fun c d θ => by
      ext p
      refine Eq.trans ?_ (ihom_app_map e.edge.1 (SSet.stdSimplex.objEquiv p.2).op θ
        (fun _ => oneApp BZTwo.X c, p.1))
      exact congrArg (fun q => e.edge.1.app d ((SSet.stdSimplex.objEquiv p.2).op ≫ θ)
        (q, X.X.map θ p.1)) (funext fun _ => (map_oneApp BZTwo.X θ).symm) }
  h₀ := by
    ext c x
    have h := congrArg (fun a : (Superspace.mapSpace X Y) _⦋0⦌ =>
      a.1.app c (c.unop.const ⦋0⦌ 0).op (fun _ => oneApp BZTwo.X c, x)) e.src_eq
    refine Eq.trans ?_ h
    refine congrArg (fun θ => e.edge.1.app c θ (fun _ => oneApp BZTwo.X c, x)) ?_
    refine Quiver.Hom.unop_inj (SimplexCategory.Hom.ext _ _ (OrderHom.ext _ _ (funext fun i => ?_)))
    rfl
  h₁ := by
    ext c x
    have h := congrArg (fun a : (Superspace.mapSpace X Y) _⦋0⦌ =>
      a.1.app c (c.unop.const ⦋0⦌ 0).op (fun _ => oneApp BZTwo.X c, x)) e.tgt_eq
    refine Eq.trans ?_ h
    refine congrArg (fun θ => e.edge.1.app c θ (fun _ => oneApp BZTwo.X c, x)) ?_
    refine Quiver.Hom.unop_inj (SimplexCategory.Hom.ext _ _ (OrderHom.ext _ _ (funext fun i => ?_)))
    rfl
  rel := by
    ext _ ⟨⟨_, hx⟩, _⟩
    simp at hx

/-- A cochain with values in an abelian group. -/
noncomputable def cochainMap {A : Type} [AddCommGroup A] {Z : SSet.{0}} {n : ℕ} (φ : Z _⦋n⦌ → A) :
    (Z.chainComplex (AddCommGrpCat.of ℤ)).X n ⟶ AddCommGrpCat.of A :=
  Limits.Sigma.desc fun z => AddCommGrpCat.ofHom (zmultiplesHom A (φ z))

/-- The value of a cochain on a simplex. -/
theorem ι_cochainMap {A : Type} [AddCommGroup A] {Z : SSet.{0}} {n : ℕ} (φ : Z _⦋n⦌ → A)
    (z : Z _⦋n⦌) :
    Z.ιChainComplex z ≫ cochainMap φ = AddCommGrpCat.ofHom (zmultiplesHom A (φ z)) :=
  Limits.Sigma.ι_desc _ _

/-- A cocycle vanishes on boundaries. -/
theorem d_cochainMap {A : Type} [AddCommGroup A] {Z : SSet.{0}} {n : ℕ} (φ : Z _⦋n⦌ → A)
    (hφ : ∀ z : Z _⦋n + 1⦌, ∑ i : Fin (n + 2), (-1 : ℤ) ^ (i : ℕ) • φ (Z.δ i z) = 0) :
    (Z.chainComplex (AddCommGrpCat.of ℤ)).d (n + 1) n ≫ cochainMap φ = 0 := by
  refine SSet.chainComplex_hom_ext fun z => ?_
  rw [SSet.ιChainComplex_d_assoc, Preadditive.sum_comp]
  simp only [Preadditive.zsmul_comp, ι_cochainMap]
  let F : A →+ (AddCommGrpCat.of ℤ ⟶ AddCommGrpCat.of A) :=
    AddMonoidHom.mk' (fun a => AddCommGrpCat.ofHom (zmultiplesHom A a)) fun a b => by
      ext
      simp
  have h := congrArg F (hφ z)
  rw [map_sum, map_zero] at h
  simp only [map_zsmul] at h
  rw [Limits.comp_zero]
  exact h

/-- The values of a cocycle on a cycle under homotopic maps agree. -/
theorem evaluation_eq {A : Type} [AddCommGroup A] {n : ℕ} (φ : Y.X _⦋n + 1⦌ → A)
    (hφ : ∀ y : Y.X _⦋n + 2⦌, ∑ i : Fin (n + 3), (-1 : ℤ) ^ (i : ℕ) • φ (Y.X.δ i y) = 0)
    (c : AddCommGrpCat.of ℤ ⟶ (X.X.chainComplex (AddCommGrpCat.of ℤ)).X (n + 1))
    (hc : c ≫ (X.X.chainComplex (AddCommGrpCat.of ℤ)).d (n + 1) n = 0)
    {a b : (Superspace.mapSpace X Y) _⦋0⦌} (h : SSet.π₀.mk a = SSet.π₀.mk b) :
    c ≫ (SSet.chainComplexMap (underlying a) (AddCommGrpCat.of ℤ)).f (n + 1) ≫ cochainMap φ =
      c ≫ (SSet.chainComplexMap (underlying b) (AddCommGrpCat.of ℤ)).f (n + 1) ≫ cochainMap φ := by
  rw [SSet.π₀.mk_eq_mk_iff] at h
  induction h with
  | rel a b e =>
    obtain ⟨e⟩ := e
    have H := ((underlyingHomotopy e).chainComplexMap (AddCommGrpCat.of ℤ)).comm (n + 1)
    rw [dNext_eq _ (show (ComplexShape.down ℕ).Rel (n + 1) n from rfl),
      prevD_eq _ (show (ComplexShape.down ℕ).Rel (n + 2) (n + 1) from rfl)] at H
    rw [H, Preadditive.add_comp, Preadditive.add_comp, Category.assoc, Category.assoc,
      d_cochainMap φ hφ, Limits.comp_zero, add_zero, Preadditive.comp_add, reassoc_of% hc,
      Limits.zero_comp, zero_add]
  | refl a => rfl
  | symm a b _ h => exact h.symm
  | trans a b c _ _ h h' => exact h.trans h'

end StatementNotions
