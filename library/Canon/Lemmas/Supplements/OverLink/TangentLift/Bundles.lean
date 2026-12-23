/-
Locally compact spaces with a trivial bundle, and framings of it with a map to a space.
-/
import Canon.Lemmas.FurtherTheory.LinkManifold.SpacesFibration

/-!
# Spaces with a trivial bundle and their framings

The spaces over `BO(n)` whose bundle is trivial form a topological category: a morphism is a
continuous map with a linear isomorphism of the fibres over each point.  A framing of the bundle of
`X` with a map from `X` to `L` is a bundle map to the trivial bundle on `L`.

## Main definitions

* `Supplements.TangentLift.Bun n`: locally compact spaces with the trivial bundle of rank `n`.
* `Supplements.TangentLift.Fr n L`: these spaces with a framing and a map to `L`.
* `Supplements.TangentLift.Fr.forget`: the functor that forgets both.
-/

open CategoryTheory Topology Simplicial InfinityCat InfinityCat.OperadicNerve
open FactorizationHomology FurtherTheory.OverLink
open scoped NNReal unitInterval

noncomputable section

namespace Supplements.TangentLift

variable {n : ℕ}

/-- A locally compact space with the trivial bundle of rank `n`. -/
structure Bun (n : ℕ) : Type 1 where
  /-- The space. -/
  space : LCSpace

namespace Bun

/-- A map of bundles that is an isomorphism on each fibre: a map of spaces, with an invertible
matrix at each point of the source. -/
abbrev Hom (X Y : Bun n) : Type :=
  C(X.space.carrier, Y.space.carrier) × C(X.space.carrier, GLn n)

namespace Hom

variable {X Y Z : Bun n}

/-- The map of spaces. -/
abbrev map (f : Hom X Y) : C(X.space.carrier, Y.space.carrier) := f.1

/-- The matrices. -/
abbrev matrix (f : Hom X Y) : C(X.space.carrier, GLn n) := f.2

/-- The composite of maps of bundles. -/
protected def comp (f : Hom X Y) (g : Hom Y Z) : Hom X Z :=
  (g.map.comp f.map, g.matrix.comp f.map * f.matrix)

end Hom

instance instCategory : Category.{0} (Bun n) where
  Hom := Hom
  id X := (.id X.space.carrier, 1)
  comp := Hom.comp
  id_comp f := Prod.ext rfl (mul_one f.2)
  comp_id f := Prod.ext rfl (one_mul f.2)
  assoc f g h := Prod.ext rfl (mul_assoc (h.2.comp (g.1.comp f.1)) (g.2.comp f.1) f.2).symm

instance instTopologicalSpaceHom (X Y : Bun n) : TopologicalSpace (X ⟶ Y) :=
  instTopologicalSpaceProd

/-- Composition is continuous in both maps of bundles. -/
theorem continuous_comp (X Y Z : Bun n) :
    Continuous fun p : (X ⟶ Y) × (Y ⟶ Z) => p.1 ≫ p.2 := by
  have hf : Continuous fun p : (X ⟶ Y) × (Y ⟶ Z) => Hom.map p.1 :=
    continuous_fst.comp continuous_fst
  refine Continuous.prodMk ?_ ?_
  · exact ContinuousMap.continuous_comp'.comp (hf.prodMk (continuous_fst.comp continuous_snd))
  · exact (ContinuousMap.continuous_comp'.comp (hf.prodMk
      (continuous_snd.comp continuous_snd))).mul (continuous_snd.comp continuous_fst)

variable (n) in
/-- The objects of the simplicial category of spaces with a trivial bundle. -/
abbrev Obj : Type 1 := Objects (Bun.continuous_comp (n := n))

end Bun

variable {L : Type} [TopologicalSpace L]

/-- A path of matrices at each point of `X`, from the identity. -/
abbrev Twist (n : ℕ) (X : LCSpace) : Type := {γ : C(X.carrier × I, GLn n) // ∀ p, γ (p, 0) = 1}

variable (n L) in
/-- A locally compact space with a framing of its trivial bundle and a map to `L`. -/
structure Fr : Type 1 where
  /-- The space with its map to `L`. -/
  base : LCOver L
  /-- The coordinates of the framing. -/
  framing : C(base.space.carrier, GLn n)

namespace Fr

/-- A map of spaces with a homotopy of the maps to `L` and a path of framings. -/
abbrev Hom (M N : Fr n L) : Type := (M.base ⟶ N.base) × Twist n M.base.space

namespace Hom

variable {M N P : Fr n L}

/-- The map of spaces with the homotopy of the maps to `L`. -/
abbrev base (f : Hom M N) : M.base ⟶ N.base := f.1

/-- The map of spaces. -/
abbrev map (f : Hom M N) : C(M.base.space.carrier, N.base.space.carrier) := LCOver.Hom.map f.1

/-- The path of matrices from the identity to the change of the framing. -/
abbrev twist (f : Hom M N) : C(M.base.space.carrier × I, GLn n) := f.2.1

theorem twist_zero (f : Hom M N) (p) : f.twist (p, 0) = 1 := f.2.2 p

/-- The maps with their homotopies are composed, and the paths of matrices multiplied. -/
protected def comp (f : Hom M N) (g : Hom N P) : Hom M P :=
  (f.base ≫ g.base, ⟨g.twist.comp (f.map.prodMap (.id I)) * f.twist, fun p =>
    (congrArg₂ (· * ·) (g.twist_zero (f.map p)) (f.twist_zero p)).trans (one_mul 1)⟩)

/-- The matrices of a morphism: the end of the path, in the coordinates of the framings. -/
def matrix (f : Hom M N) : C(M.base.space.carrier, GLn n) :=
  (N.framing.comp f.map)⁻¹ * f.twist.comp ⟨fun p => (p, 1), by fun_prop⟩ * M.framing

end Hom

instance instCategory : Category.{0} (Fr n L) where
  Hom := Hom
  id M := (𝟙 M.base, ⟨1, fun _ => rfl⟩)
  comp := Hom.comp
  id_comp f := Prod.ext (Category.id_comp _) (Subtype.ext (mul_one f.twist))
  comp_id f := Prod.ext (Category.comp_id _) (Subtype.ext (one_mul f.twist))
  assoc f g h := Prod.ext (Category.assoc _ _ _) (Subtype.ext (mul_assoc
    (h.twist.comp ((g.map.comp f.map).prodMap (.id I))) (g.twist.comp (f.map.prodMap (.id I)))
      f.twist).symm)

section Strict

variable {M N P : Fr n L} (e : C(M.base.space.carrier, N.base.space.carrier))
  (h : ∀ p, N.base.toBase (e p) = M.base.toBase p)

/-- A map of spaces that commutes with the maps to `L`, with constant homotopies. -/
def strict : M ⟶ N := (LCOver.Hom.ofStrict e h, ⟨1, fun _ => rfl⟩)

variable {e h} in
/-- Equal maps with constant homotopies are equal morphisms. -/
theorem strict_congr {e' : C(M.base.space.carrier, N.base.space.carrier)} (he : e = e') :
    strict e h = strict e' (he ▸ h) := by
  subst he
  rfl

/-- The identity with constant homotopies is the identity. -/
theorem strict_eq_id {e : C(M.base.space.carrier, M.base.space.carrier)}
    {h : ∀ p, M.base.toBase (e p) = M.base.toBase p} (he : e = .id _) : strict e h = 𝟙 M :=
  strict_congr he

/-- The matrices of a map with constant homotopies compare the framings. -/
theorem matrix_strict (p : M.base.space.carrier) :
    Hom.matrix (strict e h) p = (N.framing (e p))⁻¹ * M.framing p :=
  congrArg (· * M.framing p) (mul_one _)

/-- The composite of maps with constant homotopies has constant homotopies. -/
theorem strict_comp_strict (e' : C(N.base.space.carrier, P.base.space.carrier))
    (h' : ∀ p, P.base.toBase (e' p) = N.base.toBase p) :
    strict e h ≫ strict e' h' = strict (e'.comp e) fun p => (h' (e p)).trans (h p) := by
  refine Prod.ext (LCOver.Hom.ext rfl (add_zero 0) (ContinuousMap.ext fun q => ?_))
    (Subtype.ext (ContinuousMap.ext fun _ => mul_one (1 : GLn n)))
  exact (LCOver.Hom.compFun_of_le (LCOver.Hom.ofStrict e h) (LCOver.Hom.ofStrict e' h')
    (show (0 : ℝ≥0) ≤ q.1 from zero_le)).trans (h q.2)

end Strict

instance instTopologicalSpaceHom (M N : Fr n L) : TopologicalSpace (M ⟶ N) :=
  instTopologicalSpaceProd

/-- Composition is continuous in both morphisms. -/
theorem continuous_comp (M N P : Fr n L) :
    Continuous fun p : (M ⟶ N) × (N ⟶ P) => p.1 ≫ p.2 := by
  have h₁ : Continuous fun p : (M ⟶ N) × (N ⟶ P) => Hom.base p.1 :=
    continuous_fst.comp continuous_fst
  have h₂ : Continuous fun p : (M ⟶ N) × (N ⟶ P) => Hom.map p.1 :=
    continuous_fst.comp (continuous_subtype_val.comp h₁)
  refine Continuous.prodMk ?_ (Continuous.subtype_mk ?_ _)
  · exact (LCOver.continuous_comp _ _ _).comp (h₁.prodMk (continuous_fst.comp continuous_snd))
  · exact (ContinuousMap.continuous_comp'.comp
      ((Emb1.continuous_prodMap_id.comp h₂).prodMk
        (continuous_subtype_val.comp (continuous_snd.comp continuous_snd)))).mul
          (continuous_subtype_val.comp (continuous_snd.comp continuous_fst))

variable (n L) in
/-- The objects of the simplicial category of spaces with a framing and a map to `L`. -/
abbrev Obj : Type 1 := Objects (Fr.continuous_comp (n := n) (L := L))

/-- The space with its framing and its map to `L`. -/
def Obj.fr (M : Obj n L) : Fr n L := M

variable (n L) in
/-- The functor that forgets the framings and the maps to `L`. -/
def forget : Obj n L ⥤ Bun.Obj n where
  obj M := (⟨M.fr.base.space⟩ : Bun n)
  map f := (Hom.map f, Hom.matrix f)
  map_id M := Prod.ext rfl (ContinuousMap.ext fun p => by
    change (M.fr.framing p)⁻¹ * 1 * M.fr.framing p = 1
    simp)
  map_comp {M N P} f g := Prod.ext rfl (ContinuousMap.ext fun p => by
    change (P.fr.framing _)⁻¹ * (Hom.twist g (_, 1) * Hom.twist f (p, 1)) * M.fr.framing p =
      ((P.fr.framing _)⁻¹ * Hom.twist g (_, 1) * N.fr.framing (Hom.map f p)) *
        ((N.fr.framing (Hom.map f p))⁻¹ * Hom.twist f (p, 1) * M.fr.framing p)
    simp only [mul_assoc, mul_inv_cancel_left]
    rfl)

end Fr

end Supplements.TangentLift

end
