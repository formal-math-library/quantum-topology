import Canon.AlgebraicGeometry.Sites.TorsorSheaf
import Canon.AlgebraicGeometry.Sites.TorsorSheaf.Sanity
import Mathlib.Geometry.Manifold.Instances.UnitsOfNormedAlgebra
import Mathlib.Geometry.Manifold.Sheaf.Smooth

open CategoryTheory Opposite TopologicalSpace
open scoped Manifold ContDiff

noncomputable section

namespace NT.Witnesses.AlgebraicGeometry.Sites.TorsorSheaf

/-- The sheaf `𝒪^×` of smooth maps `U → ℝˣ` on the open subsets `U ⊆ ℝ`, a sheaf of groups for
the open-cover topology. -/
def unitsSheaf : TopCat.Sheaf GrpCat.{0} (TopCat.of ℝ) :=
  smoothSheafGroup 𝓘(ℝ, ℝ) 𝓘(ℝ, ℝ) ℝ ℝˣ

/-- The underlying presheaf of sets of `𝒪^×` is a sheaf (Mathlib: a presheaf of groups is a
sheaf iff its underlying presheaf of sets is). -/
theorem unitsSheaf_isSheaf_forget :
    Presheaf.IsSheaf (Opens.grothendieckTopology (TopCat.of ℝ))
      (unitsSheaf.obj ⋙ forget GrpCat) :=
  (Presheaf.isSheaf_iff_isSheaf_forget _ _ (forget GrpCat)).mp unitsSheaf.property

/-- The right action of `𝒪^×` on itself by right translations, `(t, g) ↦ t g` on smooth
nowhere-vanishing functions on each open `U ⊆ ℝ`. -/
def unitsRightAction :
    PresheafOfGroups.RightAction unitsSheaf.obj (unitsSheaf.obj ⋙ forget GrpCat) :=
  PresheafOfGroups.RightAction.regular unitsSheaf.obj

/-- For a section `s ∈ G(U)`, left translation `t ↦ (s|_V)⁻¹ t` on `G|_U` commutes with right
translations, so it trivializes the trivial torsor over `U` (the identity is the case `s = 1`). -/
def translateTrivialization {C : Type*} [Category C] (G : Cᵒᵖ ⥤ GrpCat.{0}) (U : C)
    (s : G.obj (op U)) : (PresheafOfGroups.RightAction.regular G).Trivialization U where
  iso := NatIso.ofComponents
    (fun V => (Equiv.mulLeft (G.map V.unop.hom.op s)⁻¹).toIso) fun {V W} f => by
      ext t
      change (G.map W.unop.hom.op s)⁻¹ *
          G.map f.unop.left.op (show G.obj (op V.unop.left) from t) =
        G.map f.unop.left.op
          ((G.map V.unop.hom.op s)⁻¹ * (show G.obj (op V.unop.left) from t))
      rw [map_mul, map_inv, ← ConcreteCategory.comp_apply, ← Functor.map_comp, ← op_comp,
        Over.w f.unop]
  iso_act V t g :=
    (mul_assoc (G.map V.unop.hom.op s)⁻¹ (show G.obj (op V.unop.left) from t) g).symm

/-- The open interval `(0, 1) ⊆ ℝ`. -/
def unitInterval01 : Opens (TopCat.of ℝ) := ⟨Set.Ioo 0 1, isOpen_Ioo⟩

/-- The trivialization `t ↦ -t` of the trivial `𝒪^×`-torsor over `(0, 1)`: left translation by
the constant section `-1`, an equivariant isomorphism `T|_{(0,1)} ≅ 𝒪^×|_{(0,1)}` other than the
identity. -/
def unitsTrivialization : unitsRightAction.Trivialization unitInterval01 :=
  translateTrivialization unitsSheaf.obj unitInterval01 ⟨fun _ => -1, contMDiff_const⟩

/-- The trivial `𝒪^×`-torsor sheaf on `ℝ`: `𝒪^×` acting on itself by right translations,
trivial over every open set. -/
def unitsTrivialTorsor : Sheaf.RightTorsor unitsSheaf where
  obj := ⟨_, unitsSheaf_isSheaf_forget⟩
  act := unitsRightAction
  coversTop X := (Opens.grothendieckTopology (TopCat.of ℝ)).superset_covering
    (fun Y _ _ => ⟨⟨Y, ⟨{ iso := Iso.refl _, iso_act := fun _ _ _ => rfl }⟩⟩, ⟨𝟙 Y⟩⟩)
    ((Opens.grothendieckTopology (TopCat.of ℝ)).top_mem X)

/-- Non-degeneracy: `𝒪^×(ℝ)` is not the trivial group (the constant function `-1` is not `1`),
so the torsor is not the point. -/
theorem unitsSheaf_nontrivial :
    ∃ g : unitsSheaf.obj.obj (op (⊤ : Opens (TopCat.of ℝ))), g ≠ 1 := by
  refine ⟨⟨fun _ => -1, contMDiff_const⟩, fun h => ?_⟩
  have := congrArg (fun f : C^∞⟮𝓘(ℝ, ℝ), ↥(⊤ : Opens (TopCat.of ℝ)); 𝓘(ℝ, ℝ), ℝˣ⟯ =>
    ((f ⟨0, trivial⟩ : ℝˣ) : ℝ)) h
  change ((-1 : ℝˣ) : ℝ) = ((1 : ℝˣ) : ℝ) at this
  norm_num at this

end NT.Witnesses.AlgebraicGeometry.Sites.TorsorSheaf
