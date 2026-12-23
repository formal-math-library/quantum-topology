import Canon.Other.Proofs.HigherCategory.Bordism.FrameSpace
import Canon.Other.Proofs.HigherCategory.Bordism.WithStructure
import Canon.Other.Proofs.HigherCategory.SimplicialSpace.EquivariantMaps
import Mathlib.LinearAlgebra.Dimension.OrzechProperty

/-!
# Framed bordisms

A framing of a family of manifolds in the ambient space is a continuously varying basis of the
vertical tangent spaces. Framed bordisms form a Gamma-space forgetting to all bordisms, on which
the orthogonal group acts by changing the framings.
-/

open CategoryTheory Opposite Set

namespace Canon.Bordism

variable {n : ℕ} {a b : SimplexCategory}

/-- A framing of a family of `n`-manifolds: at each of its points a basis of the vertical tangent
space, depending continuously on the point and on the parameter.


-/
@[ext]
structure Framing (T : Set (Point n a.len)) where
  /-- The vectors of the framing. -/
  vec : T → Fin n → Ambient n
  continuous_vec : Continuous vec
  linearIndependent : ∀ p, LinearIndependent ℝ (vec p)
  span_eq : ∀ p : T, Submodule.span ℝ (range (vec p)) = verticalTangent T p.1

/-- The point of a family lying under a point of an open pullback of it. -/
noncomputable def IsOpenPullback.toBase {f : a ⟶ b} {T' : Set (Point n a.len)}
    {T : Set (Point n b.len)} (h : IsOpenPullback f T' T) (p : T') : T :=
  ⟨(p.1.1, TopologicalSimplex.map f p.1.2), (h p p.2).1⟩

theorem IsOpenPullback.continuous_toBase {f : a ⟶ b} {T' : Set (Point n a.len)}
    {T : Set (Point n b.len)} (h : IsOpenPullback f T' T) : Continuous h.toBase :=
  ((continuous_pull f).comp continuous_subtype_val).subtype_mk _

theorem IsOpenPullback.toBase_refl (T : Set (Point n a.len)) (p : T) :
    (IsOpenPullback.refl T).toBase p = p :=
  Subtype.ext (by simp [IsOpenPullback.toBase])

theorem IsOpenPullback.toBase_comp {c : SimplexCategory} {f : a ⟶ b} {g : c ⟶ a}
    {T : Set (Point n b.len)} {T' : Set (Point n a.len)} {T'' : Set (Point n c.len)}
    (h : IsOpenPullback f T' T) (h' : IsOpenPullback g T'' T') (p : T'') :
    h.toBase (h'.toBase p) = (h.comp h').toBase p :=
  Subtype.ext (by simp [IsOpenPullback.toBase])

theorem Framing.continuous_pull {f : a ⟶ b} {T' : Set (Point n a.len)} {T : Set (Point n b.len)}
    (h : IsOpenPullback f T' T) (φ : Framing T) : Continuous fun p ↦ φ.vec (h.toBase p) :=
  φ.continuous_vec.comp h.continuous_toBase

theorem Framing.continuous_changeBy {T : Set (Point n a.len)}
    (g : C(TopologicalSimplex a.len, Matrix.orthogonalGroup (Fin n) ℝ)) (φ : Framing T) :
    Continuous fun p : T ↦ frameSMul (g p.1.2) (φ.vec p) :=
  continuous_pi fun j ↦ continuous_finsetSum _ fun i _ ↦
    ((continuous_id.matrix_elem j i).comp (continuous_subtype_val.comp
      (g.continuous.comp (continuous_snd.comp continuous_subtype_val)))).smul
      ((continuous_apply i).comp φ.continuous_vec)

theorem Framing.span_eq_pull {f : a ⟶ b} {T' : Set (Point n a.len)} {T : Set (Point n b.len)}
    (h : IsOpenPullback f T' T) (φ : Framing T) (p : T') :
    Submodule.span ℝ (range (φ.vec (h.toBase p))) = verticalTangent T' p.1 :=
  (φ.span_eq _).trans (h.verticalTangent_eq p.2).symm

/-- Restriction of a framing along an open pullback. -/
noncomputable def Framing.pull {f : a ⟶ b} {T' : Set (Point n a.len)} {T : Set (Point n b.len)}
    (h : IsOpenPullback f T' T) (φ : Framing T) : Framing T' where
  vec p := φ.vec (h.toBase p)
  continuous_vec := φ.continuous_pull h
  linearIndependent _ := φ.linearIndependent _
  span_eq := φ.span_eq_pull h

theorem span_range_frameSMul (g : Matrix.orthogonalGroup (Fin n) ℝ) (v : Fin n → Ambient n) :
    Submodule.span ℝ (range (frameSMul g v)) = Submodule.span ℝ (range v) := by
  have key : ∀ (g : Matrix.orthogonalGroup (Fin n) ℝ) (v : Fin n → Ambient n),
      Submodule.span ℝ (range (frameSMul g v)) ≤ Submodule.span ℝ (range v) := fun g v ↦ by
    refine Submodule.span_le.2 ?_
    rintro _ ⟨j, rfl⟩
    exact Submodule.sum_mem _ fun i _ ↦
      Submodule.smul_mem _ _ (Submodule.subset_span (mem_range_self i))
  refine le_antisymm (key g v) ?_
  conv_lhs => rw [← frameSMul_one (n := n) v, ← inv_mul_cancel g, frameSMul_mul]
  exact key _ _

theorem Framing.span_eq_changeBy {T : Set (Point n a.len)}
    (g : C(TopologicalSimplex a.len, Matrix.orthogonalGroup (Fin n) ℝ)) (φ : Framing T) (p : T) :
    Submodule.span ℝ (range (frameSMul (g p.1.2) (φ.vec p))) = verticalTangent T p.1 :=
  (span_range_frameSMul _ _).trans (φ.span_eq p)

/-- The framing `g ∘ φ` obtained from a framing `φ` by a family of orthogonal matrices. -/
noncomputable def Framing.changeBy {T : Set (Point n a.len)}
    (g : C(TopologicalSimplex a.len, Matrix.orthogonalGroup (Fin n) ℝ)) (φ : Framing T) :
    Framing T where
  vec p := frameSMul (g p.1.2) (φ.vec p)
  continuous_vec := φ.continuous_changeBy g
  linearIndependent p := by
    rw [linearIndependent_iff_card_eq_finrank_span, Set.finrank, span_range_frameSMul,
      ← Set.finrank]
    exact linearIndependent_iff_card_eq_finrank_span.1 (φ.linearIndependent p)
  span_eq := φ.span_eq_changeBy g

/-- Framings as a kind of structure on families of manifolds. -/
noncomputable def framingStructure (n : ℕ) : FamilyPresheaf n :=
  FamilyPresheaf.ofPull
    (fun _ T ↦ Framing T)
    (fun h φ ↦ φ.pull h)
    (fun φ ↦ Framing.ext (funext fun p ↦ congrArg φ.vec (IsOpenPullback.toBase_refl _ p)))
    (fun h h' φ ↦ Framing.ext (funext fun p ↦
      congrArg φ.vec (IsOpenPullback.toBase_comp h h' p)))

end Canon.Bordism

namespace Canon

open Bordism

/-- The Gamma-space of framed bordisms: families of bordisms with a framing of the union of their
parts.


-/
noncomputable abbrev PBordFr (n : ℕ) : GammaSpace n := StructuredFamily.gammaSpace (framingStructure n)

/-- The orthogonal group acts on framed bordisms by changing the framings.


-/
noncomputable def PBordFr.orthogonalAction (n : ℕ) :
    DiagramAction (Matrix.orthogonalGroup (Fin n) ℝ) (PBordFr n) where
  action _ :=
    { smul := fun _ g σ ↦ ⟨σ.family, Framing.changeBy g σ.str⟩
      one_smul := fun _ σ ↦ congrArg (Sigma.mk σ.family)
        (Framing.ext (funext fun p ↦ frameSMul_one _))
      mul_smul := fun _ g h σ ↦ congrArg (Sigma.mk σ.family)
        (Framing.ext (funext fun p ↦ frameSMul_mul _ _ _))
      map_smul := fun _ _ _ _ _ ↦ rfl }
  naturality i j u a g σ := by
    refine congrArg (Sigma.mk _) (Framing.ext (funext fun p ↦ ?_))
    refine congrArg₂ frameSMul (congrArg (fun t ↦ g t) ?_) rfl
    exact DFunLike.congr_fun (TopologicalSimplex.map_id a.unop) p.1.2

end Canon
