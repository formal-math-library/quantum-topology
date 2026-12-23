/-
The value of a group class on a square of a bundle of a moving point.
-/
import Canon.Lemmas.SingularCohomology.Simplex
import Canon.Lemmas.StableMappingClass.Recon.Bundle.Classifying
import Canon.Lemmas.StableMappingClass.Recon.Euler.PushLabels

/-!
# The value on a square of the bundle of a moving point

A square of the bundle with all corners at the base point is a torus when opposite edges are
glued.  Lifted from one corner, the other corners carry the classes of the edges, so the value of
a class on the torus is that of the group cocycle on the elements of the two edges.

## Main definitions

* `StableMappingClass.Recon.squareLift`: a simplex of the plane mapped to the space, lifted from
  its first vertex.

## Main results

* `StableMappingClass.Recon.PointAction.torusValue_lifted_eq_sub`: the value.
-/

open CategoryTheory MonoidalCategory CartesianMonoidalCategory Simplicial Opposite
open StableMappingClass.Classifying
open FundamentalGroup (fromPath)
open Path.Homotopic.Quotient renaming mk → pathClass
open SingularSimplex (affine affine_apply)
open InfinityCat (vertexOf)

noncomputable section

namespace StableMappingClass.Recon

variable {Y : Type} [TopologicalSpace Y] {y₀ : Y} {d : SimplexCategoryᵒᵖ}

/-- A class following the constant class at the base point, up to renaming its end points. -/
theorem sigma_trans_eq {x y : Y} (h : x = y₀) (hy : y = y₀) (w : Path.Homotopic.Quotient x y) :
    (⟨y, ((Path.Homotopic.Quotient.refl y₀).cast rfl h).trans w⟩ :
      Σ z : Y, Path.Homotopic.Quotient y₀ z) = ⟨y₀, w.cast h.symm hy.symm⟩ := by
  subst h hy
  simp

/-- A simplex of the plane mapped to the space, lifted from its first vertex. -/
def squareLift (S : C(ℝ × ℝ, Y)) (T : C(Simp d, ℝ × ℝ))
    (h : S (T (stdSimplex.vertex 0)) = y₀) : LiftedSimplex y₀ d :=
  LiftedSimplex.ofClass (S.comp T) (stdSimplex.vertex 0)
    ((Path.Homotopic.Quotient.refl y₀).cast rfl h)

/-- A vertex of a lifted simplex at the base point with the class of a loop. -/
theorem vertexOf_pathCover (L : (PathCover y₀).obj d) (i : Fin (d.unop.len + 1)) (γ : Path y₀ y₀)
    (h : (L : LiftedSimplex y₀ d).toFun (stdSimplex.vertex i) = ⟨y₀, pathClass γ⟩) :
    vertexOf (X := PathCover y₀) L i =
      (PathCover.deck (fromPath (pathClass γ))⁻¹ (PointAction.baseLift (op ⦋0⦌)) :
        LiftedSimplex y₀ (op ⦋0⦌)) := by
  refine LiftedSimplex.ext (funext fun s => ?_)
  show (L : LiftedSimplex y₀ d).toFun (simpMap (SimplexCategory.const ⦋0⦌ d.unop i).op s) = _
  rw [show simpMap (SimplexCategory.const ⦋0⦌ d.unop i).op s = stdSimplex.vertex i from ?_, h]
  · refine Sigma.ext rfl (heq_of_eq ?_)
    show pathClass γ = ((fromPath (pathClass γ))⁻¹⁻¹ : FundamentalGroup Y y₀).trans
      (Path.Homotopic.Quotient.refl y₀)
    rw [inv_inv, Path.Homotopic.Quotient.trans_refl]
  · rw [Subsingleton.elim s (stdSimplex.vertex 0)]
    exact stdSimplex.map_vertex _ _

/-- The class of the lift at a vertex is that of the image of any path of the plane to it. -/
theorem squareLift_vertex (S : C(ℝ × ℝ, Y)) (T : C(Simp d, ℝ × ℝ))
    (h : S (T (stdSimplex.vertex 0)) = y₀) (i : Fin (d.unop.len + 1))
    (hi : S (T (stdSimplex.vertex i)) = y₀) (γ : Path y₀ y₀)
    (c : Path (T (stdSimplex.vertex 0)) (T (stdSimplex.vertex i))) (hc : ∀ t, S (c t) = γ t) :
    (squareLift S T h).toFun (stdSimplex.vertex i) = ⟨y₀, pathClass γ⟩ := by
  refine (sigma_trans_eq h hi ((segClass (stdSimplex.vertex 0) (stdSimplex.vertex i)).map
    (S.comp T))).trans (Sigma.ext rfl (heq_of_eq ?_))
  let p := PathConnectedSpace.somePath
    (stdSimplex.vertex 0 : Simp d) (stdSimplex.vertex i)
  show ((Path.Homotopic.Quotient.map (pathClass p) (S.comp T)).cast h.symm hi.symm) = _
  rw [← Path.Homotopic.Quotient.mk_map, ← Path.Homotopic.Quotient.mk_cast]
  refine Path.Homotopic.Quotient.eq.2 ?_
  have hom := (SimplyConnectedSpace.paths_homotopic (p.map T.continuous) c).map S
  exact (hom.pathCast h.symm hi.symm).trans
    ⟨(Path.Homotopy.refl γ).cast (Path.ext (funext fun t => (hc t).symm)) rfl⟩

namespace PointAction

variable {E Q : SSet.{0}} {G : Type} [Group G] {A : SimplicialAction E Q G}
  (P : PointAction A y₀) [PathConnectedSpace Y] {k : Type} [CommRing k]

/-- **The value of a class on a square of the bundle.** -/
theorem torusValue_lifted_eq_sub {f : P.total ⟶ barSSet P.bundleGroup}
    (hf : P.lifted.freeQuotient.IsClassifying f)
    (z : groupCohomology.cocycles (Rep.trivial k P.bundleGroup k) 2)
    (Φ : Classifying.cocycles k P.total 2)
    (hΦ : cohomologyMap k f 2 (barClass P.bundleGroup k 2 (groupCohomology.π _ 2 z)) = classOf Φ)
    (e₀ : E _⦋0⦌) (x₁ x₂ : E _⦋2⦌) (a : A.sym.obj (op ⦋0⦌))
    (h₁₀ : vertexOf x₁ (0 : Fin 3) = e₀) (h₁₁ : vertexOf x₁ (1 : Fin 3) = A.act _ a e₀)
    (h₁₂ : vertexOf x₁ (2 : Fin 3) = A.act _ a e₀) (h₂₀ : vertexOf x₂ (0 : Fin 3) = e₀)
    (h₂₁ : vertexOf x₂ (1 : Fin 3) = e₀) (h₂₂ : vertexOf x₂ (2 : Fin 3) = A.act _ a e₀)
    (S : C(ℝ × ℝ, Y)) (hS00 : S (0, 0) = y₀) (hS10 : S (1, 0) = y₀) (hS01 : S (0, 1) = y₀)
    (hS11 : S (1, 1) = y₀) (ρ v v' : Path y₀ y₀) (hρ : ∀ t : unitInterval, ρ t = S (t, 0))
    (hv : ∀ t : unitInterval, v t = S (0, t)) (hv' : ∀ t : unitInterval, v' t = S (1, t))
    (hav : P.hom (A.component _ a) (fromPath (pathClass v)) = fromPath (pathClass v'))
    (hcomm : Commute (⟨(fromPath (pathClass ρ))⁻¹, A.component _ a⟩ : P.bundleGroup)
      (SemidirectProduct.inl (fromPath (pathClass v))⁻¹))
    (σ₁ σ₂ : C(Simp (op ⦋2⦌), Y))
    (hσ₁ : σ₁ = S.comp (affine ![((0 : ℝ), (0 : ℝ)), (1, 0), (1, 1)]))
    (hσ₂ : σ₂ = S.comp (affine ![((0 : ℝ), (0 : ℝ)), (0, 1), (1, 1)]))
    (hd₀ : P.total.δ 0 (P.orbit x₁ σ₁) = P.total.δ 2 (P.orbit x₂ σ₂))
    (hd₁ : P.total.δ 1 (P.orbit x₁ σ₁) = P.total.δ 1 (P.orbit x₂ σ₂))
    (hd₂ : P.total.δ 2 (P.orbit x₁ σ₁) = P.total.δ 0 (P.orbit x₂ σ₂)) :
    torusValue (groupCohomology.iCocycles (Rep.trivial k P.bundleGroup k) 2 z)
        ⟨(fromPath (pathClass ρ))⁻¹, A.component _ a⟩
        (SemidirectProduct.inl (fromPath (pathClass v))⁻¹) =
      Φ.1 (P.orbit x₁ σ₁) - Φ.1 (P.orbit x₂ σ₂) := by
  subst hσ₁ hσ₂
  let T₁ : C(Simp (op ⦋2⦌), ℝ × ℝ) := affine ![((0 : ℝ), (0 : ℝ)), (1, 0), (1, 1)]
  let T₂ : C(Simp (op ⦋2⦌), ℝ × ℝ) := affine ![((0 : ℝ), (0 : ℝ)), (0, 1), (1, 1)]
  have hT : ∀ (p : Fin 3 → ℝ × ℝ) (i : Fin 3), affine p (stdSimplex.vertex i) = p i := fun p i => by
    simp [affine_apply, stdSimplex.vertex, Pi.single_apply]
  have h₁0 : T₁ (stdSimplex.vertex 0) = (0, 0) := hT _ 0
  have h₂0 : T₂ (stdSimplex.vertex 0) = (0, 0) := hT _ 0
  let L₁ := squareLift (y₀ := y₀) S T₁ (by rw [h₁0]; exact hS00)
  let L₂ := squareLift (y₀ := y₀) S T₂ (by rw [h₂0]; exact hS00)
  -- straight paths in the plane
  let line : ∀ P Q : ℝ × ℝ, Path P Q := fun P Q =>
    ⟨⟨fun t => (1 - (t : ℝ)) • P + (t : ℝ) • Q, by fun_prop⟩, by simp, by simp⟩
  let bottom : Path ((0 : ℝ), (0 : ℝ)) (1, 0) := line _ _
  let side : Path ((0 : ℝ), (0 : ℝ)) (0, 1) := line _ _
  let corner : Path ((0 : ℝ), (0 : ℝ)) (1, 1) := bottom.trans (line _ _)
  have hbottom : ∀ t, S (bottom t) = ρ t := fun t => by
    rw [hρ]; exact congrArg S (by simp [bottom, line])
  have hside : ∀ t, S (side t) = v t := fun t => by
    rw [hv]; exact congrArg S (by simp [side, line])
  have hcorner : ∀ t, S (corner t) = (ρ.trans v') t := fun t => by
    simp only [corner, Path.trans_apply]
    split
    · exact hbottom _
    · rw [hv']; exact congrArg S (Prod.ext (by simp [line]) (by simp [line]))
  have hrefl : ∀ (c : ℝ × ℝ) (t : unitInterval), Path.refl c t = c := fun _ _ => rfl
  let e : E _⦋0⦌ × LiftedSimplex y₀ (op ⦋0⦌) := (e₀, baseLift (op ⦋0⦌))
  let u : FundamentalGroup Y y₀ → A.sym.obj (op ⦋0⦌) → P.liftedSym (op ⦋0⦌) := fun γ b => ⟨γ, b⟩
  have hact : ∀ γ b, P.lifted.act (op ⦋0⦌) (u γ b) e =
      (A.act _ b e₀, PathCover.deck γ (baseLift (op ⦋0⦌))) := fun γ b =>
    Prod.ext rfl (congrArg (PathCover.deck γ) (P.moveLift_baseLift b))
  have vert : ∀ (x : E _⦋2⦌) (L : LiftedSimplex y₀ (op ⦋2⦌)) (i : Fin 3) (γ : Path y₀ y₀)
      (b : A.sym.obj (op ⦋0⦌)), vertexOf x i = A.act _ b e₀ →
      L.toFun (stdSimplex.vertex i) = ⟨y₀, pathClass γ⟩ →
      vertexOf (X := (E ⊗ PathCover y₀ : SSet.{0})) (n := op ⦋2⦌) (x, L) i =
        P.lifted.act (op ⦋0⦌) (u (fromPath (pathClass γ))⁻¹ b) e := fun x L i γ b hx hL => by
    rw [hact]
    exact Prod.ext hx (vertexOf_pathCover (d := op ⦋2⦌) L i γ hL)
  have hone : A.act _ (1 : A.sym.obj (op ⦋0⦌)) e₀ = e₀ := A.act_one _ _
  have hu0 : u (fromPath (pathClass (Path.refl y₀)))⁻¹ 1 = 1 := by
    refine SemidirectProduct.ext ?_ rfl
    show (fromPath (pathClass (Path.refl y₀)))⁻¹ = (1 : FundamentalGroup Y y₀)
    exact inv_eq_one.2 rfl
  have hmul : fromPath (pathClass (ρ.trans v')) =
      fromPath (pathClass v') * fromPath (pathClass ρ) := by
    rw [FundamentalGroup.mul_def, Path.Homotopic.Quotient.mk_trans]
  have hab : SemidirectProduct.map (MonoidHom.id _) (A.component _) (fun _ => rfl)
      (u (fromPath (pathClass (ρ.trans v')))⁻¹ a) =
      (⟨(fromPath (pathClass ρ))⁻¹, A.component _ a⟩ : P.bundleGroup) *
        SemidirectProduct.inl (fromPath (pathClass v))⁻¹ := by
    refine SemidirectProduct.ext ?_ (mul_one _).symm
    show (fromPath (pathClass (ρ.trans v')))⁻¹ =
      (fromPath (pathClass ρ))⁻¹ * P.hom (A.component _ a) (fromPath (pathClass v))⁻¹
    rw [map_inv, hav, hmul, mul_inv_rev]
  have hb : SemidirectProduct.map (MonoidHom.id _) (A.component _) (fun _ => rfl)
      (u (fromPath (pathClass v))⁻¹ 1) =
      (SemidirectProduct.inl (fromPath (pathClass v))⁻¹ : P.bundleGroup) :=
    SemidirectProduct.ext rfl (map_one _)
  have key := torusValue_eq_sub P.lifted hf z Φ hΦ e (x₁, L₁) (x₂, L₂)
    (u (fromPath (pathClass ρ))⁻¹ a) (u (fromPath (pathClass v))⁻¹ 1)
    (u (fromPath (pathClass (ρ.trans v')))⁻¹ a)
    (by
      refine (vert x₁ L₁ 0 (Path.refl y₀) 1 (h₁₀.trans hone.symm) ?_).trans ?_
      · exact squareLift_vertex S T₁ _ 0 (by rw [h₁0]; exact hS00) _ (Path.refl _)
          fun t => by rw [hrefl, h₁0]; exact hS00
      · rw [hu0]; exact P.lifted.act_one _ _)
    (vert x₁ L₁ 1 ρ a h₁₁ (squareLift_vertex S T₁ _ 1 (by erw [hT]; exact hS10) _
      (bottom.cast h₁0 (hT _ 1)) hbottom))
    (vert x₁ L₁ 2 (ρ.trans v') a h₁₂ (squareLift_vertex S T₁ _ 2 (by erw [hT]; exact hS11) _
      (corner.cast h₁0 (hT _ 2)) hcorner))
    (by
      refine (vert x₂ L₂ 0 (Path.refl y₀) 1 (h₂₀.trans hone.symm) ?_).trans ?_
      · exact squareLift_vertex S T₂ _ 0 (by rw [h₂0]; exact hS00) _ (Path.refl _)
          fun t => by rw [hrefl, h₂0]; exact hS00
      · rw [hu0]; exact P.lifted.act_one _ _)
    (vert x₂ L₂ 1 v 1 (h₂₁.trans hone.symm) (squareLift_vertex S T₂ _ 1
      (by erw [hT]; exact hS01) _ (side.cast h₂0 (hT _ 1)) hside))
    (vert x₂ L₂ 2 (ρ.trans v') a h₂₂ (squareLift_vertex S T₂ _ 2 (by erw [hT]; exact hS11) _
      (corner.cast h₂0 (hT _ 2)) hcorner))
    (hab.trans (congrArg _ hb.symm))
    (hab.trans (hcomm.eq.trans (congrArg (· * _) hb.symm)))
    hd₀ hd₁ hd₂
  erw [hb] at key
  exact key

end PointAction

end StableMappingClass.Recon
