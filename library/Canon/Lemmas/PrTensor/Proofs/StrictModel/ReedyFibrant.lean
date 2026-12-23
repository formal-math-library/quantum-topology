import Canon.Bridge.Proofs.InfinityCat.ClassifyingFibrant
import Canon.Bridge.Proofs.InfinityCat.SimplicialSpaceFibrant
import Canon.PrTensor.Presentation.Proofs.Model4.Labels.StrictLifts

/-!
# Reedy fibrant simplicial spaces are injectively fibrant

A simplicial space into which restriction of maps along every monomorphism of discrete simplicial
spaces is a Kan fibration is injectively fibrant.

## Main results

* `Canon.SimplicialSpace.IsDiscretelyFibrant.isInjectivelyFibrant`
-/

universe u

open CategoryTheory Simplicial Opposite HomotopicalAlgebra
open SSet.modelCategoryQuillen

noncomputable section

namespace Canon.SimplicialSpace

variable {X : SimplicialSpace.{u}} {U V K L : SSet.{u}}

/-- Families, indexed by `U`, of maps out of a discrete simplicial space are maps into the vertices
of the levelwise families. -/
def familyEquiv (X : SimplicialSpace.{u}) (U K : SSet.{u}) :
    (U ⟶ mapSpace (discreteSpace K) X) ≃ (K ⟶ levelVertices (X ⋙ ihom U)) :=
  (mapSpace.cotensorEquiv U).trans (discreteHomEquiv K (X ⋙ ihom U))

theorem familyEquiv_precomp (c : K ⟶ L) (ψ : U ⟶ mapSpace (discreteSpace L) X) :
    familyEquiv X U K (ψ ≫ mapSpace.precomp (discreteSpaceMap c) X) = c ≫ familyEquiv X U L ψ :=
  congrArg (discreteHomEquiv K (X ⋙ ihom U)) (mapSpace.cotensorEquiv_precomp _ ψ)

theorem familyEquiv_comp (i : V ⟶ U) (ψ : U ⟶ mapSpace (discreteSpace K) X) :
    familyEquiv X V K (i ≫ ψ) =
      familyEquiv X U K ψ ≫ levelVerticesMap (Functor.whiskerLeft X (MonoidalClosed.pre i)) :=
  congrArg (discreteHomEquiv K (X ⋙ ihom V)) (mapSpace.cotensorEquiv_comp i ψ)

/-- Families of points of the levels, as maps out of standard simplices. -/
def levelFamily {a : SimplexCategory} (f : U ⟶ X.obj (op a)) :
    SSet.stdSimplex.{u}.obj a ⟶ levelVertices (X ⋙ ihom U) :=
  familyEquiv X U _ (f ≫ (evalStd a X).inv)

theorem map_levelFamily {a b : SimplexCategory} (θ : a ⟶ b) (f : U ⟶ X.obj (op b)) :
    SSet.stdSimplex.map θ ≫ levelFamily f = levelFamily (f ≫ X.map θ.op) := by
  rw [levelFamily, levelFamily, ← familyEquiv_precomp, Category.assoc, Category.assoc]
  congr 2
  rw [Iso.inv_comp_eq, ← reassoc_of% evalStd_naturality θ X, Iso.hom_inv_id, Category.comp_id]

theorem map_map_levelFamily {a b c : SimplexCategory} (θ : a ⟶ b) (η : b ⟶ c)
    (f : U ⟶ X.obj (op c)) :
    SSet.stdSimplex.map θ ≫ SSet.stdSimplex.map η ≫ levelFamily f =
      levelFamily (f ≫ X.map (θ ≫ η).op) := by
  rw [map_levelFamily, map_levelFamily, Category.assoc, ← Functor.map_comp, ← op_comp]

/-- Families of points with compatible faces glue to a map out of the boundary. -/
theorem exists_boundaryFamily {m : ℕ} (f : Fin (m + 2) → (U ⟶ X.obj (op ⦋m⦌)))
    (hf : ∀ p p' (e e' : (⦋m⦌ : SimplexCategory) ⟶ ⦋m⦌),
      e ≫ SimplexCategory.δ p = e' ≫ SimplexCategory.δ p' →
        f p ≫ X.map e.op = f p' ≫ X.map e'.op) :
    ∃ φ : (∂Δ[m + 1] : SSet.{u}) ⟶ levelVertices (X ⋙ ihom U),
      ∀ p, SSet.boundary.ι p ≫ φ = levelFamily (f p) := by
  cases m with
  | zero => exact BoundaryColimit.exists_desc_one fun p ↦ levelFamily (f p)
  | succ k =>
    refine BoundaryColimit.exists_desc (fun p ↦ levelFamily (f p)) fun p p' h ↦ ?_
    let a := SimplexCategory.δ (p'.pred (Fin.ne_zero_of_lt h))
    let a' := SimplexCategory.δ (p.castPred (Fin.ne_last_of_lt h))
    have : Epi (SSet.stdSimplex.map (SimplexCategory.σ (n := k) 0) :
        (Δ[k + 1] : SSet.{u}) ⟶ Δ[k]) :=
      (SplitEpi.map { section_ := SimplexCategory.δ (Fin.castSucc (0 : Fin (k + 1)))
                      id := SimplexCategory.δ_comp_σ_self :
                    SplitEpi (SimplexCategory.σ (n := k) 0) }
        SSet.stdSimplex.{u}).epi
    rw [← cancel_epi (SSet.stdSimplex.map (SimplexCategory.σ (n := k) 0) :
      (Δ[k + 1] : SSet.{u}) ⟶ Δ[k])]
    change SSet.stdSimplex.map _ ≫ SSet.stdSimplex.map a ≫ levelFamily (f p) =
      SSet.stdSimplex.map _ ≫ SSet.stdSimplex.map a' ≫ levelFamily (f p')
    refine (map_map_levelFamily _ a (f p)).trans
      (Eq.trans ?_ (map_map_levelFamily _ a' (f p')).symm)
    refine congrArg levelFamily (hf p p' (SimplexCategory.σ 0 ≫ a) (SimplexCategory.σ 0 ≫ a') ?_)
    rw [Category.assoc, Category.assoc]
    refine congrArg (SimplexCategory.σ 0 ≫ ·) ?_
    have := SimplexCategory.δ_comp_δ (i := p.castPred (Fin.ne_last_of_lt h))
      (j := p'.pred (Fin.ne_zero_of_lt h)) (by
        have : (p : ℕ) < p' := h
        simp only [Fin.le_def, Fin.coe_castPred, Fin.val_pred]
        omega)
    simpa [a, a'] using this.symm

/-- A simplicial space into which restriction along every monomorphism of discrete simplicial spaces
is a Kan fibration is injectively fibrant. -/
theorem IsDiscretelyFibrant.isInjectivelyFibrant (hX : X.IsDiscretelyFibrant) :
    IsInjectivelyFibrant X := by
  have := hX.kanComplex_mapSpace (SSet.stdSimplex.{u}.obj ⦋0⦌)
  have : SSet.KanComplex (X.obj (op ⦋0⦌)) := isFibrant_of_fibration (evalStd ⦋0⦌ X).inv
  refine isInjectivelyFibrant_of_boundary_lifting fun m U L hL t f hf hft ↦ ?_
  obtain ⟨φ, hφ⟩ := exists_boundaryFamily f hf
  have := hX.kanComplex_mapSpace (SSet.stdSimplex.{u}.obj ⦋m + 1⦌)
  have := hX.kanComplex_mapSpace (∂Δ[m + 1] : SSet.{u})
  let ρ := mapSpace.precomp (discreteSpaceMap (∂Δ[m + 1] : (Δ[m + 1] : SSet.{u}).Subcomplex).ι) X
  have : Fibration ρ := hX _ inferInstance
  have hι : ∀ p, SSet.boundary.ι p ≫ (∂Δ[m + 1] : (Δ[m + 1] : SSet.{u}).Subcomplex).ι =
      SSet.stdSimplex.map (SimplexCategory.δ p) := fun p ↦ SSet.boundary.ι_ι p
  let k := (familyEquiv X U _).symm φ
  have hk : familyEquiv X U _ k = φ := Equiv.apply_symm_apply _ _
  have hface : ∀ {V : SSet.{u}} (s : V ⟶ mapSpace (discreteSpace (Δ[m + 1] : SSet.{u})) X) p,
      SSet.boundary.ι p ≫ familyEquiv X V _ (s ≫ ρ) =
        levelFamily (s ≫ (evalStd _ X).hom ≫ X.map (SimplexCategory.δ p).op) := fun s p ↦ by
    refine (congrArg (_ ≫ ·) (familyEquiv_precomp _ s)).trans ((Category.assoc _ _ _).symm.trans
      ((congrArg (· ≫ _) (hι p)).trans ?_))
    have h := map_levelFamily (SimplexCategory.δ p) (s ≫ (evalStd _ X).hom)
    rw [levelFamily, Category.assoc, Iso.hom_inv_id, Category.comp_id, Category.assoc] at h
    exact h
  have hkι : ∀ p, SSet.boundary.ι p ≫ familyEquiv X _ _ (L.ι ≫ k) = levelFamily (L.ι ≫ f p) :=
    fun p ↦ by
      rw [familyEquiv_comp, hk, reassoc_of% hφ p, levelFamily, levelFamily, Category.assoc,
        ← familyEquiv_comp]
  obtain ⟨t', h₁, h₂⟩ := exists_lift_of_isWeakEquivalence ρ L.ι hL (t ≫ (evalStd _ X).inv) k
    ((familyEquiv X _ _).injective (SSet.boundary.hom_ext fun p ↦ by
      rw [hface, hkι, ← hft, Category.assoc, Iso.inv_hom_id_assoc]))
  refine ⟨t' ≫ (evalStd _ X).hom, ?_, fun p ↦ ?_⟩
  · rw [reassoc_of% h₁, Iso.inv_hom_id, Category.comp_id]
  · have h := (hface t' p).symm.trans ((congrArg (fun s ↦ SSet.boundary.ι p ≫ familyEquiv X U _ s)
      h₂).trans ((congrArg (_ ≫ ·) hk).trans (hφ p)))
    rw [Category.assoc]
    exact (cancel_mono (evalStd _ X).inv).1 ((familyEquiv X U _).injective h)

end Canon.SimplicialSpace

end
