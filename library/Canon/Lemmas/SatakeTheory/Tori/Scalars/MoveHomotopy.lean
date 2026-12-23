import Canon.Lemmas.SatakeTheory.Tori.Scalars.PointMoves

/-!
# Spectral points moved over the same tuples

A spectral point that is moved over its own tuple only loses the change of operation of its maps.
This is homotopic to doing nothing, over the tuples.

## Main results

* `SatakeTheory.IsMove.exists_homotopy`: the homotopy.
-/

universe u

open CategoryTheory AlgebraicGeometry Simplicial Opposite Limits MonoidalCategory
  CartesianMonoidalCategory DerivedGeometry InfinityCat LanglandsStatement SSet
  SSet.ArrowRetraction
open LanglandsTheory.SpectralFibration (Triples tripleAlgebras exists_transfer_homotopy)

noncomputable section

namespace SatakeTheory

variable {k : Type u} [Field k] {X : Over (Spec (CommRingCat.of k))} {W : Prestack k}
  {K M : SSet.{u + 1}} {q : K ⟶ (heckeTuples X).left} {q' : M ⟶ (heckeTuples X).left}

/-- The map of a restricted family over given tuples. -/
theorem pointValue_comp_of_eq {c : M ⟶ K} (hc : c ≫ q = q') {w : K ⟶ (localSystemPoints X W).left}
    (h : w ≫ (localSystemPoints X W).hom = q)
    (h' : (c ≫ w) ≫ (localSystemPoints X W).hom = q') :
    pointValue (c ≫ w) h' = arrowTriplesMap c hc (heckeSupport X).hom ≫ pointValue w h := by
  subst hc
  exact pointValue_comp c w h

/-- **A move over the same tuples is homotopic to doing nothing.** -/
theorem IsMove.exists_homotopy {w w' : K ⟶ (localSystemPoints X W).left} (h : IsMove w w')
    (e : w' ≫ (localSystemPoints X W).hom = w ≫ (localSystemPoints X W).hom) :
    ∃ H : K ⊗ Δ[1] ⟶ (localSystemPoints X W).left, ι₀ ≫ H = w' ∧ ι₁ ≫ H = w ∧
      H ≫ (localSystemPoints X W).hom = fst _ _ ≫ w ≫ (localSystemPoints X W).hom := by
  let N := (heckeSupport X).hom
  let q := w ≫ (localSystemPoints X W).hom
  obtain ⟨G, hG, hw⟩ := h.exists_transfer e
  obtain ⟨Φ, hΦ₀, hΦ₁, hΦ, -⟩ := exists_transfer_homotopy q G hG.point (by
    rw [← hG.algebras]
    exact CartesianMonoidalCategory.hom_ext _ _
      (by rw [lift_fst, Category.assoc]; exact hG.operations) (by rw [lift_snd, Category.assoc]))
    hG.ends
  let S : Triples (fst K Δ[1] ≫ q) ⟶ Triples q ⊗ Δ[1] :=
    lift (arrowTriplesMap (fst K Δ[1]) rfl N) (triplePoint _ N ≫ snd _ _)
  obtain ⟨H, hH, hv⟩ := exists_point (fst K Δ[1] ≫ q) (S ≫ Φ ≫ pointValue w rfl) (by
    rw [Category.assoc, Category.assoc, pointValue_proj]
    refine (congrArg (S ≫ ·) hΦ).trans ?_
    refine (lift_fst_assoc _ _ _).trans ((Category.assoc _ _ _).symm.trans ?_)
    exact congrArg (· ≫ _) (arrowTriplesMap_end _ _ _))
  have hι : ∀ (i : Fin 2) (j : K ⟶ K ⊗ Δ[1]) (j' : Triples q ⟶ Triples q ⊗ Δ[1])
      (hj : j = lift (𝟙 K) (SSet.const (stdSimplex.obj₀Equiv.symm i)))
      (hj' : j' = lift (𝟙 _) (SSet.const (stdSimplex.obj₀Equiv.symm i)))
      (w'' : K ⟶ (localSystemPoints X W).left) (hw'' : w'' ≫ (localSystemPoints X W).hom = q)
      (hv'' : pointValue w'' hw'' = j' ≫ Φ ≫ pointValue w rfl), j ≫ H = w'' := by
    rintro i _ _ rfl rfl w'' hw'' hv''
    have hc : lift (𝟙 K) (SSet.const (stdSimplex.obj₀Equiv.symm i)) ≫ fst K Δ[1] ≫ q = q := by
      rw [lift_fst_assoc, Category.id_comp]
    refine points_ext (q := q) (by rw [Category.assoc, hH, hc]) hw'' ?_
    rw [pointValue_comp_of_eq hc hH, hv, hv'', ← Category.assoc]
    refine congrArg (· ≫ _) (CartesianMonoidalCategory.hom_ext _ _ ?_ ?_)
    · rw [Category.assoc, lift_fst, lift_fst, arrowTriplesMap_comp]
      exact arrowTriplesMap_id _ _ (lift_fst _ _) _
    · rw [Category.assoc, lift_snd, lift_snd, ← Category.assoc, arrowTriplesMap_point,
        Category.assoc, lift_snd, SSet.comp_const]
  refine ⟨H, hι 0 ι₀ ι₀ rfl rfl w' e ?_, hι 1 ι₁ ι₁ rfl rfl w rfl ?_, hH⟩
  · rw [hw, ← hΦ₀, Category.assoc]
  · rw [← Category.assoc, hΦ₁, Category.id_comp]

end SatakeTheory
