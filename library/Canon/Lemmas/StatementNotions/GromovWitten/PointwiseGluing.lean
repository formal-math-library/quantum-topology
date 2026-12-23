import Mathlib.AlgebraicGeometry.AlgClosed.Basic
import Mathlib.AlgebraicGeometry.Gluing

/-!
# Morphisms given on closed points

Over an algebraically closed field, a map of points from a reduced scheme to a separated one that
is locally a morphism, on closed points, comes from a morphism.

## Main results

* `StatementNotions.GromovWitten.exists_hom_of_locally`.
-/

open AlgebraicGeometry CategoryTheory Limits TopologicalSpace

universe u

namespace StatementNotions.GromovWitten

variable {k : Type u} [Field k] [IsAlgClosed k] {X Y : Scheme.{u}}

/-- A map of points that agrees near each point with a morphism over the field, on closed points,
agrees with one morphism on all closed points. -/
theorem exists_hom_of_locally (f : X ⟶ Spec (.of k)) (g : Y ⟶ Spec (.of k))
    [LocallyOfFiniteType f] [LocallyOfFiniteType g] [IsReduced X] [IsSeparated g] (μ : X → Y)
    (h : ∀ x : X, ∃ (U : X.Opens) (m : U.toScheme ⟶ Y), x ∈ U ∧ m ≫ g = U.ι ≫ f ∧
      ∀ u : U.toScheme, IsClosed {U.ι u} → m u = μ (U.ι u)) :
    ∃ m : X ⟶ Y, m ≫ g = f ∧ ∀ x, IsClosed {x} → m x = μ x := by
  choose U m hU hm hμ using h
  have hX : JacobsonSpace X := LocallyOfFiniteType.jacobsonSpace f
  let 𝒰 : X.OpenCover := X.openCoverOfIsOpenCover U
    (IsOpenCover.mk (top_le_iff.1 fun x _ ↦ Opens.mem_iSup.2 ⟨x, hU x⟩))
  have hover (x y : X) :
      pullback.fst (U x).ι (U y).ι ≫ m x = pullback.snd (U x).ι (U y).ι ≫ m y := by
    have h1 : (pullback.fst (U x).ι (U y).ι ≫ m x) ≫ g =
        (pullback.fst (U x).ι (U y).ι ≫ (U x).ι) ≫ f := by simp [hm]
    have : IsReduced (pullback (U x).ι (U y).ι) :=
      isReduced_of_isOpenImmersion (pullback.fst (U x).ι (U y).ι)
    have : LocallyOfFiniteType ((pullback.fst (U x).ι (U y).ι ≫ m x) ≫ g) := by
      rw [h1]
      infer_instance
    refine ext_of_apply_eq g Set.univ isClosed_univ.isLocallyClosed dense_univ (fun p _ hp ↦ ?_) ?_
    · have h2 : (U x).ι (pullback.fst (U x).ι (U y).ι p) =
          (U y).ι (pullback.snd (U x).ι (U y).ι p) := by
        rw [← Scheme.Hom.comp_apply, ← Scheme.Hom.comp_apply, pullback.condition]
      have h3 : IsClosed {(U x).ι (pullback.fst (U x).ι (U y).ι p)} := by
        have := (pullback.fst (U x).ι (U y).ι ≫ (U x).ι).isOpenEmbedding.preimage_closedPoints
        rw [← Scheme.Hom.comp_apply]
        exact (Set.ext_iff.1 this p).2 hp
      rw [Scheme.Hom.comp_apply, Scheme.Hom.comp_apply, hμ x _ h3, hμ y _ (h2 ▸ h3), h2]
    · rw [h1, pullback.condition]
      simp [hm]
  obtain ⟨φ, hφ⟩ : ∃ φ : X ⟶ Y, ∀ x, (U x).ι ≫ φ = m x :=
    ⟨𝒰.glueMorphisms m hover, 𝒰.ι_glueMorphisms m hover⟩
  refine ⟨φ, Scheme.Cover.hom_ext 𝒰 _ _ fun x ↦ ?_, fun x hx ↦ ?_⟩
  · exact (Category.assoc _ _ _).symm.trans ((congr($(hφ x) ≫ g)).trans (hm x))
  · obtain ⟨u, hu⟩ : ∃ u : (U x).toScheme, (U x).ι u = x := ⟨⟨x, hU x⟩, rfl⟩
    have h1 := hμ x u (by rwa [hu])
    rwa [← hφ x, Scheme.Hom.comp_apply, hu] at h1

end StatementNotions.GromovWitten
