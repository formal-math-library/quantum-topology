/-
Closed surface groups with a maximal free abelian subgroup of rank two and index two.
-/
import Canon.Manifold3.Fibration.Proofs.SurfaceTorsion
import Canon.Manifold3.Hyperbolisation.Proofs.Exceptional.IndexTwoGroup
import Canon.Manifold3.TorusDecomposition.Proofs.Position.Thick
import Canon.Other.Proofs.Lemmas.Combinatorics.SurfaceWord.Abelianization
import Canon.Other.Proofs.Lemmas.Manifold.PeripheralRigid.WallGroup
import Canon.Other.Proofs.Lemmas.Manifold.SurfaceCells.FundamentalGroup

/-!
# Surface groups with a maximal `ℤ²` of index two

A compact surface whose group has a subgroup of index two isomorphic to `ℤ²` that contains every
other such subgroup is closed and its group has a non-trivial homomorphism to the integers.

* `Canon.manifoldBoundary_eq_empty_of_prod_subgroup`;
* `Canon.exists_hom_ne_one_of_index_eq_two`.

This file contains auxiliary lemmas only.
-/

open Set Function
open scoped Manifold ContDiff

namespace Canon

/-- A compact surface whose fundamental group holds a `ℤ²` has no boundary. -/
theorem manifoldBoundary_eq_empty_of_prod_subgroup {F : Type} [TopologicalSpace F] [CompactSpace F]
    [ConnectedSpace F] (hF : IsTopologicalManifoldWithBoundary 2 F) (x : F)
    {P : Subgroup (FundamentalGroup F x)} (e : P ≃* Multiplicative (ℤ × ℤ)) :
    manifoldBoundary 2 F = ∅ := by
  by_contra hb
  have := hF.isFreeGroup_of_manifoldBoundary_nonempty (nonempty_iff_ne_empty.2 hb) x
  have hP : IsFreeGroup P := subgroupIsFreeOfIsFree P
  refine NormalSurfaces.TorusPosition.not_isCyclic_lattice ?_
  have := NormalSurfaces.TorusPosition.isCyclic_of_isFreeGroup (G := P) fun a b =>
    e.injective (by rw [map_mul, map_mul, mul_comm])
  exact isCyclic_of_surjective e.toMonoidHom e.surjective

/-- A group whose abelianisation is a lattice of positive rank has independent homomorphisms to
the integers, one for each coordinate. -/
theorem exists_hom_toAdd_eq {G : Type*} [Group G] {ι B : Type*} [DecidableEq ι] [AddCommGroup B]
    (e : Additive (Abelianization G) ≃+ (ι → ℤ) × B) (i : ι) :
    ∃ φ : G →* Multiplicative ℤ, ∀ v : (ι → ℤ) × B, ∃ g, (φ g).toAdd = v.1 i ∧
      e (Additive.ofMul (Abelianization.of g)) = v := by
  let f : Additive (Abelianization G) →+ ℤ :=
    (Pi.evalAddMonoidHom (fun _ : ι => ℤ) i).comp ((AddMonoidHom.fst _ _).comp e.toAddMonoidHom)
  refine ⟨(AddMonoidHom.toMultiplicativeRight f).comp Abelianization.of, fun v => ?_⟩
  obtain ⟨g, hg⟩ : ∃ g, Abelianization.of g = (e.symm v).toMul :=
    QuotientGroup.mk_surjective _
  refine ⟨g, ?_, ?_⟩
  · show f (Additive.ofMul (Abelianization.of g)) = _
    rw [hg]
    simp [f]
  · rw [hg]
    simp

/-- If any two homomorphisms to the integers are dependent, the abelianisation has at most one
free coordinate. -/
theorem subsingleton_of_dependent_homs {G : Type*} [Group G] {ι B : Type*} [DecidableEq ι]
    [AddCommGroup B] (e : Additive (Abelianization G) ≃+ (ι → ℤ) × B)
    (h : ∀ φ ψ : G →* Multiplicative ℤ, ∃ a b : ℤ, (a ≠ 0 ∨ b ≠ 0) ∧ ∀ g, φ g ^ a * ψ g ^ b = 1) :
    Subsingleton ι := by
  refine ⟨fun i j => by_contra fun hij => ?_⟩
  obtain ⟨φ, hφ⟩ := exists_hom_toAdd_eq e i
  obtain ⟨ψ, hψ⟩ := exists_hom_toAdd_eq e j
  obtain ⟨a, b, hab, hg⟩ := h φ ψ
  have key : ∀ v : ι → ℤ, a * v i + b * v j = 0 := fun v => by
    obtain ⟨g, hg₁, hgv⟩ := hφ (v, 0)
    obtain ⟨g', hg₂, hgv'⟩ := hψ (v, 0)
    have hgg : Abelianization.of g = Abelianization.of g' :=
      Additive.ofMul.injective (e.injective (hgv.trans hgv'.symm))
    have : ψ g = ψ g' := by
      rw [← Abelianization.lift_apply_of ψ, hgg, Abelianization.lift_apply_of]
    have h0 := congrArg Multiplicative.toAdd (hg g)
    simp [this, hg₁, hg₂] at h0
    exact h0
  rcases hab with ha | hb
  · exact ha (by simpa [hij, Ne.symm hij] using key (Pi.single i 1))
  · exact hb (by simpa [hij, Ne.symm hij] using key (Pi.single j 1))

/-- A closed surface group with a maximal `ℤ²` of index two maps onto the integers. -/
theorem exists_hom_ne_one_of_index_eq_two {F : Type} [TopologicalSpace F] [T2Space F]
    [CompactSpace F] [ConnectedSpace F] [ChartedSpace (EuclideanSpace ℝ (Fin 2)) F]
    [IsManifold (𝓡 2) ∞ F] (x : F) {P : Subgroup (FundamentalGroup F x)}
    (e : P ≃* Multiplicative (ℤ × ℤ)) (h2 : P.index = 2)
    (hmax : ∀ H : Subgroup (FundamentalGroup F x),
      Nonempty (H ≃* Multiplicative (ℤ × ℤ)) → H ≤ P) :
    ∃ φ : FundamentalGroup F x →* Multiplicative ℤ, φ ≠ 1 := by
  have hdep := Subgroup.exists_zpow_mul_zpow_eq_one_of_index_eq_two e h2 hmax
  have hint : ∀ y : F, y ∈ (𝓡 2).interior F := fun y =>
    BoundarylessManifold.isInteriorPoint (I := 𝓡 2) (x := y)
  rcases (SurfaceCells.surfaceGroup_of_forall_mem_interior (I := 𝓡 2)
    finrank_euclideanSpace_fin hint x).1 with ⟨g, ⟨f⟩⟩ | ⟨k, hk, ⟨f⟩⟩
  · exfalso
    obtain ⟨a⟩ := SurfaceWord.nonempty_addEquiv_abelianization_orientableWord g
    let a' : Additive (Abelianization (FundamentalGroup F x)) ≃+ (Fin g × Fin 2 → ℤ) × Unit :=
      (MulEquiv.toAdditive f.abelianizationCongr).trans (a.trans AddEquiv.prodUnique.symm)
    have := subsingleton_of_dependent_homs a' hdep
    rcases Nat.eq_zero_or_pos g with rfl | hg
    · have : Subsingleton (PresentedGroup {SurfaceWord.orientableWord 0}) := by
        refine ⟨fun u v => ?_⟩
        induction u using QuotientGroup.induction_on with | H u => ?_
        induction v using QuotientGroup.induction_on with | H v => ?_
        rw [Subsingleton.elim u v]
      have := f.toEquiv.subsingleton
      have : Subsingleton P := inferInstance
      have := e.symm.toEquiv.subsingleton
      exact absurd (Subsingleton.elim (Multiplicative.ofAdd ((1 : ℤ), (0 : ℤ))) 1) (by decide)
    · have := Subsingleton.elim ((⟨0, hg⟩ : Fin g), (0 : Fin 2)) (⟨0, hg⟩, 1)
      simp at this
  · obtain ⟨n, rfl⟩ : ∃ n, k = n + 1 := ⟨k - 1, by omega⟩
    rcases Nat.eq_zero_or_pos n with rfl | hn
    · exfalso
      obtain ⟨c⟩ := nonempty_mulEquiv_squaresWord_one
      have := Finite.of_equiv _ (f.trans c).symm.toEquiv
      have := Finite.of_equiv _ e.toEquiv
      exact (inferInstance : Infinite (Multiplicative (ℤ × ℤ))).not_finite this
    obtain ⟨a⟩ := SurfaceWord.nonempty_addEquiv_abelianization_squaresWord n
    obtain ⟨φ, hφ⟩ := exists_hom_toAdd_eq
      ((MulEquiv.toAdditive f.abelianizationCongr).trans a) ⟨0, hn⟩
    obtain ⟨g, hg, -⟩ := hφ (Pi.single ⟨0, hn⟩ 1, 0)
    refine ⟨φ, fun h => ?_⟩
    simp [h] at hg

end Canon
