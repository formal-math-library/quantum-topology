import Canon.Lemmas.SingularHomology.Pair
import Canon.Lemmas.SingularHomology.RelativeFunctor

/-!
# The second homology of a pair on a sphere and a disc

## Main results

* `AlgebraicTopology.relativeHomology.exists_sphere_disc`: if the second homology of `X` comes from
  a sphere and the loops of `L` bound in `X`, then `H₂(X, L)` is free on the sphere and a class
  bounded by a generator of `H₁(L)`.
-/

open CategoryTheory

noncomputable section

namespace AlgebraicTopology

universe u

variable {M : Type u} [TopologicalSpace M]

/-- If `H₁(X) = 0`, `H₂(P) → H₂(X)` is bijective with `H₂(P)` infinite cyclic, `H₁(L)` is
infinite cyclic and `H₂(L) = 0`, then `H₂(X, L)` is free on the image of a generator of `H₂(P)`
and a class whose boundary generates `H₁(L)`. -/
theorem relativeHomology.exists_sphere_disc (X P L : Set M) (hP : P ⊆ X) (hL : L ⊆ X)
    (hX : Subsingleton ((singularChainComplexB ℤ ↥X).homology 1))
    (hPX : Function.Bijective (inclusionHomologyMap ℤ X P hP 2).hom)
    (φ : (singularChainComplexB ℤ ↥P).homology 2 ≃ₗ[ℤ] ℤ)
    (hL2 : Subsingleton ((singularChainComplexB ℤ ↥L).homology 2))
    (ψ : (singularChainComplexB ℤ ↥L).homology 1 ≃ₗ[ℤ] ℤ) :
    ∃ (e : relativeHomology ℤ X L hL 2 ≃ₗ[ℤ] ℤ × ℤ)
      (g : relativeHomology ℤ P ∅ (Set.empty_subset P) 2) (b : relativeHomology ℤ X L hL 2),
      (∀ c, ∃ k : ℤ, k • g = c) ∧
        e ((relativeHomology.map ℤ (ContinuousMap.id M) (Set.empty_subset P) hL hP
          (Set.mapsTo_empty _ _) 2).hom g) = (1, 0) ∧
        e b = (0, 1) ∧
        Function.Bijective fun k : ℤ => k • (relativeHomology.boundary ℤ X L hL 1).hom b := by
  obtain ⟨b, hb⟩ : ∃ b, (relativeHomology.boundary ℤ X L hL 1).hom b = ψ.symm 1 :=
    (relativeHomology.inclusionHomologyMap_eq_zero_iff ℤ X L hL 1 _).1 (Subsingleton.elim _ _)
  let χ := (LinearEquiv.ofBijective (inclusionHomologyMap ℤ X P hP 2).hom hPX).symm.trans φ
  have hχ : ∀ y, χ ((inclusionHomologyMap ℤ X P hP 2).hom y) = φ y := fun y => by
    show φ ((LinearEquiv.ofBijective _ hPX).symm (LinearEquiv.ofBijective _ hPX y)) = φ y
    rw [LinearEquiv.symm_apply_apply]
  let s := (relativeHomology.fromAbsolute ℤ X L hL 2).hom (χ.symm 1)
  let T : ℤ × ℤ →ₗ[ℤ] relativeHomology ℤ X L hL 2 :=
    (LinearMap.toSpanSingleton ℤ _ s).coprod (LinearMap.toSpanSingleton ℤ _ b)
  have hTs : ∀ p : ℤ × ℤ, T p = p.1 • s + p.2 • b := fun p => by
    simp [T]
    congr 1 <;> exact int_smul_eq_zsmul _ _ _
  have hbs : (relativeHomology.boundary ℤ X L hL 1).hom s = 0 :=
    (relativeHomology.boundary_eq_zero_iff ℤ X L hL 1 s).2 ⟨_, rfl⟩
  have hbT : ∀ p : ℤ × ℤ,
      ψ ((relativeHomology.boundary ℤ X L hL 1).hom (T p)) = p.2 := fun p => by
    rw [hTs, map_add, map_zsmul, map_zsmul, hbs, hb]
    simp
  have hT : Function.Bijective T := by
    refine ⟨(injective_iff_map_eq_zero T).2 fun p hp => ?_, fun z => ?_⟩
    · have h2 : p.2 = 0 := by rw [← hbT p, hp, map_zero, map_zero]
      rw [hTs, h2, zero_smul, add_zero, ← map_zsmul] at hp
      obtain ⟨y, hy⟩ := (relativeHomology.fromAbsolute_eq_zero_iff ℤ X L hL 2 _).1 hp
      rw [Subsingleton.elim y 0, map_zero] at hy
      have h1 := congrArg χ hy
      simp at h1
      exact Prod.ext h1.symm h2
    · let m := ψ ((relativeHomology.boundary ℤ X L hL 1).hom z)
      obtain ⟨x, hx⟩ := (relativeHomology.boundary_eq_zero_iff ℤ X L hL 1 (z - m • b)).1
        (ψ.injective (by simp [hb, m]))
      refine ⟨(χ x, m), ?_⟩
      rw [hTs, ← map_zsmul, ← map_zsmul χ.symm, smul_eq_mul, mul_one, χ.symm_apply_apply, hx]
      abel
  let e := (LinearEquiv.ofBijective T hT).symm
  refine ⟨e, (relativeHomology.fromAbsolute ℤ P ∅ (Set.empty_subset _) 2).hom (φ.symm 1), b,
    fun c => ?_, ?_, ?_, ?_⟩
  · obtain ⟨y, rfl⟩ := (relativeHomology.bijective_fromAbsolute_of_isEmpty ℤ
      (Set.empty_subset P) 2).2 c
    exact ⟨φ y, by rw [← map_zsmul, ← map_zsmul φ.symm]; simp⟩
  · have h := congrArg (fun f => f.hom (φ.symm 1)) (relativeHomology.fromAbsolute_naturality ℤ
      (ContinuousMap.id M) (Set.empty_subset P) hL hP (Set.mapsTo_empty _ _) 2)
    simp only [ModuleCat.hom_comp, LinearMap.comp_apply] at h
    rw [h]
    apply e.symm.injective
    rw [e.symm_apply_apply]
    refine ((hTs (1, 0)).trans ?_).symm
    have hs : χ.symm 1 = (inclusionHomologyMap ℤ X P hP 2).hom (φ.symm 1) :=
      χ.injective (by rw [hχ, LinearEquiv.apply_symm_apply, LinearEquiv.apply_symm_apply])
    simp [s, hs, inclusionHomologyMap, inclusionChainMap]
  · apply e.symm.injective
    rw [e.symm_apply_apply]
    exact ((hTs (0, 1)).trans (by simp)).symm
  · rw [hb]
    refine ⟨fun i j hij => ?_, fun x => ⟨ψ x, ψ.injective (by simp)⟩⟩
    simpa using congrArg ψ hij

end AlgebraicTopology
