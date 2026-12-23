/-
The boundary circles of a compact surface in abelian quotients of its fundamental group.
-/
import Canon.Lemmas.FundamentalGroup.FreeLoopValue
import Canon.Lemmas.Manifold.PuncturedTangentProduct
import Canon.Lemmas.Surface.PuncturedBasis.Basic

/-!
# The boundary circles and homomorphisms to the signs

On a surface that is the complement of open discs in a standard closed surface, a homomorphism from
the fundamental group to `{1, -1}` takes on the boundary circles values with product one: the
boundary bounds the surface.

## Main results

* `Surface.prod_peripheralWord_eq_one`: the same for the words of the circles.
* `Surface.prod_eq_one_of_representsLoop`: the product.
-/

open Set Function Metric Topology FundamentalGroup

namespace Surface

/-- The words of the boundary circles have product one in abelian groups. -/
theorem prod_peripheralWord_eq_one {A : Type*} [CommGroup A] {g m : ℕ}
    (β : FreeGroup ((Fin g ⊕ Fin g) ⊕ Fin m) →* A) : ∏ k, β (peripheralWord g m k) = 1 := by
  have h : β (FreeGroup.map Sum.inl (surfaceRelator g)) = 1 := by
    simp only [surfaceRelator, map_list_prod, List.map_ofFn, Function.comp_def, map_mul, map_inv,
      mul_inv_cancel_comm, mul_inv_cancel]
    exact List.prod_eq_one fun x hx => (by simpa using hx : _ ∧ _).2
  rw [Fin.prod_univ_castSucc, peripheralWord_last, map_inv, map_mul, h, one_mul, map_list_prod,
    List.map_ofFn, List.prod_ofFn]
  simp

/-- On the complement of disjoint open discs in a standard closed surface, a homomorphism from the
fundamental group to `{1, -1}` has on the boundary circles values with product one. -/
theorem prod_eq_one_of_representsLoop {g m : ℕ} {F : Type*} [TopologicalSpace F]
    {e : F → standard g} (he : IsEmbedding e) {D : Fin m → EuclideanSpace ℝ (Fin 2) → standard g}
    (hD : ∀ k, IsOpenEmbedding (D k))
    (hd : Pairwise fun i j => Disjoint (D i '' closedBall 0 1) (D j '' closedBall 0 1))
    (her : range e = (⋃ k, D k '' ball 0 1)ᶜ) {x : F} (α : FundamentalGroup F x →* ℤˣ)
    {c : Fin m → C(Circle, F)} (hc : ∀ k z, e (c k z) = D k (circlePlane z))
    {γ : Fin m → FundamentalGroup F x} (hγ : ∀ k, RepresentsLoop (γ k) (c k)) :
    ∏ k, α (γ k) = 1 := by
  obtain _ | m := m
  · simp
  have h0 : ∀ z, e z ∈ (range fun k => D k 0)ᶜ := fun z ⟨k, hk⟩ =>
    (her ▸ mem_range_self z : e z ∈ (⋃ k, D k '' ball 0 1)ᶜ)
      (mem_iUnion_of_mem k ⟨0, by simp, hk⟩)
  let κ : C(F, ↥(range fun k => D k 0)ᶜ) := ⟨fun z => ⟨e z, h0 z⟩, he.continuous.subtype_mk h0⟩
  obtain ⟨f, hf⟩ := exists_homotopyEquiv_compl_balls hD hd IsEmbedding.subtypeVal
    Subtype.range_coe κ he her
  obtain ⟨ψ, hψ⟩ := exists_mulEquiv_freeGroup_punctured
    (isOfType_of_homeomorph_standard (Homeomorph.refl (standard g))) IsEmbedding.subtypeVal hD hd
    Subtype.range_coe (κ x)
  let K := MulEquiv.ofBijective (map κ x) (hf ▸ map_bijective_of_homotopyEquiv f x)
  let β : FreeGroup ((Fin g ⊕ Fin g) ⊕ Fin m) →* ℤˣ :=
    α.comp (K.symm.toMonoidHom.comp ψ.symm.toMonoidHom)
  rw [← prod_peripheralWord_eq_one β]
  refine Finset.prod_congr rfl fun k _ => ?_
  obtain ⟨ε, hε⟩ := hψ k
  have h := RepresentsLoop.map_eq (α.comp K.symm.toMonoidHom) ((hγ k).map κ)
    (hε (κ.comp (c k)) fun z => hc k z)
  have h1 : α (γ k) = β (peripheralWord g m k ^ (ε : ℤ)) := by
    rw [← K.symm_apply_apply (γ k)]
    exact h
  rw [h1, map_zpow]
  obtain rfl | rfl := Int.units_eq_one_or ε <;> simp

end Surface
