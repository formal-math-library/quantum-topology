/-
Functions on commuting pairs of points of a reductive group.
-/
import Canon.Lemmas.StatementNotions.CommutingPairs.Detection
import Canon.Lemmas.StatementNotions.CommutingPairs.FiniteOrder
import Canon.Lemmas.StatementNotions.CommutingPairs.FixedTorus
import Canon.Lemmas.StatementNotions.CommutingPairs.FormAlgebra
import Canon.Lemmas.StatementNotions.CommutingPairs.NormalForm
import Canon.Lemmas.StatementNotions.CommutingPairs.Theorem

/-!
# Functions on commuting pairs

A function of two points of a reductive group that is invariant under conjugation vanishes on all
commuting pairs, with coefficients in any algebra, if it vanishes on the commuting pairs of complex
points whose second point lies in a set that meets the fixed tori in enough points.

## Main results

* `StatementNotions.CommutingPairs.productMap_eq_zero`
-/

noncomputable section

open AffineGroup TensorProduct
open HopfAlgebra hiding Points

namespace StatementNotions.CommutingPairs

variable {H : Type} [CommRing H] [HopfAlgebra ℂ H]

/-- Finitely many functions lie in the span of a matrix of functions that multiply like the entries
of a representation. -/
theorem exists_comatrix_subset (s : Finset H) : ∃ (N : ℕ) (c : Fin N → Fin N → H),
    FDComod.IsComatrix (k := ℂ) c ∧
      (s : Set H) ⊆ Submodule.span ℂ (Set.range fun p : Fin N × Fin N ↦ c p.1 p.2) := by
  choose W hW hW' hW'' using (RightComodule.self ℂ H).exists_finite_stable
  have h : Module.Finite ℂ ↥(s.sup W) ∧ (RightComodule.self ℂ H).IsStable (s.sup W) :=
    Finset.sup_induction (p := fun V : Submodule ℂ H ↦ Module.Finite ℂ V ∧
      (RightComodule.self ℂ H).IsStable V)
      ⟨inferInstance, fun x hx ↦ ⟨0, by simp [(Submodule.mem_bot ℂ).1 hx]⟩⟩
      (fun V ⟨_, hV⟩ V' ⟨_, hV'⟩ ↦ ⟨inferInstance, hV.sup hV'⟩) fun a _ ↦ ⟨hW' a, hW'' a⟩
  have := h.1
  obtain ⟨N, c, hc, hle⟩ := exists_comatrix_of_isStable h.2
  exact ⟨N, c, hc, fun a ha ↦ hle (Finset.le_sup (f := W) ha (hW a))⟩

variable [Algebra.FiniteType ℂ H]

/-- **Reduction to local algebras**: a function that vanishes on the commuting pairs with
coefficients in local algebras of finite dimension vanishes on all commuting pairs. -/
theorem productMap_eq_zero_of_forall_local {F : H ⊗[ℂ] H}
    (h : ∀ (R : Type) [CommRing R] [Algebra ℂ R] [Module.Finite ℂ R] [IsLocalRing R]
      (x y : Points ℂ H R), Commute x y → Algebra.TensorProduct.productMap x.hom y.hom F = 0)
    {A : Type} [CommRing A] [Algebra ℂ A] {x y : Points ℂ H A} (hxy : Commute x y) :
    Algebra.TensorProduct.productMap x.hom y.hom F = 0 := by
  let x₀ : Points ℂ H (H ⊗[ℂ] H) := .of Algebra.TensorProduct.includeLeft
  let y₀ : Points ℂ H (H ⊗[ℂ] H) := .of Algebra.TensorProduct.includeRight
  let I : Ideal (H ⊗[ℂ] H) := Ideal.span (Set.range fun a ↦ (x₀ * y₀).hom a - (y₀ * x₀).hom a)
  have key {R : Type} [CommRing R] [Algebra ℂ R] (f : H ⊗[ℂ] H →ₐ[ℂ] R) :
      I ≤ RingHom.ker f ↔ Commute (Points.map f x₀) (Points.map f y₀) := by
    rw [Ideal.span_le, Set.range_subset_iff, Commute, SemiconjBy, ← map_mul, ← map_mul,
      Points.ext_iff]
    exact forall_congr' fun a ↦ by
      rw [SetLike.mem_coe, RingHom.mem_ker, map_sub, sub_eq_zero]
      rfl
  have hf {R : Type} [CommRing R] [Algebra ℂ R] (f : H ⊗[ℂ] H →ₐ[ℂ] R) :
      Algebra.TensorProduct.productMap (Points.map f x₀).hom (Points.map f y₀).hom = f := by
    ext <;> simp [x₀, y₀, ← map_mul]
  have hx : Points.map (Algebra.TensorProduct.productMap x.hom y.hom) x₀ = x := by ext; simp [x₀]
  have hy : Points.map (Algebra.TensorProduct.productMap x.hom y.hom) y₀ = y := by ext; simp [y₀]
  have : Algebra.FiniteType ℂ (H ⊗[ℂ] H) := .trans (S := H) ‹_› inferInstance
  exact (key _).2 (hx.symm ▸ hy.symm ▸ hxy) (mem_of_forall_algHom fun R _ _ _ _ f hI ↦
    (congrArg (· F) (hf f)).symm.trans (h R _ _ ((key f).1 hI)))

variable [ConnectedSpace (PrimeSpectrum H)]

/-- **Functions on commuting pairs.** Let a function of two points of a connected reductive group be
invariant under conjugation, and let it vanish on the commuting pairs of complex points whose second
point lies in `P`.  If every maximal torus fixed by two commuting semisimple points has a translate
of which enough points of finite order lie in `P`, the function vanishes on all commuting pairs. -/
theorem productMap_eq_zero (hH : IsReductive ℂ H) {ℓ : ℕ} (hℓ : 0 < ℓ) {P : Set (Points ℂ H ℂ)}
    (hP : ∀ s t : Points ℂ H ℂ, Commute s t →
      Module.End.IsSemisimple (PointDerivation.adjoint (k := ℂ) s.hom) →
      Module.End.IsSemisimple (PointDerivation.adjoint (k := ℂ) t.hom) →
      ∀ (X : Type) [AddCommGroup X] [Module.Free ℤ X] [Module.Finite ℤ X]
        (φ : H →ₐc[ℂ] AddMonoidAlgebra ℂ X), IsFixedTorus s t φ →
      ∃ τ₀, ∀ τ : Points ℂ (AddMonoidAlgebra ℂ X) ℂ, (∃ m, 0 < m ∧ m.Coprime ℓ ∧ τ ^ m = 1) →
        t * torusPoints φ τ₀ * torusPoints φ τ ∈ P) {F : H ⊗[ℂ] H}
    (hinv : ∀ (A : Type) [CommRing A] [Algebra ℂ A] (g x y : Points ℂ H A),
      Algebra.TensorProduct.productMap (g * x * g⁻¹).hom (g * y * g⁻¹).hom F =
        Algebra.TensorProduct.productMap x.hom y.hom F)
    (hF : ∀ x y : Points ℂ H ℂ, Commute x y → y ∈ P →
      Algebra.TensorProduct.productMap x.hom y.hom F = 0)
    {A : Type} [CommRing A] [Algebra ℂ A] {x y : Points ℂ H A} (hxy : Commute x y) :
    Algebra.TensorProduct.productMap x.hom y.hom F = 0 := by
  classical
  refine productMap_eq_zero_of_forall_local (fun R _ _ _ _ x y hxy ↦ ?_) hxy
  obtain ⟨S, hS⟩ := TensorProduct.exists_finset F
  obtain ⟨T, hT⟩ := ‹Algebra.FiniteType ℂ H›.out
  obtain ⟨N, c, hc, hs⟩ := exists_comatrix_subset (T ∪ (S.image Prod.fst ∪ S.image Prod.snd))
  have hgen : Algebra.adjoin ℂ (Set.range fun p : Fin N × Fin N ↦ c p.1 p.2) = ⊤ :=
    top_le_iff.1 (hT.ge.trans (Algebra.adjoin_le fun a ha ↦ Algebra.span_le_adjoin ℂ _
      (hs (Finset.mem_union_left _ ha))))
  obtain ⟨g, s, t, a, b, n, hst, hs', ht', hab, hx, hy⟩ := exists_normalForm hc hgen hxy
  replace hs' := isSemisimple_adjoint hc hgen hs'
  replace ht' := isSemisimple_adjoint hc hgen ht'
  obtain ⟨X, _, _, _, φ, hφ⟩ := exists_isFixedTorus hH hst hs' ht'
  have := hφ.isCartanSubalgebra
  have h0 := pairValue_eq_zero (productMap_torusPoints_eq_zero hℓ hst hφ hF
    (hP s t hst hs' ht' X φ hφ))
  rw [← hinv R g x y, hS, productMap_eq_sum hc hx hy fun p hp ↦
    ⟨hs (Finset.mem_union_right _ (Finset.mem_union_left _ (Finset.mem_image_of_mem _ hp))),
      hs (Finset.mem_union_right _ (Finset.mem_union_right _ (Finset.mem_image_of_mem _ hp)))⟩,
    ← hS]
  refine Finset.sum_eq_zero fun i _ ↦ Finset.sum_eq_zero fun j _ ↦ ?_
  have key := trace_eq_zero_of_lie_eq_zero (radical_fixedLie hH hst hs' ht')
    ((PointDerivation.map φ).range.comap (fixedLie s t).incl)
    (leftForm ∘ₗ (fixedLie s t).toSubmodule.subtype)
    (rightForm ∘ₗ (fixedLie s t).toSubmodule.subtype)
    (fun x y ↦ leftForm_lie x.1 y.1) (fun x y ↦ rightForm_lie x.1 y.1)
    (fun x y ↦ leftForm_mul_rightForm x.1 y.1) (pairValue s t F)
    (fun x u ↦ pairValue_add_mul hinv x.2 u) ?_ a b hab i j
  · rw [LinearMap.lTensor_comp_apply, LinearMap.lTensor_comp_apply] at key
    exact (congrArg _ (congrArg _ ((congrArg (TensorProduct.rid ℂ R) key).trans
      (map_zero _)))).trans (by rw [smul_zero, smul_zero])
  · rintro x ⟨ξ, hξ : PointDerivation.map φ ξ = x⟩ y ⟨η, hη : PointDerivation.map φ η = y⟩ k l
    have := h0 ξ η k l
    rwa [hξ, hη] at this

end StatementNotions.CommutingPairs

end
