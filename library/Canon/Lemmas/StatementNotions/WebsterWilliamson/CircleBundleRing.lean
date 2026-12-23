import Canon.Lemmas.StatementNotions.WebsterWilliamson.GradedPolynomials
import Canon.Lemmas.StatementNotions.WebsterWilliamson.LineClasses

/-!
# The cohomology ring of the base of a circle bundle

Consequences of the Gysin sequence: if the cohomology ring of a circle bundle is a polynomial ring,
the cohomology ring of the base is a polynomial ring in one more variable, the Euler class.
-/

universe w

open CategoryTheory Limits TopCat.Sheaf TopCat.Sheaf.Microlocal DirectSum

noncomputable section

namespace StatementNotions.WebsterWilliamson.HasEulerClass

attribute [local instance] sheafLinear endGRing endGAlgebra

variable {k : Type} [CommRing k] {P X : TopCat.{0}}
  [∀ X : TopCat.{0}, HasDerivedCategory.{w} (TopCat.Sheaf (ModuleCat.{0} k) X)] {p : P ⟶ X}

/-- The classes of degree two of the base of a circle bundle. -/
theorem span_eq_top {N : ℕ} {x : Fin (N + 1) → CohomologyClass k X 2} (h : HasEulerClass p (x 0))
    (hX : ∀ b : CohomologyClass k X 0, ∃ r : k, r • oneClass k X = b)
    (hP : Submodule.span k (Set.range fun i : Fin N ↦ pullClass p (x i.succ)) = ⊤) :
    Submodule.span k (Set.range x) = ⊤ := by
  refine Submodule.eq_top_iff'.2 fun a ↦ ?_
  let φ := transportLinear k (inverseImagePlus k p) (pullConstantIso p) 2
  have h₁ : (Set.range fun i : Fin N ↦ pullClass p (x i.succ)) =
      φ '' Set.range fun i : Fin N ↦ x i.succ := Set.range_comp φ fun i : Fin N ↦ x i.succ
  rw [h₁, ← Submodule.map_span] at hP
  obtain ⟨b, hb, hab⟩ := hP.ge (Submodule.mem_top (x := φ a))
  obtain ⟨r, rfl⟩ := h.exists_eq_smul_add hX (Eq.symm hab)
  refine add_mem (Submodule.smul_mem _ _ (Submodule.subset_span ⟨0, rfl⟩))
    (Submodule.span_mono ?_ hb)
  rintro _ ⟨i, rfl⟩
  exact ⟨_, rfl⟩

/-- A class of degree two commutes with an Euler class up to scalars. -/
theorem exists_mul_eq {x : Fin 2 → CohomologyClass k X 2} (h : HasEulerClass p (x 1))
    (hx : Submodule.span k (Set.range x) = ⊤) : ∃ s t : k,
      DirectSum.of (CohomologyClass k X) 2 (x 0) * DirectSum.of (CohomologyClass k X) 2 (x 1) =
        DirectSum.of (CohomologyClass k X) 2 (x 1) *
          (s • DirectSum.of (CohomologyClass k X) 2 (x 0) +
            t • DirectSum.of (CohomologyClass k X) 2 (x 1)) := by
  have h₁ : pullClass p ((x 1).comp (x 0) (show (2 : ℤ) + 2 = 4 from rfl)) = 0 := by
    rw [pullClass_mul, h.pullClass_eq_zero, ShiftedHom.zero_comp]
  obtain ⟨b, hb⟩ := h.exists_comp (show (2 : ℤ) + 2 = 4 from rfl) h₁
  obtain ⟨c, rfl⟩ := (Submodule.mem_span_range_iff_exists_fun k).1
    (hx.ge (Submodule.mem_top (x := b)))
  refine ⟨c 0, c 1, (directSum_of_comp _ (x 0) (x 1)).symm.trans ((congrArg _ hb).trans
    ((directSum_of_comp _ (x 1) _).trans ?_))⟩
  rw [Fin.sum_univ_two, map_add]
  rfl

variable {c : CohomologyClass k X 2} (h : HasEulerClass p c)
  (hP : ∀ n, Odd n → ∀ a : CohomologyClass k P n, a = 0)
include h hP

/-- If the cohomology of a circle bundle is even, so is that of the base. -/
theorem eq_zero_of_odd (n : ℤ) (hn : Odd n) (a : CohomologyClass k X n) : a = 0 := by
  obtain hn' | hn' := lt_or_ge n 0
  · exact cohomologyClass_eq_zero_of_neg hn' a
  obtain ⟨b, rfl⟩ := h.exists_comp (m := n - 2) (by lia) (hP n hn (pullClass p a))
  rw [eq_zero_of_odd (n - 2) (hn.sub_even even_two) b, ShiftedHom.zero_comp]
termination_by (n + 2).toNat

/-- The Euler class is no zero divisor if the cohomology of the circle bundle is even. -/
theorem eq_zero_of_mul_eq_zero {a : CohomologyRing k X}
    (ha : DirectSum.of (CohomologyClass k X) 2 c * a = 0) : a = 0 := by
  refine DFinsupp.ext fun n ↦ ?_
  obtain hn | hn := Int.even_or_odd n
  · exact h.eq_zero (l := 1 + n) rfl rfl (hP _ (odd_one.add_even hn))
      ((directSum_mul_apply rfl c a).symm.trans (by rw [ha]; rfl))
  · exact h.eq_zero_of_odd hP n hn _

/-- If the cohomology ring of a circle bundle is polynomial, so is that of the base. -/
theorem bijective {N : ℕ} {x : Fin (N + 1) → CohomologyClass k X 2} (hx : x 0 = c)
    {φ : MvPolynomial (Fin (N + 1)) k →ₐ[k] CohomologyRing k X}
    (hφ : ∀ i, φ (.X i) = DirectSum.of (CohomologyClass k X) 2 (x i))
    {e : MvPolynomial (Fin N) k ≃ₐ[k] CohomologyRing k P}
    (he : ∀ i, e (.X i) = cohomologyMap k p (φ (.X i.succ))) : Function.Bijective φ := by
  subst hx
  have hp (f : MvPolynomial (Fin N) k) :
      cohomologyMap k p (φ (MvPolynomial.rename Fin.succ f)) = e f := by
    have : (cohomologyMap k p).comp (φ.comp (MvPolynomial.rename Fin.succ)) = (e : _ →ₐ[k] _) :=
      MvPolynomial.algHom_ext fun i ↦ by simp [he]
    exact DFunLike.congr_fun this f
  refine ⟨injective_of_quotient (q := cohomologyMap k p) ?_ ?_ fun a ha ↦ ?_,
    surjective_of_quotient (fun n hn ↦ cohomologyClass_eq_zero_of_neg hn) hφ
      (q := cohomologyMap k p) (fun a ↦ ?_) 0 fun a ha n ↦ ?_⟩
  · simpa only [hp] using e.injective
  · rw [hφ, cohomologyMap_of, h.pullClass_eq_zero, map_zero]
  · exact h.eq_zero_of_mul_eq_zero hP (by rwa [hφ] at ha)
  · obtain ⟨f, hf⟩ := e.surjective (cohomologyMap k p a)
    exact ⟨_, (hp f).trans hf⟩
  · have h₁ : cohomologyMap k p a n = 0 := by rw [ha, DirectSum.zero_apply]
    exact h.exists_comp _ ((transportHom_apply _ _ a n).symm.trans h₁)

end StatementNotions.WebsterWilliamson.HasEulerClass
