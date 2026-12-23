import Canon.Bridge.Proofs.CGP.State.Assembly
import Canon.Bridge.Proofs.CGP.State.Pants.ImagePants
import Canon.Bridge.Proofs.CGP.State.Pants.Scalars
import Canon.Bridge.Proofs.CGP.State.Translation
import Canon.Bridge.Proofs.CGP.State.UnitBallTranslation

/-!
# The product of the pants: the two definitions agree

`CGP.IsPantsProduct` and `Canon.IsPantsProduct` are the product `P^⊔` of the graded vector spaces
of decorated surfaces, in two presentations of decorated cobordisms. The first speaks of one pair
of degrees, the second of the whole direct sum. The translation of the one presentation into the
other takes the pants to the pants up to scalars that form a cocycle on the integers. A cocycle on
the integers is a coboundary, so the translation, multiplied by a scalar in every degree, takes
the one product to the other.

## Main results

* `SharedLemmasB.exists_mul_eq_mul_add`: a cocycle of nonzero scalars on the integers is a
  coboundary.
* `SharedLemmasB.isPantsProduct_unique`: there is at most one product in a pair of degrees.
* `SharedLemmasB.exists_isPantsProduct_iff`: the two products agree.
-/

noncomputable section

open scoped Manifold ContDiff TensorProduct
open Canon.DecoratedCobordism (isDiffeomorphic_refl)
open Canon.DecoratedSurface (Relabelling gradingSphere)
open CGP

namespace SharedLemmasB

/-- A two-cocycle of nonzero scalars on the integers is a coboundary. -/
theorem exists_mul_eq_mul_add {k : Type*} [Field k] {c : ℤ → ℤ → k} (h0 : ∀ m n, c m n ≠ 0)
    (hc : ∀ l m n, c l m * c (l + m) n = c m n * c l (m + n)) :
    ∃ a : ℤ → k, (∀ n, a n ≠ 0) ∧ ∀ m n, a m * a n = c m n * a (m + n) := by
  let σ : Equiv.Perm (ℤ × k) :=
    { toFun := fun p => (p.1 + 1, p.2 / c p.1 1)
      invFun := fun p => (p.1 - 1, p.2 * c (p.1 - 1) 1)
      left_inv := fun p => by simp [h0]
      right_inv := fun p => by simp [h0] }
  have hσ : ∀ n : ℤ, (σ ^ (n + 1)) (0, c 0 0) = σ ((σ ^ n) (0, c 0 0)) := fun n => by
    rw [add_comm, zpow_add, zpow_one, Equiv.Perm.mul_apply]
  have h1 : ∀ n : ℤ, ((σ ^ n) (0, c 0 0)).1 = n := fun n => by
    induction n using Int.induction_on with
    | zero => rfl
    | succ n ih => rw [hσ]; exact congrArg (· + 1) ih
    | pred n ih =>
      have h := hσ (-n - 1)
      rw [sub_add_cancel] at h
      rw [h] at ih
      exact eq_sub_of_add_eq ih
  let a : ℤ → k := fun n => ((σ ^ n) (0, c 0 0)).2
  have ha : ∀ n, a (n + 1) * c n 1 = a n := fun n => by
    show ((σ ^ (n + 1)) (0, c 0 0)).2 * c n 1 = _
    rw [hσ]
    show ((σ ^ n) (0, c 0 0)).2 / c ((σ ^ n) (0, c 0 0)).1 1 * c n 1 = _
    rw [h1, div_mul_cancel₀ _ (h0 n 1)]
  have hr : ∀ m, c m 0 = c 0 0 := fun m => by
    have h := hc m 0 0
    rw [add_zero, add_zero] at h
    exact mul_right_cancel₀ (h0 m 0) h
  have key : ∀ m n, a m * a n = c m n * a (m + n) := fun m n => by
    have hs : ∀ n, a m * a n = c m n * a (m + n) ↔
        a m * a (n + 1) = c m (n + 1) * a (m + (n + 1)) := fun n => by
      have e := hc m n 1
      rw [← ha n, ← ha (m + n), ← add_assoc]
      constructor <;> intro h
      · refine mul_right_cancel₀ (h0 n 1) ?_
        linear_combination h + a (m + n + 1) * e
      · linear_combination c n 1 * h - a (m + n + 1) * e
    induction n using Int.induction_on with
    | zero =>
      rw [hr, add_zero, mul_comm]
      rfl
    | succ n ih => exact (hs n).1 ih
    | pred n ih => exact (hs (-n - 1)).2 (by rwa [sub_add_cancel])
  refine ⟨a, fun n hn => ?_, key⟩
  have h := key n (-n)
  rw [hn, zero_mul, add_neg_cancel] at h
  exact (mul_ne_zero (h0 n (-n)) (h0 0 0)) h.symm

variable {r : ℕ} [NeZero r]

/-- There is at most one product in a pair of degrees. -/
theorem isPantsProduct_unique {S T : DecoratedSurface r} {k l j : ℤ} {h : j = k + l}
    {p p' : StateSpace r (S.sum (sphere r k)) →ₗ[ℂ] StateSpace r (T.sum (sphere r l)) →ₗ[ℂ]
      StateSpace r ((S.sum T).sum (sphere r j))}
    (hp : IsPantsProduct S T k l j h p) (hp' : IsPantsProduct S T k l j h p') : p = p' := by
  refine Submodule.linearMap_qext _ (Finsupp.lhom_ext' fun W₁ => LinearMap.ext_ring ?_)
  refine Submodule.linearMap_qext _ (Finsupp.lhom_ext' fun W₂ => LinearMap.ext_ring ?_)
  obtain ⟨⟨E, hE⟩, W₁⟩ := W₁
  obtain ⟨⟨E', hE'⟩, W₂⟩ := W₂
  show p (StateSpace.of W₁) (StateSpace.of W₂) = p' (StateSpace.of W₁) (StateSpace.of W₂)
  obtain ⟨u, g₁, g₂, hu, ⟨R, hR⟩, hg₁, ⟨I, P, X, hI, hP, hX⟩, hg₂, hpu⟩ := hp
  obtain ⟨u', g₁', g₂', hu', -, hg₁', -, hg₂', hpu'⟩ := hp'
  obtain ⟨Y, hY⟩ := W₁.exists_isDisjointUnion W₂
  obtain ⟨Z, hZ⟩ := Y.exists_isGluing R
  obtain ⟨V, hV⟩ := Z.exists_isGluing X
  rw [hpu, hpu', hu E E' W₁ W₂ Y hY, hu' E E' W₁ W₂ Y hY, hg₁ R hR _ Y Z hZ, hg₁' R hR _ Y Z hZ,
    hg₂ I P X hI hP hX _ Z V hV, hg₂' I P X hI hP hX _ Z V hV]

variable [r.AtLeastTwo]

/-- **The product of the pants.** Read in the other presentation of decorated cobordisms, the
spheres being turned into the grading spheres and the vectors of degree `k` being multiplied by a
scalar `b k`, the product `P^⊔` of two decorated surfaces in the degrees `k` and `l` is the part in
these degrees of the product there, and it is the only bilinear map with this property. -/
theorem exists_isPantsProduct_iff (h4 : ¬ 4 ∣ r) {P : Canon.StatePairing r}
    (hP : Canon.IsStatePairing P) : ∃ b : ℤ → ℂ, (∀ k, b k ≠ 0) ∧
      ∀ (S T : DecoratedSurface r) (k l j : ℤ) (h : j = k + l)
        (p : StateSpace r (S.sum (sphere r k)) →ₗ[ℂ] StateSpace r (T.sum (sphere r l)) →ₗ[ℂ]
          StateSpace r ((S.sum T).sum (sphere r j)))
        (F : Canon.gradedStateSpace P S.toOther ⊗[ℂ] Canon.gradedStateSpace P T.toOther →ₗ[ℂ]
          Canon.gradedStateSpace P (S.toOther.disjointUnion T.toOther)),
        Canon.IsPantsProduct P S.toOther T.toOther F →
          let e := (isMonoidalTranslation_toOther h4).spherePart hP h4 (sphereAdaptor r)
          IsPantsProduct S T k l j h p ↔ ∀ x y,
            DirectSum.lof ℂ ℤ (fun m => Canon.decoratedStateSpace P
                ((S.toOther.disjointUnion T.toOther).disjointUnion (gradingSphere r (-m)))) j
              (hP.relabelSpace h4 ((S.toOtherSum T).sum (Relabelling.refl (gradingSphere r (-j))))
                (b j • e (S.sum T) j (p x y))) =
              F (DirectSum.lof ℂ ℤ _ k (b k • e S k x) ⊗ₜ[ℂ]
                DirectSum.lof ℂ ℤ _ l (b l • e T l y)) := by
  classical
  obtain ⟨c, -, hc, hcc, -, -, -, hpants, -⟩ := Translation.exists_scalars_of_images h4 hP
    (F := toOtherTranslation r) isDiffeomorphic_toOther_sphereImage
    isDiffeomorphic_state_toOther_sphereImage
  obtain ⟨a, ha, hac⟩ := exists_mul_eq_mul_add hc hcc
  have hJ : ∀ (j : ℤ) (B : Canon.DecoratedSurface r), Function.Injective
      (hP.inducedMap h4 (B.identityCylinder.disjointSum (sphereAdaptor r j))) := fun j B => by
    obtain ⟨g, hg⟩ := exists_linearEquiv_sphereAdaptor h4 hP j B
    rw [Canon.IsStatePairing.isStateSpaceMap_unique (isDiffeomorphic_refl _)
      (hP.isStateSpaceMap_inducedMap h4 _) hg]
    exact g.injective
  refine ⟨fun k => a (-k), fun k => ha _, fun S T k l j h p F hF => ?_⟩
  intro e
  have hrel : ∀ {A B : Canon.DecoratedSurface r} (L : Relabelling A B),
      Function.Injective (hP.relabelSpace h4 L) := fun L =>
    Function.LeftInverse.injective (hP.relabelSpace_apply_symm h4 L)
  have he : ∀ (S : DecoratedSurface r) (k : ℤ), Function.Injective (e S k) := fun S k =>
    (hJ k S.toOther).comp ((hrel _).comp (LinearEquiv.injective _))
  obtain ⟨p₀, hp₀, hpF⟩ := (isMonoidalTranslation_toOther h4).exists_isPantsProduct hP h4
    (sphereAdaptor r) (S := S) (T := T) (c := c (-k) (-l)) isDiffeomorphic_toOther_relabel (hJ j)
    (hpants k l j) h hF.1
  have hp₀F : ∀ x y, DirectSum.lof ℂ ℤ (fun m => Canon.decoratedStateSpace P
        ((S.toOther.disjointUnion T.toOther).disjointUnion (gradingSphere r (-m)))) j
      (hP.relabelSpace h4 ((S.toOtherSum T).sum (Relabelling.refl (gradingSphere r (-j))))
        (a (-j) • e (S.sum T) j (p₀ x y))) =
      F (DirectSum.lof ℂ ℤ _ k (a (-k) • e S k x) ⊗ₜ[ℂ]
        DirectSum.lof ℂ ℤ _ l (a (-l) • e T l y)) := fun x y => by
    rw [map_smul, map_smul, hpF, map_smul, map_smul, TensorProduct.smul_tmul_smul, map_smul, hac,
      smul_smul, h, neg_add, mul_comm]
  refine ⟨fun hp => isPantsProduct_unique hp₀ hp ▸ hp₀F, fun hp => ?_⟩
  convert hp₀
  refine LinearMap.ext fun x => LinearMap.ext fun y => he _ _ ?_
  have := DirectSum.of_injective j ((hp x y).trans (hp₀F x y).symm)
  exact smul_right_injective _ (ha (-j)) (hrel _ this)

end SharedLemmasB

end
