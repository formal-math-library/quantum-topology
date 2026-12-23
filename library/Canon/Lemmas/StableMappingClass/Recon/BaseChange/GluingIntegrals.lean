/-
The integrals and the existence of push-forwards in the calculus of one-node gluings.
-/
import Canon.Lemmas.StableMappingClass.Recon.Assembly.Duality
import Canon.Lemmas.StableMappingClass.Recon.Cotangent.RelabelIntegral
import Canon.Lemmas.StableMappingClass.Recon.GraphSum.Labelled
import Canon.Lemmas.StableMappingClass.Recon.Kunneth.Coordinates

/-!
# Integrals and push-forwards of one-node gluings

The integrals of Deligne–Mumford data are symmetric under relabelling.  The cohomology of a space
is finite dimensional, so that of a product of two is spanned by cross products, on which the
integral over the pair is the product of the integrals; so that integral is symmetric too.  The
pairings are perfect, so push-forwards exist and are linear.

## Main results

* `StableMappingClass.Recon.exists_linearPush`: linear push-forwards into a stable space.
* `StableMappingClass.Recon.exists_labelPush_space`,
  `StableMappingClass.Recon.exists_loopPush_space`: those along the one-node gluings.
* `StableMappingClass.Recon.pairIntegral_relabel_space`,
  `StableMappingClass.Recon.pairIntegral_swap_space`: the symmetries.
-/

open DirectSum AlgebraicTopology ModuliIntersectionData StableMappingClass.Moduli

universe u

noncomputable section

namespace StableMappingClass.Recon

/-- Linear functionals on the cohomology of a product which agree on the cross products of
homogeneous classes agree, where the cohomology of the first factor is finite dimensional. -/
theorem linearMap_ext_cross {X Y : Type u} [TopologicalSpace X] [TopologicalSpace Y]
    (hX : ∀ p, FiniteDimensional ℂ (singularCohomologyB ℂ X ℂ p))
    {L L' : ComplexCohomology (X × Y) →ₗ[ℂ] ℂ}
    (h : ∀ p q (a : singularCohomologyB ℂ X ℂ p) (b : singularCohomologyB ℂ Y ℂ q),
      L (pullFst (ComplexCohomology.of p a) * pullSnd (ComplexCohomology.of q b)) =
        L' (pullFst (ComplexCohomology.of p a) * pullSnd (ComplexCohomology.of q b))) :
    L = L' := by
  refine DirectSum.linearMap_ext ℂ fun n => LinearMap.ext fun c => ?_
  obtain ⟨y, hy⟩ := exists_coordinates (n := n)
    (fun p => Module.Free.chooseBasis ℂ (singularCohomologyB ℂ X ℂ p)) c
  change L (ComplexCohomology.of n c) = L' (ComplexCohomology.of n c)
  simp only [hy, map_sum, h]

/-- A pull-back of a homogeneous class of even degree is central. -/
theorem commute_pullback_of_even {X Y : Type u} [TopologicalSpace X] [TopologicalSpace Y]
    (f : C(X, Y)) {p : ℕ} (hp : Even p) (a : singularCohomologyB ℂ Y ℂ p)
    (x : ComplexCohomology X) :
    Commute (ComplexCohomology.pullback f (ComplexCohomology.of p a)) x := by
  rw [ComplexCohomology.of, DirectSum.lof_eq_of, ComplexCohomology.pullback,
    singularCohomologyRingMap_of]
  exact commute_of_even ℂ hp _ x

/-- A product of maps pulls back a class of the first factor to one. -/
theorem pullback_prodMap_pullFst {X Y X' Y' : Type u} [TopologicalSpace X] [TopologicalSpace Y]
    [TopologicalSpace X'] [TopologicalSpace Y'] (f : C(X', X)) (f' : C(Y', Y))
    (x : ComplexCohomology X) :
    ComplexCohomology.pullback (f.prodMap f') (pullFst x) =
      pullFst (ComplexCohomology.pullback f x) :=
  (singularCohomologyRingMap_map ℂ _ _ _).trans
    (singularCohomologyRingMap_map ℂ f (⟨Prod.fst, continuous_fst⟩ : C(X' × Y', X')) x).symm

/-- A product of maps pulls back a class of the second factor to one. -/
theorem pullback_prodMap_pullSnd {X Y X' Y' : Type u} [TopologicalSpace X] [TopologicalSpace Y]
    [TopologicalSpace X'] [TopologicalSpace Y'] (f : C(X', X)) (f' : C(Y', Y))
    (y : ComplexCohomology Y) :
    ComplexCohomology.pullback (f.prodMap f') (pullSnd y) =
      pullSnd (ComplexCohomology.pullback f' y) :=
  (singularCohomologyRingMap_map ℂ _ _ _).trans
    (singularCohomologyRingMap_map ℂ f' (⟨Prod.snd, continuous_snd⟩ : C(X' × Y', Y')) y).symm

variable {M : ModuliIntersectionData.{1}}

/-- The cohomology of a stable space is finite dimensional. -/
theorem finiteDimensional_cohomology_space (hM : M.IsDeligneMumford) {g n : ℕ}
    (hs : 2 < 2 * g + n) (p : ℕ) :
    FiniteDimensional ℂ (singularCohomologyB ℂ (M.space g n) ℂ p) := by
  by_cases hd : 3 * g + n - 3 = 0
  · obtain ⟨rfl, rfl⟩ : g = 0 ∧ n = 3 := by omega
    have := subsingleton_space_zero_three hM
    obtain rfl | hp := eq_or_ne p 0
    · obtain ⟨e, -⟩ := hM
      obtain ⟨B, -⟩ := exists_threePointedSphere
      have : Nonempty (M.space 0 3) := ⟨(e 0 3).symm (StableNodalCurve.Moduli.mk B)⟩
      have : PathConnectedSpace (M.space 0 3) :=
        ⟨this, fun x y => by rw [Subsingleton.elim x y]⟩
      exact (singularCohomologyZeroEquivOfPathConnected
        (R := ℂ) (X := M.space 0 3) (A := ℂ)).symm.finiteDimensional
    · have := subsingleton_singularCohomology_of_subsingleton (R := ℂ) (A := ℂ)
        (X := M.space 0 3) hp
      infer_instance
  · obtain ⟨hT, hC, weight, chart, h, -⟩ := exists_isOrbifoldAtlas_space hM hs hd
    exact h.finiteDimensional_cohomology hd p

/-- **The integral over a pair on cross products.** -/
theorem pairIntegral_cross (hM : M.IsDeligneMumford) (g₁ n₁ g₂ n₂ : ℕ)
    (a : ComplexCohomology (M.space g₁ n₁)) (b : ComplexCohomology (M.space g₂ n₂)) :
    pairIntegral M g₁ n₁ g₂ n₂ (pullFst a * pullSnd b) =
      M.integral g₁ n₁ a * M.integral g₂ n₂ b := by
  let c : ∀ i : Fin 2, ComplexCohomology (M.space (![g₁, g₂] i) (![n₁, n₂] i)) :=
    Fin.cons a (Fin.cons b fun i => i.elim0)
  have h := (integralFacts_of_isDeligneMumford hM).integrates 2 ![g₁, g₂] ![n₁, n₂] c
  rw [Fin.prod_univ_two] at h
  refine Eq.trans ?_ h
  rw [pairIntegral, LinearMap.comp_apply, AlgHom.toLinearMap_apply, map_mul, List.ofFn_succ,
    List.ofFn_succ, List.ofFn_zero, List.prod_cons, List.prod_singleton]
  congr 2 <;> exact singularCohomologyRingMap_map ℂ _ _ _

/-- **Linear push-forwards** into a stable space, from any space with any integration. -/
theorem exists_linearPush (hM : M.IsDeligneMumford) {g n : ℕ} (hs : 2 < 2 * g + n) {X : Type 1}
    [TopologicalSpace X] (f : C(X, M.space g n)) (I : ComplexCohomology X →ₗ[ℂ] ℂ) :
    ∃ P : ComplexCohomology X →ₗ[ℂ] ComplexCohomology (M.space g n),
      ∀ y, IsPushforward f I (M.integral g n) y (P y) := by
  choose P hP using exists_isPushforward_space hM hs f I
  refine ⟨{ toFun := P, map_add' := fun y y' => ?_, map_smul' := fun c y => ?_ }, hP⟩
  · exact IsPushforward.unique (fun _ => eq_zero_of_integral_mul hM hs) (hP _)
      (IsPushforward.add (hP y) (hP y'))
  · exact IsPushforward.unique (fun _ => eq_zero_of_integral_mul hM hs) (hP _)
      (IsPushforward.smul c (hP y))

/-- **Push-forwards along the gluings with a labelled separating node.** -/
theorem exists_labelPush_space (hM : M.IsDeligneMumford) :
    ∀ g n g₁ n₁ g₂ n₂ (hg : g₁ + g₂ = g) (e : Fin n₁ ⊕ Fin n₂ ≃ Fin n),
    2 < 2 * g₁ + (n₁ + 1) → 2 < 2 * g₂ + (n₂ + 1) →
    ∃ P : ComplexCohomology (M.space g₁ (n₁ + 1) × M.space g₂ (n₂ + 1)) →ₗ[ℂ]
      ComplexCohomology (M.space g n), ∀ y, IsPushforward (labelGlue M hg e)
        (pairIntegral M g₁ (n₁ + 1) g₂ (n₂ + 1)) (M.integral g n) y (P y) :=
  fun _ _ _ _ _ _ hg e h₁ h₂ => exists_linearPush hM
    (by have := card_labels e; omega) (labelGlue M hg e) _

/-- **Push-forwards along the non-separating gluing.** -/
theorem exists_loopPush_space (hM : M.IsDeligneMumford) :
    ∀ g n g' (h : g' + 1 = g), 2 < 2 * g' + (n + 2) →
    ∃ P : ComplexCohomology (M.space g' (n + 2)) →ₗ[ℂ] ComplexCohomology (M.space g n),
      ∀ y, IsPushforward (M.glueNonsep (n := n) h).hom (M.integral g' (n + 2)) (M.integral g n)
        y (P y) :=
  fun _ _ _ h h' => exists_linearPush hM (by omega) _ _

/-- **Relabelling keeps the integral over a pair.** -/
theorem pairIntegral_relabel_space (hM : M.IsDeligneMumford) :
    ∀ g₁ n₁ g₂ n₂, 2 < 2 * g₁ + n₁ → 2 < 2 * g₂ + n₂ →
    ∀ (σ₁ : Equiv.Perm (Fin n₁)) (σ₂ : Equiv.Perm (Fin n₂)) x,
    pairIntegral M g₁ n₁ g₂ n₂ (ComplexCohomology.pullback
      ((M.relabel (g := g₁) σ₁).hom.prodMap (M.relabel (g := g₂) σ₂).hom) x) =
      pairIntegral M g₁ n₁ g₂ n₂ x := fun g₁ n₁ g₂ n₂ h₁ h₂ σ₁ σ₂ => by
  refine LinearMap.congr_fun (f := (pairIntegral M g₁ n₁ g₂ n₂).comp
    (ComplexCohomology.pullback _).toLinearMap) ?_
  refine linearMap_ext_cross (finiteDimensional_cohomology_space hM h₁) fun p q a b => ?_
  rw [LinearMap.comp_apply, AlgHom.toLinearMap_apply, map_mul, pairIntegral_cross hM,
    pullback_prodMap_pullFst, pullback_prodMap_pullSnd,
    pairIntegral_cross hM, integral_pullback_relabel hM h₁, integral_pullback_relabel hM h₂]

/-- **Exchanging the factors keeps the integral over a pair.** -/
theorem pairIntegral_swap_space (hM : M.IsDeligneMumford) :
    ∀ g₁ n₁ g₂ n₂, 2 < 2 * g₁ + n₁ → 2 < 2 * g₂ + n₂ → ∀ x,
    pairIntegral M g₁ n₁ g₂ n₂ (ComplexCohomology.pullback ContinuousMap.prodSwap x) =
      pairIntegral M g₂ n₂ g₁ n₁ x := fun g₁ n₁ g₂ n₂ h₁ h₂ => by
  refine LinearMap.congr_fun (f := (pairIntegral M g₁ n₁ g₂ n₂).comp
    (ComplexCohomology.pullback _).toLinearMap) ?_
  refine linearMap_ext_cross (finiteDimensional_cohomology_space hM h₂) fun p q a b => ?_
  rw [LinearMap.comp_apply, AlgHom.toLinearMap_apply, map_mul, pairIntegral_cross hM,
    show ComplexCohomology.pullback
        (ContinuousMap.prodSwap :
          C(M.space g₁ n₁ × M.space g₂ n₂, M.space g₂ n₂ × M.space g₁ n₁))
        (pullFst (ComplexCohomology.of p a)) = pullSnd (ComplexCohomology.of p a)
      from singularCohomologyRingMap_map ℂ _ _ _,
    show ComplexCohomology.pullback
        (ContinuousMap.prodSwap :
          C(M.space g₁ n₁ × M.space g₂ n₂, M.space g₂ n₂ × M.space g₁ n₁))
        (pullSnd (ComplexCohomology.of q b)) = pullFst (ComplexCohomology.of q b)
      from singularCohomologyRingMap_map ℂ _ _ _]
  have H := integralFacts_of_isDeligneMumford hM
  by_cases hp : p = 2 * (3 * g₂ + n₂ - 3)
  · rw [(commute_pullback_of_even _ ⟨3 * g₂ + n₂ - 3, hp.trans (two_mul _)⟩ a _).eq,
      pairIntegral_cross hM, mul_comm]
  · rw [H.integral_of g₂ n₂ h₂ p a hp, zero_mul]
    by_cases hq : q = 2 * (3 * g₁ + n₁ - 3)
    · rw [← (commute_pullback_of_even _ ⟨3 * g₁ + n₁ - 3, hq.trans (two_mul _)⟩ b _).eq,
        pairIntegral_cross hM, H.integral_of g₂ n₂ h₂ p a hp, mul_zero]
    · obtain ⟨a', ha⟩ := IsPureDegree.pullback (k := p)
        (x := ComplexCohomology.of p a) (hx := ⟨a, rfl⟩)
        (⟨Prod.snd, continuous_snd⟩ : C(M.space g₁ n₁ × M.space g₂ n₂, M.space g₂ n₂))
      obtain ⟨b', hb⟩ := IsPureDegree.pullback (k := q)
        (x := ComplexCohomology.of q b) (hx := ⟨b, rfl⟩)
        (⟨Prod.fst, continuous_fst⟩ : C(M.space g₁ n₁ × M.space g₂ n₂, M.space g₁ n₁))
      rw [pullFst, pullSnd, ha, hb, of_mul_of_comm a' b', ← hb, ← ha, map_zsmul,
        pairIntegral_cross hM, H.integral_of g₂ n₂ h₂ p a hp, mul_zero, smul_zero]

end StableMappingClass.Recon
