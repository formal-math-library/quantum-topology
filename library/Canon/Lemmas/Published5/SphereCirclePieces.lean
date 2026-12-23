/-
The product of the two-sphere and the circle, and its quotient by a free involution.
-/
import Canon.Lemmas.Covering.ProdMap
import Canon.Lemmas.FundamentalGroup.Product
import Canon.Lemmas.FundamentalGroup.Sphere
import Canon.Lemmas.Manifold.EuclideanModel
import Canon.Lemmas.Manifold.QuotientManifold
import Mathlib.Analysis.SpecialFunctions.Complex.Circle
import Mathlib.Geometry.Manifold.Instances.Sphere
import Mathlib.Topology.Connected.LocallyPathConnected
import Mathlib.Topology.Homotopy.Lifting

/-!
# The product of the two-sphere and the circle, and a quotient of it

The involution `(x, z) ↦ (-x, z⁻¹)` of `S² × S¹` has no fixed points.  Its orbit space is the
connected sum of two real projective spaces.

* `Published5.exists_sphere_prod_circle`, `Published5.exists_quotient_sphere_prod_circle`: the
  product `S² × S¹` and its quotient, charted over `ℝ³`.
* `Published5.not_isLocalHomeomorph_sphere_three`, `Published5.not_isLocalHomeomorph_quotient`: the
  three-sphere covers neither of them.
* `Published5.not_isLocalHomeomorph_of_invariant`: the quotient is not homeomorphic to the product.
-/

open scoped Manifold ContDiff
open Metric Set

namespace Published5

/-- The product of the two-sphere and the circle. -/
abbrev SphereCircle : Type := sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 × Circle

/-- A compact space has no local homeomorphism to `S² × S¹` whose second coordinate has a
logarithm. -/
theorem not_isLocalHomeomorph_of_lift {X : Type*} [TopologicalSpace X] [CompactSpace X] [Nonempty X]
    {f : X → SphereCircle} {u : X → ℝ} (hu : Continuous u) (h : ∀ x, Circle.exp (u x) = (f x).2) :
    ¬ IsLocalHomeomorph f := by
  intro hf
  have hF : IsLocalHomeomorph fun x => ((f x).1, u x) :=
    IsLocalHomeomorph.of_comp (g := Prod.map id Circle.exp)
      (by convert hf using 1; exact funext fun x => Prod.ext rfl (h x))
        (IsCoveringMap.id.prodMap Circle.isCoveringMap_exp).isLocalHomeomorph
          ((continuous_fst.comp hf.continuous).prodMk hu)
  have := EuclideanSpace.simplyConnectedSpace_sphere (n := 2) le_rfl
  have hc := isCompact_range hF.continuous
  rw [IsClopen.eq_univ ⟨hc.isClosed, hF.isOpenMap.isOpen_range⟩ (range_nonempty _)] at hc
  have h1 := hc.image continuous_snd
  rw [image_univ, Prod.range_snd] at h1
  exact noncompact_univ ℝ h1

/-- The three-sphere has no local homeomorphism to `S² × S¹`. -/
theorem not_isLocalHomeomorph_sphere_three
    (f : sphere (0 : EuclideanSpace ℝ (Fin (3 + 1))) 1 → SphereCircle) : ¬ IsLocalHomeomorph f := by
  intro hf
  have := EuclideanSpace.simplyConnectedSpace_sphere (n := 3) (by norm_num)
  have := ChartedSpace.locallyPathConnectedSpace (EuclideanSpace ℝ (Fin 3))
    (sphere (0 : EuclideanSpace ℝ (Fin (3 + 1))) 1)
  obtain ⟨a⟩ : Nonempty (sphere (0 : EuclideanSpace ℝ (Fin (3 + 1))) 1) := inferInstance
  obtain ⟨t, ht⟩ := Circle.exp_surjective (f a).2
  obtain ⟨u, ⟨-, hu⟩, -⟩ := Circle.isCoveringMap_exp.existsUnique_continuousMap_lifts
    ⟨fun x => (f x).2, continuous_snd.comp hf.continuous⟩ a t ht
  exact not_isLocalHomeomorph_of_lift u.continuous (congrFun hu) hf

/-- The three-sphere has no local homeomorphism to a space that `S² × S¹` covers. -/
theorem not_isLocalHomeomorph_quotient {M : Type*} [TopologicalSpace M] {π : SphereCircle → M}
    (hπ : IsCoveringMap π) (hπ' : Function.Surjective π)
    (f : sphere (0 : EuclideanSpace ℝ (Fin (3 + 1))) 1 → M) : ¬ IsLocalHomeomorph f := by
  intro hf
  have := EuclideanSpace.simplyConnectedSpace_sphere (n := 3) (by norm_num)
  have := ChartedSpace.locallyPathConnectedSpace (EuclideanSpace ℝ (Fin 3))
    (sphere (0 : EuclideanSpace ℝ (Fin (3 + 1))) 1)
  obtain ⟨a⟩ : Nonempty (sphere (0 : EuclideanSpace ℝ (Fin (3 + 1))) 1) := inferInstance
  obtain ⟨p, hp⟩ := hπ' (f a)
  obtain ⟨F, ⟨-, hF⟩, -⟩ := hπ.existsUnique_continuousMap_lifts ⟨f, hf.continuous⟩ a p hp
  exact not_isLocalHomeomorph_sphere_three F
    (.of_comp (g := π) (by rw [hF]; exact hf) hπ.isLocalHomeomorph F.continuous)

/-- No local homeomorphism of `S² × S¹` to itself is invariant under `(x, z) ↦ (-x, z⁻¹)`. -/
theorem not_isLocalHomeomorph_of_invariant {f : SphereCircle → SphereCircle}
    (h : ∀ p, f (-p.1, p.2⁻¹) = f p) : ¬ IsLocalHomeomorph f := by
  intro hf
  have := EuclideanSpace.simplyConnectedSpace_sphere (n := 2) le_rfl
  have := ChartedSpace.locallyPathConnectedSpace (EuclideanSpace ℝ (Fin 2))
    (sphere (0 : EuclideanSpace ℝ (Fin 3)) 1)
  have : SimplyConnectedSpace (sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 × ℝ) :=
    SimplyConnectedSpace.prod
  let q : sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 × ℝ → SphereCircle := Prod.map id Circle.exp
  have hq : Continuous q := continuous_id.prodMap Circle.exp.continuous
  obtain ⟨a⟩ : Nonempty (sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 × ℝ) := inferInstance
  obtain ⟨t, ht⟩ := Circle.exp_surjective (f (q a)).2
  obtain ⟨U, ⟨-, hU⟩, -⟩ := Circle.isCoveringMap_exp.existsUnique_continuousMap_lifts
    ⟨fun x => (f (q x)).2, continuous_snd.comp (hf.continuous.comp hq)⟩ a t ht
  have hU' (x) : Circle.exp (U x) = (f (q x)).2 := congrFun hU x
  -- a transformation that keeps `f ∘ q` adds a constant to `U`
  have key (g : sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 × ℝ → _) (hg : Continuous g)
      (h : ∀ x, f (q (g x)) = f (q x)) : ∃ c : ℝ, ∀ x, U (g x) = U x + c := by
    refine ⟨U (g a) - U a, congrFun (Circle.isCoveringMap_exp.eq_of_comp_eq (U.continuous.comp hg)
      (U.continuous.add continuous_const) (funext fun x => ?_) a (add_sub_cancel _ _).symm)⟩
    simp only [Function.comp_apply, Circle.exp_add, Circle.exp_sub, hU', h, div_self', mul_one]
  obtain ⟨c, hc⟩ := key (fun x => (x.1, x.2 + 2 * Real.pi)) (by fun_prop) fun x =>
    congrArg f (Prod.ext rfl (Circle.exp_add_two_pi x.2))
  obtain ⟨d, hd⟩ := key (fun x => (-x.1, -x.2)) (by fun_prop) fun x => by
    rw [← h (q x)]
    exact congrArg f (Prod.ext rfl (Circle.exp_neg x.2))
  have hc0 : c = 0 := by
    have h1 := hd (a.1, a.2 + 2 * Real.pi)
    have h2 := hc (-a.1, -(a.2 + 2 * Real.pi))
    have h3 := hc a
    have h4 := hd a
    simp only [neg_add, neg_add_cancel_right] at h1 h2 h4
    linarith
  have hper (x) : Function.Periodic (fun t => U (x, t)) (2 * Real.pi) := fun t => by
    simpa [hc0] using hc (x, t)
  -- so `U` is a function on `S² × S¹`
  have hs (p : SphereCircle) : q (p.1, Complex.arg p.2) = p := Prod.ext rfl (Circle.exp_arg p.2)
  have hUs (x) : U ((q x).1, Complex.arg (q x).2) = U x := by
    obtain ⟨m, hm⟩ := Circle.exp_eq_exp.1 (congrArg Prod.snd (hs (q x)))
    change U (x.1, _) = _
    rw [hm]
    exact (hper x.1).int_mul m x.2
  have hql : IsLocalHomeomorph q :=
    (IsCoveringMap.id.prodMap Circle.isCoveringMap_exp).isLocalHomeomorph
  refine not_isLocalHomeomorph_of_lift (u := fun p => U (p.1, Complex.arg p.2)) ?_ (fun p => ?_) hf
  · exact (hql.isOpenMap.isQuotientMap hq fun p => ⟨_, hs p⟩).continuous_iff.2
      (by simpa only [Function.comp_def, hUs] using U.continuous)
  · rw [hU', hs]

/-- The product of the two-sphere and the circle, charted over `ℝ³`. -/
theorem exists_sphere_prod_circle : ∃ (M : Type) (_ : TopologicalSpace M) (_ : T2Space M)
    (_ : ChartedSpace (EuclideanSpace ℝ (Fin 3)) M) (_ : IsManifold (𝓡 3) ∞ M),
    Nonempty (SphereCircle ≃ₘ⟮(𝓡 2).prod (𝓡 1), 𝓡 3⟯ M) := by
  obtain ⟨M, _, _, _, ⟨f⟩⟩ :=
    Manifold.exists_diffeomorph_euclideanSpace ((𝓡 2).prod (𝓡 1)) (n := 3) (by simp) ∞ SphereCircle
  exact ⟨M, _, f.toHomeomorph.t2Space, _, inferInstance, ⟨f⟩⟩

/-- The quotient of the product of the two-sphere and the circle by `(x, z) ↦ (-x, z⁻¹)`, charted
over `ℝ³`. -/
theorem exists_quotient_sphere_prod_circle : ∃ (M : Type) (_ : TopologicalSpace M) (_ : T2Space M)
    (_ : ChartedSpace (EuclideanSpace ℝ (Fin 3)) M) (_ : IsManifold (𝓡 3) ∞ M)
    (π : SphereCircle → M), Function.Surjective π ∧
      IsLocalDiffeomorph ((𝓡 2).prod (𝓡 1)) (𝓡 3) ∞ π ∧ IsCoveringMap π ∧
        ∀ p q, π p = π q ↔ q = p ∨ q = (-p.1, p.2⁻¹) := by
  let τ : SphereCircle → SphereCircle := fun p => (-p.1, p.2⁻¹)
  have hττ (p : SphereCircle) : τ (τ p) = p := Prod.ext (neg_neg _) (inv_inv _)
  have hτ (p : SphereCircle) : τ p ≠ p := fun h =>
    ne_neg_of_mem_unit_sphere ℝ p.1 (congrArg Prod.fst h).symm
  let _ : MulAction ℤˣ SphereCircle :=
    { smul u p := if u = 1 then p else τ p
      one_smul p := if_pos rfl
      mul_smul u v p := by
        show (if u * v = 1 then p else τ p) =
          if u = 1 then if v = 1 then p else τ p else τ (if v = 1 then p else τ p)
        rcases Int.units_eq_one_or u with rfl | rfl <;>
          rcases Int.units_eq_one_or v with rfl | rfl <;> simp [hττ] }
  have h1 (p : SphereCircle) : (-1 : ℤˣ) • p = τ p := if_neg (by decide)
  have h2 (u : ℤˣ) : (u • · : SphereCircle → SphereCircle) = id ∨ (u • ·) = τ :=
    (Int.units_eq_one_or u).imp (by rintro rfl; exact funext (one_smul ℤˣ))
      (by rintro rfl; exact funext h1)
  have : IsCancelSMul ℤˣ SphereCircle :=
    { left_cancel' u p q h := by
        have := congrArg (u⁻¹ • ·) h
        simpa using this
      right_cancel' u v p h := by
        rcases Int.units_eq_one_or u with rfl | rfl <;> rcases Int.units_eq_one_or v with rfl | rfl
        · rfl
        · exact absurd (by rw [← h1, ← h, one_smul]) (hτ p)
        · exact absurd (by rw [← h1, h, one_smul]) (hτ p)
        · rfl }
  have := Fact.mk (@finrank_euclideanSpace_fin ℝ _ (2 + 1))
  have hd : ContMDiff ((𝓡 2).prod (𝓡 1)) ((𝓡 2).prod (𝓡 1)) ∞ τ :=
    (contMDiff_neg_sphere.comp contMDiff_fst).prodMk ((contMDiff_inv (𝓡 1) ∞).comp contMDiff_snd)
  have hu (u : ℤˣ) : ContMDiff ((𝓡 2).prod (𝓡 1)) ((𝓡 2).prod (𝓡 1)) ∞
      (u • · : SphereCircle → SphereCircle) := by
    rcases h2 u with h | h <;> rw [h]
    exacts [contMDiff_id, hd]
  have : ContinuousConstSMul ℤˣ SphereCircle := ⟨fun u => (hu u).continuous⟩
  have := MulAction.isManifold_orbitRelQuotient hu
  obtain ⟨M, _, _, _, ⟨f⟩⟩ := Manifold.exists_diffeomorph_euclideanSpace ((𝓡 2).prod (𝓡 1)) (n := 3)
    (by simp) ∞ (MulAction.orbitRel.Quotient ℤˣ SphereCircle)
  refine ⟨M, _, f.toHomeomorph.t2Space, _, inferInstance, f ∘ Quotient.mk _,
    f.surjective.comp Quotient.mk_surjective, fun p => ?_, ?_, fun p q => ?_⟩
  · exact IsLocalDiffeomorphAt.comp _ _ (MulAction.isLocalDiffeomorph_quotientMk hu p)
      (f.isLocalDiffeomorph _)
  · exact (isQuotientCoveringMap_quotientMk_of_properlyDiscontinuousSMul (G := ℤˣ)
      (E := SphereCircle)).isCoveringMap.homeomorph_comp f.toHomeomorph
  · refine f.injective.eq_iff.trans (Quotient.eq''.trans ⟨?_, ?_⟩)
    · rintro ⟨u, hu⟩
      rcases h2 u with h | h
      · exact .inl ((congrFun h q).symm.trans hu)
      · exact .inr (by rw [← hττ q]; exact congrArg τ ((congrFun h q).symm.trans hu))
    · rintro (rfl | rfl)
      · exact ⟨1, one_smul _ _⟩
      · exact ⟨-1, (h1 _).trans (hττ p)⟩

end Published5
