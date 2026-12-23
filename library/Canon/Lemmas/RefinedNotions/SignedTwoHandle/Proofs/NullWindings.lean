/-
Windings of an exchange of one circle along a class that dies in two handlebodies.
-/
import Canon.Lemmas.FloerTheory.AbsoluteGrading.Periodic.SystemLagrangian
import Canon.Lemmas.FurtherProofs.FloerNaturality.ExchangeMaps.Proofs.DualCircles
import Canon.Lemmas.FurtherProofs.FloerNaturality.Labels.Proofs.CommonWindings
import Canon.Lemmas.FurtherProofs.FloerNaturality.Surgeries.Proofs.TorsionSurgeries

/-!
# Windings of a null-homologous exchange

In a complete system of a handlebody one circle is exchanged.  A class of the surface that dies in
this handlebody and in another one, and has degree one along the new circle, is dual to a winding of
both, in which the old circle occurs once.  So the old circle is a combination of circles of the
other handlebody and of those that stay.

## Main results

* `RefinedNotions.exists_dual_winding`: the winding dual to a class of a surface.
* `RefinedNotions.windingSpan_le_sup_of_dual`: systems of circles on a surface.
* `RefinedNotions.windings_le_sup_of_dual`: handlebodies.
-/

noncomputable section

open Set Filter Function Topology Canon HeegaardFloer HeegaardFloer.CurveFamily FloerAnalysis
open FloerAnalysis.BDC Bruschlinsky FloerTheory.AbsoluteGrading FloerTheory.GradingAgreement Module
open FurtherProofs.FloerNaturality BasedSurface
open scoped Manifold ContDiff

namespace RefinedNotions

section Surface

variable {S : Type} [TopologicalSpace S] [ChartedSpace ℂ S] [RiemannSurface S] [CompactSpace S]
  {d : ℕ} {a b b' : Fin d → Circle → S} {z : S}

/-- **The winding dual to a class** of a closed surface is integral. -/
theorem exists_dual_winding (hS : _root_.Surface.IsOfType S d 0 0) (ha : IsAttachingFamily a z)
    {Q : LinearMap.BilinForm ℚ (H1 S →ₗ[ℤ] ℚ)} (hQ : IsIntersectionForm ℚ Q) (hn : Q.Nondegenerate)
    [FiniteDimensional ℚ (H1 S →ₗ[ℤ] ℚ)] (hdim : finrank ℚ (H1 S →ₗ[ℤ] ℚ) = 2 * d) (y : H1 S) :
    ∃ L : H1 S →ₗ[ℤ] ℤ, evalClass y = Q ((Int.castAddHom ℚ).toIntLinearMap ∘ₗ L) := by
  obtain ⟨δ, hδ, hd⟩ := FurtherProofs.GradingAgreement.exists_dual_system hS ha
  refine ⟨∑ i, algebraicIntersection (a i) (δ i) •
    (degree (circleMap (hδ.1 i)) y • degree (circleMap (ha.1 i)) -
      degree (circleMap (ha.1 i)) y • degree (circleMap (hδ.1 i))),
    (Q.toDual hn).symm_apply_eq.1 (LinearMap.ext fun κ =>
      (toDual_symm_evalClass hd ha hδ hQ hn hdim κ y).trans ?_)⟩
  simp [dualValue]

/-- **An exchange of one circle along a class.**  The class has degree zero along the circles of two
systems and `±1` along the new circle.  Then the circles of the second system are combinations of
those of the first one and of those that stay. -/
theorem windingSpan_le_sup_of_dual (hS : _root_.Surface.IsOfType S d 0 0)
    (ha : IsAttachingFamily a z) (hb : IsAttachingFamily b z) (hb' : IsAttachingFamily b' z)
    {j : Fin d} (hj : ∀ k, k ≠ j → range (b k) = range (b' k)) {y : H1 S}
    (hya : ∀ k, degree (circleMap (ha.1 k)) y = 0) (hyb : ∀ k, degree (circleMap (hb.1 k)) y = 0)
    (hy : IsUnit (degree (circleMap (hb'.1 j)) y)) :
    windingSpan (range (range ∘ b)) ≤ windingSpan (range (range ∘ a)) ⊔
      (windingSpan (range (range ∘ b)) ⊓ windingSpan (range (range ∘ b'))) := by
  obtain ⟨Q, hQ, -, hn, hfin, hdim⟩ := exists_intersectionForm_of_system ℚ hS ha
  obtain ⟨M, hM⟩ := exists_dual_winding hS ha hQ hn hdim y
  obtain ⟨q, rfl⟩ := exists_circleSum_eq (fun k => (hb.1 k).isEmbedding)
    (mem_windingSpan_of_dual hS hb hQ hn hdim hM hyb)
  -- the exchanged circle occurs once
  choose u hu hu0 using fun k => exists_isDualClass (hb.1 k)
  have hqj : q j * degree (circleMap (hb'.1 j)) (u j) = degree (circleMap (hb'.1 j)) y := by
    have h1 := LinearMap.congr_fun hM (circleClass ℚ (circleMap (hb'.1 j)))
    have e : (Int.castAddHom ℚ).toIntLinearMap ∘ₗ circleSum b hb.isCurveFamily.continuous q =
        ∑ k, (q k : ℚ) • circleClass ℚ (circleMap (hb.1 k)) := LinearMap.ext fun u => by
      simp [circleSum, LinearMap.sum_apply]
    rw [e, map_sum, LinearMap.sum_apply, evalClass_apply, circleClass_apply,
      Finset.sum_eq_single j (fun k _ hk => ?_) fun h => absurd (Finset.mem_univ j) h] at h1
    · rw [map_smul, LinearMap.smul_apply, hQ _ _ (hb.1 j) (hb'.1 j) _ (hu j), smul_eq_mul] at h1
      exact_mod_cast h1.symm
    · rw [map_smul, LinearMap.smul_apply, hQ _ _ (hb.1 k) (hb'.1 j) _ (hu k),
        degree_eq_zero_of_disjoint (hu k) (hb'.1 j) (hj k hk ▸ hb'.2.1 hk), Int.cast_zero,
        smul_zero]
  have hmem : ∀ k, k ≠ j → degree (circleMap (hb.1 k)) ∈
      windingSpan (range (range ∘ b)) ⊓ windingSpan (range (range ∘ b')) := fun k hk =>
    ⟨degree_mem_windingSpan (γ := circleMap (hb.1 k)) (hb.1 k).isEmbedding ⟨k, rfl⟩,
      degree_mem_windingSpan (γ := circleMap (hb.1 k)) (hb.1 k).isEmbedding ⟨k, (hj k hk).symm⟩⟩
  have hsum : circleSum b hb.isCurveFamily.continuous q = q j • degree (circleMap (hb.1 j)) +
      ∑ k ∈ Finset.univ.erase j, q k • degree (circleMap (hb.1 k)) :=
    (Finset.add_sum_erase _ _ (Finset.mem_univ j)).symm
  intro L hL
  obtain ⟨p, rfl⟩ := (mem_windingSpan_iff_exists_sum hb.1).1 hL
  refine Submodule.sum_mem _ fun k _ => Submodule.smul_mem _ _ ?_
  rcases eq_or_ne k j with rfl | hk
  · refine (Submodule.smul_mem_iff_of_isUnit _ (isUnit_of_mul_isUnit_left (hqj ▸ hy))).1 ?_
    rw [← sub_eq_iff_eq_add.2 hsum]
    exact sub_mem (Submodule.mem_sup_left (mem_windingSpan_of_dual hS ha hQ hn hdim hM hya))
      (Submodule.sum_mem _ fun l hl => Submodule.smul_mem _ _
        (Submodule.mem_sup_right (hmem l (Finset.ne_of_mem_erase hl))))
  · exact Submodule.mem_sup_right (hmem k hk)

end Surface

/-- **An exchange of one circle is null-homologous** when a class of the surface dies in the first
two handlebodies and has degree `±1` along the new circle. -/
theorem windings_le_sup_of_dual {F : BasedSurface} {V X X' : Body F} {n : ℕ}
    {b b' : Fin n → SimpleClosedCurve (𝓡 2) F}
    (hV : ∃ (g : ℕ) (a : Fin g → SimpleClosedCurve (𝓡 2) F), V.IsCompleteSystem a)
    (hX : X.IsCompleteSystem b) (hX' : X'.IsCompleteSystem b') {j : Fin n}
    (hj : ∀ k, k ≠ j → (b k).range = (b' k).range) {κ : H1 F}
    (hκV : ∀ L ∈ V.windings, L κ = 0) (hκX : ∀ L ∈ X.windings, L κ = 0)
    (hκ : IsUnit (degree (curveMap (b' j)) κ)) :
    X.windings ≤ V.windings ⊔ (X.windings ⊓ X'.windings) := by
  obtain ⟨g, a, ha⟩ := hV
  obtain rfl : g = n := ha.isOfType.genus_unique hX.isOfType
  obtain ⟨S, _, _, _, w, d, hS, hd⟩ := BasedSurface.exists_reading hX.isOfType
  have := hS.compactSpace
  have := hS.connectedSpace
  have key : ∀ {W : Body F} {x : Fin g → SimpleClosedCurve (𝓡 2) F}, W.IsCompleteSystem x →
      ∃ (c : Fin g → Circle → S), IsAttachingFamily c w ∧ W.IsReadBy d c ∧
        ∀ i, (x i).range = d '' range (c i) := fun {W x} hx => by
    choose c hc hcr using fun i => Sutured.Slides.exists_circle_of_curve d (x i)
    have h : W.IsReadBy d c := ⟨x, hx, fun i => (hcr i).symm⟩
    exact ⟨c, h.isAttachingFamily hd hc, h, fun i => (hcr i).symm⟩
  obtain ⟨α, hα, hVα, -⟩ := key ha
  obtain ⟨β, hβ, hXβ, hβr⟩ := key hX
  obtain ⟨β', hβ', hXβ', hβr'⟩ := key hX'
  have hdeg : ∀ {W : Body F} {c : Fin g → Circle → S} (hc : IsAttachingFamily c w),
      W.IsReadBy d c → (∀ L ∈ W.windings, L κ = 0) → ∀ k,
        degree (circleMap (hc.1 k)) (pullback (d.toHomeomorph : C(S, F)) κ) = 0 :=
    fun hc h h0 k => h0 _ (h.mem_windingSpan_iff.1
      (degree_mem_windingSpan (γ := circleMap (hc.1 k)) (hc.1 k).isEmbedding ⟨k, rfl⟩))
  have h1 := windingSpan_le_sup_of_dual hS hα hβ hβ' (j := j) (fun k hk =>
    d.injective.image_injective ((hβr k).symm.trans ((hj k hk).trans (hβr' k))))
    (hdeg hα hVα hκV) (hdeg hβ hXβ hκX) (by
      obtain ⟨ε, hε⟩ := exists_degree_eq_smul (isEmbedding_curveMap (b' j))
        (γ' := (d.toHomeomorph : C(S, F)).comp (circleMap (hβ'.1 j)))
        (d.toHomeomorph.isEmbedding.comp (hβ'.1 j).isEmbedding)
        ((range_curveMap _).trans ((hβr' j).trans (range_comp _ _).symm))
      rw [hε, LinearMap.smul_apply, smul_eq_mul] at hκ
      exact degree_pullback (d.toHomeomorph : C(S, F)) _ κ ▸ isUnit_of_mul_isUnit_right hκ)
  intro L hL
  obtain ⟨A, hA, U, hU, e⟩ := Submodule.mem_sup.1 (h1 (hXβ.comp_pullback_mem hL))
  refine Submodule.mem_sup.2 ⟨_, hVα.mem_windingSpan_iff.1 hA, _,
    ⟨hXβ.mem_windingSpan_iff.1 hU.1, hXβ'.mem_windingSpan_iff.1 hU.2⟩, ?_⟩
  rw [← LinearMap.add_comp, e]
  exact LinearMap.ext fun u => congrArg L ((pullbackEquiv d.toHomeomorph).symm_apply_apply u)

end RefinedNotions

end
