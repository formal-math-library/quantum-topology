/-
Chirality of closed 3-manifolds with first homology of order three.
-/
import Canon.Bridge.Proofs.Manifold3.ClosedLinkingPairing
import Canon.Bridge.Proofs.Manifold.FirstHomology
import Canon.Bridge.Proofs.Manifold.SmoothOrientation
import Canon.Lemmas.Manifold.LinkingFormHomeomorph
import Canon.Lemmas.Manifold.LinkingFormValue
import Canon.Lemmas.Manifold.SignatureNeg
import Canon.Other.Proofs.Lemmas.Manifold.Chartwise.Diffeomorph

/-!
# Chirality by the linking form

Minus one is no square modulo three, so the linking form of a closed oriented 3-manifold with
first homology of order three is not isometric to its negative, and the manifold has no
self-homeomorphism that reverses orientation.

## Main results

* `NormalSurfaces.SeifertClass.isLinkingValue_neg_orientation`: the form for the opposite
  orientation.
* `NormalSurfaces.SeifertClass.not_reversing_of_card_homology_eq_three`: the chirality.
-/

open scoped Manifold ContDiff
open CategoryTheory AlgebraicTopology

noncomputable section

namespace NormalSurfaces.SeifertClass

universe u

/-- The opposite orientation has the opposite linking form. -/
theorem isLinkingValue_neg_orientation {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
    {M : Type u} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I 1 M]
    {o : Manifold.Orientation I M} {k : ℕ}
    {y z : ((singularHomologyFunctor (ModuleCat.{u} ℤ) k).obj
      (ModuleCat.of ℤ (ULift.{u} ℤ))).obj (TopCat.of M)}
    {q : AddCircle (1 : ℚ)} (h : Manifold.IsLinkingValue o y z q) :
    Manifold.IsLinkingValue (-o) y z (-q) := by
  obtain ⟨h1, h2, h3, hy, hz, μ, α, α', γ, γ', c, c', hμ, hγ, hγ', hc, hcy, hc', hcz, rfl⟩ := h
  refine ⟨h1, h2, h3, hy, hz, -μ, -α, -α', -γ, -γ', c, c', hμ.neg_orientation, fun σ => ?_,
    fun σ => ?_, fun φ => ?_, hcy, fun φ => ?_, hcz, ?_⟩
  · rw [map_neg, Pi.neg_apply, hγ σ, Pi.neg_apply, Int.cast_neg]
  · rw [map_neg, Pi.neg_apply, hγ' σ, Pi.neg_apply, Int.cast_neg]
  · rw [hc φ]
    simp [Finsupp.linearCombination_apply, Finsupp.sum]
  · rw [hc' φ]
    simp [Finsupp.linearCombination_apply, Finsupp.sum]
  · rw [show (fun σ => (((-γ) σ : ℚ) : AddCircle (1 : ℚ))) =
        -(fun σ => ((γ σ : ℚ) : AddCircle (1 : ℚ))) from funext fun σ => AddCircle.coe_neg _]
    simp [Finsupp.linearCombination_apply, Finsupp.sum]

/-- **Chirality.**  A closed connected oriented 3-manifold with first homology of order three has
no self-homeomorphism that reverses orientation. -/
theorem not_reversing_of_card_homology_eq_three {M : Type} [TopologicalSpace M] [T2Space M]
    [CompactSpace M] [ConnectedSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
    [IsManifold (𝓡 3) ∞ M] (o : Canon.ManifoldOrientation (𝓡 3) M)
    (hcard : Nat.card (((singularHomologyFunctor (ModuleCat.{0} ℤ) 1).obj
      (ModuleCat.of ℤ (ULift.{0} ℤ))).obj (TopCat.of M)) = 3) (f : M ≃ₜ M) :
    ¬ Canon.IsTopologicallyOrientationPreserving o (-o) f := by
  intro hf
  obtain ⟨Φ, hΦ⟩ := Canon.exists_diffeomorph_of_homeomorph o (-o) f hf
  set p : Manifold.Orientation (𝓡 3) M := Manifold.Orientation.ofOther o
  have hΦp : p.Preserves (-p) Φ :=
    (Manifold.Orientation.preserves_ofOther_iff o (-o) _).2 hΦ
  set A := ((singularHomologyFunctor (ModuleCat.{0} ℤ) 1).obj
    (ModuleCat.of ℤ (ULift.{0} ℤ))).obj (TopCat.of M)
  obtain ⟨l, -, -, hnd, hlv⟩ := Manifold3.exists_isLinkingPairing_of_closed p
  have : Finite A := Nat.finite_of_card_ne_zero (by rw [hcard]; norm_num)
  have htor : ∀ a : A, a ∈ AddCommGroup.torsion A := fun a =>
    isOfFinAddOrder_of_finite a
  obtain ⟨t, ht⟩ : ∃ t : A, t ≠ 0 := by
    have : Nontrivial A := Finite.one_lt_card_iff_nontrivial.1 (by rw [hcard]; norm_num)
    exact exists_ne 0
  have htop : ∀ b : A, ∃ j : ℤ, j • t = b := fun b => by
    have : Fact (Nat.Prime 3) := ⟨Nat.prime_three⟩
    have h := zmultiples_eq_top_of_prime_card hcard ht
    exact AddSubgroup.mem_zmultiples_iff.1 (h ▸ AddSubgroup.mem_top b)
  let T : AddCommGroup.torsion A := ⟨t, htor t⟩
  let e : M ≃ₜ M := Φ.toHomeomorph
  obtain ⟨j, hj⟩ := htop ((((singularHomologyFunctor (ModuleCat.{0} ℤ) 1).obj
    (ModuleCat.of ℤ (ULift.{0} ℤ))).map (TopCat.ofHom ⟨e, e.continuous⟩)).hom t)
  obtain ⟨x₀⟩ := (inferInstance : Nonempty M)
  have h1 := (hlv T T).map_homeomorph e (x0 := x₀) (o' := -p)
    (Φ.mdifferentiable (by simp) x₀) (hΦp x₀)
  rw [← hj] at h1
  have h2 := isLinkingValue_neg_orientation (hlv (j • T) (j • T))
  have heq : l T T = -l (j • T) (j • T) := h1.unique h2
  simp only [map_zsmul, AddMonoidHom.smul_apply] at heq
  set c := l T T
  have h3 : (3 : ℤ) • c = 0 := by
    have h3t : (3 : ℤ) • T = 0 := Subtype.ext (by
      show (3 : ℤ) • t = 0
      rw [show (3 : ℤ) = ((3 : ℕ) : ℤ) from rfl, natCast_zsmul, ← hcard]
      exact card_nsmul_eq_zero')
    rw [← map_zsmul (l T), h3t, map_zero]
  have hjc : (1 + j * j) • c = 0 := by
    rw [add_zsmul, one_zsmul, mul_zsmul]
    nth_rw 1 [heq]
    exact neg_add_cancel _
  have hcop : IsCoprime (1 + j * j) (3 : ℤ) := by
    refine (Int.prime_three.coprime_iff_not_dvd.2 fun hd => ?_).symm
    have hz : ((1 + j * j : ℤ) : ZMod 3) = 0 := (ZMod.intCast_zmod_eq_zero_iff_dvd _ 3).2 hd
    push_cast at hz
    exact (by decide : ∀ a : ZMod 3, 1 + a * a ≠ 0) _ hz
  obtain ⟨a, b, hab⟩ := hcop
  have hc : c = 0 := by
    rw [← one_zsmul c, ← hab, add_zsmul, mul_zsmul, mul_zsmul, hjc, h3, zsmul_zero, zsmul_zero,
      add_zero]
  refine ht (congrArg Subtype.val (hnd T fun b => ?_))
  obtain ⟨i, hi⟩ := htop b.1
  rw [show b = i • T from Subtype.ext hi.symm, map_zsmul, show l T T = 0 from hc, zsmul_zero]

end NormalSurfaces.SeifertClass
