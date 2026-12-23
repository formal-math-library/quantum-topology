/-
The spinᶜ structures of a plumbed 3-manifold are the classes of its labels.
-/
import Canon.GukovManolescu.PlumbedKnot
import Canon.Lemmas.Checks.Plumbing.SpinCLabels
import Canon.Lemmas.Checks.SeibergWitten.Proofs.SpincFields
import Canon.Lemmas.EulerStructure.Proofs.ChargeExists
import Canon.Lemmas.FurtherTheory.ChargeChern.Proofs.Intrinsic

/-!
# Labels and spinᶜ structures of a plumbed 3-manifold

Let `M` be the plumbed 3-manifold of a weighted tree.  A vector `a` is a label exactly when `a + 1`
is a charge on the plumbing link, so every label stands for the smooth Euler structure of this
charge.  Two labels stand for the same structure exactly when they differ by twice a vector in the
image of the linking matrix, every structure has a label, and `-a` belongs to the conjugate
structure.  Smooth Euler structures are spinᶜ structures, so the same holds for those.

## Main results

* `Manifold3.IsChargeStructure.conj`: the charge `2 - k` presents the conjugate structure.
* `Plumbing.Graph.IsPlumbingPresentation.exists_smoothEulerStructure`
* `Plumbing.Graph.IsPlumbingPresentation.exists_spincStructure`
-/

open scoped Manifold ContDiff Real
open Metric AlgebraicTopology Matrix

noncomputable section

variable {M : Type} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  [IsManifold (𝓡 3) ∞ M] {o : Manifold.Orientation (𝓡 3) M}
  {φ : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1 → M} {n : ℕ}
  {L : Knot.Link (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) n} {T : Knot.Tube L}

namespace Manifold3

/-- The circles of the meridians, as singular simplices. -/
private theorem IsSurgeryMap.exists_meridian
    (h : IsSurgeryMap (Manifold.sphereOrientation 3) T 0 1 o φ) :
    ∃ μ : Fin n → C(stdSimplex ℝ (Fin 2), M), ∀ j s,
      μ j s = φ (T j (0, Circle.exp (2 * π * (s : Fin 2 → ℝ) 1))) := by
  have hcont (j) : Continuous fun z : Circle => φ (T j (0, (z : ℂ))) := by
    obtain ⟨-, -, -, -, -, he, -⟩ := id h
    exact he.continuous.comp (f := fun z : Circle =>
      (⟨T j (0, (z : ℂ)), T.mem_complement j 0 z.coe_ne_zero⟩ : L.complement))
      (Continuous.subtype_mk ((T.contMDiff j).continuous.comp
        (continuous_const.prodMk continuous_subtype_val)) _)
  refine ⟨fun j => ContinuousMap.comp ⟨_, hcont j⟩ Circle.loopSimplex, fun j s => ?_⟩
  show φ (T j (0, (Circle.loopSimplex s : ℂ))) = _
  rw [Circle.loopSimplex_apply]
  rfl

omit [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M] [IsManifold (𝓡 3) ∞ M] in
/-- The two ways to write a meridian. -/
private theorem exp_eq {μ : Fin n → C(stdSimplex ℝ (Fin 2), M)}
    (hμ : ∀ j s, μ j s = φ (T j (0, Circle.exp (2 * π * (s : Fin 2 → ℝ) 1)))) (j s) :
    μ j s = φ (T j (0, Complex.exp (2 * π * (s : Fin 2 → ℝ) 1 * Complex.I))) := by
  rw [hμ, Circle.coe_exp]
  push_cast
  rfl

/-- Elements that differ from a third one by opposite combinations. -/
private theorem eq_of_sub_eq_sum {G : Type*} [AddCommGroup G] {x : Fin n → G} {a b : Fin n → ℤ}
    {s t u : G} (h : t - s = ∑ j, a j • x j) (h' : s - u = ∑ j, b j • x j)
    (hab : ∀ j, a j + b j = 0) : t = u := by
  rw [← sub_eq_zero, ← sub_add_sub_cancel t s, h, h', ← Finset.sum_add_distrib]
  refine Finset.sum_eq_zero fun j _ => ?_
  rw [← add_zsmul, hab, zero_zsmul]

/-- **The conjugate of a presented structure.**  If the charge `k` presents the structure `σ`, the
charge `2 - k` presents the conjugate structure. -/
theorem IsChargeStructure.conj [TopologicalSpace.MetrizableSpace M] {k : Fin n → ℤ}
    {σ : SmoothEulerStructure (𝓡 3) M} (h : IsChargeStructure o T φ k σ) :
    IsChargeStructure o T φ (fun j => 2 - k j) σ.conj := by
  have := h.1.1
  have := h.1.compactSpace_and_metrizableSpace.1
  have := FurtherTheory.ChargeChern.pathConnectedSpace_of_isSurgeryMap h.1
  obtain ⟨μ, hμ⟩ := h.1.exists_meridian
  have hk : IsChargeStructure.IsCharge L fun j => 2 - k j := fun j => by
    obtain ⟨a, ha⟩ := h.2.1 j
    exact ⟨-a - ∑ i, L.sphereLinkingNumber j i, by linarith⟩
  obtain ⟨τ, hτ, -⟩ := h.1.existsUnique_isChargeStructure hk
  obtain ⟨m, hm, hm'⟩ := h.exists_homologyAction hτ μ (exp_eq hμ)
  obtain ⟨δ, hδ⟩ := FurtherTheory.ChargeChern.exists_coordinates_homologyAction_iff o
  have h1 := (FurtherTheory.ChargeChern.isChargeChernClass_iff μ (exp_eq hμ) σ _).2 ⟨h, rfl⟩
  obtain ⟨-, _, -, h2⟩ := h1
  have h3 := (hδ _ _ _).1 h2
  have h4 := (hδ _ _ _).1 hm'
  rwa [← δ.injective (eq_of_sub_eq_sum h4 h3 fun j => by linarith [hm j])]

end Manifold3

namespace Plumbing.Graph

variable {Γ : Graph n}

namespace IsPlumbingPresentation

/-- The linking matrix of the plumbing link, with the framings of the tube, is that of the
graph. -/
private theorem linkingMatrix_eq (h : Γ.IsPlumbingPresentation T o φ) :
    L.linkingMatrix (fun i => (T.corePair i).sphereLinkingNumber 0 1) = Γ.linkingMatrix := by
  rw [show (fun i => (T.corePair i).sphereLinkingNumber 0 1) = Γ.weight from funext h.1.2]
  exact h.2.1

/-- A vector is a label of a spinᶜ structure exactly when the vector with entries larger by one is
a charge on the plumbing link. -/
theorem isSpinCLabel_iff_isCharge (h : Γ.IsPlumbingPresentation T o φ) (a : Fin n → ℤ) :
    Γ.IsSpinCLabel a ↔ Manifold3.IsChargeStructure.IsCharge L fun i => a i + 1 := by
  refine forall_congr' fun j => ?_
  have h1 : ∑ i, L.sphereLinkingNumber j i = Γ.degree j := by
    have h2 : ∑ i, Γ.linkingMatrix j i = Γ.weight j + Γ.degree j := by
      rw [← Checks.SpinCLabels.linkingMatrix_mulVec_one]
      simp [mulVec, dotProduct]
    rw [← h.2.1, ← Finset.add_sum_erase _ _ (Finset.mem_univ j),
      Knot.Link.linkingMatrix_apply_self, add_right_inj] at h2
    rw [← h2, ← Finset.add_sum_erase _ _ (Finset.mem_univ j), Knot.Link.sphereLinkingNumber_self,
      zero_add]
    exact Finset.sum_congr rfl fun i hi =>
      (L.linkingMatrix_apply_of_ne _ (Finset.ne_of_mem_erase hi).symm).symm
  rw [h1, add_sub_cancel_right, ← Int.modEq_iff_dvd]
  exact ⟨Int.ModEq.symm, Int.ModEq.symm⟩

/-- **The labels are the smooth Euler structures.**  Every label `a` of the plumbed manifold of `Γ`
stands for the structure `S a` of the charge `a + 1` on the plumbing link, every structure has a
label, two labels stand for the same structure exactly when they differ by twice a vector in the
image of the linking matrix, and `-a` stands for the conjugate structure.  The Chern class of `S a`
is the sum of the classes of the meridians with the coefficients `a`
(`FurtherTheory.ChargeChern.isChargeChernClass_iff`). -/
theorem exists_smoothEulerStructure [TopologicalSpace.MetrizableSpace M]
    (h : Γ.IsPlumbingPresentation T o φ) :
    ∃ S : {a : Fin n → ℤ // Γ.IsSpinCLabel a} → SmoothEulerStructure (𝓡 3) M,
      Function.Surjective S ∧ (∀ a b, S a = S b ↔ Γ.SameSpinCLabel a b) ∧
        (∀ a b, b.1 = -a.1 → S b = (S a).conj) ∧
        ∀ a, Manifold3.IsChargeStructure o T φ (fun i => a.1 i + 1) (S a) := by
  have hφ := h.2.2
  have := hφ.1
  have := hφ.compactSpace_and_metrizableSpace.1
  have := FurtherTheory.ChargeChern.pathConnectedSpace_of_isSurgeryMap hφ
  choose S hS hu using fun a : {a : Fin n → ℤ // Γ.IsSpinCLabel a} =>
    hφ.existsUnique_isChargeStructure ((h.isSpinCLabel_iff_isCharge a.1).1 a.2)
  obtain ⟨μ, hμ⟩ := hφ.exists_meridian
  obtain ⟨δ, hδ⟩ := FurtherTheory.ChargeChern.exists_coordinates_homologyAction_iff o
  refine ⟨S, fun σ => ?_, fun a b => ?_, fun a b hab => (hu b _ ?_).symm, hS⟩
  · obtain ⟨k, hk⟩ := hφ.exists_isChargeStructure σ
    refine ⟨⟨fun i => k i - 1, (h.isSpinCLabel_iff_isCharge _).2 ?_⟩, (hu _ _ ?_).symm⟩
    · simpa only [sub_add_cancel] using hk.2.1
    · simpa only [sub_add_cancel] using hk
  · obtain ⟨m, hm, hm'⟩ := (hS a).exists_homologyAction (hS b) μ (Manifold3.exp_eq hμ)
    rw [← δ.injective.eq_iff, eq_comm, ← sub_eq_zero, (hδ _ _ _).1 hm']
    refine (FurtherTheory.ChargeChern.sum_smul_meridian_eq_zero_iff hφ hμ m).trans
      (exists_congr fun v => ?_)
    rw [h.linkingMatrix_eq, ← mulVec_transpose, show Γ.linkingMatrixᵀ = Γ.linkingMatrix from
      Matrix.ext fun i j => Checks.SpinCLabels.linkingMatrix_symm Γ j i, funext_iff, funext_iff]
    refine forall_congr' fun j => ?_
    have h1 := hm j
    simp only [Pi.sub_apply, Pi.smul_apply, nsmul_eq_mul, Nat.cast_ofNat]
    constructor <;> intro h2 <;> linarith
  · simpa only [hab, Pi.neg_apply, show ∀ x : ℤ, 2 - (x + 1) = -x + 1 from fun x => by ring] using
      (hS a).conj

/-- **The labels are the spinᶜ structures.**  For every metric the labels `a` of the plumbed
manifold of `Γ` stand for spinᶜ structures `S a`: every structure has a label, two labels stand for
equivalent structures exactly when they differ by twice a vector in the image of the linking matrix,
and `-a` stands for the conjugate structure.  The vector fields that belong to `S a` are those that
the charge `a + 1` on the plumbing link presents. -/
theorem exists_spincStructure [T2Space M] [CompactSpace M] [ConnectedSpace M]
    [SecondCountableTopology M] (h : Γ.IsPlumbingPresentation T o φ)
    (g : Bundle.ContMDiffRiemannianMetric (𝓡 3) ∞ (EuclideanSpace ℝ (Fin 3))
      fun x : M => TangentSpace (𝓡 3) x) :
    ∃ S : {a : Fin n → ℤ // Γ.IsSpinCLabel a} → Checks.SeibergWitten.SpincStructure g o,
      (∀ R, ∃ a, (S a).IsEquivalent R) ∧
        (∀ a b, (S a).IsEquivalent (S b) ↔ Γ.SameSpinCLabel a b) ∧
        (∀ a b, b.1 = -a.1 → (S a).IsConjugate (S b)) ∧
        ∀ a, Manifold3.IsChargeStructure o T φ (fun i => a.1 i + 1) (S a).eulerStructure := by
  have := h.2.2.compactSpace_and_metrizableSpace.2
  obtain ⟨E, hs, he, hc, hk⟩ := h.exists_smoothEulerStructure
  choose S hS using fun a =>
    Checks.SeibergWitten.SpincStructure.surjective_eulerStructure (g := g) (o := o) (E a)
  refine ⟨S, fun R => ?_, fun a b => ?_, fun a b hab => ?_, fun a => (hS a).symm ▸ hk a⟩
  · obtain ⟨a, ha⟩ := hs R.eulerStructure
    exact ⟨a, Checks.SeibergWitten.SpincStructure.eulerStructure_eq_iff.1 ((hS a).trans ha)⟩
  · rw [← Checks.SeibergWitten.SpincStructure.eulerStructure_eq_iff, hS, hS, he]
  · rw [← Checks.SeibergWitten.SpincStructure.eulerStructure_eq_conj_iff, hS, hS, hc a b hab]

end IsPlumbingPresentation

end Plumbing.Graph
