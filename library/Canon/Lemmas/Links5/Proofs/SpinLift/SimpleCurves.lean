/-
Characters modulo two of a surface are given by their values on simple closed curves.
-/
import Canon.Lemmas.Skein.ChebyshevFrobenius.Generators
import Canon.Lemmas.Skein.ChebyshevFrobenius.ShadowGroupSkein
import Canon.Lemmas.Skein.TraceHom

/-!
# Characters and simple closed curves

A homomorphism `χ : π₁(S, x) → {1, -1}` of an oriented surface is trivial as soon as it is trivial
on the simple closed curves.  The function `2 χ` satisfies the trace identities, so it defines a
homomorphism of the skein algebra at `A = -1` to the integers, and the classes of the simple closed
curves generate this algebra.

## Main statement

* `Links5.SpinLift.character_eq_one`: a character that is trivial on simple closed curves is
  trivial.
-/

open scoped Manifold ContDiff

namespace Links5.SpinLift

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {S : Type*} [TopologicalSpace S] [ChartedSpace H S] [IsManifold I ∞ S] [T2Space S]
  [ConnectedSpace S]

/-- **Simple closed curves detect characters modulo two.**  A homomorphism from the fundamental
group of an oriented surface without boundary to `{1, -1}` is trivial when it is trivial on every
element represented by a simple closed curve. -/
theorem character_eq_one [BoundarylessManifold I S] (hE : Module.finrank ℝ E = 2)
    (o : Manifold.Orientation I S) {x : S} {χ : FundamentalGroup S x →* ℤˣ}
    (h : ∀ γ : C(Circle, S), Function.Injective γ →
      ContMDiff 𝓘(ℝ, ℝ) I ∞ (fun t : ℝ => γ (Circle.exp t)) →
      (∀ t : ℝ, mfderiv 𝓘(ℝ, ℝ) I (fun t : ℝ => γ (Circle.exp t)) t ≠ 0) →
      ∀ g : FundamentalGroup S x, FundamentalGroup.RepresentsLoop g γ → χ g = 1) : χ = 1 := by
  have : PathConnectedSpace S := ChartedSpace.pathConnectedSpace_of_modelWithCorners I S
  have hE3 : Module.finrank ℝ (E × ℝ) = 3 := by
    rw [Module.finrank_prod, hE, Module.finrank_self]
  -- the two homomorphisms of the skein algebra
  obtain ⟨T, hT⟩ := Skein.SkeinAlgebra.exists_algHom_traceLike_fst o ℤ x
    (fun g => 2 * ((χ g : ℤˣ) : ℤ)) (by rw [map_one, Units.val_one, mul_one])
    (fun g k => by rw [map_mul, map_mul, map_inv, mul_right_comm, mul_inv_cancel, one_mul])
    (fun g k => by
      rw [map_mul, map_mul, map_inv, Int.units_inv_eq_self, Units.val_mul]
      ring)
  obtain ⟨T₁, hT₁⟩ := Skein.SkeinAlgebra.exists_algHom_traceLike_fst o ℤ x
    (fun _ : FundamentalGroup S x => (2 : ℤ)) rfl (fun _ _ => rfl) fun _ _ => by norm_num
  have heq : T = T₁ := by
    refine AlgHom.ext_of_adjoin_eq_top (Skein.KCF.adjoin_curveClass_eq_top hE o ℤ (-1)) ?_
    rintro _ ⟨γ, hinj, hsm, hreg, rfl⟩
    obtain ⟨K, hK, hc⟩ := Skein.KCF.exists_hasCores_curveClass o ℤ (-1) γ hinj hsm hreg
      fun _ => BoundarylessManifold.isInteriorPoint
    obtain ⟨g, hg⟩ := FundamentalGroup.exists_representsLoop x γ
    rw [hK, hT 1 K _ hc (fun _ => g) fun _ => hg, hT₁ 1 K _ hc (fun _ => g) fun _ => hg,
      h γ hinj hsm hreg g hg]
    simp
  refine MonoidHom.ext fun g => ?_
  obtain ⟨g, rfl⟩ := (FundamentalGroup.fstMulEquiv x (0 : ℝ)).surjective g
  obtain ⟨K, c, hK, hc⟩ := Skein.Homotopy.exists_hasCores_representsLoop (I := I.prod 𝓘(ℝ, ℝ))
    hE3 (x, (0 : ℝ)) (fun _ : Fin 1 => g)
  have hg := fun i => (hc i).map ContinuousMap.fst
  have h2 := DFunLike.congr_fun heq (Skein.SkeinModule.mk (Skein.thickenedOrientation o) ℤ (-1) K)
  rw [hT 1 K c hK _ hg, hT₁ 1 K c hK _ hg] at h2
  rw [MonoidHom.one_apply, FundamentalGroup.fstMulEquiv_apply]
  simpa using h2

end Links5.SpinLift
