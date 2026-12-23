import Canon.Other.Proofs.Manifold.Slope

/-!
# Telling slopes apart

The winding numbers of a curve on the standard torus are invariants of its isotopy class, so
curves with non-proportional classes have different slopes.
-/

noncomputable section

open Topology unitInterval

namespace Canon

/-- Isotopic homeomorphisms are homotopic after any map. -/
theorem AreIsotopic.homotopic_comp {X Y Z : Type*} [TopologicalSpace X] [TopologicalSpace Y]
    [TopologicalSpace Z] {f g : X ≃ₜ Y} (h : AreIsotopic f g) (π : C(Y, Z)) :
    (π.comp (f : C(X, Y))).Homotopic (π.comp (g : C(X, Y))) := by
  obtain ⟨F, -, h0, h1⟩ := h
  exact ⟨⟨⟨fun p => π (F p).2, by fun_prop⟩, fun x => by simp [h0], fun x => by simp [h1]⟩⟩

theorem range_torusCurve_neg (p q : ℤ) :
    Set.range (torusCurve (-p) (-q)) = Set.range (torusCurve p q) := by
  have h : ⇑(torusCurve (-p) (-q)) = torusCurve p q ∘ (fun z : Circle => z⁻¹) := by
    ext z <;> simp [torusCurve, zpow_neg]
  rw [h, inv_surjective.range_comp]

/-- Isotopic torus curves have proportional winding numbers. -/
theorem eq_of_areAmbientIsotopic_torusCurve {p q p' q' : ℤ}
    (h : AreAmbientIsotopic (Set.range (torusCurve p q)) (Set.range (torusCurve p' q'))) :
    p' * q = p * q' := by
  obtain ⟨f, hf, hC⟩ := h
  let π : C(Torus, Circle) := ⟨fun x => x.1 ^ p' * x.2 ^ (-q'), by fun_prop⟩
  have hom := (hf.homotopic_comp π).comp (ContinuousMap.Homotopic.refl (torusCurve p q))
  have h1 : ∀ z, π (f (torusCurve p q z)) = 1 := fun z => by
    obtain ⟨w, hw⟩ : f (torusCurve p q z) ∈ Set.range (torusCurve p' q') :=
      hC ▸ Set.mem_image_of_mem f (Set.mem_range_self z)
    rw [← hw]
    simp only [π, torusCurve, ContinuousMap.coe_mk, ← zpow_mul, ← zpow_add]
    rw [show q' * p' + p' * -q' = 0 by ring, zpow_zero]
  have key := Circle.eq_zero_of_nullhomotopic_zpow (n := q * p' + p * (-q'))
    (f := π.comp (torusCurve p q)) (fun z => by
      simp only [π, torusCurve, ContinuousMap.comp_apply, ContinuousMap.coe_mk, zpow_add,
        zpow_mul])
    ⟨1, hom.trans (by
      rw [show (π.comp (f : C(Torus, Torus))).comp (torusCurve p q) =
        ContinuousMap.const Circle 1 from ContinuousMap.ext fun z => h1 z])⟩
  linear_combination key

namespace Slope

theorem ofCoprime_eq_of_range_eq {p q p' q' : ℤ} {h : IsCoprime p q} {h' : IsCoprime p' q'}
    (e : Set.range (torusCurve p q) = Set.range (torusCurve p' q')) :
    ofCoprime p q h = ofCoprime p' q' h' := by
  unfold ofCoprime
  congr 1
  exact Subtype.ext e

theorem eq_of_ofCoprime_eq {p q p' q' : ℤ} {h : IsCoprime p q} {h' : IsCoprime p' q'}
    (e : ofCoprime p q h = ofCoprime p' q' h') : p' * q = p * q' :=
  eq_of_areAmbientIsotopic_torusCurve (Quotient.exact e)

/-- The slope of `p μ + q λ` depends on the pair up to sign only. -/
theorem ofCoprime_eq_iff {p q p' q' : ℤ} (h : IsCoprime p q) (h' : IsCoprime p' q') :
    ofCoprime p q h = ofCoprime p' q' h' ↔ (p = p' ∧ q = q') ∨ (p = -p' ∧ q = -q') := by
  constructor
  · intro e
    have key := eq_of_ofCoprime_eq e
    have hd : p ∣ p' := h.dvd_of_dvd_mul_right ⟨q', key⟩
    have hd' : p' ∣ p := h'.dvd_of_dvd_mul_right ⟨q, key.symm⟩
    have hn : p.natAbs = p'.natAbs := Nat.dvd_antisymm (Int.natAbs_dvd_natAbs.2 hd)
      (Int.natAbs_dvd_natAbs.2 hd')
    rcases Int.natAbs_eq_natAbs_iff.1 hn with rfl | rfl
    · rcases eq_or_ne p 0 with rfl | hp
      · rcases Int.isUnit_eq_one_or (isCoprime_zero_left.1 h) with rfl | rfl <;>
          rcases Int.isUnit_eq_one_or (isCoprime_zero_left.1 h') with rfl | rfl <;> simp
      · exact Or.inl ⟨rfl, mul_left_cancel₀ hp (by linear_combination key)⟩
    · rcases eq_or_ne p' 0 with rfl | hp
      · rcases Int.isUnit_eq_one_or (isCoprime_zero_left.1 h') with rfl | rfl <;>
          rcases Int.isUnit_eq_one_or (isCoprime_zero_left.1 (neg_zero (G := ℤ) ▸ h)) with
            rfl | rfl <;> simp
      · exact Or.inr ⟨rfl, mul_left_cancel₀ hp (by linear_combination key)⟩
  · rintro (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩)
    · rfl
    · exact ofCoprime_eq_of_range_eq (range_torusCurve_neg p' q')

theorem ofRat_injective : Function.Injective ofRat := by
  intro a b e
  induction a using OnePoint.rec <;> induction b using OnePoint.rec
  · rfl
  · rename_i r
    rcases (ofCoprime_eq_iff isCoprime_one_left (Rat.isCoprime_num_den r)).1 e with h | h <;>
      exact absurd h.2.symm (by simp)
  · rename_i r
    rcases (ofCoprime_eq_iff (Rat.isCoprime_num_den r) isCoprime_one_left).1 e with h | h <;>
      exact absurd h.2 (by simp)
  · rename_i r r'
    rcases (ofCoprime_eq_iff (Rat.isCoprime_num_den r) (Rat.isCoprime_num_den r')).1 e with
      ⟨hn, hd⟩ | ⟨-, hd⟩
    · exact congrArg _ (Rat.ext hn (by exact_mod_cast hd))
    · have h1 := r.den_pos
      have h2 := r'.den_pos
      omega

theorem ofCoprime_eq_meridian_iff {p q : ℤ} (h : IsCoprime p q) :
    ofCoprime p q h = meridian ↔ q = 0 := by
  rw [show meridian = ofCoprime 1 0 isCoprime_one_left from rfl, ofCoprime_eq_iff]
  constructor
  · rintro (⟨-, rfl⟩ | ⟨-, rfl⟩) <;> simp
  · rintro rfl
    rcases Int.isUnit_eq_one_or (isCoprime_zero_right.1 h) with rfl | rfl <;> simp

end Slope

end Canon
