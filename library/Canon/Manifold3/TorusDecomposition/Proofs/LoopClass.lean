/-
Classes of closed curves, freely homotopic curves and powers.
-/
import Canon.Manifold3.TorusDecomposition.Proofs.Slope
import Canon.Lemmas.NormalSurfaces.TorusFamily.FibreLoop
import Canon.Lemmas.Surface.HomotopicallyAperiodic.Basic
import Canon.Other.Proofs.Lemmas.Manifold.Torus.Curve

/-!
# Classes of closed curves

The class of a closed curve and of its powers, at any name of its base point, free homotopy read
as conjugation by a path, winding numbers as degrees, and curves of a torus with a common power.

This file contains auxiliary lemmas only.
-/

open Set Function Topology Canon FundamentalGroup
open scoped unitInterval

noncomputable section

namespace NormalSurfaces.TorusUniqueness

variable {Y Z : Type*} [TopologicalSpace Y] [TopologicalSpace Z]

/-- The class of a closed curve is the image of the generator. -/
theorem curveClass_eq_mapOfEq (γ : C(Circle, Y)) :
    curveClass γ = mapOfEq γ (rfl : γ 1 = γ 1) (Circle.positiveGenerator 1) := by
  rw [SeifertClass.mapOfEq_rfl]
  exact congrArg (FundamentalGroup.map γ 1)
    (Circle.eq_positiveGenerator Circle.fundamentalGroupEquiv_circleClass_id)

/-- The class of a power of a closed curve. -/
theorem mapOfEq_comp_circlePower (γ : C(Circle, Y)) (n : ℤ) (h : γ (circlePower n 1) = γ 1) :
    mapOfEq (γ.comp (circlePower n)) h (Circle.positiveGenerator 1) = curveClass γ ^ n := by
  have h1 : Circle.zpowMap n 1 = 1 := one_zpow _
  have hgen : mapOfEq (Circle.zpowMap n) h1 (Circle.positiveGenerator 1) =
      Circle.positiveGenerator 1 ^ n := (Circle.fundamentalGroupEquiv 1).injective (by
    rw [Circle.fundamentalGroupEquiv_mapOfEq_zpow, map_zpow])
  rw [curveClass_eq_mapOfEq, ← map_zpow, ← hgen,
    SeifertClass.mapOfEq_mapOfEq γ (Circle.zpowMap n) h1 rfl]
  exact SeifertClass.mapOfEq_congr (ContinuousMap.ext fun z => rfl) _ _ _

/-- The class of a power of a closed curve, read at another name of its base point. -/
theorem mapOfEq_comp_circlePower_of_eq (γ : C(Circle, Y)) (n : ℤ) {x : Y} (h' : γ 1 = x)
    (h : γ (circlePower n 1) = x) :
    mapOfEq (γ.comp (circlePower n)) h (Circle.positiveGenerator 1) =
      mapOfEq γ h' (Circle.positiveGenerator 1) ^ n := by
  subst h'
  rw [mapOfEq_comp_circlePower, curveClass_eq_mapOfEq]

/-- Freely homotopic curves have classes that a path carries to one another. -/
theorem exists_path_of_homotopic {f f' : C(Circle, Y)} {x x' : Y} (hf : f 1 = x)
    (hf' : f' 1 = x') (h : f.Homotopic f') :
    ∃ l : Path x x', fundamentalGroupMulEquivOfPath l
      (mapOfEq f hf (Circle.positiveGenerator 1)) =
        mapOfEq f' hf' (Circle.positiveGenerator 1) := by
  subst hf hf'
  rw [← curveClass_eq_mapOfEq, ← curveClass_eq_mapOfEq]
  obtain ⟨l, hl⟩ := (representsLoop_circleClass f).of_homotopic h
  exact ⟨l, (congrArg (fundamentalGroupMulEquivOfPath l)
    (congrArg Path.Homotopic.Quotient.mk (Path.ext rfl))).trans
      (hl.trans (congrArg Path.Homotopic.Quotient.mk (Path.ext rfl)))⟩

/-- Curves whose classes a path carries to one another are freely homotopic. -/
theorem homotopic_of_mulEquivOfPath {f f' : C(Circle, Y)} {x x' : Y} (hf : f 1 = x)
    (hf' : f' 1 = x') (l : Path x x')
    (h : fundamentalGroupMulEquivOfPath l (mapOfEq f hf (Circle.positiveGenerator 1)) =
      mapOfEq f' hf' (Circle.positiveGenerator 1)) :
    f.Homotopic f' := by
  subst hf hf'
  rw [← curveClass_eq_mapOfEq, ← curveClass_eq_mapOfEq] at h
  refine (representsLoop_circleClass f).homotopic_of_representsLoop ⟨l, ?_⟩
  exact (congrArg (fundamentalGroupMulEquivOfPath l)
    (congrArg Path.Homotopic.Quotient.mk (Path.ext rfl))).trans
      (h.trans (congrArg Path.Homotopic.Quotient.mk (Path.ext rfl)))

/-- A map carries classes that a path carries to one another to such classes. -/
theorem map_mulEquivOfPath_eq (φ : C(Y, Z)) {x x' : Y} {l : Path x x'}
    {a : FundamentalGroup Y x} {b : FundamentalGroup Y x'}
    (h : fundamentalGroupMulEquivOfPath l a = b) :
    fundamentalGroupMulEquivOfPath (l.map φ.continuous) (FundamentalGroup.map φ x a) =
      FundamentalGroup.map φ x' b := by
  rw [← h, map_fundamentalGroupMulEquivOfPath]

/-- The class of an image is the image of the class. -/
theorem curveClass_comp (φ : C(Y, Z)) (γ : C(Circle, Y)) :
    (curveClass (φ.comp γ) : FundamentalGroup Z (φ (γ 1))) =
      FundamentalGroup.map φ (γ 1) (curveClass γ) :=
  congrArg Path.Homotopic.Quotient.mk (Path.ext rfl)

/-- The winding number of a closed curve in the circle is its degree. -/
theorem fundamentalGroupEquiv_curveClass (s : C(Circle, Circle)) :
    Circle.fundamentalGroupEquiv (s 1) (curveClass s) =
      Multiplicative.ofAdd (Circle.degree s) := by
  rw [curveClass_eq_mapOfEq, SeifertClass.mapOfEq_rfl, Circle.fundamentalGroupEquiv_map,
    Circle.fundamentalGroupEquiv_positiveGenerator, ← ofAdd_zsmul, smul_eq_mul, mul_one]

/-- The winding number of a closed curve in the circle, at any name of its base point. -/
theorem fundamentalGroupEquiv_mapOfEq (s : C(Circle, Circle)) {y : Circle} (h : s 1 = y) :
    Circle.fundamentalGroupEquiv y (mapOfEq s h (Circle.positiveGenerator 1)) =
      Multiplicative.ofAdd (Circle.degree s) := by
  subst h
  rw [← curveClass_eq_mapOfEq, fundamentalGroupEquiv_curveClass]

/-- Two elements of a free abelian group of rank two with a common power, neither a proper power,
are equal or inverse. -/
theorem eq_or_inv_of_zpow_eq_zpow {G : Type*} [Group G] (e : G ≃* Multiplicative (ℤ × ℤ))
    {a b : G} (ha : ∀ d : G, ∀ r : ℤ, d ^ r = a → r = 1 ∨ r = -1)
    (hb : ∀ d : G, ∀ r : ℤ, d ^ r = b → r = 1 ∨ r = -1) {m n : ℤ} (hm : m ≠ 0)
    (h : a ^ m = b ^ n) : a = b ∨ a = b⁻¹ := by
  have key : ∀ c : G, (∀ d : G, ∀ r : ℤ, d ^ r = c → r = 1 ∨ r = -1) →
      ((e c).toAdd.1).gcd (e c).toAdd.2 = 1 := fun c hc => by
    set p := (e c).toAdd with hp
    obtain ⟨u, hu⟩ := Int.gcd_dvd_left p.1 p.2
    obtain ⟨v, hv⟩ := Int.gcd_dvd_right p.1 p.2
    rcases hc (e.symm (.ofAdd (u, v))) (p.1.gcd p.2) (e.injective (by
      rw [map_zpow, e.apply_symm_apply, ← ofAdd_zsmul, show (p.1.gcd p.2 : ℤ) • (u, v) = p from
        Prod.ext hu.symm hv.symm, hp, ofAdd_toAdd])) with h1 | h1
    · exact_mod_cast h1
    · omega
  have h' : m • (e a).toAdd = n • (e b).toAdd := by
    rw [← toAdd_zpow, ← toAdd_zpow, ← map_zpow, ← map_zpow, h]
  have h1 : m * (e a).toAdd.1 = n * (e b).toAdd.1 := congrArg Prod.fst h'
  have h2 : m * (e a).toAdd.2 = n * (e b).toAdd.2 := congrArg Prod.snd h'
  have habs : m.natAbs = n.natAbs := by
    have h3 := Int.gcd_mul_left m (e a).toAdd.1 (e a).toAdd.2
    rw [h1, h2, Int.gcd_mul_left, key b hb, key a ha, mul_one, mul_one] at h3
    exact h3.symm
  rcases Int.natAbs_eq_natAbs_iff.1 habs with rfl | rfl
  · refine .inl (e.injective (Multiplicative.toAdd.injective (Prod.ext ?_ ?_)))
    · exact mul_left_cancel₀ hm h1
    · exact mul_left_cancel₀ hm h2
  · refine .inr (e.injective (Multiplicative.toAdd.injective ?_))
    rw [map_inv, toAdd_inv]
    exact Prod.ext (mul_left_cancel₀ hm (h1.trans (by rw [Prod.fst_neg]; ring)))
      (mul_left_cancel₀ hm (h2.trans (by rw [Prod.snd_neg]; ring)))

/-- A simple closed curve of the torus with a power that is a power of the vertical circle through
its base point is homotopic to that circle, up to direction. -/
theorem homotopic_vertical_or_of_zpow_eq (c f : C(Circle, Circle × Circle)) (hc : Injective c)
    (hfz : ∀ z, f z = ((c 1).1, z * (c 1).2)) (hf1 : f 1 = c 1) {m n : ℤ} (hm : m ≠ 0)
    (hA : curveClass c ≠ 1)
    (hAB : curveClass c ^ m = mapOfEq f hf1 (Circle.positiveGenerator 1) ^ n) :
    c.Homotopic f ∨ c.Homotopic (f.comp (circlePower (-1))) := by
  let A : FundamentalGroup (Circle × Circle) (c 1) := curveClass c
  let B : FundamentalGroup (Circle × Circle) (c 1) :=
    mapOfEq f hf1 (Circle.positiveGenerator 1)
  let π₁ : C(Circle × Circle, Circle) := ⟨Prod.fst, continuous_fst⟩
  let π₂ : C(Circle × Circle, Circle) := ⟨Prod.snd, continuous_snd⟩
  have hAB : A ^ m = B ^ n := hAB
  have hB₂ : Circle.fundamentalGroupEquiv _ (FundamentalGroup.map π₂ (c 1) B) =
      Multiplicative.ofAdd 1 := by
    let P : Path (c 1).2 1 := PathConnectedSpace.somePath _ _
    have hrot : Circle.degree (π₂.comp f) = 1 := by
      rw [Circle.degree_eq_of_homotopic (g := ContinuousMap.id Circle)
        ⟨{ toContinuousMap := ⟨fun p => p.2 * P p.1, by fun_prop⟩
           map_zero_left := fun z => by simp [P, π₂, hfz]
           map_one_left := fun z => by simp [P] }⟩, Circle.degree_id]
    rw [← SeifertClass.mapOfEq_rfl, SeifertClass.mapOfEq_mapOfEq π₂ f hf1 rfl,
      fundamentalGroupEquiv_mapOfEq, hrot]
  have hB₁ : FundamentalGroup.map π₁ (c 1) B = 1 := by
    refine (Circle.fundamentalGroupEquiv _).injective ?_
    rw [← SeifertClass.mapOfEq_rfl, SeifertClass.mapOfEq_mapOfEq π₁ f hf1 rfl,
      fundamentalGroupEquiv_mapOfEq, map_one,
      show π₁.comp f = ContinuousMap.const Circle (c 1).1 from
        ContinuousMap.ext fun z => (congrArg Prod.fst (hfz z) :), Circle.degree_const, ofAdd_zero]
  have hA₁ : FundamentalGroup.map π₁ (c 1) A = 1 := by
    have h1 := congrArg (fun u => Circle.fundamentalGroupEquiv _
      (FundamentalGroup.map π₁ (c 1) u)) hAB
    simp only [map_zpow, hB₁, map_one, one_zpow] at h1
    exact (Circle.fundamentalGroupEquiv _).injective
      ((zpow_left_injective hm (h1.trans (one_zpow m).symm)).trans (map_one _).symm)
  obtain ⟨d, hd⟩ : ∃ d : ℤ, B ^ d = A := by
    refine ⟨Multiplicative.toAdd (Circle.fundamentalGroupEquiv _
      (FundamentalGroup.map π₂ (c 1) A)),
        (FundamentalGroup.prodMulEquiv _ _).injective (Prod.ext ?_ ?_)⟩
    · show FundamentalGroup.map π₁ (c 1) _ = FundamentalGroup.map π₁ (c 1) A
      rw [map_zpow, hA₁]
      exact (congrArg (· ^ _) hB₁).trans (one_zpow _)
    · show FundamentalGroup.map π₂ (c 1) _ = FundamentalGroup.map π₂ (c 1) A
      refine (Circle.fundamentalGroupEquiv _).injective ?_
      rw [map_zpow, map_zpow, hB₂, ← ofAdd_zsmul, smul_eq_mul, mul_one, ofAdd_toAdd]
  rcases curveClass_torus_primitive c hc hA B d hd with rfl | rfl
  · refine .inl (homotopic_of_mulEquivOfPath rfl hf1 (Path.refl _) ?_)
    rw [fundamentalGroupMulEquivOfPath_refl, ← curveClass_eq_mapOfEq]
    exact (zpow_one B ▸ hd).symm
  · refine .inr (homotopic_of_mulEquivOfPath rfl
      ((congrArg f (one_zpow (-1))).trans hf1) (Path.refl _) ?_)
    rw [fundamentalGroupMulEquivOfPath_refl, ← curveClass_eq_mapOfEq]
    refine hd.symm.trans ?_
    exact (mapOfEq_comp_circlePower_of_eq f (-1) hf1 _).symm

end NormalSurfaces.TorusUniqueness

end
