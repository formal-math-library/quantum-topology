/-
The areas of the spheres of twisted representations whose poles may be reducible.
-/
import Canon.Lemmas.Supplements.PrequantumIntegrality.PoleSphere
import Canon.Lemmas.Supplements.PrequantumIntegrality.ReduciblePoles
import Canon.Lemmas.FurtherNotions.PrequantumIntegrality.TwistSphere

/-!
# Spheres of twisted representations

The twists of a path of representations along the boundary of the first handle form a sphere when
the values on this handle commute with the twists at the beginning of the path, and the other values
do so at its end.  The two poles may be reducible.  The area of the sphere under the curvature form
of a line bundle over the whole moduli space is an integer.

## Main result

* `Supplements.PrequantumIntegrality.exists_int_of_twisted`
-/

open FurtherTheory.Faithful FlatConnection Matrix Module QuantumRep.SUn Set Topology
open FurtherNotions.PrequantumIntegrality
open scoped commutatorElement ContDiff Manifold Matrix.Norms.L2Operator

noncomputable section

namespace Supplements.PrequantumIntegrality

variable {g n : ℕ} {d : ZMod n} {p : ℝ → Tuple g n} {X L : suAlgebra n}

/-- Twisted values depend smoothly on the parameters. -/
theorem contDiff_twisted (hp : ∀ x, ContDiff ℝ ∞ fun s => (p s x).1) (c : Fin g → ℝ)
    (x : Fin g × Fin 2) : ContDiff ℝ ∞ fun y => (twisted p c X y x).1 := by
  have h1 : ContDiff ℝ ∞ fun y : ℝ × ℝ => (suExp ((c x.1 * y.2) • X)).1 :=
    contDiff_suExp.comp ((contDiff_const.mul contDiff_snd).smul contDiff_const)
  have h2 : ContDiff ℝ ∞ fun y : ℝ × ℝ => ((suExp ((c x.1 * y.2) • X))⁻¹).1 :=
    (starL' ℝ : Matrix (Fin n) (Fin n) ℂ ≃L[ℝ] Matrix (Fin n) (Fin n) ℂ).contDiff.comp h1
  exact (h1.mul ((hp x).comp contDiff_fst)).mul h2

/-- The twists by a one-parameter group that is central at time one are periodic. -/
theorem twisted_add_one (hXc : suExp X ∈ Subgroup.center (specialUnitaryGroup (Fin n) ℂ))
    (i : Fin g) (s t : ℝ) :
    twisted p (Pi.single i 1) X (s, t + 1) = twisted p (Pi.single i 1) X (s, t) := by
  funext x
  rcases eq_or_ne x.1 i with hx | hx
  · rw [twisted_add (by rw [hx, Pi.single_eq_same]), one_smul,
      ← Subgroup.mem_center_iff.1 hXc, mul_inv_cancel_right]
  · rw [twisted_of_eq_zero (Pi.single_eq_of_ne hx _), twisted_of_eq_zero (Pi.single_eq_of_ne hx _)]

variable [ChartedSpace (EuclideanSpace ℝ (Fin (moduliDim g n))) (irreducibleModuli g n d)]
  [IsManifold (𝓡 (moduliDim g n)) ∞ (irreducibleModuli g n d)] {K : ℝ}
  {Ω : Π m : irreducibleModuli g n d, TangentSpace (𝓡 (moduliDim g n)) m →L[ℝ]
    TangentSpace (𝓡 (moduliDim g n)) m →L[ℝ] ℝ} {P : Type*} [TopologicalSpace P] [T2Space P]
  [ChartedSpace (EuclideanSpace ℝ (Fin (moduliDim g n + 1))) P]
  [IsManifold (𝓡 (moduliDim g n + 1)) ∞ P] [MulAction Circle P] {π : P → irreducibleModuli g n d}
  {θ : Π p : P, TangentSpace (𝓡 (moduliDim g n + 1)) p →L[ℝ] ℝ} {Y : Type*} [TopologicalSpace Y]
  [T2Space Y] [MulAction Circle Y] [ContinuousSMul Circle Y] {ι : P → Y}

/-- **The area of a sphere of twisted representations is an integer** if the form is the curvature
form of a line bundle with connection over the whole moduli space.  The two poles of the sphere may
be reducible. -/
theorem exists_int_of_twisted (hA : IsModuliAtlas g n d) (hΩ : IsAtiyahBottForm K Ω) (hg : 0 < g)
    (h : IsCircleConnection (E := EuclideanSpace ℝ (Fin (moduliDim g n)))
      (fun (t : ℝ) (p : P) => Circle.exp t • p) π θ) (hπ : Function.Surjective π)
    (hc : HasCurvatureForm (𝓡 (moduliDim g n + 1)) θ fun p v w => Ω (π p)
      (mfderiv (𝓡 (moduliDim g n + 1)) (𝓡 (moduliDim g n)) π p v)
      (mfderiv (𝓡 (moduliDim g n + 1)) (𝓡 (moduliDim g n)) π p w))
    (hY : ∀ (c : Circle) (p : Y), c • p = p → c = 1) (hι : Function.Injective ι)
    (hιs : ∀ (c : Circle) p, ι (c • p) = c • ι p) (hL : HasHorizontalLifts π θ ι)
    (hp : ∀ x, ContDiff ℝ ∞ fun s => (p s x).1)
    (hr : ∀ s, FreeGroup.lift (p s) (FreeGroup.mk (surfaceWord g)) = (specialUnitaryCentre n d).1)
    {γ : ℝ → ℝ} (hγ : ContDiff ℝ ∞ γ) (hγ0 : ∀ s ≤ 0, γ s = γ 0) (hγ1 : ∀ s, 1 ≤ s → γ s = γ 1)
    (hγL : ∀ s, ⁅p s (⟨0, hg⟩, 0), p s (⟨0, hg⟩, 1)⁆ = suExp (γ s • L)) (hXL : Commute X.1 L.1)
    {a : Fin n → ℝ} (hX : X.1 = diagonal fun j => (a j : ℂ) * Complex.I)
    (hXc : suExp X ∈ Subgroup.center (specialUnitaryGroup (Fin n) ℂ))
    (h0 : ∀ s ≤ 0, ∀ k, Commute X.1 (p s (⟨0, hg⟩, k)).1)
    (h1 : ∀ s, 1 ≤ s → ∀ x : Fin g × Fin 2, x.1 ≠ ⟨0, hg⟩ → Commute X.1 (p s x).1)
    (hi : ∀ s ∈ Ioo (0 : ℝ) 1, ∀ t, IsIrreducible (twisted p (Pi.single ⟨0, hg⟩ 1) X (s, t))) :
    ∃ m : ℤ, K * ((γ 1 - γ 0) * suForm n L X / (8 * Real.pi ^ 2)) = m := by
  set i : Fin g := ⟨0, hg⟩
  have hrt : ∀ s t, FreeGroup.lift (twisted p (Pi.single i 1) X (s, t))
      (FreeGroup.mk (surfaceWord g)) = (specialUnitaryCentre n d).1 := fun s t =>
    (lift_twisted (hγL s) hXL t).trans (hr s)
  choose F hF using fun y : ℝ × ℝ =>
    exists_tuple_eq (d := d) (hi _ (toUnit_mem y.1) y.2) (hrt _ _)
  have hF' : ∀ y, tuple (F y) = twisted (fun s => p (toUnit s)) (Pi.single i 1) X y := hF
  have hs : ∀ y, IsSmoothFamilyAt 𝓘(ℝ, ℝ × ℝ) F y := fun y => isSmoothFamilyAt_of_values fun x => by
    simp only [hF']
    exact (contDiff_twisted (fun x => (hp x).comp contDiff_toUnit) _ x).contMDiff.contMDiffAt
  have hl : ∀ {l : ℝ → ℝ × ℝ}, ContDiff ℝ ∞ l → IsSmoothRepCurve fun u => F (l u) := fun hl =>
    isSmoothRepCurve_iff.2 fun u => (hs _).comp hl.contMDiff.contMDiffAt
  -- the representations on the curves into the poles
  have hFs : ∀ {s : ℝ}, s ∈ Ioo (0 : ℝ) 1 → ∀ t,
      tuple (F (toUnit.symm s, t)) = twisted p (Pi.single i 1) X (s, t) := fun {s} hs t => by
    rw [hF]
    exact congrArg (fun s => twisted p (Pi.single i 1) X (s, t)) (toUnit_symm_apply hs)
  have hs' : ∀ {s : ℝ}, s ∈ Ioo (0 : ℝ) 1 → 1 - s ∈ Ioo (0 : ℝ) 1 := fun hs =>
    ⟨sub_pos.2 hs.2, sub_lt_self 1 hs.1⟩
  have hp' : ∀ x, ContDiff ℝ ∞ fun s => (p (1 - s) x).1 := fun x =>
    (hp x).comp (contDiff_const.sub contDiff_id)
  have hent : ∀ {q : ℝ → Tuple g n}, (∀ x, ContDiff ℝ ∞ fun s => (q s x).1) → ∀ x i j,
      ContDiff ℝ ∞ fun s => (q s x).1 i j := fun hq x i j =>
    (Matrix.entryLinearMap ℝ ℂ i j).toContinuousLinearMap.contDiff.comp (hq x)
  have ht0 : ∀ s, twisted p (Pi.single i 1) X (s, 0) = p s := fun s => by
    funext x
    simp [twisted, suExp_zero]
  have e1 : ContMDiff 𝓘(ℝ, ℝ × ℝ) (𝓡 (moduliDim g n)) ∞ fun y => (F y).toModuli :=
    fun y => hA.contMDiffAt_toModuli hg (hs y)
  have e2 : ∀ s t, (F (s, t + 1)).toModuli = (F (s, t)).toModuli := fun s t =>
    congrArg _ (injective_tuple (by rw [hF', hF', twisted_add_one hXc]))
  have e3 : ∀ y v w, pullTwoForm (fun m v w => Ω m v w) (fun y => (F y).toModuli) y v w =
      deriv (fun x => K * (suForm n L X / (8 * Real.pi ^ 2)) * γ (toUnit x)) y.1 *
        (v.1 * w.2 - v.2 * w.1) := fun ⟨x, t⟩ v w => by
    have h2 : HasDerivAt (fun x => γ (toUnit x)) (deriv (fun x => γ (toUnit x)) x) x :=
      ((hγ.comp contDiff_toUnit).differentiable (by simp) x).hasDerivAt
    refine (pullTwoForm_pairingForm_eq hΩ hA hg (hs _) (hl (by fun_prop)) (hl (by fun_prop))
      v w).trans ?_
    rw [atiyahBottPairing_twisted hF' hg rfl (fun s => hγL (toUnit s)) hXL h2,
      (h2.const_mul _).deriv]
    ring
  have c1 : HasConvergentLift π θ ι fun s => (F (toUnit.symm s, s⁻¹)).toModuli :=
    hasConvergentLift_of_tuple hι hL (R := fun s => twisted p (Pi.single i 1) X (s, s⁻¹))
      (fun x => contDiff_twisted_inv hX (hp x) (by
        rcases eq_or_ne x.1 i with hx | hx
        · exact Or.inr fun s hs => by
            obtain ⟨j, k⟩ := x
            obtain rfl : j = i := hx
            exact h0 s hs k
        · exact Or.inl (Pi.single_eq_of_ne hx _))) (fun s => hrt _ _)
      fun s hs => ⟨1, F (toUnit.symm s, s⁻¹), (conjTuple_one _).trans (hFs hs _), rfl⟩
  have c2 : HasConvergentLift π θ ι fun s => (F (toUnit.symm s, 0)).toModuli :=
    hasConvergentLift_of_tuple hι hL (R := p) (hent hp) hr
      fun s hs => ⟨1, F (toUnit.symm s, 0), (conjTuple_one _).trans ((hFs hs _).trans (ht0 s)), rfl⟩
  have hc3 : ∀ s, conjTuple (suExp ((-1 * s⁻¹) • X)) (twisted p (Pi.single i 1) X (1 - s, s⁻¹)) =
      twisted (fun s => p (1 - s)) (fun j => (Pi.single i 1 : Fin g → ℝ) j + -1) X (s, s⁻¹) :=
    fun s => conjTuple_twisted (p := fun s => p (1 - s)) (Pi.single i 1) (-1) s s⁻¹
  have c3 : HasConvergentLift π θ ι fun s => (F (toUnit.symm (1 - s), s⁻¹)).toModuli :=
    hasConvergentLift_of_tuple hι hL
      (fun x => contDiff_twisted_inv hX (hp' x) (by
        rcases eq_or_ne x.1 i with hx | hx
        · exact Or.inl (by simp [hx])
        · exact Or.inr fun s hs => h1 _ (le_sub_self_iff 1 |>.2 hs) x hx))
      (fun s => by
        rw [← hc3, lift_conjTuple, hrt, Subgroup.mem_center_iff.1 (specialUnitaryCentre n d).2,
          mul_inv_cancel_right])
      fun s hs => ⟨suExp ((-1 * s⁻¹) • X), F (toUnit.symm (1 - s), s⁻¹),
        (congrArg _ (hFs (hs' hs) _)).trans (hc3 s), rfl⟩
  have c4 : HasConvergentLift π θ ι fun s => (F (toUnit.symm (1 - s), 0)).toModuli :=
    hasConvergentLift_of_tuple hι hL (R := fun s => p (1 - s)) (hent hp') (fun s => hr _)
      fun s hs => ⟨1, F (toUnit.symm (1 - s), 0),
        (conjTuple_one _).trans ((hFs (hs' hs) _).trans (ht0 _)), rfl⟩
  obtain ⟨m, hm⟩ := exists_int_of_poles h (by simp) hπ hc e1 e2
    (H := fun s => K * (suForm n L X / (8 * Real.pi ^ 2)) * γ s) (contDiff_const.mul hγ)
    (fun s hs => by simp only [hγ0 s hs]) (fun s hs => by simp only [hγ1 s hs]) e3 hY hιs
    c1 c2 c3 c4
  exact ⟨m, by rw [← hm]; ring⟩

end Supplements.PrequantumIntegrality
