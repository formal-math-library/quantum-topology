/-
The gauge classes of irreducible Seiberg-Witten configurations on a four-manifold.
-/
import Canon.Lemmas.Manifold.MFDerivZero
import Canon.Lemmas.SeibergWitten.Four.Gauge.Residual

/-!
# The space of gauge classes of irreducible configurations

On a connected manifold the gauge group acts freely on the pairs `(A, ψ)` with `ψ ≠ 0`.  Relative to
a base connection such a pair is a smooth real one-form with a non-zero positive spinor, and two of
them have one class exactly when a unique gauge transformation carries the first to the second.

## Main results

* `Manifold.SpincStructureFour.eq_of_angularForm_eq`: a map to the circle is determined by its
  angular form and one value.
* `Manifold.SpincStructureFour.eq_of_gauge`: the action on irreducible pairs is free.
* `Manifold.SpincStructureFour.exists_irreducible_classes`: the space of classes.
-/

open Set
open scoped Manifold ContDiff ComplexConjugate

noncomputable section

namespace Manifold.SpincStructureFour

variable {M : Type} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 4)) M]
  [IsManifold (𝓡 4) ∞ M]
  {g : Bundle.ContMDiffRiemannianMetric (𝓡 4) ∞ (EuclideanSpace ℝ (Fin 4))
    (fun x : M => TangentSpace (𝓡 4) x)}
  {o : Orientation (𝓡 4) M} {S : SpincStructureFour g o}

/-- On a connected manifold a smooth map to the circle is determined by its angular form and its
value at one point. -/
theorem eq_of_angularForm_eq [PreconnectedSpace M] {u w : M → ℂ}
    (hu : ContMDiff (𝓡 4) 𝓘(ℝ, ℂ) ∞ u) (hu1 : ∀ x, ‖u x‖ = 1)
    (hw : ContMDiff (𝓡 4) 𝓘(ℝ, ℂ) ∞ w) (hw1 : ∀ x, ‖w x‖ = 1)
    (h : angularForm (𝓡 4) u = angularForm (𝓡 4) w) {x₀ : M} (h0 : u x₀ = w x₀) : u = w := by
  have hone : ∀ x, u x * conj (u x) = 1 := fun x => by
    rw [Complex.mul_conj, Complex.normSq_eq_norm_sq, hu1]
    simp
  have hd : ∀ x, HasMFDerivAt (𝓡 4) 𝓘(ℝ, ℂ) (fun y => conj (u y) * w y) x
      (0 : EuclideanSpace ℝ (Fin 4) →L[ℝ] ℂ) := fun x => by
    obtain ⟨d, hd⟩ : ∃ d : EuclideanSpace ℝ (Fin 4) →L[ℝ] ℂ,
        HasMFDerivAt (𝓡 4) 𝓘(ℝ, ℂ) u x d := ⟨_, (hu.mdifferentiableAt (by simp)).hasMFDerivAt⟩
    obtain ⟨e, he⟩ : ∃ e : EuclideanSpace ℝ (Fin 4) →L[ℝ] ℂ,
        HasMFDerivAt (𝓡 4) 𝓘(ℝ, ℂ) w x e := ⟨_, (hw.mdifferentiableAt (by simp)).hasMFDerivAt⟩
    have hc : HasMFDerivAt (𝓡 4) 𝓘(ℝ, ℂ) (fun y => conj (u y)) x
        (Complex.conjCLE.toContinuousLinearMap.comp d) :=
      Complex.conjCLE.toContinuousLinearMap.hasMFDerivAt.comp x hd
    refine (hc.mul he).congr_mfderiv ?_
    ext v
    have h1 : d v = _ := (congrArg (fun L : EuclideanSpace ℝ (Fin 4) →L[ℝ] ℂ => L v)
      hd.mfderiv).symm.trans (mfderiv_eq_mul_angularForm hu hu1 x v)
    have h2 : e v = _ := (congrArg (fun L : EuclideanSpace ℝ (Fin 4) →L[ℝ] ℂ => L v)
      he.mfderiv).symm.trans (mfderiv_eq_mul_angularForm hw hw1 x v)
    show conj (u x) * e v + w x * conj (d v) = 0
    rw [h1, h2, h]
    simp only [map_mul, Complex.conj_ofReal, Complex.conj_I]
    ring
  have hconst := fun x => eq_of_mfderiv_eq_zero_of_isPreconnected (I := 𝓡 4) isOpen_univ
    isPreconnected_univ (fun y _ => (hd y).mdifferentiableAt) (fun y _ => (hd y).mfderiv)
    (mem_univ x) (mem_univ x₀)
  funext x
  have h1 : conj (u x) * w x = 1 := (hconst x).trans (by rw [← h0, mul_comm, hone])
  calc u x = u x * (conj (u x) * w x) := by rw [h1, mul_one]
    _ = w x := by rw [← mul_assoc, hone, one_mul]

/-- **The gauge group acts freely on irreducible pairs** of a connected manifold: a gauge
transformation is determined by its effect on a connection form and on a non-zero spinor. -/
theorem eq_of_gauge [PreconnectedSpace M] {u w : M → ℂ}
    (hu : ContMDiff (𝓡 4) 𝓘(ℝ, ℂ) ∞ u) (hu1 : ∀ x, ‖u x‖ = 1)
    (hw : ContMDiff (𝓡 4) 𝓘(ℝ, ℂ) ∞ w) (hw1 : ∀ x, ‖w x‖ = 1) {ψ : M → Fin 2 → ℂ} (hψ : ψ ≠ 0)
    (hs : ∀ x, (u x)⁻¹ • ψ x = (w x)⁻¹ • ψ x)
    (hf : ∀ x, ∀ v : TangentSpace (𝓡 4) x,
      2 * ((u x)⁻¹ * (show ℂ from mfderiv (𝓡 4) 𝓘(ℝ, ℂ) u x v)).im =
        2 * ((w x)⁻¹ * (show ℂ from mfderiv (𝓡 4) 𝓘(ℝ, ℂ) w x v)).im) : u = w := by
  obtain ⟨x₀, hx₀⟩ := Function.ne_iff.1 hψ
  refine eq_of_angularForm_eq hu hu1 hw hw1 (funext fun x =>
    ContinuousAlternatingMap.ext_fin_one fun v => ?_) (x₀ := x₀) ?_
  · have h := hf x v
    rw [two_mul_im_inv_mul_mfderiv (hu1 x), two_mul_im_inv_mul_mfderiv (hw1 x)] at h
    exact mul_left_cancel₀ (by positivity) h
  · have h := hs x₀
    rw [← sub_eq_zero, ← sub_smul] at h
    exact inv_injective (sub_eq_zero.1 ((smul_eq_zero.1 h).resolve_right hx₀))

open Configuration in
/-- **The gauge classes of irreducible pairs.**  Relative to a connection `A` an irreducible pair on
a connected manifold is a smooth real one-form `a` with a positive spinor `φ ≠ 0`, and `(a, φ)` and
`(a', φ')` have one class exactly when a unique smooth map `u` to the circle satisfies
`a' = a + 2 Im (u⁻¹ du)` and `φ' = u⁻¹ φ`. -/
theorem exists_irreducible_classes [PreconnectedSpace M] (A : DeterminantConnection S) :
    ∃ f : {p : ((x : M) → TangentSpace (𝓡 4) x [⋀^Fin 1]→L[ℝ] ℝ) × S.plusSections //
          IsSmoothForm (𝓡 4) p.1 ∧ p.2 ≠ 0} →
        Quot fun c c' : {c : Configuration S // c.IsIrreducible} => GaugeEquivalent c.1 c'.1,
      Function.Surjective f ∧
      (∀ p, ∃ c, f p = Quot.mk _ c ∧ c.1.spinor = p.1.2 ∧
        ∀ i, ∀ x ∈ S.baseSet i, c.1.connection.form i x = A.form i x + p.1.1 x) ∧
      ∀ p q, f p = f q ↔ ∃! u : M → ℂ, ContMDiff (𝓡 4) 𝓘(ℝ, ℂ) ∞ u ∧ (∀ x, ‖u x‖ = 1) ∧
        (∀ x, q.1.2.1 x = (u x)⁻¹ • p.1.2.1 x) ∧ ∀ x, ∀ v : TangentSpace (𝓡 4) x,
          q.1.1 x ![v] = p.1.1 x ![v] +
            2 * ((u x)⁻¹ * (show ℂ from mfderiv (𝓡 4) 𝓘(ℝ, ℂ) u x v)).im := by
  let c (p : {p : ((x : M) → TangentSpace (𝓡 4) x [⋀^Fin 1]→L[ℝ] ℝ) × S.plusSections //
      IsSmoothForm (𝓡 4) p.1 ∧ p.2 ≠ 0}) : {c : Configuration S // c.IsIrreducible} :=
    ⟨⟨A.addForm p.1.1 p.2.1, p.1.2⟩, p.2.2⟩
  have hquot : ∀ a b : {c : Configuration S // c.IsIrreducible},
      Quot.mk (fun c c' : {c : Configuration S // c.IsIrreducible} => GaugeEquivalent c.1 c'.1) a =
        Quot.mk _ b ↔ GaugeEquivalent a.1 b.1 := fun a b =>
    ⟨fun h => ((gaugeEquivalent_equivalence S).comap Subtype.val).eqvGen_iff.1
      (Quot.eqvGen_exact h), fun h => Quot.sound h⟩
  refine ⟨fun p => Quot.mk _ (c p), fun q => ?_, fun p => ⟨c p, rfl, rfl, fun _ _ _ => rfl⟩,
    fun p q => (hquot _ _).trans ⟨?_, ?_⟩⟩
  · induction q using Quot.inductionOn with | _ d
    obtain ⟨a, ha, h⟩ := A.exists_eq_addForm d.1.connection
    exact ⟨⟨(a, d.1.spinor), ha, d.2⟩, (hquot _ _).2 (Agree.gaugeEquivalent
      ⟨rfl, fun i x hx => (h i x hx).symm⟩)⟩
  · rintro ⟨u, hu, h1, hψ, hθ⟩
    have hf : ∀ x, ∀ v : TangentSpace (𝓡 4) x, q.1.1 x ![v] = p.1.1 x ![v] +
        2 * ((u x)⁻¹ * (show ℂ from mfderiv (𝓡 4) 𝓘(ℝ, ℂ) u x v)).im := fun x v => by
      have h := hθ (S.indexAt x) x (S.mem_baseSet_at x) v
      simp only [c, DeterminantConnection.addForm_form, ContinuousAlternatingMap.add_apply,
        add_assoc, add_right_inj] at h
      exact h
    refine ⟨u, ⟨hu, h1, hψ, hf⟩, fun w ⟨hw, hw1, hψ', hf'⟩ => ?_⟩
    exact eq_of_gauge hw hw1 hu h1 (fun h0 => p.2.2 (Subtype.ext h0))
      (fun x => (hψ' x).symm.trans (hψ x))
      (fun x v => add_left_cancel ((hf' x v).symm.trans (hf x v)))
  · rintro ⟨u, ⟨hu, h1, hψ, hf⟩, -⟩
    exact ⟨u, hu, h1, hψ, fun i x _ v => by
      simp only [c, DeterminantConnection.addForm_form, ContinuousAlternatingMap.add_apply,
        hf x v, add_assoc]⟩

end Manifold.SpincStructureFour
