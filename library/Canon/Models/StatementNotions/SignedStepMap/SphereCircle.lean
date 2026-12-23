/-
A Heegaard pair of the product of the sphere and the circle with two different integral groups.
-/
import Canon.Lemmas.FloerTheory.SphereCircleVertex.Witnesses.Count
import Canon.Lemmas.StatementNotions.SignedStepMap.Parity
import Canon.Models.FloerApplications.TopGenerator.SphereCircle

/-!
# The two systems of orientations of `S² × S¹`

On the diagram of genus one of `S² × S¹` with two crossings the path at the complex structure is
generic: the discs that are not constant are those of the two bigons, which are regular.  So the
diagram is a vertex, and its hat group over the integers is `ℤ²` for the systems of orientations of
one class and `ℤ/2` for those of the other.

## Main results

* `StatementNotions.SphereCircle.complexPath_mem_genericPaths`: the path is generic.
* `StatementNotions.SphereCircle.exists_spinClass`: the groups of the vertex.
* `StatementNotions.SphereCircle.exists_diskCoefficient_eq_zero`: a system whose counts all vanish.
* `StatementNotions.SphereCircle.not_parity_modEq`: the crossings have different parity.
* `StatementNotions.SphereCircle.exists_equiv_not_isHomogeneousModulo`: an automorphism that mixes the
  even and the odd classes.
* `StatementNotions.SphereCircle.exists_equiv_isHomogeneousModulo_iff`: the even and the odd classes
  are the two axes of `ℤ²`.
* `StatementNotions.SphereCircle.natAbs_eq_of_keepsAxes`: an automorphism of `ℤ²` that keeps the axes.
-/

open scoped Manifold ContDiff ENNReal Polynomial
open Set hiding inclusion
open HeegaardFloer FloerAnalysis FurtherTheory.OrientationSystems
open FurtherTheory.OrientationSystems.SphereCircle
open FloerTheory.SphereCircleVertex (based torusDiagram torusBasepoint_notMem isNeighbourhoodFor
  isAdmissibleFor_hat)

noncomputable section

namespace StatementNotions.SphereCircle

attribute [local instance] SphereCircleModel.fact_finrank SphereCircleModel.chartedSpace
  SphereCircleModel.isManifold

/-- The basepoint, outside the bigons. -/
abbrev base := SphereCircleFinger.inclusion_torusBasepoint_mem

/-- The path at the complex structure is generic. -/
theorem complexPath_mem_genericPaths : complexPath base ∈ GenericPaths (diagram base) :=
  have ⟨_, hD, _⟩ := (diagram base).exists_isNearlySymmetric
  ⟨(FarFloer.TopGeneratorModel.isRegular_complexPath base).1.1, ⟨_, isNeighbourhoodFor, fun _ _ =>
    ⟨hD, ComplexStructurePath.isNearlySymmetricPathFor_smul_I hD.2.2.2.1 _⟩⟩,
    FarFloer.TopGeneratorModel.isTransverse_complexPath base⟩

/-- The vertex of the hat flavour at the complex structure. -/
def vertex (s : based.SpinClass) : FloerVertex based .hat s where
  diagram := diagram base
  path := complexPath base
  inclusion_basepoint := SphereCircleFinger.inclusion_torusBasepoint
  isAdmissible := isAdmissibleFor_hat s
  mem_generic := complexPath_mem_genericPaths

/-- **The groups of the systems**: in the `Spin^c` structure of the generators the group over the
integers of the vertex is `ℤ²` for the systems of orientations of one class and `ℤ/2` for those of
the other. -/
theorem exists_spinClass : ∃ s : based.SpinClass,
    (∀ o o' : (vertex s).diagram.Orientations,
      (vertex s).diagram.AreEquivalent o o' ((vertex s).diagram.spinGenerators s) ↔
        Nonempty (integralGroup (vertex s) o ≃+ integralGroup (vertex s) o')) ∧
    (∃ o, Nonempty (integralGroup (vertex s) o ≃+ ℤ × ℤ)) ∧
    ∃ o, Nonempty (integralGroup (vertex s) o ≃+ ZMod 2) := by
  have key : ∀ G : Set (diagram base).Generator, G = univ →
      (∀ o o' : (diagram base).Orientations, (diagram base).AreEquivalent o o' G ↔
        Nonempty ((diagram base).integralHomology o (complexPath base) .hat G ≃+
          (diagram base).integralHomology o' (complexPath base) .hat G)) ∧
      (∃ o, Nonempty ((diagram base).integralHomology o (complexPath base) .hat G ≃+ ℤ × ℤ)) ∧
      ∃ o, Nonempty ((diagram base).integralHomology o (complexPath base) .hat G ≃+ ZMod 2) := by
    rintro _ rfl
    exact areEquivalent_iff_nonempty_hat_equiv base torusBasepoint_notMem.1 torusBasepoint_notMem.2
  obtain ⟨s, hs⟩ := exists_spinGenerators_eq_univ base
  exact ⟨s, key _ hs⟩

open FurtherProofs.OpenBook StepParity in
/-- **The bigons cancel** for one system of orientations: all counts of the vertex vanish. -/
theorem exists_diskCoefficient_eq_zero : ∃ o : (diagram base).Orientations,
    ∀ x y n, diskCoefficient (X := based) (D := diagram base) o (complexPath base) univ x y n =
      0 := by
  choose O hO hO' using exists_orbit base
  obtain ⟨-, ⟨o, ⟨e⟩⟩, -⟩ := areEquivalent_iff_nonempty_hat_equiv base torusBasepoint_notMem.1
    torusBasepoint_notMem.2
  have hε : ∀ s, ∃ ε : ℤˣ,
      CoherentOrientation.diskSign o (complexPath base) (theta base s) (O s) = ε := fun s => by
    rcases hO' s o with h | h
    exacts [⟨1, h⟩, ⟨-1, h⟩]
  choose ε hε using hε
  have hne : ε true ≠ ε false := fun h => by
    obtain ⟨e'⟩ := (nonempty_hat_equiv base torusBasepoint_notMem.1 torusBasepoint_notMem.2 o hO
      hε).2 h
    exact not_finite_iff_infinite.2 (inferInstanceAs (Infinite (ℤ × ℤ)))
      (Finite.of_equiv (ZMod 2) (e.symm.trans e').symm.toEquiv)
  refine ⟨o, fun x y n => ?_⟩
  by_cases h : x.1 = source base ∧ y.1 = target base
  · obtain rfl : x = ⟨source base, mem_univ _⟩ := Subtype.ext h.1
    obtain rfl : y = ⟨target base, mem_univ _⟩ := Subtype.ext h.2
    refine (count_eq base torusBasepoint_notMem.1 torusBasepoint_notMem.2 hO _ n).trans ?_
    rw [hε, hε]
    rcases Int.units_eq_one_or (ε true) with h | h <;>
      rcases Int.units_eq_one_or (ε false) with h' | h' <;> simp [h, h'] at hne ⊢
  · exact count_eq_zero base h _ _ n

open FurtherProofs.OpenBook StepParity in
/-- The two crossings have different parity. -/
theorem not_parity_modEq : ¬ parity (X := based) (source base) ≡ parity (X := based) (target base)
    [ZMOD ((2 : ℕ) : ℤ)] := fun h => by
  have h1 := StepParity.negOnePow_eq (X := based) (D := diagram base) (x := source base)
    (y := target base) (φ := theta base true)
    ((isMaslovIndex_bigon (curves_eq base).1 (curves_eq base).2 true 1).2 rfl)
  have h2 := (negOnePow_parity (X := based) (source base)).symm.trans
    ((modEq_two_iff.1 h).trans (negOnePow_parity (X := based) (target base)))
  exact absurd (h1.trans ((congrArg (· * _) h2).trans (Int.units_mul_self _))) (by decide)

open FurtherProofs.OpenBook StepParity in
/-- **An automorphism that mixes the parts**: for one system of orientations the differential of the
vertex vanishes, and an automorphism of its group carries an even class to one that is neither even
nor odd. -/
theorem exists_equiv_not_isHomogeneousModulo : ∃ (s : based.SpinClass)
    (o : (vertex s).diagram.Orientations) (h : integralGroup (vertex s) o)
    (F : integralGroup (vertex s) o ≃ₗ[ℤ[X]] integralGroup (vertex s) o),
    IsHomogeneousModulo (fun x : (vertex s).diagram.spinGenerators s => parity x.1) 2 h ∧
      ¬ IsHomogeneousModulo (fun x : (vertex s).diagram.spinGenerators s => parity x.1) 2
        (F h) := by
  obtain ⟨o, h0⟩ := exists_diskCoefficient_eq_zero
  have key : ∀ G : Set (diagram base).Generator, G = univ →
      ∃ (h : (diagram base).integralHomology o (complexPath base) .hat G)
        (F : (diagram base).integralHomology o (complexPath base) .hat G ≃ₗ[ℤ[X]]
          (diagram base).integralHomology o (complexPath base) .hat G),
        IsHomogeneousModulo (fun x : G => parity (X := based) x.1) 2 h ∧
          ¬ IsHomogeneousModulo (fun x : G => parity (X := based) x.1) 2 (F h) := by
    rintro _ rfl
    exact StepParity.exists_equiv_not_isHomogeneousModulo
      (M := fun x => parity (X := based) (D := diagram base) x.1) h0
      (x := ⟨source base, mem_univ _⟩) (y := ⟨target base, mem_univ _⟩) not_parity_modEq
  obtain ⟨s, hs⟩ := exists_spinGenerators_eq_univ base
  exact ⟨s, o, key _ hs⟩

open FurtherProofs.OpenBook StepParity in
/-- **The even and the odd classes**: for one system of orientations the group of the vertex is
`ℤ²`, and the classes of one parity are those on the axes. -/
theorem exists_equiv_isHomogeneousModulo_iff : ∃ (s : based.SpinClass)
    (o : (vertex s).diagram.Orientations) (e : integralGroup (vertex s) o ≃+ ℤ × ℤ),
    ∀ h, IsHomogeneousModulo (fun x : (vertex s).diagram.spinGenerators s => parity x.1) 2 h ↔
      (e h).1 = 0 ∨ (e h).2 = 0 := by
  obtain ⟨o, h0⟩ := exists_diskCoefficient_eq_zero
  have key : ∀ G : Set (diagram base).Generator, G = univ →
      ∃ e : (diagram base).integralHomology o (complexPath base) .hat G ≃+ ℤ × ℤ,
        ∀ h, IsHomogeneousModulo (fun x : G => parity (X := based) x.1) 2 h ↔
          (e h).1 = 0 ∨ (e h).2 = 0 := by
    rintro _ rfl
    obtain ⟨e, -, -, he⟩ := StepParity.exists_equiv_isHomogeneousModulo_iff
      (M := fun x => parity (X := based) (D := diagram base) x.1) h0
      (x := ⟨source base, mem_univ _⟩) (y := ⟨target base, mem_univ _⟩)
      (fun z => (eq_source_or_eq_target base z.1).imp Subtype.ext Subtype.ext) not_parity_modEq
    exact ⟨e, he⟩
  obtain ⟨s, hs⟩ := exists_spinGenerators_eq_univ base
  exact ⟨s, o, key _ hs⟩

/-- An automorphism of `ℤ²` that keeps the union of the axes permutes the coordinates up to
signs. -/
theorem natAbs_eq_of_keepsAxes (F : ℤ × ℤ ≃+ ℤ × ℤ)
    (hF : ∀ c, c.1 = 0 ∨ c.2 = 0 → (F c).1 = 0 ∨ (F c).2 = 0) (a : ℤ × ℤ) :
    (F a).1.natAbs = a.1.natAbs ∧ (F a).2.natAbs = a.2.natAbs ∨
      (F a).1.natAbs = a.2.natAbs ∧ (F a).2.natAbs = a.1.natAbs := by
  have h : ∀ c : ℤ × ℤ, F c = c.1 • F (1, 0) + c.2 • F (0, 1) := fun c => by
    rw [← map_zsmul, ← map_zsmul, ← map_add]
    simp
  have h1 := (h (F.symm (1, 0))).symm.trans (F.apply_symm_apply _)
  have h2 := (h (F.symm (0, 1))).symm.trans (F.apply_symm_apply _)
  have hp := hF (1, 0) (.inr rfl)
  have hq := hF (0, 1) (.inl rfl)
  have hu : ∀ {x y : ℤ}, x * y = 1 → y.natAbs = 1 := fun h =>
    Int.isUnit_iff_natAbs_eq.1 (.of_mul_eq_one_right _ h)
  rw [h a]
  simp only [Prod.ext_iff, Prod.fst_add, Prod.snd_add, Prod.smul_fst, Prod.smul_snd,
    smul_eq_mul] at h1 h2 ⊢
  rcases hp with hp | hp <;> rcases hq with hq | hq <;>
    simp only [hp, hq, mul_zero, add_zero, zero_add, zero_ne_one, false_and, and_false] at h1 h2 ⊢
  · exact .inr ⟨by simp [Int.natAbs_mul, hu h1.1], by simp [Int.natAbs_mul, hu h2.2]⟩
  · exact .inl ⟨by simp [Int.natAbs_mul, hu h1.1], by simp [Int.natAbs_mul, hu h2.2]⟩

end StatementNotions.SphereCircle

end
