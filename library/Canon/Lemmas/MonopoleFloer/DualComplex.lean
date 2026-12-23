/-
The cohomology of the “from” complex of monopole Floer theory is that of the dual complex.
-/
import Canon.Lemmas.MonopoleFloer.Complex.Cancel
import Canon.Lemmas.MonopoleFloer.Degrees.Exists
import Canon.Lemmas.MonopoleFloer.GradedCounts
import Canon.Lemmas.FurtherProofs.MonopoleKnot.Bordism.Parity

/-!
# The dual of the “from” complex

The cochains of a graded complex are the sum of the duals of its degrees.  The “from” complex of
monopole Floer theory has finitely many generators in each degree.  So its cochains are the finitely
supported functions on the generators, and the dual differential has the transposed matrix.

## Main definitions

* `MonopoleFloer.dualCochains R deg`: the cochains.
* `MonopoleFloer.dualCohomology R deg δ`: the cohomology of a graded complex.

## Main results

* `MonopoleFloer.nonempty_matrixHomology_equiv_dualCohomology`: transposed matrices.
* `MonopoleFloer.IsDegree.eq_sub_one_of_hatMatrix_ne_zero`: the degrees for torsion classes.
* `MonopoleFloer.exists_degree_equiv_dualCohomology`: **the “from” complex**.
-/

open Finsupp Manifold FurtherProofs.MonopoleKnot
open scoped ContDiff Manifold

noncomputable section

namespace MonopoleFloer

section Algebra

variable (R : Type*) [CommRing R] {G A : Type*} (deg : G → A)

/-- The *cochains* of the free module on `G`, whose generators have the degrees `deg`: the sum of
the duals of its parts of one degree.  The dual of a part consists of the functionals which are zero
on the generators of all other degrees.

See more: kmos-monopoles-lens-space-surgeries p.33 -/
def dualCochains : Submodule R (Module.Dual R (G →₀ R)) :=
  ⨆ n, (supported R R {x | deg x ≠ n}).dualAnnihilator

/-- The *cohomology* of the graded complex on `G` with the differential `δ`: the homology of the
dual map on the cochains.

See more: kmos-monopoles-lens-space-surgeries p.33 -/
def dualCohomology (δ : Module.End R (G →₀ R)) : ModuleCat R :=
  letI : AddCommGroup ↥(dualCochains R deg ⊓ LinearMap.ker δ.dualMap) := Submodule.addCommGroup _
  ModuleCat.of R (↥(dualCochains R deg ⊓ LinearMap.ker δ.dualMap) ⧸
    ((dualCochains R deg).map δ.dualMap).submoduleOf (dualCochains R deg ⊓ LinearMap.ker δ.dualMap))

variable {R deg}

/-- The functional with the given values on the generators. -/
private def pairing : (G →₀ R) →ₗ[R] Module.Dual R (G →₀ R) :=
  (llift R R R G).toLinearMap ∘ₗ lcoeFun

private theorem pairing_single (f : G →₀ R) (x : G) : pairing f (single x 1) = f x := by
  simp [pairing]

private theorem pairing_single_left (v : G →₀ R) (x : G) : pairing (single x 1) v = v x := by
  classical
  simp +contextual [pairing, single_apply, Finsupp.sum]

private theorem pairing_injective : Function.Injective (pairing : (G →₀ R) →ₗ[R] _) := fun f g h =>
  Finsupp.ext fun x => by rw [← pairing_single, h, pairing_single]

private theorem range_pairing (h : ∀ n, {x | deg x = n}.Finite) :
    LinearMap.range (pairing : (G →₀ R) →ₗ[R] _) = dualCochains R deg := by
  refine le_antisymm ?_ (iSup_le fun n φ hφ => ?_)
  · rintro _ ⟨f, rfl⟩
    induction f using Finsupp.induction_linear with
    | zero => simp
    | add f g hf hg => rw [map_add]; exact add_mem hf hg
    | single x r =>
      refine Submodule.mem_iSup_of_mem (deg x) ((Submodule.mem_dualAnnihilator _).2 fun v hv => ?_)
      have h0 : v x = 0 := not_not.1 fun h0 =>
        (mem_supported R v).1 hv (mem_support_iff.2 h0) rfl
      rw [← mul_one r, ← smul_eq_mul, ← smul_single, map_smul, LinearMap.smul_apply,
        pairing_single_left, h0, smul_zero]
  · refine ⟨Finsupp.onFinset (h n).toFinset (fun x => φ (single x 1)) fun x hx => ?_, ?_⟩
    · rw [Set.Finite.mem_toFinset]
      by_contra h0
      exact hx ((Submodule.mem_dualAnnihilator _).1 hφ _ (single_mem_supported R _ h0))
    · exact lhom_ext' fun x => LinearMap.ext_ring (pairing_single _ x)

/-- **The homology of the transpose** of a matrix is the cohomology of its complex, if there are
finitely many generators of each degree. -/
theorem nonempty_matrixHomology_equiv_dualCohomology {k : G → G → R}
    (h : ∀ n, {x | deg x = n}.Finite) (hr : ∀ x, {y | k x y ≠ 0}.Finite)
    (hc : ∀ y, {x | k x y ≠ 0}.Finite) : Nonempty
      (matrixHomology (fun x y => k y x) ≃ₗ[R] dualCohomology R deg (matrixEndomorphism k)) := by
  have h1 : pairing ∘ₗ matrixEndomorphism (fun x y => k y x) =
      (matrixEndomorphism k).dualMap ∘ₗ pairing :=
    lhom_ext' fun y => LinearMap.ext_ring <| lhom_ext' fun x => LinearMap.ext_ring <|
      (pairing_single _ x).trans <|
        (matrixEndomorphism_single_apply (k := fun x y => k y x) (hc y) x).trans <|
          (matrixEndomorphism_single_apply (hr x) y).symm.trans (pairing_single_left _ y).symm
  have h2 (f) := LinearMap.congr_fun h1 f
  have h3 : (LinearMap.ker (matrixEndomorphism fun x y => k y x)).map pairing =
      dualCochains R deg ⊓ LinearMap.ker (matrixEndomorphism k).dualMap := by
    rw [← range_pairing h, ← Submodule.map_comap_eq, ← LinearMap.ker_comp, ← h1,
      LinearMap.ker_comp_of_ker_eq_bot _ (LinearMap.ker_eq_bot.2 pairing_injective)]
  refine ⟨Submodule.Quotient.equiv _ _ ((Submodule.equivMapOfInjective _ pairing_injective _).trans
    (LinearEquiv.ofEq _ _ h3)) ?_⟩
  ext ⟨φ, hφ⟩
  refine ⟨?_, fun ⟨ψ, hψ, h0⟩ => ?_⟩
  · rintro ⟨⟨f, hf⟩, ⟨g, hg⟩, h0⟩
    refine ⟨pairing g, (range_pairing (R := R) h).le ⟨g, rfl⟩, ?_⟩
    exact (h2 g).symm.trans ((congrArg pairing hg).trans (congrArg Subtype.val h0))
  · obtain ⟨g, rfl⟩ := (range_pairing h).ge hψ
    obtain ⟨f, hf, h4⟩ := h3.ge hφ
    exact ⟨⟨f, hf⟩, ⟨g, pairing_injective ((h2 g).trans (h0.trans h4.symm))⟩, Subtype.ext h4⟩

end Algebra

variable {Y : Type} [TopologicalSpace Y] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) Y]
  [IsManifold (𝓡 3) ∞ Y] [T2Space Y] [CompactSpace Y] [MeasurableSpace Y] [BorelSpace Y]
  {o : Manifold.Orientation (𝓡 3) Y} {s : Manifold.VectorFieldClass (𝓡 3) Y}
  {e : Fin 3 → (x : Y) → TangentSpace (𝓡 3) x}
  {he : IsLocalFrameOn (𝓡 3) (EuclideanSpace ℝ (Fin 3)) ∞ e Set.univ}
  {u : (x : Y) → TangentSpace (𝓡 3) x} {q : Field Y → Field Y}

/-- The “from” differential lowers the degree by one. -/
theorem IsDegree.eq_sub_one_of_hatMatrix_ne_zero {deg : CriticalClass he u q → ℤ}
    (hdeg : IsDegree he u q deg) (hq : IsTame he u q) (d : OrientationData he u q) {R : Type*}
    [CommRing R] {x y : ↥(irreducibleClasses he u q ∪ unstableClasses he u q)}
    (h : hatMatrix (irreducibleClasses he u q) (stableClasses he u q) (unstableClasses he u q)
      (fun a b => (integralRigid d a b : R)) (fun a b => (integralRigidReducible d a b : R)) x y ≠
        0) : deg y = deg x - 1 := by
  obtain ⟨hOS, hOU, hSU⟩ := disjoint_classes d.contMDiff_field d.field_ne_zero hq
  rw [Set.disjoint_left] at hOS hOU hSU
  have hx : x.1 ∉ stableClasses he u q := x.2.elim (hOS ·) fun h h' => hSU h' h
  have h1 {b} (h0 : (integralRigid d x b : R) ≠ 0) : deg x - deg b = 1 := by
    rw [integralRigid, if_neg fun h => hx h.1] at h0
    obtain ⟨-, γ, h1, -, h2, -⟩ :=
      nonempty_of_signedCount_ne_zero fun h => h0 (by rw [h, Int.cast_zero])
    exact_mod_cast hdeg.sub_eq h1 (fun h => hx h.1) h2
  have h2 {a b} (h0 : (integralRigidReducible d a b : R) ≠ 0) :
      deg a - deg b = 1 + boundaryShift he u q a - boundaryShift he u q b := by
    obtain ⟨-, γ, h1, -, h2, h3, -⟩ :=
      nonempty_of_integralRigidReducible_ne_zero d fun h => h0 (by rw [h, Int.cast_zero])
    exact_mod_cast hdeg.sub_eq_of_radius_eq_zero h1 h2 h3
  rw [eq_sub_iff_add_eq, ← eq_sub_iff_add_eq', eq_comm]
  by_cases hyO : y.1 ∈ irreducibleClasses he u q
  · exact h1 (by simpa only [hatMatrix, if_pos hyO] using h)
  have hy1 : boundaryShift he u q y = 1 := if_pos (y.2.resolve_left hyO)
  by_cases h3 : ∑ᶠ c ∈ stableClasses he u q,
      (integralRigid d x c : R) * integralRigidReducible d c y = 0
  · have h4 : x.1 ∈ unstableClasses he u q ∧ (integralRigidReducible d x y : R) ≠ 0 := by
      simpa [hatMatrix, hyO, h3] using h
    have h5 := h2 h4.2
    rw [hy1, boundaryShift, if_pos h4.1] at h5
    omega
  · obtain ⟨c, hc, h4⟩ := exists_ne_zero_of_finsum_mem_ne_zero h3
    have h5 := h1 (left_ne_zero_of_mul h4)
    have h6 := h2 (right_ne_zero_of_mul h4)
    rw [hy1, boundaryShift, if_neg (hSU hc)] at h6
    omega

/-- **The cohomology of the “from” complex.**  For all data the generators have degrees, integers
modulo an even number, and the differential lowers them by one.  There are finitely many generators
of each degree, and the transposed matrix has the cohomology of the complex. -/
theorem exists_degree_equiv_dualCohomology [ConnectedSpace Y] (h : IsFloerDatum o s he u q)
    (d : OrientationData he u q) (R : Type*) [CommRing R] :
    let k := hatMatrix (irreducibleClasses he u q) (stableClasses he u q) (unstableClasses he u q)
      (fun a b => (integralRigid d a b : R)) (fun a b => (integralRigidReducible d a b : R))
    ∃ (N : ℕ) (deg : ↥(irreducibleClasses he u q ∪ unstableClasses he u q) → ZMod N), Even N ∧
      (∀ x y, k x y ≠ 0 → deg y = deg x - 1) ∧ (∀ n, {x | deg x = n}.Finite) ∧
      Nonempty (matrixHomology (fun x y => k y x) ≃ₗ[R]
        dualCohomology R deg (matrixEndomorphism k)) := by
  intro k
  suffices ∃ (N : ℕ) (deg : ↥(irreducibleClasses he u q ∪ unstableClasses he u q) → ZMod N),
      Even N ∧ (∀ x y, k x y ≠ 0 → deg y = deg x - 1) ∧ ∀ n, {x | deg x = n}.Finite by
    obtain ⟨N, deg, hN, h1, h2⟩ := this
    exact ⟨N, deg, hN, h1, h2, nonempty_matrixHomology_equiv_dualCohomology h2
      (fun x => (h2 _).subset fun y => h1 x y) fun y => (h2 (deg y + 1)).subset fun x hx =>
        (eq_sub_iff_add_eq.1 (h1 x y hx)).symm⟩
  borelize Y
  obtain ⟨-, -, hus, hq, ha⟩ := id h
  by_cases hf : HasFlatConnection he u
  · let D : SliceDatum :=
      ⟨Y, e, he, u, hus, d.field_ne_zero, q, hq, Set.univ, fun _ _ _ _ => trivial⟩
    obtain ⟨deg, hdeg, -⟩ := SliceDatum.exists_isDegree_lifts (D := D) hf ha
    refine ⟨0, fun x => deg x, Even.zero,
      fun x y hxy => hdeg.eq_sub_one_of_hatMatrix_ne_zero hq d hxy, fun n => ?_⟩
    refine Set.Finite.preimage Subtype.val_injective.injOn
      ((hdeg.finite n).union (hdeg.finite_unstable n)) |>.subset fun x hx => ?_
    by_cases hxU : x.1 ∈ unstableClasses he u q
    · exact .inr ⟨hxU, Eq.ge (α := ℤ) hx⟩
    · exact .inl ⟨hxU, Eq.le (α := ℤ) hx⟩
  · have hi := isIrreducible_of_isAdmissiblePerturbation ha hf
    let N : (FramedSlice.mk Y e he).FloerData := ⟨⟨u, hus, d.field_ne_zero, q, hq⟩, ha, hi, d⟩
    have : Finite N.CriticalClass := N.isRegular.finite_criticalClass
    have : Finite (CriticalClass he u q) := .of_equiv _ N.classEquiv
    refine ⟨2, fun x => N.parity (N.classEquiv.symm x.1), even_two, fun x y hxy => ?_,
      fun n => Set.toFinite _⟩
    have hy : y.1 ∈ irreducibleClasses he u q := (irreducibleClasses_eq_univ hi).ge trivial
    have h1 : integralRigid d x.1 y.1 ≠ 0 := fun h0 => hxy <| by
      simp only [k, hatMatrix, if_pos hy, h0, Int.cast_zero]
    exact eq_sub_of_add_eq (SliceDatum.natCast_framing N.orientation (a := N.classEquiv.symm x.1)
      (b := N.classEquiv.symm y.1) h1).symm

end MonopoleFloer
