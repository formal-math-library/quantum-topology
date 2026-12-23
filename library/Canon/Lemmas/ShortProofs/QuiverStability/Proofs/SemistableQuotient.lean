/-
The points of the multiplicative quiver variety and the semistable points of the fibre.
-/
import Canon.Lemmas.ShortProofs.QuiverSheaf.ProjInverts
import Canon.Lemmas.ShortProofs.QuiverStability.GITStability
import Canon.QuantumGroup.QuantumQuiver.Reduction.Variety.Sanity.Witnesses.Coefficients

/-!
# The multiplicative quiver variety as a quotient of the semistable points

Every `θ`-semistable point of the fibre of the multiplicative moment map has a point in the
multiplicative quiver variety, and these are the closed points of the variety.  Two semistable
points have the same one exactly when the closures of their orbits meet in a semistable point.

Route: where the closures do not meet, a function separates the orbits, and its average over the
unitary changes of basis, weighted with a power of the character, is a semi-invariant that separates
them.

## Main results

* `QuantumGroup.exists_semistableQuotient`
-/

noncomputable section

open MvPolynomial MeasureTheory

namespace QuantumGroup

open SourceTargetQuiver ReductiveDatum QuiverFrobenius ShortProofs.QuiverStability

section Average

universe u v

variable {Q : SourceTargetQuiver.{u, v}} {d : Q.I₀ → ℕ} [Fintype Q.I₀] [Fintype Q.I₁]

/-- **The weighted average of a polynomial** over the unitary changes of basis. -/
private theorem exists_average (θ : Q.I₀ → ℤ) (n : ℕ) (P : MvPolynomial (Q.Entry d) ℂ) :
    ∃ f : MvPolynomial (Q.Entry d) ℂ,
      (∀ (k : UnitaryBases Q d) (y : Q.Entry d → ℂ), eval (changeBasis (unitaryUnits k) y) f =
        ((weightUnit θ (unitaryUnits k) : ℂ)⁻¹) ^ n * eval y f) ∧
      ∀ y c, (∀ k : UnitaryBases Q d, (weightUnit θ (unitaryUnits k) : ℂ) ^ n *
        eval (changeBasis (unitaryUnits k) y) P = c) → eval y f = c := by
  classical
  have : ∀ v, CompactSpace (Matrix.unitaryGroup (Fin (d v)) ℂ) := fun v =>
    isCompact_iff_compactSpace.1 Gauge.isCompact_unitaryGroup
  let : MeasurableSpace (UnitaryBases Q d) := borel _
  have : BorelSpace (UnitaryBases Q d) := ⟨rfl⟩
  let μ : Measure (UnitaryBases Q d) :=
    Measure.haarMeasure (⊤ : TopologicalSpace.PositiveCompacts (UnitaryBases Q d))
  have hμ : IsProbabilityMeasure μ :=
    ⟨by simpa [μ] using Measure.haarMeasure_self (G := UnitaryBases Q d) (K₀ := ⊤)⟩
  have hright : μ.IsMulRightInvariant := by
    refine ⟨fun g => ?_⟩
    have : IsProbabilityMeasure (μ.map (· * g)) :=
      Measure.isProbabilityMeasure_map (measurable_mul_const g).aemeasurable
    exact Measure.isHaarMeasure_eq_of_isProbabilityMeasure _ _
  let w : C(UnitaryBases Q d, ℂ) :=
    ⟨fun k => (weightUnit θ (unitaryUnits k) : ℂ) ^ n, (continuous_weightUnit θ).pow n⟩
  obtain ⟨f, hf⟩ := exists_eval_eq_integral μ w P
  refine ⟨f, fun k₀ y => ?_, fun y c h => ?_⟩
  · rw [hf, hf, ← integral_const_mul, ← integral_mul_right_eq_self (fun k =>
      ((weightUnit θ (unitaryUnits k₀) : ℂ)⁻¹) ^ n *
        (w k * eval (changeBasis (unitaryUnits k) y) P)) k₀]
    refine integral_congr_ae (Filter.Eventually.of_forall fun k => ?_)
    simp only [w, ContinuousMap.coe_mk, unitaryUnits_mul, changeBasis_mul, weightUnit_mul,
      Units.val_mul, mul_pow]
    have h : (weightUnit θ (unitaryUnits k₀) : ℂ)⁻¹ ^ n *
        (weightUnit θ (unitaryUnits k₀) : ℂ) ^ n = 1 := by
      rw [← mul_pow, inv_mul_cancel₀ (Units.ne_zero _), one_pow]
    linear_combination -((weightUnit θ (unitaryUnits k) : ℂ) ^ n *
      eval (changeBasis (unitaryUnits k) (changeBasis (unitaryUnits k₀) y)) P) * h
  · rw [hf, show (fun k => w k * eval (changeBasis (unitaryUnits k) y) P) = fun _ => c from
      funext h]
    simp

end Average

section Separation

open FramedLocusRing VarietySanity

variable {Q : SourceTargetQuiver.{0, 0}} [Fintype Q.I₁] {d : Q.I₀ → ℕ}
  {x y : FramedLocusRing ℂ Q d →ₐ[ℂ] ℂ}

private theorem apply_ofPolynomial (x : FramedLocusRing ℂ Q d →ₐ[ℂ] ℂ)
    (P : MvPolynomial (Q.Entry d) ℂ) : x (ofPolynomial P) = eval (locusCoordinates x) P := by
  rw [← coe_aeval_eq_eval]
  have h : x.comp ofPolynomial = aeval (locusCoordinates x) :=
    MvPolynomial.algHom_ext fun e => by rw [aeval_X]; rfl
  exact DFunLike.congr_fun h P

/-- The values of a polynomial along the unitary part of the orbit of a point. -/
private theorem eval_changeBasis (x : FramedLocusRing ℂ Q d →ₐ[ℂ] ℂ)
    (g : ∀ v, GL (Fin (d v)) ℂ) (P : MvPolynomial (Q.Entry d) ℂ) :
    eval (ShortProofs.QuiverStability.changeBasis g (locusCoordinates x)) P =
      x (FramedLocusRing.changeBasis (transposed g) (ofPolynomial P)) := by
  have hg : transposed (transposed g) = g := by
    ext v i j
    rfl
  rw [← AlgHom.comp_apply, apply_ofPolynomial, locusCoordinates_comp_changeBasis, hg]

/-- The functions that vanish on the orbit of a point. -/
private def orbitIdeal (x : FramedLocusRing ℂ Q d →ₐ[ℂ] ℂ) : Ideal (FramedLocusRing ℂ Q d) :=
  ⨅ h : ∀ v, GL (Fin (d v)) ℂ, RingHom.ker (x.comp (FramedLocusRing.changeBasis h))

private theorem mem_orbitIdeal {a : FramedLocusRing ℂ Q d} :
    a ∈ orbitIdeal x ↔ ∀ h, x (FramedLocusRing.changeBasis h a) = 0 := by
  simp [orbitIdeal, RingHom.mem_ker]

variable [DecidableEq Q.I₀] [Fintype Q.I₀] [LinearOrder Q.I₁] {ξ : Q.I₀ → ℂ} {θ : Q.I₀ → ℤ}

/-- **Orbits whose closures do not meet are separated by a semi-invariant.** -/
private theorem exists_separating (hx : ∀ z ∈ fibreIdeal ℂ Q d ξ, x z = 0)
    (hy : ∀ z ∈ fibreIdeal ℂ Q d ξ, y z = 0) {m : ℕ} {f : FramedLocusRing ℂ Q d}
    (hf : f ∈ (action Q d).semiInvariants (fibreIdeal ℂ Q d ξ) θ m) (hfy : y f ≠ 0)
    (h : ∀ z : FramedLocusRing ℂ Q d →ₐ[ℂ] ℂ, (∀ a ∈ orbitIdeal x ⊔ orbitIdeal y, z a = 0) →
      z f = 0) :
    ∃ n, ∃ s ∈ (action Q d).semiInvariants (fibreIdeal ℂ Q d ξ) θ n, x s = 0 ∧ y s ≠ 0 := by
  obtain ⟨N, hN⟩ := ShortProofs.QuiverReductionTests.mem_radical_of_forall_eval_eq_zero _ h
  obtain ⟨a, ha, b, hb, hab⟩ := Submodule.mem_sup.1 hN
  obtain ⟨ζ, hζ, P, hP⟩ := exists_denominator fun _ : Unit => a
  replace hP := hP ()
  set P := P ()
  -- the denominator is invariant on the fibre
  have hζs : ζ ∈ (action Q d).semiInvariants (fibreIdeal ℂ Q d ξ) θ 0 := by
    have := ofPolynomial_mul_mem_semiInvariants (fibreIdeal ℂ Q d ξ) (θ := θ) (m := 0) hζ (x := 1)
      fun v A _ => by simp
    rwa [map_one, one_mul] at this
  have hζ' : ∀ z : FramedLocusRing ℂ Q d →ₐ[ℂ] ℂ, (∀ a ∈ fibreIdeal ℂ Q d ξ, z a = 0) → ∀ h,
      z (FramedLocusRing.changeBasis h ζ) = z ζ := fun z hz h => by
    have := hz _ ((GlModuleAlgebra.mem_semiInvariants_iff_generalLinearGroup ξ θ 0 ζ).1 hζs h)
    simpa [sub_eq_zero] using this
  obtain ⟨F, hF, hFc⟩ := exists_average θ (m * N) P
  have hs : ofPolynomial F * ζ ∈ (action Q d).semiInvariants (fibreIdeal ℂ Q d ξ) θ (m * N) := by
    refine ofPolynomial_mul_mem_semiInvariants _ hζ fun v A _ => ?_
    rw [familyDerivation_eq_smul hF, Finset.sum_eq_single v
      (fun w _ hw => by simp [actingFamily, vertexMatrix_of_ne hw])
      (fun h => absurd (Finset.mem_univ v) h)]
    simp [actingFamily, vertexMatrix_self, mul_assoc]
  refine ⟨m * N, _, hs, ?_, ?_⟩
  · rw [map_mul, apply_ofPolynomial, mul_eq_zero, or_iff_not_imp_right]
    refine fun hxζ => hFc _ _ fun k => mul_eq_zero_of_right _ ?_
    have h1 := mem_orbitIdeal.1 ha (transposed (unitaryUnits k))
    rw [hP, map_mul, map_mul, hζ' x hx] at h1
    rw [eval_changeBasis]
    exact (mul_eq_zero.1 h1).resolve_right hxζ
  · have hya : ∀ h, y (FramedLocusRing.changeBasis h (ofPolynomial P)) * y ζ =
        ((∏ v, (h v).1.det ^ (m * θ v)) * y f) ^ N := fun h => by
      have h1 := hy _ ((GlModuleAlgebra.mem_semiInvariants_iff_generalLinearGroup ξ θ m f).1 hf h)
      have h2 := congrArg (fun c => y (FramedLocusRing.changeBasis h c)) hab
      simp only [map_add, map_pow, mem_orbitIdeal.1 hb h, add_zero] at h2
      rw [map_sub, map_smul, sub_eq_zero, smul_eq_mul] at h1
      rw [← h1, ← h2, hP, map_mul, map_mul, hζ' y hy]
    have hyζ : y ζ ≠ 0 := fun h0 => by
      have := hya 1
      rw [h0, mul_zero] at this
      exact pow_ne_zero N hfy (by simpa using this.symm)
    rw [map_mul, apply_ofPolynomial, hFc _ (y f ^ N / y ζ) fun k => ?_, div_mul_cancel₀ _ hyζ]
    · exact pow_ne_zero N hfy
    · have hw : (weightUnit θ (unitaryUnits k) : ℂ) ^ m *
          ∏ v, (transposed (unitaryUnits k) v).1.det ^ (m * θ v) = 1 := by
        have hd (v : Q.I₀) : (transposed (unitaryUnits k) v).1.det = (unitaryUnits k v).1.det :=
          Matrix.det_transpose _
        have hk (v : Q.I₀) : (unitaryUnits k v).1.det ≠ 0 :=
          ((Matrix.isUnit_iff_isUnit_det _).1 (unitaryUnits k v).isUnit).ne_zero
        simp only [weightUnit, Units.coe_prod, Units.val_zpow_eq_zpow_val, hd]
        rw [← Finset.prod_pow, ← Finset.prod_mul_distrib]
        refine Finset.prod_eq_one fun v _ => ?_
        change ((unitaryUnits k v).1.det ^ (-θ v)) ^ m * _ = 1
        rw [← zpow_natCast, ← zpow_mul, ← zpow_add₀ (hk v), neg_mul, mul_comm (θ v),
          neg_add_cancel, zpow_zero]
      rw [eval_changeBasis, eq_div_iff hyζ, mul_assoc, hya, pow_mul, ← mul_pow, ← mul_assoc, hw,
        one_mul]

end Separation

section Points

open FramedLocusRing VarietySanity AlgebraicGeometry ShortProofs.QuiverReduction
open ShortProofs.QuiverSheaf ShortProofs.QuiverReductionTests

variable {Q : SourceTargetQuiver.{0, 0}} [DecidableEq Q.I₀] [Fintype Q.I₀] [Fintype Q.I₁]
  [LinearOrder Q.I₁] {d : Q.I₀ → ℕ} {ξ : Q.I₀ → ℂ} {θ : Q.I₀ → ℤ}

/-- A point of the fibre of the moment map over `ξ` is `θ`-semistable when some function that the
group multiplies by a positive power of the character `θ` does not vanish at it. -/
def FramedLocusRing.IsSemistablePoint (ξ : Q.I₀ → ℂ) (θ : Q.I₀ → ℤ)
    (x : FramedLocusRing ℂ Q d →ₐ[ℂ] ℂ) : Prop :=
  (∀ z ∈ fibreIdeal ℂ Q d ξ, x z = 0) ∧ ∃ (m : ℕ) (f : FramedLocusRing ℂ Q d), 0 < m ∧ x f ≠ 0 ∧
    ∀ h : ∀ v, GL (Fin (d v)) ℂ, FramedLocusRing.changeBasis h f -
      (∏ v, (h v).1.det ^ (m * θ v)) • f ∈ fibreIdeal ℂ Q d ξ

omit [Fintype Q.I₀] in
/-- A point specializes to another one if it lies in the basic open sets of that one. -/
private theorem specializes_of_basicOpen {P P' : multiplicativeQuiverVariety Q d ξ θ}
    (h : ∀ m (f : FibreSemi d ξ θ m), P' ∈ Proj.basicOpen _ (fibreClass f) →
      P ∈ Proj.basicOpen _ (fibreClass f)) : P ⤳ P' := by
  refine specializes_iff_forall_open.2 fun U hU hP' => ?_
  obtain ⟨n, t, -, ht, hP, hle⟩ := exists_basicOpen_le
    (U := (⟨U, hU⟩ : (multiplicativeQuiverVariety Q d ξ θ).Opens)) hP'
  obtain ⟨f, rfl⟩ := exists_eq_homogeneous ht
  exact hle (h n f hP)

omit [Fintype Q.I₀] in
/-- Points in the same basic open sets are equal. -/
private theorem eq_of_basicOpen {P P' : multiplicativeQuiverVariety Q d ξ θ}
    (h : ∀ m (f : FibreSemi d ξ θ m), P ∈ Proj.basicOpen _ (fibreClass f) ↔
      P' ∈ Proj.basicOpen _ (fibreClass f)) : P = P' :=
  ((specializes_of_basicOpen fun m f => (h m f).2).antisymm
    (specializes_of_basicOpen fun m f => (h m f).1)).eq

/-- The group multiplies the value of a semi-invariant at a point of the fibre by the character. -/
private theorem apply_changeBasis {x : FramedLocusRing ℂ Q d →ₐ[ℂ] ℂ}
    (hx : ∀ z ∈ fibreIdeal ℂ Q d ξ, x z = 0) {m : ℕ} (f : FibreSemi d ξ θ m)
    (h : ∀ v, GL (Fin (d v)) ℂ) :
    x (FramedLocusRing.changeBasis h f) = (∏ v, (h v).1.det ^ θ v) ^ m * x f := by
  have h1 := hx _ ((GlModuleAlgebra.mem_semiInvariants_iff_generalLinearGroup ξ θ m f.1).1 f.2 h)
  rw [map_sub, map_smul, sub_eq_zero] at h1
  rw [h1, smul_eq_mul, ← Finset.prod_pow]
  refine congrArg (· * _) (Finset.prod_congr rfl fun v _ => ?_)
  rw [mul_comm, zpow_mul, zpow_natCast]

/-- A combination of powers of two semi-invariants that vanishes at a point vanishes on its
orbit. -/
private theorem apply_changeBasis_combination {x : FramedLocusRing ℂ Q d →ₐ[ℂ] ℂ}
    (hx : ∀ z ∈ fibreIdeal ℂ Q d ξ, x z = 0) {m n : ℕ} (f : FibreSemi d ξ θ m)
    (g : FibreSemi d ξ θ n) (h : ∀ v, GL (Fin (d v)) ℂ) :
    x (FramedLocusRing.changeBasis h ((x g) ^ m • f.1 ^ n - (x f) ^ n • g.1 ^ m)) = 0 := by
  simp only [map_sub, map_smul, map_pow, apply_changeBasis hx, smul_eq_mul]
  ring

/-- **The multiplicative quiver variety is the quotient of the semistable points.**  Every
`θ`-semistable point of the fibre over `ξ` has a point in the variety, at which the same
semi-invariants vanish, and these are the closed points.  Two semistable points have the same one
exactly when a semistable point lies in the closures of both their orbits, that is, every function
that vanishes on one of the orbits vanishes at it. -/
theorem exists_semistableQuotient (d : Q.I₀ → ℕ) (ξ : Q.I₀ → ℂ) (θ : Q.I₀ → ℤ) :
    ∃ π : {x : FramedLocusRing ℂ Q d →ₐ[ℂ] ℂ // IsSemistablePoint ξ θ x} →
        multiplicativeQuiverVariety Q d ξ θ,
      (∀ x m f, π x ∈ Proj.basicOpen _ ((FramedLocusRing.action Q d).homogeneous
        (FramedLocusRing.fibreIdeal ℂ Q d ξ) θ m f) ↔ x.1 f ≠ 0) ∧
      (∀ P, P ∈ Set.range π ↔ IsClosed {P}) ∧
      ∀ x y, π x = π y ↔ ∃ z : {z : FramedLocusRing ℂ Q d →ₐ[ℂ] ℂ // IsSemistablePoint ξ θ z},
        ∀ a, ((∀ h, x.1 (FramedLocusRing.changeBasis h a) = 0) ∨
          ∀ h, y.1 (FramedLocusRing.changeBasis h a) = 0) → z.1 a = 0 := by
  have hsemi (x : {x : FramedLocusRing ℂ Q d →ₐ[ℂ] ℂ // IsSemistablePoint ξ θ x}) :
      ∃ P : multiplicativeQuiverVariety Q d ξ θ, ∀ m (f : FibreSemi d ξ θ m),
        P ∈ Proj.basicOpen _ (fibreClass f) ↔ x.1 f ≠ 0 := by
    obtain ⟨x, hx, m, f, hm, hf, hfh⟩ := x
    exact ⟨pointOf x hx hm ⟨f, (GlModuleAlgebra.mem_semiInvariants_iff_generalLinearGroup ξ θ m
      f).2 hfh⟩ hf, fun n g => pointOf_mem_basicLocus_iff x hx hm _ hf g⟩
  choose π hπ using hsemi
  refine ⟨π, hπ, fun P => ⟨?_, fun hP => ?_⟩, fun x y => ⟨fun hxy => ?_, ?_⟩⟩
  · rintro ⟨x, rfl⟩
    refine isClosed_of_closure_subset fun P hP => ?_
    have hsp {m : ℕ} (r : FibreSemi d ξ θ m) (hr : P ∈ Proj.basicOpen _ (fibreClass r)) :
        x.1 r ≠ 0 := by
      obtain ⟨_, h, rfl⟩ := mem_closure_iff.1 hP _ (Proj.basicOpen _ (fibreClass r)).isOpen hr
      exact (hπ x m r).1 h
    obtain ⟨n, t, hn, ht, hPt, -⟩ := exists_basicOpen_le (U := ⊤) (x := P) trivial
    obtain ⟨f, rfl⟩ := exists_eq_homogeneous ht
    refine eq_of_basicOpen fun m r => ⟨fun hr => (hπ x m r).2 (hsp r hr), fun hr => ?_⟩
    have hxr := (hπ x m r).1 hr
    by_contra hr'
    have h1 : fibreClass r ^ n ∈ fibreGrading Q d ξ θ (m * n) := by
      rw [mul_comm, ← smul_eq_mul]
      exact SetLike.pow_mem_graded n (GlModuleAlgebra.homogeneous_mem _ _ _ _ _)
    obtain ⟨s, hs⟩ := exists_eq_homogeneous (sub_mem (Submodule.smul_mem _ (x.1 f ^ m) h1)
      (Submodule.smul_mem _ (x.1 r ^ n) (SetLike.pow_mem_graded m
        (GlModuleAlgebra.homogeneous_mem _ _ _ _ f))))
    have hxs : x.1 s = 0 := by
      have h := congrArg (evalPoint _ _ θ x.1 x.2.1) hs
      simp only [map_sub, map_smul, map_pow, evalPoint_homogeneous, Polynomial.monomial_pow,
        Polynomial.smul_monomial, smul_eq_mul, mul_comm n] at h
      rw [mul_comm (x.1 f ^ m), sub_self] at h
      exact (Polynomial.monomial_eq_zero_iff _ _).1 h.symm
    have hP (a : FibreAlgebra Q d ξ θ) : P ∉ Proj.basicOpen _ a ↔
        a ∈ (P : ProjectiveSpectrum _).asHomogeneousIdeal.toIdeal := not_not
    have h2 := (hP _).1 fun h => hsp s h hxs
    rw [show fibreClass s = _ from hs.symm] at h2
    have h3 := sub_mem (Submodule.smul_of_tower_mem _ (x.1 f ^ m)
      (Ideal.pow_mem_of_mem _ ((hP _).1 hr') n hn)) h2
    rw [sub_sub_cancel] at h3
    have h4 := Submodule.smul_of_tower_mem _ (x.1 r ^ n)⁻¹ h3
    rw [inv_smul_smul₀ (pow_ne_zero n hxr)] at h4
    exact hPt ((P : ProjectiveSpectrum _).isPrime.mem_of_pow_mem m h4)
  · obtain ⟨n, t, hn, ht, hPt, -⟩ := exists_basicOpen_le (U := ⊤) (x := P) trivial
    obtain ⟨f, rfl⟩ := exists_eq_homogeneous ht
    -- the semi-invariants that vanish at `P`
    let U : Set (FramedLocusRing ℂ Q d) :=
      {z | ∃ m, ∃ r : FibreSemi d ξ θ m, P ∉ Proj.basicOpen _ (fibreClass r) ∧ r.1 = z}
    obtain ⟨x, hx, hxf⟩ : ∃ x : FramedLocusRing ℂ Q d →ₐ[ℂ] ℂ,
        (∀ a ∈ fibreIdeal ℂ Q d ξ ⊔ Ideal.span U, x a = 0) ∧ x f ≠ 0 := by
      by_contra! h
      obtain ⟨N, hN⟩ := mem_radical_of_forall_eval_eq_zero _ h
      obtain ⟨a, ha, b, hb, hab⟩ := Submodule.mem_sup.1 hN
      obtain ⟨k, c, v, rfl⟩ := Submodule.mem_span_set'.1 hb
      choose K r hr hrv using fun i => (v i).2
      have hK (i : Fin k) : K i ≤ n * (∑ i, K i + N) :=
        ((Finset.single_le_sum (fun _ _ => Nat.zero_le _) (Finset.mem_univ i)).trans
          (Nat.le_add_right _ N)).trans (Nat.le_mul_of_pos_left _ hn)
      obtain ⟨f', hf'⟩ := exists_fibreClass_eq_pow f (∑ i, K i + N)
      have hq : Ideal.Quotient.mk (fibreIdeal ℂ Q d ξ) (∑ i, c i * r i) =
          Ideal.Quotient.mk _ f.1 ^ N := by
        rw [← map_pow, ← hab, map_add, Ideal.Quotient.eq_zero_iff_mem.2 ha, zero_add]
        simp only [hrv, smul_eq_mul]
      have hsum : (fibreClass f').1 = ∑ i, Polynomial.monomial (n * (∑ i, K i + N) - K i)
          (Ideal.Quotient.mk _ (f.1 ^ (∑ i, K i) * c i)) * (fibreClass (r i)).1 := by
        rw [hf']
        change Polynomial.monomial n _ ^ _ = ∑ i, _ * Polynomial.monomial (K i) _
        simp only [Polynomial.monomial_pow, Polynomial.monomial_mul_monomial,
          Nat.sub_add_cancel (hK _), ← map_mul, ← map_sum, mul_assoc]
        rw [pow_add, ← hq, ← map_pow, ← map_mul]
        exact congrArg _ (congrArg _ (Finset.mul_sum _ _ _))
      obtain ⟨s, -, hs⟩ := exists_homogeneous_coefficients r f' (hsum ▸ sum_mem fun i _ =>
        Ideal.mul_mem_left _ _ (Ideal.subset_span ⟨i, rfl⟩))
      refine hPt ((P : ProjectiveSpectrum _).isPrime.mem_of_pow_mem (∑ i, K i + N) ?_)
      rw [← hf', ← hs]
      exact sum_mem fun i _ => Ideal.mul_mem_left _ _ (not_not.1 (hr i))
    let x' : {x : FramedLocusRing ℂ Q d →ₐ[ℂ] ℂ // IsSemistablePoint ξ θ x} :=
      ⟨x, fun a ha => hx a (Ideal.mem_sup_left ha), n, f, hn, hxf,
        (GlModuleAlgebra.mem_semiInvariants_iff_generalLinearGroup ξ θ n f.1).1 f.2⟩
    have h1 : P ⤳ π x' := specializes_of_basicOpen fun m r hr => by
      by_contra h
      exact (hπ x' m r).1 hr (hx _ (Ideal.mem_sup_right (Ideal.subset_span ⟨m, r, h, rfl⟩)))
    exact ⟨x', hP.closure_subset h1.mem_closure⟩
  · obtain ⟨m, f, hm, hf, hfh⟩ := y.2.2
    have hfs := (GlModuleAlgebra.mem_semiInvariants_iff_generalLinearGroup ξ θ m f).2 hfh
    by_contra hno
    obtain ⟨n, s, hs, hxs, hys⟩ := exists_separating x.2.1 y.2.1 hfs hf fun z hz => by
      by_contra hzf
      have hzx : ∀ a, (∀ h, x.1 (FramedLocusRing.changeBasis h a) = 0) → z a = 0 := fun a ha =>
        hz a (Ideal.mem_sup_left (mem_orbitIdeal.2 ha))
      refine hno ⟨⟨z, fun a ha => hzx a fun h => x.2.1 _ (changeBasis_mem_fibreIdeal h ha), m, f,
        hm, hzf, hfh⟩, fun a ha => ha.elim (hzx a) fun ha => hz a
          (Ideal.mem_sup_right (mem_orbitIdeal.2 ha))⟩
    exact (hπ x n ⟨s, hs⟩).1 (hxy ▸ (hπ y n ⟨s, hs⟩).2 hys) hxs
  · rintro ⟨z, hz⟩
    suffices h : ∀ x : {x : FramedLocusRing ℂ Q d →ₐ[ℂ] ℂ // IsSemistablePoint ξ θ x},
        (∀ a, (∀ h, x.1 (FramedLocusRing.changeBasis h a) = 0) → z.1 a = 0) → π x = π z from
      (h x fun a ha => hz a (.inl ha)).trans (h y fun a ha => hz a (.inr ha)).symm
    have hzero (x : {x : FramedLocusRing ℂ Q d →ₐ[ℂ] ℂ // IsSemistablePoint ξ θ x})
        (hx : ∀ a, (∀ h, x.1 (FramedLocusRing.changeBasis h a) = 0) → z.1 a = 0) {m : ℕ}
        (f : FibreSemi d ξ θ m) (hf : x.1 f = 0) : z.1 f = 0 :=
      hx _ fun h => by rw [apply_changeBasis x.2.1, hf, mul_zero]
    refine fun x hx => eq_of_basicOpen fun m f => (hπ x m f).trans (Iff.trans ⟨fun hxf hzf => ?_,
      fun hzf hxf => hzf (hzero x hx f hxf)⟩ (hπ z m f).symm)
    obtain ⟨n, g, hn, hg, hgh⟩ := z.2.2
    let g' : FibreSemi d ξ θ n :=
      ⟨g, (GlModuleAlgebra.mem_semiInvariants_iff_generalLinearGroup ξ θ n g).2 hgh⟩
    have h1 := hx _ (apply_changeBasis_combination x.2.1 f g')
    rw [map_sub, map_smul, map_smul, map_pow, map_pow, hzf, zero_pow hn.ne', smul_zero, zero_sub,
      neg_eq_zero, smul_eq_mul] at h1
    exact mul_ne_zero (pow_ne_zero _ hxf) (pow_ne_zero _ hg) h1

end Points

end QuantumGroup
