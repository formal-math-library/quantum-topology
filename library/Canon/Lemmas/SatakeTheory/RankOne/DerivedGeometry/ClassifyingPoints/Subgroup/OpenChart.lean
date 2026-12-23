import Canon.Lemmas.AffineGroup.Cohomological.Covering
import Canon.Lemmas.AffineGroup.Cohomological.FreeQuotient
import Canon.Lemmas.AffineGroup.Smooth
import Canon.Lemmas.SatakeTheory.RankOne.AffineGroup.Cohomological.InvariantLift
import Canon.Lemmas.SatakeTheory.RankOne.AlgebraicGroup.GeneralLinearHopf
import Canon.Lemmas.SatakeTheory.RankOne.DerivedGeometry.ClassifyingPoints.Subgroup.Quotient

/-!
# An affine chart of the cosets of a subgroup

The quotient of `GL_n` by a closed subgroup `G` need not be affine.  A translate of the
semi-invariant of `AffineGroup.exists_semiInvariant_totalIntegral` is nonzero at the unit and has
a total integral where it is invertible; one more diagonal entry in the representation, of
the inverse weight, makes it invariant.  Over that locus the cosets are affine.

## Main results

* `DerivedGeometry.exists_invariant_totalIntegral`: the invariant function.
* `DerivedGeometry.exists_affineCosetChart`: the chart.
-/

universe u

open CategoryTheory TensorProduct Coalgebra WithConv RightComodule RightComodule.IsAlgebraCoaction
  SatakeTheory.RankOne.RightComodule.IsAlgebraCoaction SatakeTheory.RankOne.Module.GeneralLinearBasis
  SatakeTheory.RankOne.HopfAlgebra.GeneralLinearQuotient

noncomputable section

namespace SatakeTheory.RankOne.DerivedGeometry

open _root_.DerivedGeometry

variable (k H : Type u) [Field k] [CommRing H] [HopfAlgebra k H] [Algebra.FiniteType k H]

/-- An affine group of finite type is a closed subgroup of some `GL_n` with an invariant function,
nonzero at the unit, over whose nonvanishing locus there is a total integral. -/
theorem exists_invariant_totalIntegral [Infinite k] :
    ∃ (n : ℕ) (π : CoordRing k n →ₐc[k] H) (b : CoordRing k n)
      (hb : (subgroupCoaction π).coact b = b ⊗ₜ 1) (φ : H →ₗ[k] Localization.Away b),
        Function.Surjective π ∧ IsUnit (counit (R := k) b) ∧
          ((isAlgebraCoaction_subgroupCoaction π).away (Localization.Away b) b
            ⟨1, isUnit_one, hb⟩).IsTotalIntegral φ := by
  classical
  obtain ⟨n, c, hc, htop⟩ := HopfAlgebra.exists_comatrix_adjoin_eq_top k H
  obtain ⟨q, hq0, hq, φ, hφ⟩ := AffineGroup.exists_semiInvariant_totalIntegral hc htop
  let D := Matrix.genDet (Fin n) k
  let pt : MvPolynomial (Fin n × Fin n) k →ₐ[k] k :=
    MvPolynomial.aeval fun s ↦ if s.1 = s.2 then 1 else 0
  have hptD : pt D = 1 := by
    refine (AlgHom.map_det pt (Matrix.mvPolynomialX (Fin n) (Fin n) k)).trans ?_
    convert Matrix.det_one (n := Fin n) (R := k)
    ext i j
    simp [pt, Matrix.one_apply]
  let ev : AffineGroup.GLCoord n k →ₐ[k] k :=
    IsLocalization.Away.liftAlgHom D (f := pt) (hptD ▸ isUnit_one)
  have hev : ∀ z, ev (AffineGroup.toGLCoord n k z) = pt z := fun z ↦
    IsLocalization.Away.lift_eq (S := AffineGroup.GLCoord n k) D (hptD ▸ isUnit_one) z
  -- a translate that does not vanish at the unit
  obtain ⟨h, hh⟩ : ∃ h, ev (AffineGroup.leftTranslate h q) ≠ 0 := by
    by_contra! H0
    have hle : Ideal.span (Set.range fun h ↦ AffineGroup.leftTranslate h q) ≤ RingHom.ker ev :=
      Ideal.span_le.2 (Set.range_subset_iff.2 H0)
    rw [AffineGroup.span_range_leftTranslate_eq_top hq0] at hle
    exact one_ne_zero ((map_one ev).symm.trans (hle Submodule.mem_top))
  set q' := AffineGroup.leftTranslate h q
  have hq' : (AffineGroup.coordComodule hc).IsSemiInvariant q' :=
    AffineGroup.isSemiInvariant_leftTranslate hc h hq
  obtain ⟨φ', hφ'⟩ := AffineGroup.exists_totalIntegral_leftTranslate hc h hq hφ
  obtain ⟨r, p, hp⟩ := IsLocalization.Away.surj D q'
  obtain ⟨u, hu, hqu⟩ := id hq'
  let v := u * (Matrix.of c).det ^ (r + 1)
  have hpD : AffineGroup.toGLCoord n k (p * D) = q' * AffineGroup.toGLCoord n k D ^ (r + 1) := by
    rw [map_mul, pow_succ, ← mul_assoc]
    exact congrArg (· * _) hp.symm
  have hcoact : (AffineGroup.coordComodule hc).coact (AffineGroup.toGLCoord n k (p * D)) =
      AffineGroup.toGLCoord n k (p * D) ⊗ₜ v := by
    rw [AffineGroup.coordComodule_coact] at hqu
    rw [AffineGroup.coordComodule_coact, hpD, map_mul, map_pow, hqu,
      AffineGroup.coordCoact_toGLCoord, AffineGroup.polyCoact_genDet,
      Algebra.TensorProduct.map_tmul, AlgHom.id_apply, Algebra.TensorProduct.tmul_pow,
      Algebra.TensorProduct.tmul_mul_tmul]
  have hinj : Function.Injective (AffineGroup.toGLCoord n k) :=
    IsLocalization.injective (AffineGroup.GLCoord n k) (powers_le_nonZeroDivisors_of_noZeroDivisors
      (show D ≠ 0 from Matrix.det_mvPolynomialX_ne_zero _ _))
  have hpoly : AffineGroup.polyCoact k c (p * D) = (p * D) ⊗ₜ v := by
    apply Module.Flat.rTensor_preserves_injective_linearMap
      (AffineGroup.toGLCoord n k).toLinearMap hinj
    rw [AffineGroup.coordComodule_coact, AffineGroup.coordCoact_toGLCoord] at hcoact
    exact hcoact
  have hne : ev (AffineGroup.toGLCoord n k (p * D)) ≠ 0 := by
    rw [hpD, map_mul, map_pow, hev, hptD, one_pow, mul_one]
    exact hh
  have hv : IsUnit v := hu.mul ((AffineGroup.isUnit_det_comatrix hc).pow _)
  obtain ⟨hvΔ, hvε⟩ := comul_eq_tmul_self_of_coact_eq (P := AffineGroup.coordComodule hc)
    (fun h0 ↦ hne (by rw [h0, map_zero])) hcoact
  let w : H := ↑hv.unit⁻¹
  have hvw : v * w = 1 := hv.mul_val_inv
  have hwΔ : comul (R := k) w = w ⊗ₜ w := by
    refine (hv.map (Bialgebra.comulAlgHom k H)).mul_left_cancel ?_
    rw [Bialgebra.comulAlgHom_apply, ← Bialgebra.comul_mul, hvw, hvΔ,
      Algebra.TensorProduct.tmul_mul_tmul, hvw, Bialgebra.comul_one,
      Algebra.TensorProduct.one_def]
  have hwε : counit (R := k) w = 1 := by
    have := congrArg (Bialgebra.counitAlgHom k H) hvw
    simpa [hvε] using this
  -- the representation with one more entry
  let c' : Fin (n + 1) → Fin (n + 1) → H :=
    Fin.lastCases (Fin.lastCases w fun _ ↦ 0) fun i ↦ Fin.lastCases 0 (c i)
  have hc' : FDComod.IsComatrix (k := k) c' := by
    constructor
    · intro i j
      induction i using Fin.lastCases <;> induction j using Fin.lastCases <;>
        simp [c', Fin.sum_univ_castSucc, hc.1, hwΔ]
    · intro i j
      induction i using Fin.lastCases <;> induction j using Fin.lastCases <;>
        simp [c', hc.2, hwε, Fin.castSucc_ne_last, (Fin.castSucc_ne_last _).symm]
  obtain ⟨π, hπ, hπe⟩ := HopfAlgebra.exists_bialgHom_entry_eq hc' (eq_top_iff.2 <|
    htop.symm.le.trans <| Algebra.adjoin_mono <| Set.range_subset_iff.2 fun s ↦
      ⟨(s.1.castSucc, s.2.castSucc), by simp [c']⟩)
  have hS := isAlgebraCoaction_subgroupCoaction π
  have hentry : ∀ i j, (subgroupCoaction π).coact (entry k (n + 1) i j) =
      ∑ l, entry k (n + 1) i l ⊗ₜ c' l j := fun i j ↦ by
    change Algebra.TensorProduct.map (AlgHom.id k _) (π : CoordRing k (n + 1) →ₐ[k] H)
      (comul (entry k (n + 1) i j)) = _
    rw [HopfAlgebra.comul_entry, map_sum]
    exact Finset.sum_congr rfl fun l _ ↦ by
      rw [Algebra.TensorProduct.map_tmul, AlgHom.id_apply, ← hπe]
      rfl
  let γ : MvPolynomial (Fin n × Fin n) k →ₐ[k] CoordRing k (n + 1) :=
    MvPolynomial.aeval fun s ↦ entry k (n + 1) s.1.castSucc s.2.castSucc
  have hγ : ∀ z, (subgroupCoaction π).coact (γ z) =
      Algebra.TensorProduct.map γ (AlgHom.id k H) (AffineGroup.polyCoact k c z) := fun z ↦ by
    have : hS.algHom.comp γ = (Algebra.TensorProduct.map γ (AlgHom.id k H)).comp
        (AffineGroup.polyCoact k c) := MvPolynomial.algHom_ext fun ⟨i, j⟩ ↦ by
      simp [γ, hentry, AffineGroup.polyCoact, Fin.sum_univ_castSucc, c']
    exact AlgHom.congr_fun this z
  let b := γ (p * D) * entry k (n + 1) (Fin.last n) (Fin.last n)
  have hb : (subgroupCoaction π).coact b = b ⊗ₜ 1 := by
    rw [hS.coact_mul, hγ, hpoly, hentry, Fin.sum_univ_castSucc, ← hvw]
    simp [c', b, Algebra.TensorProduct.tmul_mul_tmul]
  let P := hS.away (Localization.Away b) b ⟨1, isUnit_one, hb⟩
  let ι : MvPolynomial (Fin n × Fin n) k →ₐ[k] Localization.Away b :=
    (IsScalarTower.toAlgHom k (CoordRing k (n + 1)) (Localization.Away b)).comp γ
  have hι : IsUnit (ι p * ι D * algebraMap _ _ (entry k (n + 1) (Fin.last n) (Fin.last n))) := by
    rw [← map_mul]
    exact (map_mul (algebraMap (CoordRing k (n + 1)) (Localization.Away b)) _ _).symm ▸
      IsLocalization.Away.algebraMap_isUnit b
  have hιD : IsUnit (ι D) := isUnit_of_mul_isUnit_right (isUnit_of_mul_isUnit_left hι)
  let β : AffineGroup.GLCoord n k →ₐ[k] Localization.Away b :=
    IsLocalization.Away.liftAlgHom D (f := ι) hιD
  have hβ : ∀ z, β (AffineGroup.toGLCoord n k z) = ι z := fun z ↦
    IsLocalization.Away.lift_eq (S := AffineGroup.GLCoord n k) D hιD z
  have hβequiv : (AffineGroup.coordComodule hc).IsEquivariant P β.toLinearMap := by
    refine (isEquivariant_algHom_iff (AffineGroup.isAlgebraCoaction_coordComodule hc)
      (hS.isAlgebraCoaction_away _ _ _) β).2 ?_
    refine AffineGroup.glCoord_algHom_ext fun i j ↦ ?_
    change Algebra.TensorProduct.map β (AlgHom.id k H)
      (AffineGroup.coordCoact hc (AffineGroup.entry n k (i, j))) =
        P.coact (β (AffineGroup.entry n k (i, j)))
    rw [AffineGroup.coordCoact_entry, show β (AffineGroup.entry n k (i, j)) = algebraMap
      (CoordRing k (n + 1)) (Localization.Away b) (γ (MvPolynomial.X (i, j))) from hβ _]
    refine Eq.trans ?_ (hS.away_coact_algebraMap (Localization.Away b) b _ _).symm
    rw [hγ]
    simp [ι, AffineGroup.polyCoact, AffineGroup.entry, hβ]
  have hβq : IsUnit (β q') := by
    have h : β q' * β (AffineGroup.toGLCoord n k D) ^ r = ι p := by
      rw [← map_pow, ← map_mul, ← hβ]
      exact congrArg β hp
    exact isUnit_of_mul_isUnit_left (h ▸ isUnit_of_mul_isUnit_left (isUnit_of_mul_isUnit_left hι))
  let f : Localization.Away q' →ₐ[k] Localization.Away b :=
    IsLocalization.Away.liftAlgHom q' hβq
  have hf : f.comp (IsScalarTower.toAlgHom k (AffineGroup.GLCoord n k) (Localization.Away q')) =
    β :=
    AlgHom.ext fun a ↦ IsLocalization.Away.lift_eq (S := Localization.Away q') q' hβq a
  refine ⟨n + 1, π, b, hb, f.toLinearMap ∘ₗ φ', hπ, ?_, hφ'.map ?_ (map_one f)⟩
  · have hcγ : (Bialgebra.counitAlgHom k (CoordRing k (n + 1))).comp γ = pt :=
      MvPolynomial.algHom_ext fun ⟨i, j⟩ ↦ by simp [γ, pt, HopfAlgebra.counit_entry]
    rw [isUnit_iff_ne_zero, Bialgebra.counit_mul, HopfAlgebra.counit_entry, if_pos rfl, mul_one,
      ← Bialgebra.counitAlgHom_apply, ← AlgHom.comp_apply, hcγ, ← hev]
    exact hne
  · refine (AffineGroup.isAlgebraCoaction_coordComodule hc).isEquivariant_away_of_comp
      (Localization.Away q') q' hq' (hS.isAlgebraCoaction_away _ _ _) ?_
    rw [hf]
    exact hβequiv

/-- **An affine chart of the cosets of a closed subgroup of `GL_n`**: over a field of
characteristic zero an affine group of finite type embeds in some `GL_n` so that, where an
invariant function `b`, nonzero at the unit, is invertible, `GL_n` maps flatly to some `Spec B`
with the cosets as fibres and every point lifting etale locally. -/
theorem exists_affineCosetChart [CharZero k] :
    ∃ (n : ℕ) (π : CoordRing k n →ₐc[k] H), Function.Surjective π ∧
      ∃ b : CoordRing k n, (subgroupCoaction π).coact b = b ⊗ₜ 1 ∧ IsUnit (counit (R := k) b) ∧
        ∃ (B : CommAlgCat.{u} k) (ι : B →ₐ[k] Localization.Away b), ι.toRingHom.Flat ∧
          (∀ (R : CommAlgCat.{u} k) (x₁ x₂ : Localization.Away b →ₐ[k] R),
            x₁.comp ι = x₂.comp ι ↔
              (HopfAlgebra.Points.ofAlgHom k (CoordRing k n)
                  (x₁.comp (IsScalarTower.toAlgHom k _ _)))⁻¹ *
                HopfAlgebra.Points.ofAlgHom k (CoordRing k n)
                  (x₂.comp (IsScalarTower.toAlgHom k _ _)) ∈ subgroupPoints π R) ∧
          ∀ (R : CommAlgCat.{u} k) (y : B ⟶ R), ∃ (R' : CommAlgCat.{u} k) (f : R ⟶ R')
            (x : Localization.Away b →ₐ[k] R'), f.hom.toRingHom.Etale ∧
              f.hom.toRingHom.FaithfullyFlat ∧ x.comp ι = (y ≫ f).hom := by
  obtain ⟨n, π, b, hb, φ, hπ, hbu, hφ⟩ := exists_invariant_totalIntegral k H
  have hS := isAlgebraCoaction_subgroupCoaction π
  have hP := hS.isAlgebraCoaction_away (Localization.Away b) b ⟨1, isUnit_one, hb⟩
  have halg := hS.isEquivariant_algebraMap_away (Localization.Away b) b ⟨1, isUnit_one, hb⟩
  have h := hP.isTorsor_invariantSubalgebra_of_isTotalIntegral hφ
    (hS.surjective_shear_of_isEquivariant hP (surjective_shear_subgroupCoaction π hπ) _ halg)
  have := HopfAlgebra.smooth_of_finiteType_of_charZero k H
  have := h.faithfullyFlat
  let α := IsScalarTower.toAlgHom k (CoordRing k n) (Localization.Away b)
  have hact : ∀ (R : CommAlgCat.{u} k) (x : Localization.Away b →ₐ[k] R)
      (s : HopfAlgebra.Points k H R),
      HopfAlgebra.Points.ofAlgHom k (CoordRing k n)
          ((hP.act x (s : WithConv (H →ₐ[k] R))).comp α) =
        HopfAlgebra.Points.ofAlgHom k (CoordRing k n) (x.comp α) * pointsPrecomp π R s := by
    intro R x s
    refine Units.ext (ofConv_injective ?_)
    refine (hS.act_comp_of_isEquivariant hP halg x (s : WithConv (H →ₐ[k] R))).trans ?_
    exact act_subgroupCoaction π (x.comp α) s
  refine ⟨n, π, hπ, b, hb, hbu, CommAlgCat.of k hP.invariantSubalgebra,
    hP.invariantSubalgebra.val, ?_, fun R x₁ x₂ ↦ ⟨fun e ↦ ?_, fun ⟨s, hs⟩ ↦ ?_⟩, fun R y ↦ ?_⟩
  · exact RingHom.flat_algebraMap_iff.2
      (inferInstance : Module.Flat hP.invariantSubalgebra (Localization.Away b))
  · have hx : ∀ r : hP.invariantSubalgebra,
        x₁ (algebraMap _ (Localization.Away b) r) = x₂ (algebraMap _ (Localization.Away b) r) :=
      fun r ↦ DFunLike.congr_fun e r
    let s : HopfAlgebra.Points k H R :=
      HopfAlgebra.Points.ofAlgHom k H (h.translation x₁ x₂ hx).ofConv
    refine ⟨s, (eq_inv_mul_iff_mul_eq (G := HopfAlgebra.Points k (CoordRing k n) R)).2 ?_⟩
    rw [← hact R x₁ s]
    exact congrArg (fun z ↦ HopfAlgebra.Points.ofAlgHom k (CoordRing k n) (z.comp α))
      (h.act_translation x₁ x₂ hx)
  · have e : HopfAlgebra.Points.ofAlgHom k (CoordRing k n) (x₂.comp α) =
        HopfAlgebra.Points.ofAlgHom k (CoordRing k n)
          ((hP.act x₁ (s : WithConv (H →ₐ[k] R))).comp α) := by
      rw [hact, hs, mul_inv_cancel_left]
    have e' : x₂ = hP.act x₁ (s : WithConv (H →ₐ[k] R)) :=
      IsLocalization.algHom_ext (Submonoid.powers b)
        (congrArg (fun g : HopfAlgebra.Points k (CoordRing k n) R ↦
          (g : WithConv (CoordRing k n →ₐ[k] R)).ofConv) e)
    refine AlgHom.ext fun r ↦ ?_
    rw [e']
    exact (act_algebraMap hP h.isInvariantOver x₁ _ r).symm
  · obtain ⟨R', f, x, hf, hf', hx⟩ := h.exists_etale_point (T := R) y.hom
    exact ⟨R', f, x, hf, hf', AlgHom.ext hx⟩

end SatakeTheory.RankOne.DerivedGeometry
