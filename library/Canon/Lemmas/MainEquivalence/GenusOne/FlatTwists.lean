import Canon.Lemmas.MainEquivalence.GenusOne.ArcKernels
import Canon.Lemmas.MainEquivalence.GenusOne.FlatBundle
import Canon.Lemmas.MainEquivalence.GenusOne.TwistedLattice
import Canon.Lemmas.MainEquivalence.GenusOne.TwistedMembers
import Canon.Lemmas.MainEquivalence.GenusOne.TwistedSections
import Canon.Lemmas.FurtherProofs.BundleQuotient.ChartCohomology

/-!
# Twists of flat bundles on a curve of genus one

Let a torsor over a curve of genus one have a connection, and let a central tangent vector of the
group be invertible on a representation.  The sections of the associated bundle over the twists of
the torsor vanish at the centre of the disc.  So in a submersive family that contains the torsor the
equations for the sections are independent in general.

## Main results

* `ClassicalLanglands.BunG.TwoChartTorsor.FamilyConnection.pow_smul_eq_zero`: the sections over the
  twists.
* `ClassicalLanglands.BunG.TwoChartTorsor.FamilyConnection.det_ne_zero`: the equations for sections.
-/

noncomputable section

open AlgebraicSet CurveField Module TensorProduct RightComodule
open ClassicalLanglands.Picard (TwoChartCurve)
open HopfAlgebra (AffineTorsor PointDerivation adjointCoact)
open SatakeTheory.CoarseFunctor SatakeTheory.OneLabel

universe u

variable {k F : Type u} [Field k] [IsAlgClosed k] [Field F] [Algebra k F] {C : TwoChartCurve k}
  [IsDedekindDomain (k ⊗[k] C.A₀)] [IsDedekindDomain (k ⊗[k] C.A₁)] {ψ : k ⊗[k] C.A →ₐ[k] F}

/-- **On a curve of positive genus** some function on the overlap of the charts is not a difference
of functions on the charts. -/
theorem ClassicalLanglands.Picard.TwoChartCurve.IsFunctionField.exists_forall_sub_ne
    (hψ : TwoChartCurve.IsFunctionField ψ) (hg : genus k F ≠ 0) :
    ∃ h : C.A, ∀ a b, IsRegularAway k (ψ (C.coord k)) a → IsRegularAway k (ψ (C.coord k))⁻¹ b →
      a - b ≠ ψ (1 ⊗ₜ h) := by
  have := hψ.isCurveField
  by_contra! H
  obtain ⟨e⟩ := CurveField.nonempty_quotient_equiv_H1 (isLatticeFamily_regular (k := k) (K := F))
    hψ.transcendental (E := LinearMap.range ψ.toLinearMap)
    (E₀ := LinearMap.range (ψ.toLinearMap ∘ₗ (C.res₀ k).toLinearMap))
    (E₁ := LinearMap.range (ψ.toLinearMap ∘ₗ (C.res₁ k).toLinearMap))
    hψ.mem_range_iff hψ.mem_range_iff₀ hψ.mem_range_iff₁
  have h : Subsingleton (H1 (regular : Place k F → Submodule k F)) := by
    refine e.symm.toEquiv.subsingleton_congr.2 (Submodule.Quotient.subsingleton_iff.2 ?_)
    refine eq_top_iff.2 ?_
    rintro ⟨_, z, rfl⟩ -
    obtain ⟨h, rfl⟩ := (TensorProduct.lid k C.A).symm.surjective z
    obtain ⟨a, b, ha, hb, hab⟩ := H h
    refine Submodule.mem_sup.2 ⟨a, (hψ.mem_range_iff₀ a).2 ha, -b,
      neg_mem ((hψ.mem_range_iff₁ b).2 hb), ?_⟩
    rw [← sub_eq_add_neg, hab]
    rfl
  exact hg finrank_zero_of_subsingleton

namespace ClassicalLanglands.BunG.TwoChartTorsor

attribute [local instance] AffineTorsor.rowsModule

variable {H : Type u} [CommRing H] [HopfAlgebra k H] {n : ℕ} {c : Fin n → Fin n → H}
  {ζ : PointDerivation k H} {U₀ : TwoChartTorsor H C k} {E : C.CoordinateFields} {y₀ : C.A₀}
  {y₁ : C.A₁}

/-- Polynomials on the charts that differ by the exponential of a central tangent vector have no
constant term. -/
theorem FamilyConnection.eq_zero_of_exponential [CharZero k] [Algebra.FiniteType k H]
    (A : FamilyConnection E U₀) (hψ : TwoChartCurve.IsFunctionField ψ) (hg : genus k F = 1)
    (hy₀ : E.D₀ y₀ = 1) (hy₁ : E.D₁ y₁ = 1) (hc : FDComod.IsComatrix (k := k) c)
    (hζ : adjointCoact k H ζ = ζ ⊗ₜ 1)
    (hζc : IsUnit (Matrix.of fun i j ↦ PointDerivation.toForm k H ζ (c i j))) {h : C.A}
    (hh : ∀ a b, IsRegularAway k (ψ (C.coord k)) a → IsRegularAway k (ψ (C.coord k))⁻¹ b →
      a - b ≠ ψ (1 ⊗ₜ h))
    {s : ℕ → U₀.P₀.rows c} {t : ℕ → U₀.P₁.rows c}
    (hst : ∀ i ≤ n, U₀.ι₀.mapRows (s i) = ∑ j ∈ Finset.range (i + 1),
      ((1 : k) ⊗ₜ[k] ((j.factorial : k)⁻¹ • h ^ j)) •
        (centralRows U₀.P hζ c ^ j) (U₀.ι₁.mapRows (t (i - j)))) : s 0 = 0 := by
  have := hψ.isCurveField
  have hL := U₀.isLatticeFamily_lattice hψ hc
  obtain ⟨η, hη0, hη⟩ := exists_form_of_genus_eq_one hg
  obtain ⟨δ, N, hδ, hN, hNJ, hNL⟩ := A.exists_connection_lattice hψ hc hy₀ hy₁ hη0 hη
  let J : Module.End F (U₀.Fibre ψ c) := centralRows (U₀.generic ψ) hζ c
  have hJ (w : U₀.Fibre ψ c) (j : Fin n) :
      (J w).1 j = ∑ i, PointDerivation.toForm k H ζ (c i j) • w.1 i := centralDerivation_row w.2 j
  have h₀ := hL.eq_zero_of_twist (J := J) hη hδ hN hNL ?_ ?_
    (hNJ (Matrix.of fun i j ↦ PointDerivation.toForm k H ζ (c i j)) J hJ)
    (P₀ := {x | ψ (C.coord k) ∈ x.ring}) (P₁ := {x | (ψ (C.coord k))⁻¹ ∈ x.ring})
    (Set.eq_univ_of_forall fun x ↦ x.ring.mem_or_inv_mem _) hh
    (s := fun i ↦ U₀.toFibre₀ ψ c (s i)) (t := fun i ↦ U₀.toFibre₁ ψ c (t i))
    (fun i ↦ (U₀.mem_range_toFibre₀_iff hψ hc _).1 ⟨_, rfl⟩)
    (fun i ↦ (U₀.mem_range_toFibre₁_iff hψ hc _).1 ⟨_, rfl⟩) ?_
  · exact U₀.toFibre₀_injective hψ hc (h₀.trans (map_zero _).symm)
  · let Z := Matrix.of fun i j ↦ PointDerivation.toForm k H ζ (c i j)
    have hZ : Z * Z⁻¹ = 1 := Matrix.mul_nonsing_inv _ ((Matrix.isUnit_iff_isUnit_det _).1 hζc)
    refine (injective_iff_map_eq_zero J).2 fun w hw ↦ Subtype.ext (funext fun l ↦ ?_)
    have e (i : Fin n) : ∑ j, (Z⁻¹ j l * PointDerivation.toForm k H ζ (c i j)) • w.1 i =
        (1 : Matrix (Fin n) (Fin n) k) i l • w.1 i := by
      rw [← Finset.sum_smul, ← hZ, Matrix.mul_apply]
      exact congrArg (· • _) (Finset.sum_congr rfl fun j _ ↦ mul_comm _ _)
    have e' : ∑ j, Z⁻¹ j l • (J w).1 j = w.1 l := by
      simp only [hJ, Finset.smul_sum, smul_smul]
      rw [Finset.sum_comm, Finset.sum_congr rfl fun i _ ↦ e i]
      simp [Matrix.one_apply]
    rw [← e', hw]
    exact Finset.sum_eq_zero fun j _ ↦ smul_zero _
  · intro x v hv
    have hJ' (f : F) (w : U₀.Fibre ψ c) :
        J.toAddMonoidHom (f • w) = (0 : Derivation ℤ F F) f • w + f • J.toAddMonoidHom w := by
      rw [Derivation.coe_zero, Pi.zero_apply, zero_smul, zero_add]
      exact map_smul J f w
    rcases x.ring.mem_or_inv_mem (ψ (C.coord k)) with hx | hx
    · rw [U₀.lattice_eq₀ hx] at hv ⊢
      refine derivation_mem_generatedLattice (fun _ _ ↦ zero_mem _) hJ' (fun i ↦ ?_) hv
      refine Set.mem_of_eq_of_mem ((one_smul F _).trans
        (mapRows_centralRows_pow (U₀.genericHom₀ ψ) hζ 1 i)).symm ?_
      exact smul_mem_generatedLattice _ (one_mem _) (centralRows _ hζ c i)
    · rw [U₀.lattice_eq₁ hψ hc hx] at hv ⊢
      refine derivation_mem_generatedLattice (fun _ _ ↦ zero_mem _) hJ' (fun i ↦ ?_) hv
      refine Set.mem_of_eq_of_mem ((one_smul F _).trans
        (mapRows_centralRows_pow (U₀.genericHom₁ ψ) hζ 1 i)).symm ?_
      exact smul_mem_generatedLattice _ (one_mem _) (centralRows _ hζ c i)
  · intro i hi
    refine (congrArg (U₀.toFibre ψ c) (hst i (hi.trans_eq (U₀.finrank_fibre ψ hc)))).trans ?_
    rw [map_sum]
    refine Finset.sum_congr rfl fun j _ ↦ (U₀.toFibre_smul ψ _ _).trans ?_
    refine congrArg₂ (· • ·) ?_ (mapRows_centralRows_pow (U₀.genericHom ψ) hζ j _)
    rw [tmul_smul, map_smul, Algebra.smul_def, map_inv₀, map_natCast, ← map_pow,
      Algebra.TensorProduct.tmul_pow, one_pow]

/-- **The sections over the twists of a flat bundle** on a curve of genus one vanish at the centre
of the disc. -/
theorem FamilyConnection.pow_smul_eq_zero [CharZero k] [Algebra.FiniteType k H]
    (A : FamilyConnection E U₀) (hψ : TwoChartCurve.IsFunctionField ψ) (hg : genus k F = 1)
    (hy₀ : E.D₀ y₀ = 1) (hy₁ : E.D₁ y₁ = 1) (hc : FDComod.IsComatrix (k := k) c)
    (hζ : adjointCoact k H ζ = ζ ⊗ₜ 1)
    (hζc : IsUnit (Matrix.of fun i j ↦ PointDerivation.toForm k H ζ (c i j))) {h : C.A}
    (hh : ∀ a b, IsRegularAway k (ψ (C.coord k)) a → IsRegularAway k (ψ (C.coord k))⁻¹ b →
      a - b ≠ ψ (1 ⊗ₜ h))
    {B : Type u} [CommRing B] [Algebra k B]
    {U : TwoChartTorsor H C B} (f : Hom (Algebra.ofId k B) U₀ U) {τ : B} (hτ : τ ^ (n + 1) = 0)
    {l : ℕ → B →ₗ[k] k} (hl : ∀ i ≤ n, ∀ j, l i (τ ^ j) = if j = i then 1 else 0)
    (hx : ∀ b, ∑ i ∈ Finset.range (n + 1), l i b • τ ^ i = b) (hτ' : IsNilpotent τ)
    {v : (centralTwist U hζ h hτ').P₀.rows c × (centralTwist U hζ h hτ').P₁.rows c}
    (hv : (centralTwist U hζ h hτ').scaledCech c 1 v = 0) : τ ^ n • v = 0 := by
  rw [scaledCech_apply, sub_eq_zero, show overlapUnit C B 1 = 1 from map_one _, Units.val_one,
    one_smul] at hv
  obtain ⟨s, t, hst, h0⟩ := exists_expansion (v := v) f hc hζ h hτ hl hx _ hv
  have hs := A.eq_zero_of_exponential hψ hg hy₀ hy₁ hc hζ hζc hh hst
  refine h0 hs (U₀.ι₁.mapRows_injective hc (C.res₁_injective k) ?_)
  have h1 := hst 0 n.zero_le
  rw [hs, map_zero, Finset.sum_range_one, Nat.factorial_zero, Nat.cast_one, inv_one, pow_zero,
    one_smul] at h1
  exact ((one_smul (k ⊗[k] C.A) _).symm.trans h1.symm).trans (map_zero _).symm

/-- **Near a flat bundle on a curve of genus one** the equations for sections are independent in
general. -/
theorem FamilyConnection.det_ne_zero [CharZero k] [Algebra.Smooth k H]
    (A : FamilyConnection E U₀) (hψ : TwoChartCurve.IsFunctionField ψ) (hg : genus k F = 1)
    (hy₀ : E.D₀ y₀ = 1) (hy₁ : E.D₁ y₁ = 1) (hc : FDComod.IsComatrix (k := k) c)
    (hζ : adjointCoact k H ζ = ζ ⊗ₜ 1)
    (hζc : IsUnit (Matrix.of fun i j ↦ PointDerivation.toForm k H ζ (c i j)))
    {R : Type u} [CommRing R] [Algebra k R] [Algebra.FormallySmooth k R] {μ : H →ₗ[k] k}
    (hμ : IsNormalizedIntegral μ) {T : TwoChartTorsor H C R} {z : R →ₐ[k] k} (hT : IsSubmersive T)
    (q : Hom z T U₀) {a : ℕ} {φ : (Fin a → R) →ₗ[R] T.P.rows c}
    (hφ : Function.Surjective ((T.scaledCech c 1).coprod φ))
    (w : Basis (Fin a) R (LinearMap.ker ((T.scaledCech c 1).coprod φ))) :
    (Matrix.of fun i j ↦ (w j).1.2 i).det ≠ 0 := by
  intro hdet
  obtain ⟨h, hh⟩ := hψ.exists_forall_sub_ne (by rw [hg]; exact one_ne_zero)
  obtain ⟨U, ⟨f⟩⟩ := U₀.exists_hom (Algebra.ofId k (TruncatedDisc k (n + 1)))
  obtain ⟨χ, ⟨g⟩⟩ := hT.exists_hom_centralTwist hμ q hζ h n f
  obtain ⟨y, hy, i, hi⟩ := TruncatedDisc.exists_mulVec_eq_zero n.succ_ne_zero χ hdet
  obtain ⟨φ', w', -, hw'⟩ := exists_basis_ker hc hφ w χ g
  obtain ⟨v, hv, hv'⟩ := LinearMap.exists_of_mulVec_completion w' (by rw [hw']; exact hy)
  have h1 := A.pow_smul_eq_zero hψ hg hy₀ hy₁ hc hζ hζc hh f
    (TruncatedDisc.coord_pow_eq_zero le_rfl) (l := TruncatedDisc.coeff)
    (fun i hi ↦ TruncatedDisc.coeff_coord_pow_eq (Nat.lt_succ_of_le hi))
    TruncatedDisc.sum_coeff_smul _ hv
  have h2 := TruncatedDisc.coeff_coord_pow_eq (R := k) n.lt_succ_self n
  rw [hi.mul_left_eq_zero.1 (congrFun (hv' _ h1) i), map_zero, if_pos rfl] at h2
  exact zero_ne_one h2

end ClassicalLanglands.BunG.TwoChartTorsor
