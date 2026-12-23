import Canon.Lemmas.SatakeTheory.CoarseFunctor.Higgs.DominantDirection
import Canon.Lemmas.SatakeTheory.Package.ClassicalLanglands.LoopQuotientSheaf.Descent

/-!
# The modification singled out by a Higgs field

A Higgs field whose value at a point is not nilpotent stays regular after a modification there, in
the direction of a coweight, and no other modification of the same size keeps it regular with the
same codirection.

## Main definitions

* `HopfAlgebra.CellDatum.power`: the powers of the coordinate.
* `HopfAlgebra.pole`: the tangent vectors with a simple pole.
* `HopfAlgebra.WeightRep.IsDirection`
* `HopfAlgebra.IsUniqueModification`

## Main results

* `HopfAlgebra.WeightRep.IsDirection.inv_power_mul_mem_range`
* `HopfAlgebra.isUniqueModification_of_central`
* `HopfAlgebra.exists_modification`
-/

noncomputable section

open Matrix
open AlgebraicGeometry (LoopGroup ArcGroup)
open scoped PowerSeries LaurentSeries TensorProduct

universe u

namespace HopfAlgebra

/-- An eigenvector of the sum of a diagonal matrix and a nilpotent one that commutes with it lives
where the diagonal matrix has the eigenvalue. -/
theorem _root_.Matrix.eq_of_diagonal_add_mulVec {K m : Type*} [Field K] [Fintype m] [DecidableEq m]
    {N : Matrix m m K} {σ : m → K} (hN : IsNilpotent N) (hσ : ∀ i j, σ i ≠ σ j → N i j = 0) {μ : K}
    {v : m → K} (h : (diagonal σ + N) *ᵥ v = μ • v) {i : m} (hi : v i ≠ 0) : μ = σ i := by
  classical
  obtain ⟨r, hr⟩ := hN
  let u (j : m) : K := if σ j = σ i then v j else 0
  have hu : N *ᵥ u = (μ - σ i) • u := by
    ext j
    have hj := congrFun h j
    rw [add_mulVec, Pi.add_apply, mulVec_diagonal, Pi.smul_apply, smul_eq_mul] at hj
    rw [Pi.smul_apply, smul_eq_mul]
    by_cases hij : σ j = σ i
    · have h1 : (N *ᵥ u) j = (N *ᵥ v) j := Finset.sum_congr rfl fun l _ ↦ by
        change N j l * u l = N j l * v l
        by_cases hl : σ l = σ i
        · simp [u, hl]
        · rw [hσ j l fun h ↦ hl (h.symm.trans hij), zero_mul, zero_mul]
      rw [h1, show u j = v j from if_pos hij, sub_mul, ← hj, hij]
      ring
    · rw [show u j = 0 from if_neg hij, mul_zero]
      refine Finset.sum_eq_zero fun l _ ↦ ?_
      change N j l * u l = 0
      by_cases hl : σ l = σ i
      · rw [hσ j l fun h ↦ hij (h.trans hl), zero_mul]
      · rw [show u l = 0 from if_neg hl, mul_zero]
  have hpow (q : ℕ) : N ^ q *ᵥ u = (μ - σ i) ^ q • u := by
    induction q with
    | zero => simp
    | succ q ih => rw [pow_succ', ← mulVec_mulVec, ih, mulVec_smul, hu, smul_smul, pow_succ]
  have h0 := congrFun (hpow r) i
  rw [hr, zero_mulVec, Pi.smul_apply, show u i = v i from if_pos rfl, smul_eq_mul, eq_comm,
    Pi.zero_apply, mul_eq_zero] at h0
  exact sub_eq_zero.1 (eq_zero_of_pow_eq_zero (h0.resolve_right hi))

section

variable {k H : Type u} [Field k] [CommRing H] [HopfAlgebra k H] {ι X Y : Type*} [AddCommGroup X]
  [AddCommGroup Y] (D : CellDatum k H ι X Y) (K : Type*) [Field K] [Algebra k K]

/-- The power `t ^ y` of the coordinate. -/
def CellDatum.power (y : Y) : LoopGroup k H K :=
  D.tor (cocharacterPoint (D.P.toLinearMap.flip y) (LaurentSeries.unitT K))

/-- Powers over a larger field. -/
theorem CellDatum.map_power (y : Y) {F : Type*} [Field F] [Algebra k F] (j : K →ₐ[k] F) :
    pointsMap k H (LaurentSeries.mapCoeffAlgHom j) (D.power K y) = D.power F y := by
  refine (D.map_tor _ _).trans (congrArg D.tor (MonoidHom.ext fun x ↦ ?_))
  have h (n : ℤ) : LaurentSeries.mapCoeffAlgHom j ((LaurentSeries.unitT K ^ n : K⸨X⸩ˣ) : K⸨X⸩) =
      ((LaurentSeries.unitT F ^ n : F⸨X⸩ˣ) : F⸨X⸩) := by
    rw [LaurentSeries.coe_unitT_zpow, LaurentSeries.coe_unitT_zpow]
    exact (HahnSeries.map_single (j : ZeroHom K F)).trans (congrArg _ (map_one j))
  exact h _

variable {D K} {n : ℕ} (V : WeightRep D.torus n)

/-- The matrix of a power. -/
theorem WeightRep.mat_power (y : Y) :
    V.mat (D.power K y) = diagonal fun i ↦ HahnSeries.single (V.exps y i) 1 := by
  rw [CellDatum.power, V.mat_tor]
  exact congrArg diagonal (funext fun i ↦ LaurentSeries.coe_unitT_zpow _)

/-- The matrix of the inverse of a power. -/
theorem WeightRep.mat_power_inv (y : Y) :
    V.mat (D.power K y)⁻¹ = diagonal fun i ↦ HahnSeries.single (-V.exps y i) 1 := by
  refine left_inv_eq_right_inv (V.mat_inv_mul _) ?_
  rw [V.mat_power, diagonal_mul_diagonal, ← diagonal_one]
  exact congrArg diagonal (funext fun i ↦ by
    rw [HahnSeries.single_mul_single, add_neg_cancel, mul_one]; rfl)

/-- The velocity of a power. -/
theorem WeightRep.tangentMat_velocity_power (y : Y) :
    V.tangentMat (velocity (LaurentSeries.derivationT k K) (D.power K y)) =
      diagonal fun i ↦ HahnSeries.single (-1 : ℤ) (V.exps y i : K) := by
  have h (w : ℤ) : LaurentSeries.derivationT k K (HahnSeries.single w (1 : K)) =
      HahnSeries.single (w - 1) (w : K) := by
    rw [LaurentSeries.derivationT_apply, LaurentSeries.derivative_apply,
      LaurentSeries.hasseDeriv_single, Ring.choose_one_right, Nat.cast_one, zsmul_one]
  rw [V.tangentMat_velocity, V.mat_power, V.mat_power_inv, diagonal_map (map_zero _),
    diagonal_mul_diagonal]
  exact congrArg diagonal (funext fun i ↦ by
    rw [h, HahnSeries.single_mul_single, mul_one, sub_add_eq_add_sub, add_neg_cancel, zero_sub])

variable (k H K) in
/-- The tangent vector `ξ / t`. -/
def pole (ξ : PointDerivation k H) : tangentSpace k H K⸨X⸩ :=
  (HahnSeries.single (-1 : ℤ) (1 : K) : K⸨X⸩) •
    tangentBaseChange (Algebra.ofId k K⸨X⸩) (pointTangent k H ξ)

end

variable {k H K : Type u} [Field k] [CommRing H] [HopfAlgebra k H] [Field K] [Algebra k K]
  {ι : Type*} {X : Type u} {Y : Type*} [AddCommGroup X] [AddCommGroup Y] (D : CellDatum k H ι X Y)
  (b : D.P.Base) [IsAlgClosed k] [CharZero k] [IsAlgClosed K] [Algebra.FiniteType k H]
  [ConnectedSpace (PrimeSpectrum H)] [Finite ι] [D.P.IsReduced] [Module.Finite ℤ X]

omit [IsAlgClosed k] [CharZero k] [IsAlgClosed K] [Algebra.FiniteType k H]
  [ConnectedSpace (PrimeSpectrum H)] [Finite ι] [D.P.IsReduced] [Module.Finite ℤ X] in
/-- Conjugation moves through the trace form. -/
theorem WeightRep.trace_tangentMat_tangentAdjoint {n : ℕ} (V : WeightRep D.torus n) {R : Type*}
    [CommRing R] [Algebra k R] (v w : tangentSpace k H R) (g : Points k H R) :
    (V.tangentMat v * V.tangentMat (tangentAdjoint g w)).trace =
      (V.tangentMat (tangentAdjoint g⁻¹ v) * V.tangentMat w).trace := by
  rw [V.tangentMat_tangentAdjoint, V.tangentMat_tangentAdjoint, inv_inv, ← mul_assoc,
    trace_mul_comm, ← mul_assoc, ← mul_assoc]

omit [IsAlgClosed K] in
/-- The residue of a matrix of power series against a diagonal matrix with a pole. -/
theorem coeff_trace_mul_diagonal {n : ℕ} (M : Matrix (Fin n) (Fin n) K⟦X⟧) (z : Fin n → K) :
    (M.map (HahnSeries.ofPowerSeries ℤ K) *
      diagonal fun i ↦ HahnSeries.single (-1 : ℤ) (z i)).trace.coeff (-1) =
        ∑ i, PowerSeries.constantCoeff (M i i) * z i := by
  rw [Matrix.trace, HahnSeries.coeff_sum]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [diag_apply, mul_diagonal, Matrix.map_apply, mul_comm, HahnSeries.coeff_single_mul, sub_self,
    PowerSeries.coeff_coe, if_neg (by omega), mul_comm]
  simp

omit [CommRing H] [HopfAlgebra k H] [IsAlgClosed k] [CharZero k] [IsAlgClosed K]
  [Algebra.FiniteType k H] [ConnectedSpace (PrimeSpectrum H)] in
theorem constantCoeff_mapAlgHom {F : Type*} [Field F] [Algebra k F] (j : K →ₐ[k] F) (f : K⟦X⟧) :
    PowerSeries.constantCoeff (PowerSeries.mapAlgHom j f) = j (PowerSeries.constantCoeff f) := by
  rw [PowerSeries.mapAlgHom_apply, ← PowerSeries.coeff_zero_eq_constantCoeff_apply,
    ← PowerSeries.coeff_zero_eq_constantCoeff_apply, PowerSeries.coeff_map]
  rfl

/-- **A tangent vector with the direction of a coweight**: it commutes with the powers of the
coordinate, and its eigenvalues at the centre are those of the coweight, up to an additive map. -/
structure WeightRep.IsDirection {D : CellDatum k H ι X Y} {n : ℕ} (V : WeightRep D.torus n)
    {K : Type*} [Field K] [Algebra k K] (v : tangentSpace k H K⟦X⟧) (y : Y) : Prop where
  eq_zero_of_ne (i j : Fin n) (h : V.exps y i ≠ V.exps y j) : V.tangentMat v i j = 0
  exists_eq : ∃ (σ : Fin n → K) (N : Matrix (Fin n) (Fin n) K) (f : K →+ ℚ), IsNilpotent N ∧
    (∀ i j, σ i ≠ σ j → N i j = 0) ∧ (∀ i, f (σ i) = V.exps y i) ∧
      V.tangentMat (tangentBaseChange (constantAlgHom k K) v) = diagonal σ + N

omit [IsAlgClosed k] [IsAlgClosed K] [Algebra.FiniteType k H] [ConnectedSpace (PrimeSpectrum H)]
  [Finite ι] [D.P.IsReduced] [Module.Finite ℤ X] in
variable {D} in
/-- The direction does not change over a larger field. -/
theorem WeightRep.IsDirection.map {n : ℕ} {V : WeightRep D.torus n} {v : tangentSpace k H K⟦X⟧}
    {y : Y} (hv : V.IsDirection v y) {F : Type*} [Field F] [Algebra k F] (j : K →ₐ[k] F) :
    V.IsDirection (tangentBaseChange (PowerSeries.mapAlgHom j) v) y := by
  obtain ⟨σ, N, f, hN, hσ, hf, h⟩ := hv.exists_eq
  refine ⟨fun i l hil ↦ ?_, ?_⟩
  · rw [V.tangentMat_baseChange, map_apply, hv.eq_zero_of_ne i l hil, map_zero]
  · have : CharZero K := charZero_of_injective_algebraMap (algebraMap k K).injective
    have : CharZero F := charZero_of_injective_algebraMap (algebraMap k F).injective
    obtain ⟨e, he⟩ := (j : K →+ F).toRatLinearMap.exists_leftInverse_of_injective
      (LinearMap.ker_eq_bot.2 j.toRingHom.injective)
    refine ⟨j ∘ σ, N.map j, f.comp e.toAddMonoidHom, ?_, fun i l hil ↦ ?_, fun i ↦ ?_, ?_⟩
    · exact hN.map (RingHom.mapMatrix (m := Fin n) (j : K →+* F))
    · rw [map_apply, hσ i l fun h ↦ hil (congrArg j h), map_zero]
    · exact (congrArg f (LinearMap.congr_fun he (σ i))).trans (hf i)
    · have h1 : (constantAlgHom k F).comp (PowerSeries.mapAlgHom j) =
          j.comp (constantAlgHom k K) := AlgHom.ext (constantCoeff_mapAlgHom j)
      rw [tangentBaseChange_comp, h1, ← tangentBaseChange_comp, V.tangentMat_baseChange, h]
      exact (Matrix.map_add _ (map_add j) _ _).trans
        (congrArg (· + N.map j) (diagonal_map (map_zero j)))

omit [IsAlgClosed k] [CharZero k] [IsAlgClosed K] [Algebra.FiniteType k H]
  [ConnectedSpace (PrimeSpectrum H)] [Finite ι] [D.P.IsReduced] [Module.Finite ℤ X] in
/-- Velocities over a larger field. -/
theorem WeightRep.tangentMat_velocity_map {n : ℕ} (V : WeightRep D.torus n) {F : Type*} [Field F]
    [Algebra k F] (j : K →ₐ[k] F) (g : LoopGroup k H K) :
    V.tangentMat (velocity (LaurentSeries.derivationT k F)
      (pointsMap k H (LaurentSeries.mapCoeffAlgHom j) g)) =
        (V.tangentMat (velocity (LaurentSeries.derivationT k K) g)).map
          (LaurentSeries.mapCoeffAlgHom j) := by
  rw [V.tangentMat_velocity, V.tangentMat_velocity, ← map_inv]
  refine Eq.trans ?_ (Matrix.map_mul (f := LaurentSeries.mapCoeffAlgHom j)).symm
  refine congrArg (· * _) (Matrix.ext fun i l ↦ HahnSeries.ext (funext fun m ↦ ?_))
  simp only [map_apply, LaurentSeries.derivationT_apply, LaurentSeries.derivative_apply,
    LaurentSeries.coeff_mapCoeffAlgHom, LaurentSeries.hasseDeriv_coeff]
  exact (map_zsmul j _ _).symm

omit [IsAlgClosed k] [CharZero k] [Algebra.FiniteType k H] [ConnectedSpace (PrimeSpectrum H)]
  [Finite ι] [D.P.IsReduced] [Module.Finite ℤ X] in
private theorem WeightRep.IsDirection.inv_power_mul_mem_range_of_isAlgClosed {n : ℕ}
    {V : WeightRep D.torus n}
    (hV : Algebra.adjoin k (Set.range fun p : Fin n × Fin n => V.c p.1 p.2) = ⊤)
    {v : tangentSpace k H K⟦X⟧} {y : Y} (hv : V.IsDirection v y)
    (hy : b.IsDominantCoweight y) {m : Y}
    (hm : b.IsDominantCoweight m) (hym : y - m ∈ b.corootCone) {g : LoopGroup k H K}
    {h h' : ArcGroup k H K} (hg : g = ArcGroup.toLoopGroup k H K h * D.power K m *
      ArcGroup.toLoopGroup k H K h')
    {v₃ : tangentSpace k H K⟦X⟧} (hv₃ : integral v₃ = tangentAdjoint g⁻¹ (integral v))
    (hvel : (V.tangentMat (integral v) *
      V.tangentMat (velocity (LaurentSeries.derivationT k K) g)).trace.coeff (-1) =
        ∑ i, PowerSeries.constantCoeff (V.tangentMat v i i) * V.exps y i) :
    (D.power K y)⁻¹ * g ∈ (ArcGroup.toLoopGroup k H K).range := by
  obtain ⟨σ, N, f, hN, hσ, hf, hv₀⟩ := hv.exists_eq
  have hab : V.tangentMat (integral v) * V.mat g = V.mat g * V.tangentMat (integral v₃) := by
    rw [hv₃, V.tangentMat_tangentAdjoint, inv_inv, ← mul_assoc, ← mul_assoc, V.mat_mul_inv, one_mul]
  let gl (a : ArcGroup k H K) : GL (Fin n) K⟦X⟧ :=
    ⟨V.mat a, V.mat a⁻¹, V.mat_mul_inv a, V.mat_inv_mul a⟩
  obtain ⟨q, hq⟩ := LaurentSeries.exists_eq_diagonal_mul (w := V.exps y) (a := V.tangentMat v)
    (b := V.tangentMat v₃) hv.eq_zero_of_ne (ℓ := f) (ν := V.exps m) (h := gl h) (h' := gl h')
    (g := V.mat g)
    (fun μ x hx i hi ↦ by
      rw [← hf]
      refine congrArg f (eq_of_diagonal_add_mulVec hN hσ (μ := μ) (v := x) ?_ hi)
      rw [← hv₀]
      exact hx)
    (V.sum_exps_sq_le b hy hm hym)
    (by
      rw [hg, V.mat_mul, V.mat_mul, V.mat_power]
      rfl)
    hab
    (by
      rw [V.tangentMat_velocity, ← mul_assoc] at hvel
      rw [inv_eq_right_inv (V.mat_mul_inv g)]
      exact hvel.trans (Finset.sum_congr rfl fun i _ ↦ mul_comm _ _))
  refine V.mem_range_of_mat_eq hV (A := q.1) ?_
  rw [V.mat_mul, V.mat_power_inv, hq, ← mul_assoc, diagonal_mul_diagonal]
  refine Eq.trans (congrArg (· * _) ?_) (one_mul _)
  rw [← diagonal_one]
  exact congrArg diagonal (funext fun i ↦ by
    rw [HahnSeries.single_mul_single, neg_add_cancel, mul_one]; rfl)

omit [IsAlgClosed k] [IsAlgClosed K] [Algebra.FiniteType k H] [ConnectedSpace (PrimeSpectrum H)]
  [Finite ι] [D.P.IsReduced] [Module.Finite ℤ X] in
/-- **A modification is determined by its codirection**: if a tangent vector `v` with the direction
of a coweight `y` is regular after a modification `g` of type at most `t ^ y`, and its residue
against the velocity of `g` is that against the velocity of `t ^ y`, then `g` is `t ^ y`, up to
arcs. -/
theorem WeightRep.IsDirection.inv_power_mul_mem_range {n : ℕ} {V : WeightRep D.torus n}
    (hV : Algebra.adjoin k (Set.range fun p : Fin n × Fin n => V.c p.1 p.2) = ⊤)
    {v : tangentSpace k H K⟦X⟧} {y : Y} (hv : V.IsDirection v y)
    (hy : b.IsDominantCoweight y) {m : Y}
    (hm : b.IsDominantCoweight m) (hym : y - m ∈ b.corootCone) {g : LoopGroup k H K}
    {h h' : ArcGroup k H K} (hg : g = ArcGroup.toLoopGroup k H K h * D.power K m *
      ArcGroup.toLoopGroup k H K h')
    {v₃ : tangentSpace k H K⟦X⟧} (hv₃ : integral v₃ = tangentAdjoint g⁻¹ (integral v))
    (hvel : (V.tangentMat (integral v) *
      V.tangentMat (velocity (LaurentSeries.derivationT k K) g)).trace.coeff (-1) =
        ∑ i, PowerSeries.constantCoeff (V.tangentMat v i i) * V.exps y i) :
    (D.power K y)⁻¹ * g ∈ (ArcGroup.toLoopGroup k H K).range := by
  let L := AlgebraicClosure K
  let j : K →ₐ[k] L := IsScalarTower.toAlgHom k K L
  refine SatakePackage.AlgebraicGeometry.mem_range_toLoopGroup_of_jointlyInjective
    (R := .of k K) (ι := Unit) (Y := fun _ ↦ .of k L) (fun _ ↦ CommAlgCat.ofHom j)
    (fun r hr ↦ j.toRingHom.injective ((hr ()).trans (map_zero j).symm)) fun _ ↦ ?_
  let φ := LaurentSeries.mapCoeffAlgHom j
  let ψ := PowerSeries.mapAlgHom j
  have hφψ : (LaurentSeries.ofPowerSeriesAlgHom k L).comp ψ =
      φ.comp (LaurentSeries.ofPowerSeriesAlgHom k K) :=
    (AlgebraicGeometry.ofPowerSeriesAlgHom_mapAlgHom k (R := .of k K) (R' := .of k L)
      (CommAlgCat.ofHom j)).symm
  have hint (u : tangentSpace k H K⟦X⟧) :
      integral (tangentBaseChange ψ u) = tangentBaseChange φ (integral u) := by
    rw [integral, integral, tangentBaseChange_comp, tangentBaseChange_comp, hφψ]
  have harc (a : ArcGroup k H K) : pointsMap k H φ (ArcGroup.toLoopGroup k H K a) =
      ArcGroup.toLoopGroup k H L (pointsMap k H ψ a) := by
    refine Eq.trans ?_ (AlgebraicGeometry.pointsMap_comp k H _ ψ a)
    exact (congrArg (pointsMap k H · a) hφψ).symm
  have hmem := (hv.map j).inv_power_mul_mem_range_of_isAlgClosed D b hV hy hm hym
    (g := pointsMap k H φ g) (h := pointsMap k H ψ h) (h' := pointsMap k H ψ h')
    (v₃ := tangentBaseChange ψ v₃)
    (by rw [hg, map_mul, map_mul, D.map_power, harc, harc])
    (by rw [hint, hint, hv₃, tangentMap_tangentAdjoint, map_inv]) (by
      have htr (A B : Matrix (Fin n) (Fin n) K⸨X⸩) : (A.map φ * B.map φ).trace.coeff (-1) =
          j ((A * B).trace.coeff (-1)) :=
        congrArg (fun x : L⸨X⸩ ↦ x.coeff (-1)) ((congrArg Matrix.trace
          (Matrix.map_mul (f := (φ : K⸨X⸩ →+* L⸨X⸩))).symm).trans
            (AddMonoidHom.map_trace (φ : K⸨X⸩ →+ L⸨X⸩) _).symm)
      rw [hint, V.tangentMat_velocity_map, V.tangentMat_baseChange, htr, hvel, map_sum]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [map_mul, map_intCast, V.tangentMat_baseChange]
      refine congrArg (· * _) ?_
      exact (constantCoeff_mapAlgHom j _).symm)
  rw [← D.map_power K y j, ← map_inv, ← map_mul] at hmem
  exact hmem

/-- Let a bundle be modified by a loop `e`.  **No other modification** of the result, of type at
most `t ^ l`, has a Higgs field with the same codirection as `t ^ l`, not even over a larger
field. -/
def IsUniqueModification (θ : tangentSpace k H K⸨X⸩ →+ K) (l : Y) (e : LoopGroup k H K) : Prop :=
  ∀ (F : Type u) (_ : Field F) (_ : Algebra k F) (j : K →ₐ[k] F) (θ' : tangentSpace k H F⸨X⸩ →+ F),
    IsHiggsForm θ' → (∀ v, θ' (tangentBaseChange (LaurentSeries.mapCoeffAlgHom j) v) = j (θ v)) →
    ∀ (m : Y) (h h' : ArcGroup k H F), b.IsDominantCoweight m → l - m ∈ b.corootCone →
      let e' := pointsMap k H (LaurentSeries.mapCoeffAlgHom j) e
      let g := ArcGroup.toLoopGroup k H F h * D.power F m * ArcGroup.toLoopGroup k H F h'
      (∀ v, θ' (tangentAdjoint (e' * g) (integral v)) = 0) →
      θ' (tangentAdjoint e' (velocity (LaurentSeries.derivationT k F) g)) =
        θ' (tangentAdjoint e' (velocity (LaurentSeries.derivationT k F) (D.power F l))) →
      (D.power F l)⁻¹ * g ∈ (ArcGroup.toLoopGroup k H F).range

omit [IsAlgClosed K] [ConnectedSpace (PrimeSpectrum H)] [IsAlgClosed k] [Module.Finite ℤ X] in
/-- A central coweight has no other modification beside it. -/
theorem isUniqueModification_of_central (hD : Function.Surjective D.torus)
    (θ : tangentSpace k H K⸨X⸩ →+ K) {y : Y} (hy : ∀ i, D.P.root' i y = 0) :
    IsUniqueModification D b θ y (D.power K y)⁻¹ := by
  obtain ⟨n, -, V, hV⟩ := exists_weightRep D.torus
  intro F _ _ j θ' _ _ m h h' hm hlm e' g _ _
  have hdom : b.IsDominantCoweight y := fun i _ ↦ (hy i).ge
  have hdom' : b.IsDominantCoweight (-y) := fun i _ ↦ by rw [map_neg, hy, neg_zero]
  have h1 := V.sum_exps_mul_nonneg b hlm hdom
  have h2 := V.sum_exps_mul_nonneg b hlm hdom'
  have h3 := V.sum_exps_mul_nonneg b hlm hm
  have hm' : y - m = 0 := by
    refine V.eq_zero_of_sum_exps_mul b hD (le_antisymm ?_
      (Finset.sum_nonneg fun i _ ↦ mul_self_nonneg _))
    have h4 : V.exps y = V.exps (y - m) + V.exps m := by rw [← V.exps_add, sub_add_cancel]
    have h5 : V.exps (-y) = -V.exps y := funext fun i ↦ by simp [WeightRep.exps]
    simp only [h5, h4, Pi.neg_apply, Pi.add_apply, neg_mul, add_mul, Finset.sum_neg_distrib,
      Finset.sum_add_distrib] at h2
    linarith
  have hcomm : D.power F y * ArcGroup.toLoopGroup k H F h =
      ArcGroup.toLoopGroup k H F h * D.power F y := by
    refine Units.ext (WithConv.ofConv_injective (AlgHom.ext_of_adjoin_eq_top hV ?_))
    rintro _ ⟨⟨i, l⟩, rfl⟩
    have h4 (g g' : LoopGroup k H F) : V.mat (g * g') i l = (V.mat g * V.mat g') i l := by
      rw [V.mat_mul]
    refine (h4 _ _).trans (Eq.trans ?_ (h4 _ _).symm)
    rw [V.mat_power, diagonal_mul, mul_diagonal, mul_comm]
    by_cases hil : V.exps y i = V.exps y l
    · rw [hil]
    · rw [V.mat_apply, V.c_eq_zero_of_exps_ne hy hil, map_zero, zero_mul, zero_mul]
  refine ⟨h * h', ?_⟩
  simp only [g]
  rw [← sub_eq_zero.1 hm', ← hcomm, mul_assoc, inv_mul_cancel_left, map_mul]

/-- **A Higgs field that is not nilpotent singles out a modification.** `θ` is the linear form that
a Higgs field `φ` gives on the deformations at a point, `v ↦ res ⟨φ, v⟩`. -/
theorem exists_modification (hG : IsReductive k H) (hD : Function.Surjective D.torus)
    {θ : tangentSpace k H K⸨X⸩ →+ K} (hθ : IsHiggsForm θ)
    (hcent : ∀ y : Y, (∀ i, D.P.root' i y = 0) →
      θ (velocity (LaurentSeries.derivationT k K) (D.power K y)) = 0)
    {s : K ⊗[k] Module.Dual k (PointDerivation k H)}
    (hs : ∀ ξ, coadjointValue s ξ = θ (pole k H K ξ)) (hnil : ¬ IsNilpotentCoadjoint s) :
    ∃ (c : ArcGroup k H K) (l : Y), b.IsDominantCoweight l ∧ l ∈ b.corootLattice ∧
      (let e := ArcGroup.toLoopGroup k H K c * (D.power K l)⁻¹
      (∀ v, θ (tangentAdjoint e (integral v)) = 0) ∧
      θ (tangentAdjoint e (velocity (LaurentSeries.derivationT k K) (D.power K l))) ≠ 0 ∧
      IsUniqueModification D b θ l e) := by
  obtain ⟨n, -, V, hV⟩ := exists_weightRep D.torus
  obtain ⟨v, hv⟩ := hG.exists_forall_eq_residue hV hθ
  let v₀ := tangentBaseChange (constantAlgHom k K) v
  have htr (u w : tangentSpace k H K⟦X⟧) :
      (V.tangentMat (integral u) * V.tangentMat (integral w)).trace =
        HahnSeries.ofPowerSeries ℤ K (V.tangentMat u * V.tangentMat w).trace :=
    V.trace_tangentBaseChange _ u w
  have hv₀ : coadjointValue s = traceDual V v₀ := LinearMap.ext fun ξ ↦ by
    have hξ : tangentBaseChange (Algebra.ofId k K⸨X⸩) (pointTangent k H ξ) =
        integral (tangentBaseChange (Algebra.ofId k K⟦X⟧) (pointTangent k H ξ)) := by
      rw [integral, tangentBaseChange_comp, Algebra.comp_ofId]
    have hξ' : tangentBaseChange (Algebra.ofId k K) (pointTangent k H ξ) =
        tangentBaseChange (constantAlgHom k K)
          (tangentBaseChange (Algebra.ofId k K⟦X⟧) (pointTangent k H ξ)) := by
      rw [tangentBaseChange_comp, Algebra.comp_ofId]
    rw [hs, hv, pole, map_smul, Matrix.mul_smul, trace_smul, hξ, htr, smul_eq_mul,
      HahnSeries.coeff_single_mul, sub_self, one_mul, PowerSeries.coeff_coe, if_neg (by omega)]
    refine Eq.trans ?_ ((congrArg (fun w ↦ (V.tangentMat v₀ * V.tangentMat w).trace) hξ').trans
      (V.trace_tangentBaseChange (constantAlgHom k K) v _)).symm
    exact PowerSeries.coeff_zero_eq_constantCoeff_apply _
  obtain ⟨g, s₀, N, f, y, hg, hN, hsN, hdom, hy0, hy, hf⟩ := exists_dominant_direction V b hG hD
    (v := v₀) (fun h ↦ hnil ((hG.isNilpotentCoadjoint_iff hV hv₀).2 h)) (fun z hz ↦ by
      have h := hcent z hz
      rw [hv, V.tangentMat_velocity_power] at h
      refine Eq.trans ?_ ((coeff_trace_mul_diagonal _ _).symm.trans h)
      rw [Matrix.trace]
      exact Finset.sum_congr rfl fun i _ ↦ mul_diagonal _ _ _ _)
  let gc : ArcGroup k H K := pointsMap k H ((Algebra.ofId K K⟦X⟧).restrictScalars k) g
  have hgc : pointsMap k H (constantAlgHom k K) gc = g := by
    rw [pointsMap_pointsMap,
      show (constantAlgHom k K).comp ((Algebra.ofId K K⟦X⟧).restrictScalars k) =
      AlgHom.id k K from AlgHom.ext fun x ↦ PowerSeries.constantCoeff_C x]
    rfl
  have hv₁ : tangentBaseChange (constantAlgHom k K) (tangentAdjoint gc v) =
      tangentAdjoint g v₀ := by
    rw [tangentMap_tangentAdjoint, hgc]
  obtain ⟨c, hc1, hc⟩ := exists_tangentAdjoint_commute V (v := tangentAdjoint gc v)
    (s := s₀) (N := N)
    (l := y) (by rw [hv₁, hg]) hN hsN fun i hi h0 ↦ hi (by
      have h := hf (D.P.root i)
      rw [h0, map_zero] at h
      exact_mod_cast h.symm)
  set v₂ := tangentAdjoint (c * gc) v with hv₂
  have hc' (i j) (hij : V.exps y i ≠ V.exps y j) : V.tangentMat v₂ i j = 0 := by
    rw [hv₂, tangentAdjoint_mul]
    exact hc i j hij
  have hv₂0 : V.tangentMat (tangentBaseChange (constantAlgHom k K) v₂) =
      diagonal (fun i ↦ s₀ (V.χ i)) + N := by
    rw [hv₂, tangentMap_tangentAdjoint, map_mul, hc1, one_mul, hgc, hg]
  have hpow : Commute (V.tangentMat (integral v₂)) (V.mat (D.power K y)) := by
    rw [V.mat_power]
    refine commute_diagonal_iff.2 fun i j hij ↦ ?_
    refine (congrArg (LaurentSeries.ofPowerSeriesAlgHom k K) (hc' i j fun h ↦ hij ?_)).trans
      (map_zero _)
    rw [h]
  have hfy (i) : f (s₀ (V.χ i)) = V.exps y i := hf _
  have hNy : (N * diagonal fun i ↦ (V.exps y i : K)).trace = 0 :=
    trace_mul_diagonal_eq_zero hN fun i j hij ↦ hsN i j fun h ↦ hij (by
      have h1 := congrArg f h
      rw [hfy, hfy, Int.cast_inj] at h1
      rw [h1])
  have hd₀ : ∑ i, PowerSeries.constantCoeff (V.tangentMat v₂ i i) * (V.exps y i : K) =
      ∑ i, s₀ (V.χ i) * V.exps y i := by
    have h := congrArg (fun M ↦ (M * diagonal fun i ↦ (V.exps y i : K)).trace) hv₂0
    rw [add_mul, trace_add, hNy, add_zero, diagonal_mul_diagonal, trace_diagonal, Matrix.trace] at h
    rw [← h]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [diag_apply, mul_diagonal]
    rfl
  refine ⟨(c * gc)⁻¹, y, hdom, hy, ?_⟩
  intro e
  have hAd : tangentAdjoint e⁻¹ (integral v) = integral v₂ := by
    have h : tangentAdjoint e⁻¹ (integral v) = tangentAdjoint (D.power K y) (integral v₂) := by
      rw [hv₂, integral, integral, tangentMap_tangentAdjoint, ← LinearMap.comp_apply,
        ← tangentAdjoint_mul]
      simp only [e, _root_.mul_inv_rev, inv_inv, ← map_inv]
      rfl
    refine V.tangentMat_injective ?_
    rw [h, V.tangentMat_tangentAdjoint, ← hpow.eq, mul_assoc, V.mat_mul_inv, mul_one]
  have he (u : tangentSpace k H K⸨X⸩) : θ (tangentAdjoint e u) =
      (V.tangentMat (integral v₂) * V.tangentMat u).trace.coeff (-1) := by
    rw [hv, V.trace_tangentMat_tangentAdjoint, hAd]
  have hS : θ (tangentAdjoint e (velocity (LaurentSeries.derivationT k K) (D.power K y))) =
      ∑ i, s₀ (V.χ i) * V.exps y i := by
    rw [he, V.tangentMat_velocity_power]
    exact (coeff_trace_mul_diagonal _ _).trans hd₀
  have hdir : V.IsDirection v₂ y := ⟨hc', _, N, f, hN, fun i j hij ↦ hsN i j hij, hfy, hv₂0⟩
  refine ⟨fun u ↦ ?_, ?_, ?_⟩
  · rw [he, htr]
    exact (PowerSeries.coeff_coe _ _).trans (if_pos (by omega))
  · rw [hS]
    intro h0
    have h1 := congrArg f h0
    rw [map_sum, map_zero] at h1
    refine hy0 (V.eq_zero_of_sum_exps_mul b hD ?_)
    rw [← Int.cast_eq_zero (α := ℚ), ← h1, Int.cast_sum]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [mul_comm (s₀ _), ← zsmul_eq_mul, map_zsmul, hfy, zsmul_eq_mul, Int.cast_mul]
  · intro F _ _ j θ' hθ' hj m h h' hm hlm e' g hreg hgd
    have hint (u : tangentSpace k H K⟦X⟧) :
        integral (tangentBaseChange (PowerSeries.mapAlgHom j) u) =
        tangentBaseChange (LaurentSeries.mapCoeffAlgHom j) (integral u) := by
      rw [integral, integral, tangentBaseChange_comp, tangentBaseChange_comp]
      exact congrArg (tangentBaseChange · u) (AlgebraicGeometry.ofPowerSeriesAlgHom_mapAlgHom k
        (R := .of k K) (R' := .of k F) (CommAlgCat.ofHom j)).symm
    have he' (u : tangentSpace k H F⸨X⸩) : θ' (tangentAdjoint e' u) =
        (V.tangentMat (integral (tangentBaseChange (PowerSeries.mapAlgHom j) v₂)) *
          V.tangentMat u).trace.coeff (-1) := by
      rw [V.eq_residue_of_baseChange j hv hθ' hj, V.trace_tangentMat_tangentAdjoint, hint, hint,
        ← hAd, tangentMap_tangentAdjoint, map_inv]
    obtain ⟨v₃, hv₃⟩ := hG.exists_integral_eq hV (u := tangentAdjoint g⁻¹
        (integral (tangentBaseChange (PowerSeries.mapAlgHom j) v₂))) fun w ↦ by
      rw [← V.trace_tangentMat_tangentAdjoint, ← he', ← LinearMap.comp_apply, ← tangentAdjoint_mul]
      exact hreg w
    refine (hdir.map j).inv_power_mul_mem_range D b hV hdom hm hlm (h := h) (h' := h') rfl hv₃ ?_
    rw [← he', hgd, he', V.tangentMat_velocity_power]
    exact coeff_trace_mul_diagonal _ _

end HopfAlgebra
