/-
The invariant of the Killing normalisation as a trace of the weight of a braid.
-/
import Canon.Lemmas.QuantumGroup.UhTwistAssociator
import Canon.Lemmas.QuantumGroup.UhTwistContraction
import Canon.Lemmas.QuantumInvariant.WordOperator
import Canon.Lemmas.StrandChord.DrinfeldSeries
import Canon.Lemmas.StrandChord.LieWeight.CoilTrace
import Canon.Lemmas.StrandChord.LieWeight.LiftConjugate

/-!
# The link invariant of the Killing normalisation as a trace of weights

Let `φ` be a Drinfeld associator and `e` an orthonormal basis of the Killing form of a simple Lie
algebra.  A value `x` of `QuantumInvariant.IsKillingWordValue` is the trace of the iterated
coproduct of a series `v` times the weight of the image of a braid that closes to the link; the
series has constant term and counit `1`, and along the coils its traces on an irreducible module
are powers of a scalar series times its trace
(`QuantumInvariant.IsKillingWordValue.exists_trace_weightOperator`).
-/

open scoped Manifold TensorProduct
open PowerSeries UniversalEnvelopingAlgebra StrandChord Braid.BraidGroup

noncomputable section

namespace QuantumInvariant

attribute [local instance 100] LieRing.ofAssociativeRing

open QuantumGroup

namespace IsKillingWordValue

variable {g : Type} [LieRing g] [LieAlgebra ℂ g] {V : Type*} [AddCommGroup V] [Module ℂ V]
  (η : UniversalEnvelopingAlgebra ℂ g →ₐ[ℂ] Module.End ℂ V) {n : ℕ}

/-- Spreading one factor over all factors is the iterated coproduct. -/
theorem map_pull_const_factor (y : PowerSeries (UniversalEnvelopingAlgebra ℂ g)) :
    PowerSeries.map (pull ℂ g fun _ : Fin n => some (0 : Fin 1)).toRingHom
        (PowerSeries.map (factor ℂ g (0 : Fin 1)).toRingHom y) =
      PowerSeries.map
        (UniversalEnvelopingAlgebra.lift ℂ (legSumOn ℂ g (Fin n) Finset.univ)).toRingHom
        y := by
  ext d
  simp only [PowerSeries.coeff_map]
  show pull ℂ g _ (PiTensorProduct.singleAlgHom (0 : Fin 1) _) = _
  rw [pull_single, Finset.filter_true_of_mem fun _ _ => rfl]
  rfl

/-- A series that carries the operators of `y` in every factor to those of `y'` carries the
product of the copies of `y` to that of `y'`. -/
theorem map_tensorEnd_copiesProd_mul
    {y y' : (PowerSeries (UniversalEnvelopingAlgebra ℂ g))ˣ}
    (G : (PowerSeries (Module.End ℂ (⨂[ℂ] (_ : Fin n), V)))ˣ)
    (hG : ∀ j, PowerSeries.map (tensorEnd η).toRingHom
        (PowerSeries.map (factor ℂ g j).toRingHom y'.val) * G.val =
      G.val * PowerSeries.map (tensorEnd η).toRingHom
        (PowerSeries.map (factor ℂ g j).toRingHom y.val)) :
    PowerSeries.map (tensorEnd η).toRingHom (copiesProd ℂ g
          (Units.map (PowerSeries.map (factor ℂ g (0 : Fin 1)).toRingHom).toMonoidHom y') n n).val *
        G.val =
      G.val * PowerSeries.map (tensorEnd η).toRingHom (copiesProd ℂ g
      (Units.map (PowerSeries.map (factor ℂ g (0 : Fin 1)).toRingHom).toMonoidHom y) n n).val := by
  have key : ∀ m, m ≤ n → PowerSeries.map (tensorEnd η).toRingHom (copiesProd ℂ g
          (Units.map (PowerSeries.map (factor ℂ g (0 : Fin 1)).toRingHom).toMonoidHom y') n m).val *
        G.val =
      G.val * PowerSeries.map (tensorEnd η).toRingHom (copiesProd ℂ g
      (Units.map (PowerSeries.map (factor ℂ g (0 : Fin 1)).toRingHom).toMonoidHom y) n m).val := by
    intro m hm
    induction m with
    | zero => simp [copiesProd]
    | succ m ih =>
      have hone : ∀ z : (PowerSeries (UniversalEnvelopingAlgebra ℂ g))ˣ,
          (seriesPullU ℂ g (only n m) (Units.map
            (PowerSeries.map (factor ℂ g (0 : Fin 1)).toRingHom).toMonoidHom z)).val =
          PowerSeries.map (factor ℂ g (⟨m, hm⟩ : Fin n)).toRingHom z.val := fun z =>
        map_pull_factor (only n m) 0 ⟨m, hm⟩ (fun c => by simp [only, Fin.ext_iff]) z.val
      simp only [copiesProd, Units.val_mul, map_mul, hone]
      rw [mul_assoc, hG, ← mul_assoc, ih (by omega), mul_assoc]
  exact key n le_rfl

omit η in
/-- The constant term of `ψ(K_{-2ρ})` is `1`. -/
theorem coeff_zero_twistBalance {I : Type} [Fintype I] {C : CartanDatum I} {t : ℂ⟦X⟧}
    (ψ : UhB ℂ C t ≃ₐ[ℂ⟦X⟧] Hadic.FormalSeries (UniversalEnvelopingAlgebra ℂ g)) :
    PowerSeries.coeff 0 (UhB.twistBalance ψ).val = 1 := by
  classical
  obtain ⟨y, hy⟩ := UhB.KillingRibbon.exists_rootK_neg_twoRho_eq ℂ C t
  rw [coeff_zero_eq_constantCoeff_apply]
  show constantCoeff (UhB.seriesImage ψ (UhB.rootK ℂ C t (-C.twoRho) : UhB ℂ C t)) = 1
  rw [hy, map_add, map_one, map_add, map_one, add_eq_left]
  simp [UhB.seriesImage, Algebra.smul_def, Hadic.FormalSeries.algebraMap_apply]

omit η in
/-- The counit of `ψ(K_{-2ρ})` is `1`. -/
theorem counit_coeff_succ_twistBalance {I : Type} [Fintype I] [DecidableEq I] {C : CartanDatum I}
    {t : ℂ⟦X⟧} {hC : C.IsFiniteType} {τ : g ⊗[ℂ] g} {w : List I}
    {F : (PowerSeries (⨂[ℂ] (_ : Fin 2), UniversalEnvelopingAlgebra ℂ g))ˣ}
    {ψ : UhB ℂ C t ≃ₐ[ℂ⟦X⟧] Hadic.FormalSeries (UniversalEnvelopingAlgebra ℂ g)}
    (hp : UhB.IsTwistPackageOp ℂ C t g hC τ w F ψ) (j : ℕ) :
    UniversalEnvelopingAlgebra.lift ℂ (0 : g →ₗ⁅ℂ⁆ ℂ)
      (PowerSeries.coeff (j + 1) (UhB.twistBalance ψ).val) = 0 := by
  have h1 := hp.counit (UhB.rootK ℂ C t (-C.twoRho) : UhB ℂ C t)
  rw [(UhB.isAntipode_antipode ℂ C t).isBialgebra.counit_eq_one_of_comul_eq_tmul ℂ
    (Units.isUnit _) (UhB.comul_rootK ℂ C t _)] at h1
  have h2 := congrArg (PowerSeries.coeff (j + 1)) h1
  rw [PowerSeries.coeff_map, PowerSeries.coeff_one, if_neg (Nat.succ_ne_zero j)] at h2
  exact h2

section Package

variable {I : Type} [Fintype I] [DecidableEq I] {C : CartanDatum I} {t : ℂ⟦X⟧}
  {hC : C.IsFiniteType} {N : ℕ} {e : Fin N → g}
  (hfam : Raw.IsInvariantFamily ℂ fun a => UniversalEnvelopingAlgebra.ι ℂ (e a))
  {Φ : CompletedChordAlgebra ℂ (Fin 3)} (h : IsAssociator ℂ Φ) {w : List I}
  {F : (PowerSeries (⨂[ℂ] (_ : Fin 2), UniversalEnvelopingAlgebra ℂ g))ˣ}
  {ψ₀ : UhB ℂ C t ≃ₐ[ℂ⟦X⟧] Hadic.FormalSeries (UniversalEnvelopingAlgebra ℂ g)}
  (hp : UhB.IsTwistPackageOp ℂ C t g hC (∑ a, e a ⊗ₜ[ℂ] e a) w F ψ₀)
  (hΦ : ∀ p, PowerSeries.coeff p (CompletedChordAlgebra.lieWeightSeries ℂ hfam Φ) ∈
    invariants ℂ g 3)
  (ht : ∀ z : g, ⁅z, ∑ a, e a ⊗ₜ[ℂ] e a⁆ = 0)
  (hJ : twistedAssociator ℂ g F⁻¹ (CompletedChordAlgebra.lieWeightSeries ℂ hfam Φ) = 1)
  (R : (PowerSeries (⨂[ℂ] (_ : Fin 2), UniversalEnvelopingAlgebra ℂ g))ˣ)
  (hR : R.val = PowerSeries.map
      (pull ℂ g (![some 1, some 0] : Fin 2 → Option (Fin 2))).toRingHom F.val *
    expHalf ℂ g (∑ a, e a ⊗ₜ[ℂ] e a) * (F⁻¹).val)

omit η in
include hp hΦ ht hJ hR in
/-- Along the coils `ψ(K_{-2ρ})` has powers of a scalar series times its trace. -/
theorem exists_coil_trace_twistBalance {H : LieSubalgebra ℂ g} (b : LieAlgebra.Basis I H)
    (hE : ∀ j, constantCoeff (UhB.seriesImage ψ₀ (UhB.E ℂ C t j)) =
      UniversalEnvelopingAlgebra.ι ℂ (b.e j))
    (hF : ∀ j, constantCoeff (UhB.seriesImage ψ₀ (UhB.F ℂ C t j)) =
      UniversalEnvelopingAlgebra.ι ℂ (b.f j))
    (d : ℕ) (η : UniversalEnvelopingAlgebra ℂ g →ₐ[ℂ] Module.End ℂ (Fin d → ℂ))
    (hirr : ∀ S : Submodule ℂ (Fin d → ℂ), (∀ a, ∀ u ∈ S, η a u ∈ S) → S = ⊥ ∨ S = ⊤) :
    ∃ θ : PowerSeries ℂ, ∀ k j, LinearMap.trace ℂ _ (tensorEnd η (PowerSeries.coeff j
        (PowerSeries.map (UniversalEnvelopingAlgebra.lift ℂ
            (legSumOn ℂ g (Fin (k + 1)) Finset.univ)).toRingHom (UhB.twistBalance ψ₀).val *
          CompletedChordAlgebra.lieWeightSeries ℂ hfam
            (braidRep h (k + 1) (BraidRep.coil k)).left.val)) *
          permEnd (finRotate (k + 1))) =
      PowerSeries.coeff j (θ ^ k * PowerSeries.mk fun p =>
        LinearMap.trace ℂ _ (η (PowerSeries.coeff p (UhB.twistBalance ψ₀).val))) := by
  obtain ⟨hε, hΔ⟩ := hp.groupLike_twistBalance
  have hM := hp.coeff_contraction_mem_center b hE hF ht R hR
  obtain ⟨θ, hθ⟩ := exists_trace_copiesProd_coil η hfam h hΦ ht hJ R hR (UhB.twistBalance ψ₀) hM
    hirr
  refine ⟨θ, fun k j => ?_⟩
  have h1 := (trace_copiesProd_twistedBraidRep η hfam h hε hΔ (k + 1)
    (BraidRep.coil k)).symm.trans (hθ k)
  have h2 := congrArg (PowerSeries.coeff j) h1
  rw [CompletedChordAlgebra.weightOperator_apply,
    show (braidRep h (k + 1) (BraidRep.coil k)).right = finRotate (k + 1) from
      (right_braidRepOfPair _ _ _).trans (BraidRep.toPerm_coil k), ← mul_assoc] at h2
  have hv := map_pull_const_factor (g := g) (n := k + 1) (UhB.twistBalance ψ₀).val
  refine Eq.trans ?_ (h2.trans ?_)
  · rw [← hv]
    simp only [PowerSeries.mapCoeffs, AddMonoidHom.coe_mk, ZeroHom.coe_mk, PowerSeries.coeff_mk,
      PowerSeries.coeff_mul_C]
    rw [← map_mul, PowerSeries.coeff_map]
    rfl
  · congr 2

omit η in
include hp hΦ ht hJ hR in
/-- For every lift the trace of a word against a colouring of the strands by idempotents that
commute with the representation is the trace of the colours times the weight of its braid with
`ψ(K_{-2ρ})` of the twist package on all strands. -/
theorem mapCoeffs_trace_eq_weightOperator [FiniteDimensional ℂ g] [LieAlgebra.IsKilling ℂ g]
    {V : Type} [AddCommGroup V] [Module ℂ V] [FiniteDimensional ℂ V]
    (ρ : g →ₗ⁅ℂ⁆ Module.End ℂ V)
    (ψ : UhB ℂ C t ≃ₐ[ℂ⟦X⟧] Hadic.FormalSeries (UniversalEnvelopingAlgebra ℂ g))
    (hψ : ∀ u, constantCoeff (Hadic.FormalSeries.toPowerSeries (ψ₀ u)) =
      constantCoeff (Hadic.FormalSeries.toPowerSeries (ψ u)))
    (hu : IsUnit (UhB.rMatrixOp ℂ C t hC w)) {J : Type*} [Fintype J] {p : J → Module.End ℂ V}
    (hcip : CompleteOrthogonalIdempotents p)
    (hρp : ∀ a j, Commute (UniversalEnvelopingAlgebra.lift ℂ ρ a) (p j))
    {n : ℕ} (col : Fin n → J) (l : List (Fin (n - 1) × Bool)) :
    HahnSeries.ofPowerSeries ℤ ℂ (PowerSeries.mapCoeffs (LinearMap.trace ℂ (⨂[ℂ] (_ : Fin n), V))
        (PowerSeries.C (colourEnd fun s => p (col s)) *
          (PowerSeries.map (tensorEnd (UniversalEnvelopingAlgebra.lift ℂ ρ)).toRingHom
              (PowerSeries.map (UniversalEnvelopingAlgebra.lift ℂ
                (legSumOn ℂ g (Fin n) Finset.univ)).toRingHom (UhB.twistBalance ψ₀).val) *
            CompletedChordAlgebra.weightOperator hfam (UniversalEnvelopingAlgebra.lift ℂ ρ)
              (braidRep h n (Braid.BraidGroup.mk n (FreeGroup.mk l.reverse)))))) =
      (operatorMatrix V n (PowerSeries.C (colourEnd fun s => p (col s))) *
        (IsLinkValue.powOp (actionMatrix ρ ψ (UhB.rootK ℂ C t (-C.twoRho) : UhB ℂ C t)) *
          IsLinkValue.wordOp (braidingMatrix ρ ψ (UhB.rMatrixOp ℂ C t hC w)) l :
          Matrix (Fin n → Fin (Module.finrank ℂ V)) (Fin n → Fin (Module.finrank ℂ V))
            (LaurentSeries ℂ))).trace := by
  set R₀ := UhB.rMatrixOp ℂ C t hC w
  obtain ⟨hε, hΔ⟩ := hp.groupLike_twistBalance
  have hR₀ : R.val = Hadic.FormalSeries.toPowerSeries (Hadic.FormalSeries.tensorSquare ℂ
      (UniversalEnvelopingAlgebra ℂ g) (Hadic.completedTensorMap ℂ ψ₀.toAlgHom ψ₀.toAlgHom R₀)) :=
    hR.trans hp.rMatrix_eq_map_pull.symm
  obtain ⟨G, hGperm, hGcol, hGone, hGtwo⟩ :=
    exists_conj_tensorEnd_of_algEquiv (ι := Fin n) ρ hcip hρp ψ₀ ψ hψ
  let Rψ : (PowerSeries (⨂[ℂ] (_ : Fin 2), UniversalEnvelopingAlgebra ℂ g))ˣ :=
    Units.map (Hadic.FormalSeries.toPowerSeries).toMonoidHom
      (Units.map ((Hadic.FormalSeries.tensorSquare ℂ (UniversalEnvelopingAlgebra ℂ g)).comp
        (Hadic.completedTensorMap ℂ ψ.toAlgHom ψ.toAlgHom)).toMonoidHom hu.unit)
  let O₀ := (operatorHom (UniversalEnvelopingAlgebra.lift ℂ ρ)).comp (twistedBraidRep hfam h F n)
  let O := (MulAut.conj G).toMonoidHom.comp O₀
  have hO : ∀ j, O (σ j) = seriesPermU (adjSwap n j) *
      seriesEndU (UniversalEnvelopingAlgebra.lift ℂ ρ)
        (seriesPullU ℂ g (BraidRep.pair n j.val) Rψ) := by
    intro j
    have hO₀ : O₀ (σ j) = seriesPermU (adjSwap n j) *
        seriesEndU (UniversalEnvelopingAlgebra.lift ℂ ρ)
          (seriesPullU ℂ g (BraidRep.pair n j.val) R) :=
      operatorHom_twistedBraidRep_σ _ hfam h hΦ ht hJ R hR n j
    show G * O₀ (σ j) * G⁻¹ = _
    rw [hO₀, mul_inv_eq_iff_eq_mul]
    refine Units.ext ?_
    have hs := (hGperm (adjSwap n j)).eq
    have h2 := hGtwo (BraidRep.pair n j.val) ![fstSlot j, sndSlot j] (fun c l => by
        rw [BraidRep.pair]
        fin_cases l <;> simp [fstSlot, sndSlot, Fin.ext_iff]
        split_ifs <;> simp_all) R₀
    simp only [Units.val_mul]
    show G.val * (PowerSeries.C (permEnd (adjSwap n j)) *
        PowerSeries.map (tensorEnd (UniversalEnvelopingAlgebra.lift ℂ ρ)).toRingHom
          (PowerSeries.map _ R.val)) =
      PowerSeries.C (permEnd (adjSwap n j)) *
        PowerSeries.map (tensorEnd (UniversalEnvelopingAlgebra.lift ℂ ρ)).toRingHom
          (PowerSeries.map _ Rψ.val) * G.val
    rw [mul_assoc, ← mul_assoc G.val, ← hs, mul_assoc, hR₀]
    exact congrArg (_ * ·) h2.symm
  have hbridge := ofPowerSeries_trace_mul_eq_trace_powOp_mul_wordOp ρ ψ
    (UhB.rootK ℂ C t (-C.twoRho) : UhB ℂ C t)
    (Units.map (PowerSeries.map (factor ℂ g (0 : Fin 1)).toRingHom).toMonoidHom
      (UhB.twistBalance ψ))
    (by
      ext p
      simp only [Units.coe_map, PowerSeries.coeff_map]
      exact oneLeg_single ℂ g _)
    R₀ Rψ rfl O hO l (colourEnd fun s => p (col s))
  refine Eq.trans (congrArg _ (Eq.symm ?_)) hbridge
  rw [← map_pull_const_factor (UhB.twistBalance ψ₀).val]
  refine Eq.trans ?_
    (trace_mul_copiesProd_twistedBraidRep (UniversalEnvelopingAlgebra.lift ℂ ρ) hfam h hε hΔ n _ _
      fun y => commute_colourEnd_tensorEnd _ (fun s a => hρp a (col s)) y)
  show PowerSeries.mapCoeffs _ (_ * (_ * (G.val * (O₀ _).val * (G⁻¹).val))) = _
  have hconj := map_tensorEnd_copiesProd_mul (UniversalEnvelopingAlgebra.lift ℂ ρ) G
    (y := UhB.twistBalance ψ₀) (y' := UhB.twistBalance ψ) fun j => hGone _ j
  rw [← mul_assoc _ (G.val * _), ← mul_assoc _ G.val, hconj, mul_assoc G.val,
    ← mul_assoc (PowerSeries.C _), ← mul_assoc (PowerSeries.C _), (hGcol col).eq,
    mul_assoc G.val, trace_series_mul_comm, ← mul_assoc, Units.inv_mul, one_mul]
  rfl

end Package

variable [FiniteDimensional ℂ g] [LieAlgebra.IsSimple ℂ g] {V : Type} [AddCommGroup V]
  [Module ℂ V] [FiniteDimensional ℂ V]

/-- **Coloured values as traces of weights.**  For the data of a value there is a series `v` with
constant term and counit `1`, whose traces along the coils of an irreducible module are powers of
a scalar series times its trace, such that the trace of a word against a colouring of the strands
by idempotents commuting with the representation is the trace of the colours times `v` on all
strands times the weight of the braid. -/
theorem exists_series_trace_colour_weightOperator {N : ℕ} (e : Module.Basis (Fin N) ℂ g)
    (he : ∀ p q, killingForm ℂ g (e p) (e q) = if p = q then 1 else 0)
    (hfam : Raw.IsInvariantFamily ℂ fun a => UniversalEnvelopingAlgebra.ι ℂ (e a))
    {φ : GradedCompletion (FreeAlgebra.gradedPart ℂ (Fin 2))}
    (hφ : Associator.IsDrinfeldAssociator (1 : ℂ) φ) (ρ : g →ₗ⁅ℂ⁆ Module.End ℂ V)
    {J : Type*} [Fintype J] {p : J → Module.End ℂ V} (hcip : CompleteOrthogonalIdempotents p)
    (hρp : ∀ a j, Commute (UniversalEnvelopingAlgebra.lift ℂ ρ a) (p j))
    {r : ℕ} {𝔥 : LieSubalgebra ℂ g} (b : LieAlgebra.Basis (Fin r) 𝔥) (C : CartanDatum (Fin r))
    (hb : ∀ i j, b.A i j = C.cartan j i) (hC : C.IsFiniteType) (hC' : C.IsIndecomposable)
    (w₀ : List (Fin r)) (hw₀ : C.IsLongestWord w₀) (i : Fin r)
    (ψ : UhB ℂ C (UhB.killingParameter b C i) ≃ₐ[ℂ⟦X⟧]
      Hadic.FormalSeries (UniversalEnvelopingAlgebra ℂ g)) (hψ : IsKillingLinkValue.IsLift b ψ) :
    ∃ v : PowerSeries (UniversalEnvelopingAlgebra ℂ g), PowerSeries.coeff 0 v = 1 ∧
      (∀ j, UniversalEnvelopingAlgebra.lift ℂ (0 : g →ₗ⁅ℂ⁆ ℂ) (PowerSeries.coeff (j + 1) v) = 0) ∧
      (∀ (d : ℕ) (η : UniversalEnvelopingAlgebra ℂ g →ₐ[ℂ] Module.End ℂ (Fin d → ℂ)),
        (∀ S : Submodule ℂ (Fin d → ℂ), (∀ a, ∀ u ∈ S, η a u ∈ S) → S = ⊥ ∨ S = ⊤) →
        ∃ θ : PowerSeries ℂ, ∀ k j, LinearMap.trace ℂ _ (tensorEnd η (PowerSeries.coeff j
            (PowerSeries.map (UniversalEnvelopingAlgebra.lift ℂ
                (legSumOn ℂ g (Fin (k + 1)) Finset.univ)).toRingHom v *
              CompletedChordAlgebra.lieWeightSeries ℂ hfam (braidRep
                (isAssociator_evalChords hφ) (k + 1) (BraidRep.coil k)).left.val)) *
              permEnd (finRotate (k + 1))) =
          PowerSeries.coeff j (θ ^ k * PowerSeries.mk fun p =>
            LinearMap.trace ℂ _ (η (PowerSeries.coeff p v)))) ∧
      ∀ (n : ℕ) (col : Fin n → J) (w : List (Fin (n - 1) × Bool)),
        HahnSeries.ofPowerSeries ℤ ℂ (PowerSeries.mapCoeffs
            (LinearMap.trace ℂ (⨂[ℂ] (_ : Fin n), V))
            (PowerSeries.C (colourEnd fun s => p (col s)) *
              (PowerSeries.map (tensorEnd (UniversalEnvelopingAlgebra.lift ℂ ρ)).toRingHom
                  (PowerSeries.map (UniversalEnvelopingAlgebra.lift ℂ
                    (legSumOn ℂ g (Fin n) Finset.univ)).toRingHom v) *
                CompletedChordAlgebra.weightOperator hfam (UniversalEnvelopingAlgebra.lift ℂ ρ)
                  (braidRep (isAssociator_evalChords hφ) n
                    (Braid.BraidGroup.mk n (FreeGroup.mk w.reverse)))))) =
          (operatorMatrix V n (PowerSeries.C (colourEnd fun s => p (col s))) *
            (IsLinkValue.powOp (actionMatrix ρ ψ
                (UhB.rootK ℂ C (UhB.killingParameter b C i) (-C.twoRho) :
                  UhB ℂ C (UhB.killingParameter b C i))) *
              IsLinkValue.wordOp
                (braidingMatrix ρ ψ (UhB.drinfeldJimboRibbon b C hb hC hC' w₀ hw₀ i).1.1) w :
              Matrix (Fin n → Fin (Module.finrank ℂ V)) (Fin n → Fin (Module.finrank ℂ V))
                (LaurentSeries ℂ))).trace := by
  have : LieAlgebra.IsKilling ℂ g := b.isKilling C hb hC
  obtain ⟨F, ψ₀, hp, htw, hE, hF, hH⟩ :=
    UhB.exists_isTwistPackageOp_killingParameter b C hb e he hC hC' hw₀ i hφ
  have hτ := UhB.isSymmInvariantTensor_sum_tmul_self e he
  have hev := CompletedChordAlgebra.lieWeightSeries_evalChords hfam φ
  have hΦ : ∀ p, PowerSeries.coeff p (CompletedChordAlgebra.lieWeightSeries ℂ hfam
      (CompletedChordAlgebra.evalChords ℂ 1 φ)) ∈ invariants ℂ g 3 := fun p => by
    rw [hev]
    exact (Associator.IsDrinfeldAssociator.isAlgAssociator_eval hφ hτ).invariant p
  have hJ : twistedAssociator ℂ g F⁻¹ (CompletedChordAlgebra.lieWeightSeries ℂ hfam
      (CompletedChordAlgebra.evalChords ℂ 1 φ)) = 1 := by
    rw [hev]
    exact htw
  let R : (PowerSeries (⨂[ℂ] (_ : Fin 2), UniversalEnvelopingAlgebra ℂ g))ˣ :=
    seriesPullU ℂ g (![some 1, some 0] : Fin 2 → Option (Fin 2)) F *
      lieWeightU hfam (CompletedChordAlgebra.rMatrix ℂ (0 : Fin 2) 1) * F⁻¹
  have hR : R.val = PowerSeries.map
      (pull ℂ g (![some 1, some 0] : Fin 2 → Option (Fin 2))).toRingHom F.val *
      expHalf ℂ g (∑ a, e a ⊗ₜ[ℂ] e a) * (F⁻¹).val := by
    rw [Units.val_mul, Units.val_mul, val_seriesPullU, val_lieWeightU,
      CompletedChordAlgebra.lieWeightSeries_rMatrix]
  exact ⟨(UhB.twistBalance ψ₀).val, coeff_zero_twistBalance ψ₀, counit_coeff_succ_twistBalance hp,
    exists_coil_trace_twistBalance hfam (isAssociator_evalChords hφ) hp hΦ hτ.2 hJ R hR b hE hF,
    fun n col w => mapCoeffs_trace_eq_weightOperator hfam (isAssociator_evalChords hφ) hp hΦ
      hτ.2 hJ R hR ρ ψ (fun u => constantCoeff_eq_of_isLift hψ ⟨hE, hF, hH⟩ u)
      (UhB.isUniversalRMatrix_rMatrixOp_C ℂ C hC
        (isUnit_iff_ne_zero.mpr (UhB.KillingRibbon.inv_d_mul_killingForm_ne_zero b C i))
        hw₀).isUnit hcip hρp col w⟩

/-- **The value as a trace of weights.**  A value of the invariant is the trace of a series `v` on
all strands times the weight of a braid closing to the link; the braid is the reversed word, as
the first letter of a word acts first.  The series has constant term and counit `1`, and on an
irreducible module its traces along the coils are powers of a scalar series times its trace. -/
theorem exists_trace_weightOperator {N : ℕ} (e : Module.Basis (Fin N) ℂ g)
    (he : ∀ p q, killingForm ℂ g (e p) (e q) = if p = q then 1 else 0)
    (hfam : Raw.IsInvariantFamily ℂ fun a => UniversalEnvelopingAlgebra.ι ℂ (e a))
    {φ : GradedCompletion (FreeAlgebra.gradedPart ℂ (Fin 2))}
    (hφ : Associator.IsDrinfeldAssociator (1 : ℂ) φ) (ρ : g →ₗ⁅ℂ⁆ Module.End ℂ V) {m : ℕ}
    (L : Knot.IntFramedLink (𝓡 3) (Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) m)
    {x : ℂ⟦X⟧} (hL : IsKillingWordValue ρ L x) :
    ∃ (n : ℕ) (w : List (Fin (n - 1) × Bool)) (c : Fin m → ReshetikhinTuraev.Component w)
      (v : PowerSeries (UniversalEnvelopingAlgebra ℂ g)),
      Braid.IsFramedClosure w L c ∧ PowerSeries.coeff 0 v = 1 ∧
      (∀ j, UniversalEnvelopingAlgebra.lift ℂ (0 : g →ₗ⁅ℂ⁆ ℂ) (PowerSeries.coeff (j + 1) v) = 0) ∧
      (∀ (d : ℕ) (η : UniversalEnvelopingAlgebra ℂ g →ₐ[ℂ] Module.End ℂ (Fin d → ℂ)),
        (∀ S : Submodule ℂ (Fin d → ℂ), (∀ a, ∀ u ∈ S, η a u ∈ S) → S = ⊥ ∨ S = ⊤) →
        ∃ θ : PowerSeries ℂ, ∀ k j, LinearMap.trace ℂ _ (tensorEnd η (PowerSeries.coeff j
            (PowerSeries.map (UniversalEnvelopingAlgebra.lift ℂ
                (legSumOn ℂ g (Fin (k + 1)) Finset.univ)).toRingHom v *
              CompletedChordAlgebra.lieWeightSeries ℂ hfam (braidRep
                (isAssociator_evalChords hφ) (k + 1) (BraidRep.coil k)).left.val)) *
              permEnd (finRotate (k + 1))) =
          PowerSeries.coeff j (θ ^ k * PowerSeries.mk fun p =>
            LinearMap.trace ℂ _ (η (PowerSeries.coeff p v)))) ∧
      x = PowerSeries.mapCoeffs (LinearMap.trace ℂ (⨂[ℂ] (_ : Fin n), V))
        (PowerSeries.map (tensorEnd (UniversalEnvelopingAlgebra.lift ℂ ρ)).toRingHom
            (PowerSeries.map (UniversalEnvelopingAlgebra.lift ℂ
              (legSumOn ℂ g (Fin n) Finset.univ)).toRingHom v) *
          CompletedChordAlgebra.weightOperator hfam (UniversalEnvelopingAlgebra.lift ℂ ρ)
            (braidRep (isAssociator_evalChords hφ) n
              (Braid.BraidGroup.mk n (FreeGroup.mk w.reverse)))) := by
  obtain ⟨r, 𝔥, b, C, hb, hC, hC', w₀, hw₀, i, ψ, hψ, n, w, c, hw, hxeq⟩ := hL
  obtain ⟨v, hv0, hεv, hv, hx⟩ := exists_series_trace_colour_weightOperator e he hfam hφ ρ
    (p := fun _ : Fin 1 => 1) ⟨⟨fun _ => IsIdempotentElem.one,
      fun i j h => absurd (Subsingleton.elim i j) h⟩, by simp⟩ (fun _ _ => Commute.one_right _)
    b C hb hC hC' w₀ hw₀ i ψ hψ
  refine ⟨n, w, c, v, hw, hv0, hεv, hv, ?_⟩
  refine HahnSeries.ofPowerSeries_injective (hxeq.trans ?_)
  simpa [colourEnd_one] using (hx n (fun _ => 0) w).symm

end IsKillingWordValue

end QuantumInvariant

end
