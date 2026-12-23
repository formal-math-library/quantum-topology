import Canon.Lemmas.MainEquivalence.Nilpotency.Codirection
import Canon.Lemmas.MainEquivalence.Nilpotency.CommutingNilpotent
import Canon.Lemmas.MainEquivalence.Nilpotency.Dominant
import Canon.Lemmas.MainEquivalence.Nilpotency.LeviReduction
import Canon.Lemmas.MainEquivalence.Nilpotency.NilpotentCoadjoint
import Canon.Lemmas.MainEquivalence.Nilpotency.Power
import Canon.Lemmas.MainEquivalence.Nilpotency.SemisimplePart

/-!
# Higgs fields that are not nilpotent single out a modification

A Higgs field on a bundle with a reductive group gives a linear form `θ` on the tangent vectors over
`K⸨t⸩`, the residue.  If its value at the point is not nilpotent, its semisimple part gives a
dominant coweight `l`, and there is a regluing of the bundle for which `t ^ l` is the only
modification in the closure of its orbit that keeps the Higgs field regular and moves along with the
point in the same way.

## Main result

* `HopfAlgebra.exists_modification`: the modification.
-/

noncomputable section

open AlgebraicGeometry (LoopGroup ArcGroup)
open Matrix TensorProduct
open scoped PowerSeries LaurentSeries

universe u

namespace HopfAlgebra

variable {k H K X : Type u} [Field k] [CommRing H] [HopfAlgebra k H] [Field K] [Algebra k K]
  {ι Y : Type*} [AddCommGroup X] [AddCommGroup Y] (D : CellDatum k H ι X Y)

variable [IsAlgClosed k] [CharZero k] [IsAlgClosed K] [Algebra.FiniteType k H]
  [ConnectedSpace (PrimeSpectrum H)] [Finite ι] [D.P.IsReduced] [Module.Finite ℤ X] (b : D.P.Base)

/-- **A Higgs field that is not nilpotent singles out a modification.** `θ` is the linear form that
a Higgs field `φ` gives on the deformations at a point, `v ↦ res ⟨φ, v⟩`. -/
theorem exists_modification (hG : IsReductive k H) (hD : Function.Surjective D.torus)
    {θ : tangentSpace k H K⸨X⸩ →+ K} (hlin : ∀ (a : K) v, θ ((HahnSeries.C a : K⸨X⸩) • v) = a * θ v)
    (hθ : ∀ v, θ (integral v) = 0)
    {s : K ⊗[k] Module.Dual k (PointDerivation k H)}
    (hs : ∀ ξ, coadjointValue s ξ =
      θ (pole (tangentBaseChange (Algebra.ofId k K) (toTangent ξ))))
    (hnil : ¬ IsNilpotentCoadjoint s) :
    ∃ (c : ArcGroup k H K) (l : Y), b.IsDominantCoweight l ∧
      let e := ArcGroup.toLoopGroup k H K c * (D.power l)⁻¹
      let d (g : LoopGroup k H K) :=
        θ (tangentAdjoint e (velocity (LaurentSeries.derivationT k K) g))
      (∀ v, θ (tangentAdjoint e (integral v)) = 0) ∧ d (D.power l) ≠ 0 ∧
      ∀ (m : Y) (h h' : ArcGroup k H K), b.IsDominantCoweight m → l - m ∈ b.corootCone →
        let g := ArcGroup.toLoopGroup k H K h * D.power m * ArcGroup.toLoopGroup k H K h'
        (∀ v, θ (tangentAdjoint (e * g) (integral v)) = 0) → d g = d (D.power l) →
          (D.power l)⁻¹ * g ∈ (ArcGroup.toLoopGroup k H K).range := by
  have : CharZero K := charZero_of_injective_algebraMap (algebraMap k K).injective
  obtain ⟨n, -, V, hV⟩ := exists_weightRep D.torus
  obtain ⟨v, hv⟩ := hG.exists_forall_eq_residue (D := D) hV hlin hθ
  set v₀ := tangentBaseChange (constantAlgHom k K) v
  have hpole {w : tangentSpace k H K⸨X⸩} {B : Matrix (Fin n) (Fin n) K}
      (hw : V.tangentMat w = (HahnSeries.single (-1 : ℤ) 1 : K⸨X⸩) • B.map HahnSeries.C) :
      θ w = (V.tangentMat v₀ * B).trace := by
    rw [hv, hw]
    exact LaurentSeries.coeff_neg_one_trace_mul _ _
  obtain ⟨g₀, s₀, N₀, h₀, hN₀, hsN₀⟩ := hG.exists_tangentAdjoint_eq_add hD V v₀
  rw [← Matrix.commute_diagonal_iff] at hsN₀
  -- the semisimple part is not zero
  have hs₀ : s₀ ≠ 0 := by
    rintro rfl
    refine hnil ((hG.isNilpotentCoadjoint_iff_isNilpotent (D := D) hV (v := v₀) fun ξ ↦
      (hs ξ).trans (hpole (V.tangentMat_pole _))).2 ?_)
    have h := V.isNilpotent_tangentMat_tangentAdjoint (g := g₀⁻¹) (v := tangentAdjoint g₀ v₀) (by
      rw [h₀]
      simpa using hN₀)
    rwa [tangentAdjoint_inv_tangentAdjoint] at h
  -- its coweight
  obtain ⟨ℓ, l₀, hl₀, hℓ₀⟩ := D.P.exists_coweight_eq hs₀
  obtain ⟨g₁, s, N, l, h₁, hN, hsN, hℓ, hl, hdom⟩ :=
    V.exists_isDominantCoweight b h₀ hN₀ hsN₀ hℓ₀ hl₀
  -- conjugate into the centraliser of the coweight
  let φ : K →ₐ[k] K⟦X⟧ := (Algebra.ofId K K⟦X⟧).restrictScalars k
  have hφ : (constantAlgHom k K).comp φ = AlgHom.id k K := AlgHom.ext fun x ↦ by
    simp [constantAlgHom, φ]
  let g₂ : Points k H K⟦X⟧ := pointsMap k H φ g₁
  have hg₂ : pointsMap k H (constantAlgHom k K) g₂ = g₁ := by
    rw [pointsMap_pointsMap, hφ]
    rfl
  obtain ⟨c₀, hc₀, hcl⟩ := exists_tangentAdjoint_commute V (v := tangentAdjoint g₂ v) (s := s)
    (N := N) (l := l) (by rw [tangentMap_tangentAdjoint, hg₂, h₁]) hN
    (Matrix.commute_diagonal_iff.1 hsN) fun i hi h ↦ hi (by
      have := hℓ (D.P.root i)
      rw [h, map_zero] at this
      exact_mod_cast this.symm)
  let c : ArcGroup k H K := (c₀ * g₂)⁻¹
  let v' := tangentAdjoint c⁻¹ v
  let a := V.tangentMat v'
  have ha : ∀ i j, V.exps l i ≠ V.exps l j → a i j = 0 := fun i j hij ↦ by
    have h := hcl i j hij
    rwa [← tangentAdjoint_mul_apply, ← inv_inv (c₀ * g₂)] at h
  have ha₀ : a.map PowerSeries.constantCoeff = diagonal (fun i ↦ s (V.χ i)) + N := by
    refine (V.map_tangentMat (constantAlgHom k K) v').symm.trans ?_
    rw [tangentMap_tangentAdjoint, inv_inv, map_mul, hc₀, hg₂, one_mul, h₁]
  have hTa : V.tangentMat (tangentAdjoint (D.power l) (integral v')) =
      V.tangentMat (integral v') := by
    rw [V.tangentMat_tangentAdjoint, V.mat_power, V.mat_power_inv]
    ext i j : 1
    rw [mul_diagonal, diagonal_mul]
    have hij : V.tangentMat (integral v') i j = HahnSeries.ofPowerSeries ℤ K (a i j) := rfl
    by_cases h : V.exps l i = V.exps l j
    · rw [h, mul_right_comm, HahnSeries.single_mul_single]
      simp
    · rw [hij, ha i j h]
      simp
  refine ⟨c, l, hdom, ?_⟩
  intro e d
  have he (w : tangentSpace k H K⸨X⸩) : θ (tangentAdjoint e w) =
      (V.tangentMat (integral v') * V.tangentMat w).trace.coeff (-1) := by
    have hc : tangentAdjoint (ArcGroup.toLoopGroup k H K c)⁻¹ (integral v) = integral v' := by
      rw [integral, integral, tangentMap_tangentAdjoint, map_inv]
      rfl
    rw [hv, V.trace_tangentMat_mul_tangentAdjoint, _root_.mul_inv_rev, inv_inv,
      tangentAdjoint_mul_apply, hc, hTa]
  have hdl : d (D.power l) =
      (a.map PowerSeries.constantCoeff * diagonal fun i ↦ (V.exps l i : K)).trace := by
    refine (he _).trans ?_
    rw [V.tangentMat_velocity_power]
    exact LaurentSeries.coeff_neg_one_trace_mul _ _
  refine ⟨fun w ↦ ?_, ?_, ?_⟩
  · rw [he]
    have h : V.tangentMat (integral v') * V.tangentMat (integral w) =
        (V.tangentMat v' * V.tangentMat w).map (HahnSeries.ofPowerSeries ℤ K) :=
      (Matrix.map_mul (f := HahnSeries.ofPowerSeries ℤ K)).symm
    rw [h, ← AddMonoidHom.map_trace, LaurentSeries.coeff_neg_one_ofPowerSeries]
  · intro h0
    have h1 : Commute (diagonal fun i ↦ (V.exps l i : K)) N := by
      refine Matrix.commute_diagonal_iff.2 fun i j hij ↦ ?_
      have h2 := congrFun₂ ha₀ i j
      rw [map_apply, ha i j fun h ↦ hij (by rw [h]), map_zero, Matrix.add_apply,
        diagonal_apply_ne _ fun h ↦ hij (by rw [h]), zero_add] at h2
      exact h2.symm
    have h2 : ∑ i, V.exps l i * s (V.χ i) = 0 := by
      rw [hdl, ha₀, Matrix.trace_mul_comm, mul_add, Matrix.trace_add,
        Matrix.trace_mul_eq_zero_of_isNilpotent hN h1, add_zero, diagonal_mul_diagonal,
        Matrix.trace_diagonal] at h0
      exact h0
    have h3 : ∑ i, V.exps l i * V.exps l i = 0 := by
      have h := congrArg ℓ h2
      rw [map_sum, map_zero] at h
      have hi (i : Fin n) : ℓ (V.exps l i * s (V.χ i)) = ((V.exps l i * V.exps l i : ℤ) : ℚ) := by
        rw [← zsmul_eq_mul, map_zsmul, hℓ, zsmul_eq_mul, WeightRep.exps, Int.cast_mul]
      simp only [hi] at h
      exact_mod_cast h
    refine hl (V.exps_injective b hD (funext fun i ↦ ?_))
    have h4 := (Finset.sum_eq_zero_iff_of_nonneg fun i _ ↦ mul_self_nonneg _).1 h3 i
      (Finset.mem_univ i)
    rw [mul_self_eq_zero.1 h4]
    exact (map_zero _).symm
  · intro m h h' hm hlm g hreg hdg
    obtain ⟨b', hb'⟩ := hG.exists_integral_eq (D := D) hV
      (u := tangentAdjoint g⁻¹ (integral v')) fun w ↦ by
        have h := hreg w
        rwa [tangentAdjoint_mul_apply, he, V.trace_tangentMat_mul_tangentAdjoint] at h
    have hcomm : V.tangentMat (integral v') * V.mat g = V.mat g * V.tangentMat (integral b') := by
      rw [hb', V.tangentMat_tangentAdjoint, inv_inv, ← mul_assoc, ← mul_assoc, V.mat_mul_inv,
        one_mul]
    have hginv : V.mat g⁻¹ = (V.mat g)⁻¹ := (Matrix.inv_eq_right_inv (V.mat_mul_inv g)).symm
    let G (x : ArcGroup k H K) : GL (Fin n) K⟦X⟧ :=
      ⟨V.mat x, V.mat x⁻¹, V.mat_mul_inv x, V.mat_inv_mul x⟩
    have hG' (x : ArcGroup k H K) : V.mat (ArcGroup.toLoopGroup k H K x) =
        (G x).1.map (HahnSeries.ofPowerSeries ℤ K) := rfl
    obtain ⟨q, hq⟩ := LaurentSeries.exists_eq_diagonal_mul (b := V.tangentMat b') (ℓ := ℓ) ha
      (fun μ x hx i hi ↦ by
        rw [ha₀] at hx
        rw [← Matrix.eq_of_add_mulVec_eq_smul hN hsN hx hi, hℓ]
        rfl) (V.sum_exps_sq_le hm hlm) (h := G h) (h' := G h') (g := V.mat g) (by
        rw [← hG', ← hG', ← V.mat_power, ← V.mat_mul, ← V.mat_mul]) hcomm (by
        have h := (he _).symm.trans (hdg.trans hdl)
        rw [V.tangentMat_velocity, ← mul_assoc, hginv] at h
        refine h.trans ?_
        simp only [Matrix.trace, diag_apply, mul_diagonal, map_apply]
        exact Finset.sum_congr rfl fun i _ ↦ mul_comm _ _)
    have hq' : V.mat ((D.power l)⁻¹ * g) = q.1.map (HahnSeries.ofPowerSeries ℤ K) := by
      rw [V.mat_mul, hq, ← V.mat_power, ← mul_assoc, V.mat_inv_mul, one_mul]
    refine V.mem_range_toLoopGroup_of_map (A := q.1) (B := q⁻¹.1) hq'
      (left_inv_eq_right_inv (V.mat_inv_mul _) ?_)
    rw [hq', LaurentSeries.map_mul_map_inv]

end HopfAlgebra
