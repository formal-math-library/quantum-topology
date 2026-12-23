import Canon.Lemmas.Analysis.OneParameterLift
import Canon.Lemmas.MilnorJoin.EquivariantMaps
import Canon.Lemmas.SymmetryType.ExtendedGroup
import Mathlib.Analysis.Calculus.InverseFunctionTheorem.FDeriv
import Mathlib.Analysis.Normed.Algebra.MatrixExponential
import Mathlib.Analysis.SpecialFunctions.Exponential
import Mathlib.LinearAlgebra.UnitaryGroup

/-!
# Universal bundles of a group over a sphere and of the stabiliser of a point

Let a compact group `G` with a faithful finite-dimensional representation act on `ℝ^{m+1}`
through a homomorphism onto at least `SO(m + 1)`, and let `ι : K → G` be the stabiliser of the
first basis vector. The plane rotations through that vector lift to one-parameter subgroups of
`G`, so by the inverse function theorem the map from `G` to the unit sphere has local sections,
and finitely many translates of one of them give a `K`-equivariant map from the infinite join of
`G` to that of `K`. For the extended symmetry groups this is a map `E Ĥ_{m+1} → E Ĥ_m` over
`î_m`.

## Main results

* `MilnorJoin.exists_map_of_stabilizer`: the map of joins.
* `SymmetryType.Stabilization.exists_joinRetraction`: the map `E Ĥ_{m+1} → E Ĥ_m`.
-/

open Matrix NormedSpace Set Topology Filter
open scoped Matrix.Norms.Operator

namespace MilnorJoin

variable {m : ℕ}

/-- The skew-symmetric matrix with first row `(0, w)` and zero outside the first row and column:
the velocity of the rotations that take the first basis vector towards `w`. -/
def rowGenerator (m : ℕ) : (Fin m → ℝ) →ₗ[ℝ] Matrix (Fin (m + 1)) (Fin (m + 1)) ℝ where
  toFun w := Matrix.of fun a b => (if a = 0 then Fin.cons (α := fun _ => ℝ) 0 w b else 0) -
    (if b = 0 then Fin.cons (α := fun _ => ℝ) 0 w a else 0)
  map_add' v w := by
    ext a b
    induction a using Fin.cases <;> induction b using Fin.cases <;> simp [add_comm]
  map_smul' r w := by
    ext a b
    induction a using Fin.cases <;> induction b using Fin.cases <;> simp

theorem transpose_rowGenerator (w : Fin m → ℝ) : (rowGenerator m w)ᵀ = -rowGenerator m w := by
  ext a b
  simp [rowGenerator]

theorem rowGenerator_zero_succ (w : Fin m → ℝ) (j : Fin m) :
    rowGenerator m w 0 j.succ = w j := by
  simp [rowGenerator, Fin.succ_ne_zero]

/-- The exponential of a skew-symmetric matrix is a special orthogonal matrix. -/
theorem exp_mem_of_transpose_eq_neg {l : ℕ} {P : Matrix (Fin l) (Fin l) ℝ} (hP : Pᵀ = -P) :
    exp P ∈ orthogonalGroup (Fin l) ℝ ∧ (exp P).det = 1 := by
  have hmem : ∀ Q : Matrix (Fin l) (Fin l) ℝ, Qᵀ = -Q →
      exp Q ∈ orthogonalGroup (Fin l) ℝ := fun Q hQ => by
    rw [mem_orthogonalGroup_iff, ← Matrix.exp_transpose, hQ,
      ← Matrix.exp_add_of_commute _ _ (Commute.neg_right (Commute.refl Q)), add_neg_cancel,
      exp_zero]
  refine ⟨hmem P hP, ?_⟩
  have h2 := congrArg Matrix.det ((mem_orthogonalGroup_iff (Fin l) ℝ).1
    (hmem ((2 : ℝ)⁻¹ • P) (by rw [transpose_smul, hP, smul_neg])))
  rw [det_mul, det_transpose, det_one] at h2
  have h3 : exp P = exp ((2 : ℝ)⁻¹ • P) * exp ((2 : ℝ)⁻¹ • P) := by
    rw [← Matrix.exp_add_of_commute _ _ (Commute.refl _), ← two_smul ℝ, smul_smul,
      mul_inv_cancel₀ (two_ne_zero' ℝ), one_smul]
  rw [h3, det_mul, h2]

variable {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [CompactSpace G]
  [T2Space G] {K : Type*} [Group K] [TopologicalSpace K] [CompactSpace K]
  {𝔸 : Type*} [NormedRing 𝔸] [NormedAlgebra ℝ 𝔸] [FiniteDimensional ℝ 𝔸]

/-- If a compact group `G` with a faithful representation maps to `O(m + 1)` with image
containing `SO(m + 1)`, and `ι : K → G` is the stabiliser of the first basis vector, then some
continuous map `E G → E K` is equivariant along `ι`. -/
theorem exists_map_of_stabilizer {f : G →* 𝔸} (hf : Continuous f) (hfi : Function.Injective f)
    {ρ : G →* orthogonalGroup (Fin (m + 1)) ℝ} (hρ : Continuous ρ)
    (hSO : ∀ A : orthogonalGroup (Fin (m + 1)) ℝ, A.1.det = 1 → ∃ g, ρ g = A) {ι : K →* G}
    (hι : Continuous ι) (hιi : Function.Injective ι) (hιρ : ∀ k, (ρ (ι k)).1 0 = Pi.single 0 1)
    (hrange : ∀ g, (ρ g).1 0 0 = 1 → g ∈ ι.range) :
    ∃ r : C(Point G, Point K), ∀ k x, r (ι k • x) = k • r x := by
  classical
  have := FiniteDimensional.complete ℝ 𝔸
  let +nondep : NormedAlgebra ℚ 𝔸 := .restrictScalars ℚ ℝ 𝔸
  let +nondep : NormedAlgebra ℚ (Matrix (Fin (m + 1)) (Fin (m + 1)) ℝ) :=
    .restrictScalars ℚ ℝ _
  let R : G →* Matrix (Fin (m + 1)) (Fin (m + 1)) ℝ :=
    (orthogonalGroup (Fin (m + 1)) ℝ).subtype.comp ρ
  have hR : Continuous R := continuous_subtype_val.comp hρ
  set H : Set (𝔸 × Matrix (Fin (m + 1)) (Fin (m + 1)) ℝ) := range fun g => (f g, R g) with hH
  have hcl : IsClosed H := (isCompact_range (hf.prodMk hR)).isClosed
  have hmul : ∀ a ∈ H, ∀ b ∈ H, a * b ∈ H := by
    rintro _ ⟨g, rfl⟩ _ ⟨g', rfl⟩
    exact ⟨g * g', by simp⟩
  have hlift : ∀ j : Fin m, ∃ X : 𝔸, (X, rowGenerator m (Pi.single j 1)) ∈ JonesRep.lieSet H := by
    refine fun j => JonesRep.exists_lieSet_lift hf hR fun t => ?_
    obtain ⟨h1, h2⟩ := exp_mem_of_transpose_eq_neg
      (P := t • rowGenerator m (Pi.single j 1)) (by rw [transpose_smul, transpose_rowGenerator,
        smul_neg])
    obtain ⟨g, hg⟩ := hSO ⟨_, h1⟩ h2
    exact ⟨g, congrArg Subtype.val hg⟩
  choose X hX using hlift
  let L : (Fin m → ℝ) →ₗ[ℝ] 𝔸 := ∑ j, (LinearMap.proj j).smulRight (X j)
  have hL : ∀ w, (L w, rowGenerator m w) ∈ JonesRep.lieSet H := fun w => by
    have h : (L w, rowGenerator m w) =
        ∑ j, w j • (X j, rowGenerator m (Pi.single j 1)) := by
      refine Prod.ext (by simp [L, LinearMap.sum_apply, Prod.fst_sum]) ?_
      simp only [Prod.snd_sum, Prod.smul_snd, ← map_smul, ← map_sum]
      exact congrArg _ (by ext i; simp [Pi.single_apply, Finset.sum_apply])
    rw [h]
    refine Finset.sum_induction _ (· ∈ JonesRep.lieSet H)
      (fun a b ha hb => JonesRep.lieSet_add_mem hcl hmul ha hb) (fun t => ?_)
      fun j _ => JonesRep.lieSet_smul_mem _ (hX j)
    rw [smul_zero, exp_zero]
    exact ⟨1, by simp⟩
  choose F hF using fun w => JonesRep.exp_mem_of_mem_lieSet (hL w)
  have hF1 : ∀ w, f (F w) = exp (L w) := fun w => by
    simpa [Prod.fst_exp] using congrArg Prod.fst (hF w)
  have hF2 : ∀ w, R (F w) = exp (rowGenerator m w) := fun w =>
    (congrArg Prod.snd (hF w)).trans (Prod.snd_exp _)
  have hFc : Continuous F := by
    refine (hf.isClosedEmbedding hfi).isEmbedding.continuous_iff.2 ?_
    rw [show f ∘ F = fun w => exp (L w) from funext hF1]
    exact exp_continuous.comp L.continuous_of_finiteDimensional
  let c : G → Fin (m + 1) → ℝ := fun g => R g 0
  have hc : Continuous c := (continuous_apply 0).comp hR
  have hc1 : c 1 = Pi.single 0 1 := by
    funext i
    simp [c, Matrix.one_apply, Pi.single_apply, eq_comm]
  have hnorm : ∀ g, c g ⬝ᵥ c g = 1 := fun g => by
    have h := congrFun (congrFun ((mem_orthogonalGroup_iff (Fin (m + 1)) ℝ).1 (ρ g).2) 0) 0
    simpa [c, R, Matrix.mul_apply, dotProduct] using h
  have hcι : ∀ k g, c (ι k * g) = c g := fun k g => by
    funext i
    show R (ι k * g) 0 i = R g 0 i
    rw [map_mul, Matrix.mul_apply, show R (ι k) 0 = Pi.single 0 1 from hιρ k]
    simp [Pi.single_apply]
  let tail : (Fin (m + 1) → ℝ) → Fin m → ℝ := fun v j => v j.succ
  let D : Matrix (Fin (m + 1)) (Fin (m + 1)) ℝ →L[ℝ] (Fin m → ℝ) :=
    LinearMap.toContinuousLinearMap
      { toFun := fun A j => A 0 j.succ
        map_add' := fun _ _ => rfl
        map_smul' := fun _ _ => rfl }
  let P : (Fin m → ℝ) →L[ℝ] Matrix (Fin (m + 1)) (Fin (m + 1)) ℝ :=
    LinearMap.toContinuousLinearMap (rowGenerator m)
  have hid : D.comp ((1 : Matrix (Fin (m + 1)) (Fin (m + 1)) ℝ →L[ℝ] _).comp P) =
      ((ContinuousLinearEquiv.refl ℝ (Fin m → ℝ) : (Fin m → ℝ) ≃L[ℝ] (Fin m → ℝ)) :
        (Fin m → ℝ) →L[ℝ] (Fin m → ℝ)) := by
    ext w j
    exact rowGenerator_zero_succ w j
  let Φ : (Fin m → ℝ) → Fin m → ℝ := fun w => D (exp (P w))
  have hΦ : HasStrictFDerivAt Φ ((ContinuousLinearEquiv.refl ℝ (Fin m → ℝ) :
      (Fin m → ℝ) ≃L[ℝ] (Fin m → ℝ)) : (Fin m → ℝ) →L[ℝ] (Fin m → ℝ)) 0 := by
    rw [← hid]
    refine D.hasStrictFDerivAt.comp (0 : Fin m → ℝ) ?_
    refine HasStrictFDerivAt.comp (0 : Fin m → ℝ) ?_ P.hasStrictFDerivAt
    rw [map_zero]
    exact hasStrictFDerivAt_exp_zero (𝕂 := ℝ)
  let e := hΦ.toOpenPartialHomeomorph Φ
  let s : (Fin (m + 1) → ℝ) → G := fun v => F (e.symm (tail v))
  have hΦ0 : Φ 0 = 0 := by
    funext j
    show exp (P 0) 0 j.succ = 0
    rw [map_zero, exp_zero]
    exact Matrix.one_apply_ne (Fin.succ_ne_zero j).symm
  have he0 : (0 : Fin m → ℝ) ∈ e.target ∧ e.symm 0 = 0 := by
    have h0 := hΦ.mem_toOpenPartialHomeomorph_source
    have h1 : e 0 = 0 := hΦ0
    refine ⟨h1 ▸ e.map_source h0, ?_⟩
    have h2 := e.left_inv h0
    rwa [h1] at h2
  let V : Set (Fin (m + 1) → ℝ) := {v | tail v ∈ e.target ∧ 0 < c (s v) 0 ∧ 0 < v 0}
  have htail : Continuous tail := continuous_pi fun j => continuous_apply j.succ
  have hsc : ContinuousOn s (tail ⁻¹' e.target) :=
    hFc.comp_continuousOn (e.continuousOn_symm.comp htail.continuousOn fun v hv => hv)
  have hV : IsOpen V := by
    have h1 : IsOpen (tail ⁻¹' e.target ∩ (fun v => c (s v) 0) ⁻¹' Ioi 0) :=
      (((continuous_apply 0).comp hc).comp_continuousOn hsc).isOpen_inter_preimage
        (e.open_target.preimage htail) isOpen_Ioi
    convert h1.inter (isOpen_lt continuous_const (continuous_apply 0)) using 1
    exact Set.ext fun v => ⟨fun h => ⟨⟨h.1, h.2.1⟩, h.2.2⟩, fun h => ⟨h.1.1, h.1.2, h.2⟩⟩
  have hV1 : c 1 ∈ V := by
    have h0 : tail (c 1) = 0 := funext fun j => by simp [tail, hc1]
    refine ⟨h0 ▸ he0.1, ?_, by simp [hc1]⟩
    simp only [s, h0, he0.2, c, hF2, map_zero, exp_zero]
    simp
  have hsec : ∀ g, c g ∈ V → c (s (c g)) = c g := fun g hg => by
    have htl : ∀ j : Fin m, c (s (c g)) j.succ = c g j.succ := fun j => by
      show R (F (e.symm (tail (c g)))) 0 j.succ = _
      rw [hF2]
      exact congrFun (e.right_inv hg.1) j
    funext i
    induction i using Fin.cases with
    | succ j => exact htl j
    | zero =>
      have h1 := hnorm (s (c g))
      have h2 := hnorm g
      simp only [dotProduct, Fin.sum_univ_succ, htl] at h1 h2
      nlinarith [hg.2.1, hg.2.2]
  let r₀ : G → K := fun g => Function.invFun ι (g * (s (c g))⁻¹)
  have hr₀ : ∀ g, c g ∈ V → ι (r₀ g) = g * (s (c g))⁻¹ := fun g hg => by
    refine Function.invFun_eq (MonoidHom.mem_range.1 (hrange _ ?_))
    have hinv : R (s (c g))⁻¹ = (R (s (c g)))ᵀ := by
      exact congrArg Subtype.val (map_inv ρ (s (c g)))
    show R (g * (s (c g))⁻¹) 0 0 = 1
    rw [map_mul, hinv, Matrix.mul_apply]
    simp only [Matrix.transpose_apply]
    show c g ⬝ᵥ c (s (c g)) = 1
    rw [hsec g hg, hnorm]
  let d : (Fin (m + 1) → ℝ) → ℝ := fun v => Metric.infDist v Vᶜ
  have hVne : (Vᶜ).Nonempty := ⟨0, fun h => lt_irrefl (0 : ℝ) h.2.2⟩
  have hd : ∀ v, d v ≠ 0 ↔ v ∈ V := fun v => by
    rw [← not_iff_not, not_not]
    exact (hV.isClosed_compl.mem_iff_infDist_zero hVne).symm
  obtain ⟨t, ht⟩ := isCompact_univ.elim_finite_subcover (fun a : G => {g | c (g * a⁻¹) ∈ V})
    (fun a => hV.preimage (hc.comp (continuous_id.mul continuous_const)))
    fun g _ => mem_iUnion.2 ⟨g, by show c (g * g⁻¹) ∈ V; rwa [mul_inv_cancel]⟩
  let a : Fin t.card → G := fun i => (t.equivFin.symm i).1
  let u : Fin t.card → G → ℝ := fun i g => d (c (g * (a i)⁻¹))
  have hu0 : ∀ i g, 0 ≤ u i g := fun _ _ => Metric.infDist_nonneg
  have huc : ∀ i, Continuous (u i) := fun i =>
    (Metric.continuous_infDist_pt _).comp (hc.comp (continuous_id.mul continuous_const))
  have hpos : ∀ g, 0 < ∑ i, u i g := fun g => by
    obtain ⟨b, hb, hg⟩ := mem_iUnion₂.1 (ht (mem_univ g))
    refine Finset.sum_pos' (fun i _ => hu0 i g) ⟨t.equivFin ⟨b, hb⟩, Finset.mem_univ _, ?_⟩
    refine lt_of_le_of_ne (hu0 _ _) (Ne.symm ?_)
    simpa [u, a] using (hd _).2 hg
  have huι : ∀ i k g, u i (ι k * g) = u i g := fun i k g => by
    simp only [u, mul_assoc, hcι]
  refine exists_map_of_shares ι (fun i g => u i g / ∑ j, u j g)
    (fun i g => r₀ (g * (a i)⁻¹))
    (fun i => (huc i).div (continuous_finsetSum _ fun j _ => huc j) fun g => (hpos g).ne')
    (fun i g => div_nonneg (hu0 i g) (hpos g).le)
    (fun g => by rw [← Finset.sum_div, div_self (hpos g).ne'])
    (fun i k g => by simp only [huι]) (fun i => ?_) (fun i k g hg => ?_)
  · have hmem : ∀ g, u i g / ∑ j, u j g ≠ 0 → c (g * (a i)⁻¹) ∈ V := fun g hg =>
      (hd _).1 (div_ne_zero_iff.1 hg).1
    refine (hι.isClosedEmbedding hιi).isEmbedding.isInducing.continuousOn_iff.2 ?_
    have hmc : Continuous fun g => g * (a i)⁻¹ := continuous_id.mul continuous_const
    refine ContinuousOn.congr (f := fun g => g * (a i)⁻¹ * (s (c (g * (a i)⁻¹)))⁻¹) ?_
      fun g hg => hr₀ _ (hmem g hg)
    exact hmc.continuousOn.mul
      ((hsc.comp (hc.comp hmc).continuousOn fun g hg => (hmem g hg).1).inv)
  · have hv : c (g * (a i)⁻¹) ∈ V := (hd _).1 (div_ne_zero_iff.1 hg).1
    have hv' : c (ι k * g * (a i)⁻¹) ∈ V := by rwa [mul_assoc, hcι]
    refine hιi ?_
    rw [map_mul, hr₀ _ hv, hr₀ _ hv', mul_assoc (ι k) g, hcι, mul_assoc]

end MilnorJoin

namespace SymmetryType.Stabilization

variable {n : ℕ} {H : Type*} [Group H] [TopologicalSpace H] {S : SymmetryType n H}
  (T : S.Stabilization) (k : ℕ)

/-- The groups `H_m` of a stabilization are Hausdorff: they have faithful representations. -/
theorem t2Space_group : T2Space (T.group k) := by
  obtain ⟨_, f, hfc, hfi⟩ := T.exists_faithful k
  exact T2Space.of_injective_continuous (f := Units.val ∘ f)
    (Units.val_injective.comp hfi) (Units.continuous_val.comp hfc)

/-- The extended symmetry groups are Hausdorff. -/
theorem t2Space_extendedGroup : T2Space (T.extendedGroup k) :=
  haveI := T.t2Space_group (k + 3)
  T2Space.of_injective_continuous (T.extendedFst_injective k) (T.continuous_extendedFst k)

/-- Some map `E Ĥ_{m+1} → E Ĥ_m` of universal bundles is equivariant along `î_m`, for
`m = n + k`. -/
theorem exists_joinRetraction :
    ∃ r : C(MilnorJoin.Point (T.extendedGroup (k + 1)), MilnorJoin.Point (T.extendedGroup k)),
      ∀ γ x, r (T.extendedIncl k γ • x) = γ • r x := by
  obtain ⟨N, f, hfc, hfi⟩ := T.exists_faithful (k + 1 + 3)
  have := T.t2Space_extendedGroup (k + 1)
  refine MilnorJoin.exists_map_of_stabilizer
    (f := (Units.coeHom (Matrix (Fin N) (Fin N) ℂ)).comp (f.comp (T.extendedFst (k + 1))))
    (Units.continuous_val.comp (hfc.comp (T.continuous_extendedFst (k + 1))))
    (fun a b h => T.extendedFst_injective (k + 1) (hfi (Units.ext h)))
    (ρ := (MonoidHom.snd ℤˣ (orthogonalGroup (Fin (n + k + 1)) ℝ)).comp (T.extendedHom (k + 1)))
    (continuous_snd.comp (T.continuous_extendedHom (k + 1)))
    (fun A _ => T.exists_extendedHom_snd_eq (k + 1) A) (T.continuous_extendedIncl k)
    (T.extendedIncl_injective k) (fun γ => ?_) (T.mem_range_extendedIncl k)
  funext i
  show succDiag _ 0 i = _
  induction i using Fin.cases with
  | zero => simp
  | succ j => simp [Fin.succ_ne_zero]

end SymmetryType.Stabilization
