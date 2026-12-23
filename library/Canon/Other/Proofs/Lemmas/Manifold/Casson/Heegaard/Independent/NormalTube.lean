import Canon.Other.Proofs.Lemmas.Manifold.Casson.Heegaard.Independent.System
import Canon.Other.Proofs.Lemmas.Manifold.Casson.Heegaard.Transverse.Flow
import Canon.Other.Proofs.Lemmas.CharacterVariety.SUTwo.Deformation
import Mathlib.Analysis.Calculus.ContDiff.RCLike

/-!
# The normals leave the representations of the surface

Moved along a small normal, a representation of the surface no longer satisfies the relation: the
relator then moves by the Gram matrix of its differential, which is invertible, and this holds
uniformly near a compact set of irreducible representations.

## Main results

* `Canon.CassonHeegaard.exists_pos_forall_relatorValue_normal`
-/

noncomputable section

open Matrix Set Filter Topology
open scoped ContDiff Matrix.Norms.Operator

namespace Canon.CassonHeegaard

open CharacterVariety (nearOne nearOne_zero contDiffAt_nearOne fderiv_nearOne_zero toCoords)
open Transverse (relatorMatrix relatorMatrix_entries contDiff_relatorMatrix relatorExtension
  contDiff_relatorExtension relatorExtension_entries contDiff_toCoords Entries continuous_entries)

variable {g : ℕ}

/-- Minus the normal with given coordinates, in the member `j`, from the entries of the tuple. -/
def normalShift (q : Entries g × (Fin 3 → ℝ)) (j : Fin g × Fin 2) : Fin 3 → ℝ :=
  fun m => -((relatorMatrix q.1)ᵀ *ᵥ q.2) (j, m)

theorem contDiff_normalShift (j : Fin g × Fin 2) :
    ContDiff ℝ ∞ fun q : Entries g × (Fin 3 → ℝ) => normalShift q j := by
  refine contDiff_pi.2 fun m => ?_
  simp only [normalShift, mulVec, dotProduct, transpose_apply]
  exact (ContDiff.sum fun l _ => ((contDiff_relatorMatrix l (j, m)).comp contDiff_fst).mul
    ((contDiff_apply ℝ ℝ l).comp contDiff_snd)).neg

/-- The relator, in coordinates, of a tuple moved along a normal. -/
def normalRelator (q : Entries g × (Fin 3 → ℝ)) : Fin 3 → ℝ :=
  toCoords (Matrix.of (relatorExtension g fun j r c =>
    (Matrix.of (q.1 j) * (nearOne (normalShift q j) : Matrix (Fin 2) (Fin 2) ℂ)) r c))

theorem normalRelator_entries (y : SUTwoTuple (Fin g × Fin 2)) (v : Fin 3 → ℝ) :
    normalRelator (entries y, v) = toCoords ((relatorValue fun j => y j * nearOne fun m =>
      -((relatorDifferential y)ᵀ *ᵥ v) (j, m) : SUTwoGroup) : Matrix (Fin 2) (Fin 2) ℂ) := by
  rw [normalRelator, ← relatorExtension_entries]
  refine congrArg (fun e => toCoords (Matrix.of (relatorExtension g e))) (funext fun j => ?_)
  have hs : normalShift (entries y, v) j = fun m => -((relatorDifferential y)ᵀ *ᵥ v) (j, m) :=
    funext fun m => by rw [normalShift, relatorMatrix_entries]
  rw [hs]
  funext r c
  change _ = ((y j * nearOne fun m => -((relatorDifferential y)ᵀ *ᵥ v) (j, m) : SUTwoGroup) :
    Matrix (Fin 2) (Fin 2) ℂ) r c
  generalize nearOne (fun m => -((relatorDifferential y)ᵀ *ᵥ v) (j, m)) = b
  rw [coe_mul]
  rfl

theorem contDiffAt_normalRelator (y : SUTwoTuple (Fin g × Fin 2)) :
    ContDiffAt ℝ ∞ normalRelator (entries y, (0 : Fin 3 → ℝ)) := by
  have hM : ContDiffAt ℝ ∞ (fun q : Entries g × (Fin 3 → ℝ) => fun (j : Fin g × Fin 2) r c =>
      (Matrix.of (q.1 j) * (nearOne (normalShift q j) : Matrix (Fin 2) (Fin 2) ℂ)) r c)
      (entries y, (0 : Fin 3 → ℝ)) := by
    refine contDiffAt_pi.2 fun j => contDiffAt_pi.2 fun r => contDiffAt_pi.2 fun c => ?_
    have hn : ContDiffAt ℝ ∞ (fun q : Entries g × (Fin 3 → ℝ) =>
        (nearOne (normalShift q j) : Matrix (Fin 2) (Fin 2) ℂ)) (entries y, (0 : Fin 3 → ℝ)) :=
      (contDiffAt_nearOne (s := normalShift (entries y, (0 : Fin 3 → ℝ)) j)
        (by simp [normalShift])).comp (x := (entries y, (0 : Fin 3 → ℝ)))
        (f := fun q => normalShift q j) (contDiff_normalShift j).contDiffAt
    simp only [Matrix.mul_apply, of_apply]
    refine ContDiffAt.sum fun l _ => ContDiffAt.mul ?_ ?_
    · exact (contDiff_pi.1 (contDiff_pi.1 ((contDiff_apply ℝ (Fin 2 → Fin 2 → ℂ) j).comp
        contDiff_fst) r) l).contDiffAt
    · exact (CharacterVariety.contDiffAt_matrix_iff.1 hn) l c
  exact (contDiff_pi.2 fun l => contDiff_toCoords (fun r c =>
    contDiff_pi.1 (contDiff_pi.1 contDiff_relatorExtension r) c) l).contDiffAt.comp _ hM

/-- Where the relation holds the derivative of the relator along the normals is minus the Gram
matrix of its differential. -/
theorem fderiv_normalRelator_normal {y : SUTwoTuple (Fin g × Fin 2)} (hy : relatorValue y = 1)
    (v : Fin 3 → ℝ) :
    fderiv ℝ normalRelator (entries y, (0 : Fin 3 → ℝ)) (0, v) =
      -((relatorDifferential y * (relatorDifferential y)ᵀ) *ᵥ v) := by
  set a : Fin g × Fin 2 → Fin 3 → ℝ := fun j m => -((relatorDifferential y)ᵀ *ᵥ v) (j, m) with ha
  let c : ℝ → SUTwoTuple (Fin g × Fin 2) := fun t j => y j * nearOne (t • a j)
  have hc0 : c 0 = y := by
    funext j
    simp [c, nearOne_zero]
  have hn : ∀ j, HasTangent (fun t => nearOne (t • a j)) (CharacterVariety.ofCoords (a j)) := by
    intro j r s
    have hd := (CharacterVariety.entryCLM r s).hasFDerivAt.comp (0 : Fin 3 → ℝ)
      ((contDiffAt_nearOne (s := (0 : Fin 3 → ℝ)) (by simp)).differentiableAt
        (by simp)).hasFDerivAt
    have := hd.comp_hasDerivAt_of_eq (0 : ℝ) ((hasDerivAt_id (0 : ℝ)).smul_const (a j)) (by simp)
    simp only [Function.comp_def, id_eq, one_smul] at this
    exact this.congr_deriv (congrArg (fun M : Matrix (Fin 2) (Fin 2) ℂ => M r s)
      (fderiv_nearOne_zero (a j)))
  have hv : ∀ j, HasVelocity (fun t => c t j) (a j) := fun j => by
    simpa [HasVelocity, c, nearOne_zero] using (hasTangent_const (y j)).mul (hn j)
  have hvel : velocity c = fun p => a p.1 p.2 :=
    funext fun p => HasVelocity.velocity_apply hv p.1 p.2
  have hc : HasTangents c := fun j => ⟨_, hv j⟩
  obtain ⟨E, hE⟩ := hasTangents_wordMap (fun _ : Unit => SurfaceWord.orientableWord g) hc ()
  have h1 := velocity_wordMap (fun _ : Unit => SurfaceWord.orientableWord g) hc0 hc
  have hE0 : ∀ m, toCoords E m = (relatorDifferential y *ᵥ velocity c) m := fun m => by
    refine Eq.trans ?_ (congrFun h1 ((), m))
    rw [velocity_eq (c := fun t => wordMap (fun _ : Unit => SurfaceWord.orientableWord g) (c t))
      (D := fun _ => E) (fun _ => hE) () m, show wordMap (fun _ : Unit =>
        SurfaceWord.orientableWord g) (c 0) () = 1 from hc0.symm ▸ hy]
    simp
  have hQ : HasDerivAt (fun t : ℝ => normalRelator (entries y, t • v)) (toCoords E) 0 := by
    have e : (fun t : ℝ => normalRelator (entries y, t • v)) = fun t => toCoords
        (Matrix.of fun r s => (relatorValue (c t) : Matrix (Fin 2) (Fin 2) ℂ) r s) :=
      funext fun t => by
        rw [normalRelator_entries]
        refine congrArg (fun x : SUTwoTuple (Fin g × Fin 2) =>
          toCoords ((relatorValue x : SUTwoGroup) : Matrix (Fin 2) (Fin 2) ℂ))
          (funext fun j => congrArg (y j * nearOne ·) (funext fun m => ?_))
        simp [ha, mulVec_smul]
    rw [e]
    let T : (Fin 2 → Fin 2 → ℂ) →ₗ[ℝ] Fin 3 → ℝ :=
      { toFun := fun M => toCoords (Matrix.of M)
        map_add' := fun M M' => by rw [← Matrix.of_add_of, map_add]
        map_smul' := fun r M => by rw [← Matrix.smul_of, map_smul, RingHom.id_apply] }
    exact T.toContinuousLinearMap.hasFDerivAt.comp_hasDerivAt (0 : ℝ)
      (hasDerivAt_pi.2 fun r => hasDerivAt_pi.2 fun s => hE r s)
  have hcurve : HasDerivAt (fun t : ℝ => ((entries y, t • v) : Entries g × (Fin 3 → ℝ))) (0, v) 0 :=
    (hasDerivAt_const _ _).prodMk (by simpa using (hasDerivAt_id (0 : ℝ)).smul_const v)
  have hd := ((contDiffAt_normalRelator y).differentiableAt (by simp)).hasFDerivAt
    |>.comp_hasDerivAt_of_eq (0 : ℝ) hcurve (by simp)
  rw [hd.unique hQ]
  funext m
  rw [hE0, hvel, ← Matrix.mulVec_mulVec, show (fun p => a p.1 p.2) =
    -((relatorDifferential y)ᵀ *ᵥ v) from rfl, Matrix.mulVec_neg]

/-- Near an irreducible representation only the zero normal keeps the relator. -/
theorem eventually_normal_eq_zero {y : SUTwoTuple (Fin g × Fin 2)}
    (hirr : IsIrreducibleTuple y) (hy : relatorValue y = 1) :
    ∀ᶠ q in 𝓝 ((0 : Fin 3 → ℝ), y),
      normalRelator (entries q.2, q.1) = normalRelator (entries q.2, 0) → q.1 = 0 := by
  set L := fderiv ℝ normalRelator (entries y, (0 : Fin 3 → ℝ))
  let B : (Fin 3 → ℝ) →ₗ[ℝ] Fin 3 → ℝ :=
    L.toLinearMap ∘ₗ LinearMap.inr ℝ (Entries g) (Fin 3 → ℝ)
  have hB : ∀ v, B v = -((relatorDifferential y * (relatorDifferential y)ᵀ) *ᵥ v) :=
    fderiv_normalRelator_normal hy
  have hker : LinearMap.ker B = ⊥ := LinearMap.ker_eq_bot.2 fun v w h => by
    rw [hB, hB, neg_inj] at h
    exact (Matrix.mulVec_injective_iff_isUnit.2 ((Matrix.isUnit_iff_isUnit_det _).2
      (isUnit_det_relatorDifferential_gram hirr))) h
  obtain ⟨K, hK0, hK⟩ := LinearMap.exists_antilipschitzWith B hker
  have hK' : (0 : ℝ) < K := hK0
  have hs := ((contDiffAt_normalRelator y).hasStrictFDerivAt (by simp)).isLittleO.def
    (show (0 : ℝ) < 1 / (2 * K) by positivity)
  have ht : Tendsto (fun q : (Fin 3 → ℝ) × SUTwoTuple (Fin g × Fin 2) =>
      ((entries q.2, q.1), (entries q.2, (0 : Fin 3 → ℝ)))) (𝓝 (0, y))
      (𝓝 ((entries y, 0), (entries y, 0))) :=
    Continuous.tendsto (((continuous_entries.comp continuous_snd).prodMk continuous_fst).prodMk
      ((continuous_entries.comp continuous_snd).prodMk continuous_const)) (0, y)
  filter_upwards [ht.eventually hs] with ⟨v, x⟩ hv he
  simp only at hv he ⊢
  rw [he, sub_self, zero_sub, norm_neg, Prod.mk_sub_mk, sub_self, sub_zero] at hv
  have h1 : ‖B v‖ ≤ 1 / (2 * K) * ‖v‖ := by
    rw [Prod.norm_mk, norm_zero, max_eq_right (norm_nonneg v)] at hv
    exact hv
  have h2 : ‖v‖ ≤ K * ‖B v‖ := by simpa using hK.le_mul_dist v 0
  refine norm_eq_zero.1 (le_antisymm ?_ (norm_nonneg v))
  have h3 : K * ‖B v‖ ≤ ‖v‖ / 2 := (mul_le_mul_of_nonneg_left h1 hK'.le).trans_eq (by field_simp)
  linarith

/-- Near a compact set of irreducible tuples only the zero normal keeps the relator. -/
theorem exists_pos_forall_relatorValue_normal {L : Set (SUTwoTuple (Fin g × Fin 2))}
    (hL : IsCompact L) (hirr : ∀ y ∈ L, IsIrreducibleTuple y) :
    ∃ δ > 0, ∀ y ∈ L, ∀ v : Fin 3 → ℝ, ‖v‖ ≤ δ →
      (∀ j, ∑ m, (((relatorDifferential y)ᵀ *ᵥ v) (j, m)) ^ 2 < 1) ∧
      (relatorValue y = 1 → relatorValue (fun j => y j * CharacterVariety.nearOne fun m =>
          -((relatorDifferential y)ᵀ *ᵥ v) (j, m)) = 1 → v = 0) := by
  have hclosed : IsClosed {y : SUTwoTuple (Fin g × Fin 2) | relatorValue y = 1} :=
    isClosed_eq (continuous_lift_apply _) continuous_const
  have h1 : ∀ᶠ v in 𝓝 (0 : Fin 3 → ℝ), ∀ y ∈ L,
      ∀ j, ∑ m, (((relatorDifferential y)ᵀ *ᵥ v) (j, m)) ^ 2 < 1 := by
    refine hL.eventually_forall_of_forall_eventually fun y _ => eventually_all.2 fun j => ?_
    have hm : ∀ m, Continuous fun p : Entries g × (Fin 3 → ℝ) => normalShift p j m := fun m =>
      (contDiff_pi.1 (contDiff_normalShift j) m).continuous
    have hp : Continuous fun q : (Fin 3 → ℝ) × SUTwoTuple (Fin g × Fin 2) => (entries q.2, q.1) :=
      (continuous_entries.comp continuous_snd).prodMk continuous_fst
    have hc : Continuous fun q : (Fin 3 → ℝ) × SUTwoTuple (Fin g × Fin 2) =>
        ∑ m, normalShift (entries q.2, q.1) j m ^ 2 :=
      continuous_finsetSum _ fun m _ => ((hm m).comp hp).pow 2
    have := (hc.tendsto' ((0 : Fin 3 → ℝ), y) 0 (by simp [normalShift])).eventually_lt_const one_pos
    filter_upwards [this] with q hq
    simpa [normalShift, relatorMatrix_entries] using hq
  have h2 : ∀ᶠ v in 𝓝 (0 : Fin 3 → ℝ), ∀ y ∈ L ∩ {y | relatorValue y = 1},
      normalRelator (entries y, v) = normalRelator (entries y, 0) → v = 0 :=
    (hL.inter_right hclosed).eventually_forall_of_forall_eventually fun y hy =>
      eventually_normal_eq_zero (hirr y hy.1) hy.2
  obtain ⟨ε, hε, hball⟩ := Metric.eventually_nhds_iff.1 (h1.and h2)
  refine ⟨ε / 2, half_pos hε, fun y hy v hv => ?_⟩
  obtain ⟨hsum, hzero⟩ := hball (show dist v 0 < ε by rw [dist_zero_right]; linarith)
  refine ⟨hsum y hy, fun hy1 hv1 => hzero y ⟨hy, hy1⟩ ?_⟩
  rw [normalRelator_entries, normalRelator_entries, hv1]
  simp [show (fun _ : Fin 3 => (0 : ℝ)) = 0 from rfl, nearOne_zero, hy1]

end Canon.CassonHeegaard

end
