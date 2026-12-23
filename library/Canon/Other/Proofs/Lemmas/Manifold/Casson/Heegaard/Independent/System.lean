import Canon.Other.Proofs.Lemmas.Manifold.Casson.Heegaard.Independent.Coordinates
import Canon.Other.Proofs.Lemmas.Manifold.Casson.Heegaard.Transverse.Fields
import Canon.Other.Proofs.Lemmas.Manifold.Casson.Heegaard.WordDegree.Squash

/-!
# The equation of a meeting of two equivariant maps

Two maps `f`, `h` from the irreducible tuples to the representations of the surface give an
equation in two non-zero tuples of quaternions with directions `u`, `v`, scalars `ρ` and a vector
`μ`: `fⱼ(u) = hⱼ(v) (ρⱼ - nⱼ)`, where `n` is the normal of the representations at `h(v)` with
coordinates `μ`, and the quaternions have norm one. At `ρ = 1`, `μ = 0` its zeros are the
meetings. It commutes with conjugation and is smooth in a smooth family of pairs of maps.

## Main definitions

* `Canon.CassonHeegaard.IsEquivariantFamily`
* `Canon.CassonHeegaard.meetingEquation`

## Main results

* `Canon.CassonHeegaard.IsEquivariantFamily.contDiffOn_meetingEquation`
* `Canon.CassonHeegaard.meetingEquation_systemAct`
-/

noncomputable section

open Matrix Set Quaternion Function
open scoped ContDiff Quaternion

namespace Canon.CassonHeegaard

open CharacterVariety (suTwo_apply)
open Transverse (relatorMatrix relatorMatrix_entries contDiff_relatorMatrix)

variable {g : ℕ}

/-- A smooth family of maps from the irreducible tuples to the representations of the surface
that commute with conjugation, smoothness being that of an extension to tuples of matrices. -/
structure IsEquivariantFamily
    (f : ℝ → SUTwoTuple (Fin g) → SUTwoTuple (Fin g × Fin 2)) : Prop where
  /-- The family extends smoothly. -/
  smooth : ∃ F : ℝ → (Fin g → Fin 2 → Fin 2 → ℂ) → Fin g × Fin 2 → Fin 2 → Fin 2 → ℂ,
    ContDiff ℝ ∞ (uncurry F) ∧ ∀ t u, IsIrreducibleTuple u → F t (entries u) = entries (f t u)
  /-- The values represent the surface irreducibly. -/
  mem : ∀ t u, IsIrreducibleTuple u → f t u ∈ surfaceRepresentations g
  /-- Each member commutes with conjugation. -/
  map_conjugate : ∀ t u, IsIrreducibleTuple u → ∀ k, f t (conjugate k u) = conjugate k (f t u)

theorem entries_eq_quaternionEntries {ι : Type*} (u : SUTwoTuple ι) (i : ι) :
    entries u i = quaternionEntries (toQuaternion (u i)) := by
  ext r c
  exact (quaternionEntries_toQuaternion (u i) r c).symm

/-- The element of `SU(2)` in the direction of a quaternion, and `1` for zero. -/
def ofQuaternion (q : ℍ[ℝ]) : SUTwoGroup :=
  open scoped Classical in
  if h : ∃ A, toQuaternion A = unitize q then h.choose else 1

theorem toQuaternion_ofQuaternion {q : ℍ[ℝ]} (hq : q ≠ 0) :
    toQuaternion (ofQuaternion q) = unitize q := by
  have h := exists_toQuaternion_eq (norm_unitize hq)
  rw [ofQuaternion, dif_pos h]
  exact h.choose_spec

theorem ofQuaternion_toQuaternion (A : SUTwoGroup) : ofQuaternion (toQuaternion A) = A :=
  toQuaternion_injective (by
    rw [toQuaternion_ofQuaternion (toQuaternion_ne_zero A),
      unitize_of_norm_eq_one (norm_toQuaternion A)])

theorem ofQuaternion_conj (k : SUTwoGroup) {q : ℍ[ℝ]} (hq : q ≠ 0) :
    ofQuaternion (toQuaternion k * q * star (toQuaternion k)) = k * ofQuaternion q * k⁻¹ := by
  have hn : ‖toQuaternion k * q * star (toQuaternion k)‖ = ‖q‖ := by
    rw [norm_mul, norm_mul, norm_star, norm_toQuaternion, one_mul, mul_one]
  have hne : toQuaternion k * q * star (toQuaternion k) ≠ 0 :=
    mul_ne_zero (mul_ne_zero (toQuaternion_ne_zero k) hq) (star_ne_zero.2 (toQuaternion_ne_zero k))
  refine toQuaternion_injective ?_
  rw [toQuaternion_ofQuaternion hne, map_mul, map_mul, toQuaternion_inv,
    toQuaternion_ofQuaternion hq, unitize, unitize, hn, mul_smul_comm, smul_mul_assoc]

theorem commute_ofQuaternion_iff {p q : ℍ[ℝ]} (hp : p ≠ 0) (hq : q ≠ 0) :
    Commute (ofQuaternion p) (ofQuaternion q) ↔ p * q = q * p := by
  have hp' : ‖p‖ ≠ 0 := norm_ne_zero_iff.2 hp
  have hq' : ‖q‖ ≠ 0 := norm_ne_zero_iff.2 hq
  rw [commute_iff_eq, ← toQuaternion_injective.eq_iff, map_mul, map_mul,
    toQuaternion_ofQuaternion hp, toQuaternion_ofQuaternion hq, unitize, unitize,
    smul_mul_smul_comm, smul_mul_smul_comm, mul_comm ‖q‖⁻¹]
  exact (smul_right_injective ℍ[ℝ] (mul_ne_zero (inv_ne_zero hp') (inv_ne_zero hq'))).eq_iff

/-- The two tuples of the directions of the quaternions of a vector of unknowns. -/
def directions (z : Unknown g → ℝ) : SUTwoTuple (Fin g) × SUTwoTuple (Fin g) :=
  (fun i => ofQuaternion (member (Sum.inl i) z), fun i => ofQuaternion (member (Sum.inr i) z))

theorem directions_systemAct (k : SUTwoGroup) {z : Unknown g → ℝ} (hz : ∀ i, member i z ≠ 0) :
    directions (systemAct g k *ᵥ z) =
      (conjugate k (directions z).1, conjugate k (directions z).2) := by
  refine Prod.ext (funext fun i => ?_) (funext fun i => ?_) <;>
    simp [directions, conjugate, ofQuaternion_conj k (hz _)]

theorem isIrreducible_directions {z : Unknown g → ℝ} (hz : z ∈ systemDomain g) :
    IsIrreducibleTuple (directions z).1 ∧ IsIrreducibleTuple (directions z).2 := by
  obtain ⟨hne, ⟨i, j, hij⟩, ⟨k, l, hkl⟩⟩ := hz
  exact ⟨(isIrreducibleTuple_iff _).2 ⟨i, j, fun h => hij ((commute_ofQuaternion_iff (hne _)
      (hne _)).1 h)⟩,
    (isIrreducibleTuple_iff _).2 ⟨k, l, fun h => hkl ((commute_ofQuaternion_iff (hne _)
      (hne _)).1 h)⟩⟩

theorem systemDomain_act (k : SUTwoGroup) {z : Unknown g → ℝ} (hz : z ∈ systemDomain g) :
    systemAct g k *ᵥ z ∈ systemDomain g := by
  have h1 : star (toQuaternion k) * toQuaternion k = 1 := by
    rw [← toQuaternion_inv, ← map_mul, inv_mul_cancel, map_one]
  have hmul : ∀ p q : ℍ[ℝ], toQuaternion k * p * star (toQuaternion k) *
      (toQuaternion k * q * star (toQuaternion k)) =
        toQuaternion k * (p * q) * star (toQuaternion k) := fun p q => by
    simp only [mul_assoc]
    rw [← mul_assoc (star (toQuaternion k)) (toQuaternion k), h1, one_mul]
  have hinj : ∀ {p q : ℍ[ℝ]}, toQuaternion k * p * star (toQuaternion k) =
      toQuaternion k * q * star (toQuaternion k) → p = q := fun {p q} h =>
    mul_left_cancel₀ (toQuaternion_ne_zero k)
      (mul_right_cancel₀ (star_ne_zero.2 (toQuaternion_ne_zero k)) h)
  obtain ⟨hne, ⟨i, j, hij⟩, ⟨a, b, hab⟩⟩ := hz
  refine ⟨fun i => ?_, ⟨i, j, ?_⟩, ⟨a, b, ?_⟩⟩
  · rw [member_systemAct]
    exact mul_ne_zero (mul_ne_zero (toQuaternion_ne_zero k) (hne i))
      (star_ne_zero.2 (toQuaternion_ne_zero k))
  · rw [member_systemAct, member_systemAct, hmul, hmul]
    exact fun h => hij (hinj h)
  · rw [member_systemAct, member_systemAct, hmul, hmul]
    exact fun h => hab (hinj h)

theorem isOpen_systemDomain : IsOpen (systemDomain g) := by
  have hc : ∀ i : Fin g ⊕ Fin g, Continuous (member (g := g) i) := fun i =>
    LinearMap.continuous_of_finiteDimensional _
  simp only [systemDomain, ofPred_and, ofPred_forall, ofPred_exists]
  refine ((isOpen_iInter_of_finite fun i => isOpen_ne_fun (hc i) continuous_const).inter
    ((isOpen_iUnion fun i => isOpen_iUnion fun j => ?_).inter
      (isOpen_iUnion fun i => isOpen_iUnion fun j => ?_))) <;>
    exact isOpen_ne_fun ((hc _).mul (hc _)) ((hc _).mul (hc _))

/-- The normal with given coordinates of the representations of the surface at a tuple, as
quaternions. -/
def normalQuaternion (y : SUTwoTuple (Fin g × Fin 2)) (v : Fin 3 → ℝ) (j : Fin g × Fin 2) :
    ℍ[ℝ] :=
  imQuaternion fun m => ((relatorDifferential y)ᵀ *ᵥ v) (j, m)

/-- The equation of a meeting of two maps. -/
def meetingEquation (f h : SUTwoTuple (Fin g) → SUTwoTuple (Fin g × Fin 2))
    (z : Unknown g → ℝ) : Equation g → ℝ :=
  let x := f (directions z).1
  let y := h (directions z).2
  Sum.elim (fun p => quatCoords (toQuaternion (x p.1) - scale z p.1 • toQuaternion (y p.1) +
      toQuaternion (y p.1) * normalQuaternion y (multiplier z) p.1) p.2)
    fun i => normSq (member i z) - 1

theorem imQuaternion_adMatrix (k : SUTwoGroup) (v : Fin 3 → ℝ) :
    imQuaternion (adMatrix k *ᵥ v) =
      toQuaternion k * imQuaternion v * star (toQuaternion k) := by
  rw [← matrixQuaternion_ofCoords, ← matrixQuaternion_ofCoords, adMatrix,
    LinearMap.toMatrix'_mulVec, ofCoords_adCoords, ← coe_inv, ← toQuaternion_inv,
    toQuaternion_apply, toQuaternion_apply,
    matrixQuaternion_mul _ (suTwo_apply k⁻¹).1 (suTwo_apply k⁻¹).2,
    matrixQuaternion_mul _ (by simp [CharacterVariety.ofCoords])
      (by simp [CharacterVariety.ofCoords]; ring)]

theorem normalQuaternion_conjugate (k : SUTwoGroup) (y : SUTwoTuple (Fin g × Fin 2))
    (v : Fin 3 → ℝ) (j : Fin g × Fin 2) :
    normalQuaternion (conjugate k y) (adMatrix k *ᵥ v) j =
      toQuaternion k * normalQuaternion y v j * star (toQuaternion k) := by
  have e : (relatorDifferential (conjugate k y))ᵀ *ᵥ (adMatrix k *ᵥ v) =
      adBlock k *ᵥ ((relatorDifferential y)ᵀ *ᵥ v) := by
    have h := congrArg transpose (relatorDifferential_conjugate k y)
    rw [transpose_mul, transpose_mul, adBlock_transpose, adMatrix_transpose] at h
    calc (relatorDifferential (conjugate k y))ᵀ *ᵥ (adMatrix k *ᵥ v)
        = (adBlock k * (adBlock k⁻¹ * (relatorDifferential (conjugate k y))ᵀ)) *ᵥ
            (adMatrix k *ᵥ v) := by
          rw [← Matrix.mul_assoc, adBlock_mul, mul_inv_cancel, adBlock_one, Matrix.one_mul]
      _ = _ := by
          rw [h, mulVec_mulVec, Matrix.mul_assoc, Matrix.mul_assoc, ← adMatrix_mul, inv_mul_cancel,
            adMatrix_one, Matrix.mul_one, ← mulVec_mulVec]
  rw [normalQuaternion, normalQuaternion, ← imQuaternion_adMatrix, e]
  congr 1
  funext m
  rw [adBlock_mulVec, adMatrix, LinearMap.toMatrix'_mulVec]

/-- The equation commutes with conjugation when the maps do. -/
theorem meetingEquation_systemAct {f h : SUTwoTuple (Fin g) → SUTwoTuple (Fin g × Fin 2)}
    {z : Unknown g → ℝ} (hz : ∀ i, member i z ≠ 0) (k : SUTwoGroup)
    (hf : f (conjugate k (directions z).1) = conjugate k (f (directions z).1))
    (hh : h (conjugate k (directions z).2) = conjugate k (h (directions z).2)) :
    meetingEquation f h (systemAct g k *ᵥ z) = systemEqAct g k *ᵥ meetingEquation f h z := by
  have hn : ∀ q : ℍ[ℝ], normSq (toQuaternion k * q * star (toQuaternion k)) = normSq q :=
      fun q => by
    simp only [map_mul, normSq_eq_norm_mul_self, norm_star, norm_toQuaternion]
    ring
  have h1 : star (toQuaternion k) * toQuaternion k = 1 := by
    rw [← toQuaternion_inv, ← map_mul, inv_mul_cancel, map_one]
  simp only [meetingEquation, directions_systemAct k hz, hf, hh, scale_systemAct,
    multiplier_systemAct, member_systemAct, hn]
  rw [systemEqAct_mulVec k (fun j => toQuaternion (f (directions z).1 j) -
    scale z j • toQuaternion (h (directions z).2 j) + toQuaternion (h (directions z).2 j) *
      normalQuaternion (h (directions z).2) (multiplier z) j)]
  refine congrArg₂ Sum.elim (funext fun p => congrArg (fun q => quatCoords q p.2) ?_) rfl
  rw [normalQuaternion_conjugate]
  simp only [conjugate, map_mul, toQuaternion_inv, mul_add, mul_sub, add_mul, sub_mul,
    mul_smul_comm, smul_mul_assoc, mul_assoc]
  rw [← mul_assoc (star (toQuaternion k)) (toQuaternion k), h1, one_mul]

/-- The smooth map giving the entries of the directions of one of the two tuples. -/
theorem contDiffOn_entries_directions :
    ContDiffOn ℝ ∞ (fun z : Unknown g → ℝ => entries (directions z).1) (systemDomain g) ∧
      ContDiffOn ℝ ∞ (fun z : Unknown g → ℝ => entries (directions z).2) (systemDomain g) := by
  have key : ∀ i : Fin g ⊕ Fin g, ContDiffOn ℝ ∞
      (fun z : Unknown g → ℝ => quaternionEntries (unitize (member i z))) (systemDomain g) :=
    fun i z hz => (quaternionEntries.toContinuousLinearMap.contDiff.contDiffAt.comp z
      ((contDiffAt_unitize (hz.1 i)).comp z
        (member i).toContinuousLinearMap.contDiff.contDiffAt)).contDiffWithinAt
  constructor <;> refine contDiffOn_pi.2 fun i => ?_
  · exact (key (Sum.inl i)).congr fun z hz => by
      rw [entries_eq_quaternionEntries]
      simp [directions, toQuaternion_ofQuaternion (hz.1 _)]
  · exact (key (Sum.inr i)).congr fun z hz => by
      rw [entries_eq_quaternionEntries]
      simp [directions, toQuaternion_ofQuaternion (hz.1 _)]

theorem contDiff_rowQuaternion_entries (j : Fin g × Fin 2) :
    ContDiff ℝ ∞ fun E : Fin g × Fin 2 → Fin 2 → Fin 2 → ℂ =>
      rowQuaternion (E j 0 0, E j 0 1) :=
  rowQuaternion.toContinuousLinearMap.contDiff.comp
    ((contDiff_pi.1 (contDiff_pi.1 (contDiff_apply ℝ (Fin 2 → Fin 2 → ℂ) j) 0) 0).prodMk
      (contDiff_pi.1 (contDiff_pi.1 (contDiff_apply ℝ (Fin 2 → Fin 2 → ℂ) j) 0) 1))

/-- The equation of a smooth family of pairs of maps is smooth. -/
theorem IsEquivariantFamily.contDiffOn_meetingEquation
    {f h : ℝ → SUTwoTuple (Fin g) → SUTwoTuple (Fin g × Fin 2)}
    (hf : IsEquivariantFamily f) (hh : IsEquivariantFamily h) :
    ContDiffOn ℝ ∞ (uncurry fun t => meetingEquation (f t) (h t)) (univ ×ˢ systemDomain g) := by
  obtain ⟨F, hF, hFf⟩ := hf.smooth
  obtain ⟨G, hG, hGh⟩ := hh.smooth
  set D : Set (ℝ × (Unknown g → ℝ)) := univ ×ˢ systemDomain g
  have hx : ContDiffOn ℝ ∞ (fun p : ℝ × (Unknown g → ℝ) => entries (f p.1 (directions p.2).1)) D :=
    (hF.comp_contDiffOn (contDiffOn_fst.prodMk
      (contDiffOn_entries_directions.1.comp contDiffOn_snd fun p hp => hp.2))).congr fun p hp =>
        (hFf p.1 _ (isIrreducible_directions hp.2).1).symm
  have hy : ContDiffOn ℝ ∞ (fun p : ℝ × (Unknown g → ℝ) => entries (h p.1 (directions p.2).2)) D :=
    (hG.comp_contDiffOn (contDiffOn_fst.prodMk
      (contDiffOn_entries_directions.2.comp contDiffOn_snd fun p hp => hp.2))).congr fun p hp =>
        (hGh p.1 _ (isIrreducible_directions hp.2).2).symm
  have hq : ∀ {e : ℝ × (Unknown g → ℝ) → SUTwoTuple (Fin g × Fin 2)},
      ContDiffOn ℝ ∞ (fun p => entries (e p)) D → ∀ j,
        ContDiffOn ℝ ∞ (fun p => toQuaternion (e p j)) D := fun {e} he j =>
    ((contDiff_rowQuaternion_entries j).comp_contDiffOn he).congr fun p _ => rfl
  have hz : ∀ i : Unknown g, ContDiffOn ℝ ∞ (fun p : ℝ × (Unknown g → ℝ) => p.2 i) D := fun i =>
    ((contDiff_apply ℝ ℝ i).comp contDiff_snd).contDiffOn
  have hmu : ContDiffOn ℝ ∞ (fun p : ℝ × (Unknown g → ℝ) => multiplier p.2) D :=
    contDiffOn_pi.2 fun l => hz _
  have hn : ∀ j, ContDiffOn ℝ ∞ (fun p : ℝ × (Unknown g → ℝ) =>
      normalQuaternion (h p.1 (directions p.2).2) (multiplier p.2) j) D := fun j => by
    refine imQuaternion.toContinuousLinearMap.contDiff.comp_contDiffOn (contDiffOn_pi.2 fun m => ?_)
    simp only [mulVec, dotProduct, transpose_apply, ← relatorMatrix_entries]
    exact ContDiffOn.sum fun l _ =>
      ((contDiff_relatorMatrix l (j, m)).comp_contDiffOn hy).mul (contDiffOn_pi.1 hmu l)
  refine contDiffOn_pi.2 fun i => ?_
  rcases i with ⟨j, r⟩ | i
  · exact (contDiff_apply ℝ ℝ r).comp_contDiffOn
      (quatCoords.toLinearMap.toContinuousLinearMap.contDiff.comp_contDiffOn
        (((hq hx j).sub ((hz _).smul (hq hy j))).add ((hq hy j).mul (hn j))))
  · exact ((contDiff_norm_sq ℝ).comp_contDiffOn
      ((member i).toContinuousLinearMap.contDiff.comp_contDiffOn contDiffOn_snd)).congr
        (fun p _ => by simp [normSq_eq_norm_mul_self, sq]) |>.sub contDiffOn_const

end Canon.CassonHeegaard

end
