/-
Fields glued along the necks of a cut manifold, up to positive factors.
-/
import Canon.Lemmas.SeibergWitten.ConjugationHomologous
import Canon.Lemmas.SeibergWitten.Cylinder.EndDegree.RelativeDegree
import Canon.Lemmas.SeibergWitten.TorsionSide.Instance.Cap.GluedField

/-!
# Glued fields as representatives

A field glued from fields of the pieces has their directions on the pieces and the direction of
the field of the necks on the collars of the seams, so it is determined up to a positive factor.
Hence it may be replaced by the field of its direction, and two glued fields from tuples which
differ in one piece can be made equal outside a compact part of that piece.  So a map of the
structures which changes in a known way with every piece is additive in the pieces.

## Main definitions

* `SeibergWitten.TorsionSide.TorusCut.Neck.IsGluedField`: glued fields.

## Main results

* `SeibergWitten.TorsionSide.TorusCut.Neck.IsGluedField.exists_normalised`: the representative.
* `SeibergWitten.TorsionSide.TorusCut.Neck.IsGluedField.direction_eq_of_eq`: where glued fields
  have one direction.
* `SeibergWitten.TorsionSide.TorusCut.Neck.sub_eq_sum_of_update`: additivity in the pieces.
-/

open scoped Manifold ContDiff Matrix
open Set Function Module Manifold

noncomputable section

namespace SeibergWitten.TorsionSide.TorusCut.Neck

open Cylinder

variable {M : TorusManifold} {ι : Type} {P : ι → TorusManifold} {C : TorusCut M P}
  {n : ι → ℕ} {b : ∀ a, Basis (Fin (n a)) ℤ (P a).H} {d : ∀ a, (P a).Data (b a)} {r : ℝ}
  {N : C.Neck d}

/-- A field glued from fields of the pieces which have the directions of the data beyond height
one: it has their directions on the pieces and that of the field of the necks on the collars. -/
structure IsGluedField (N : C.Neck d) (w : ∀ a, (P a).Field) (v : M.Field) : Prop where
  /-- It is smooth. -/
  contMDiff : ContMDiff (𝓡 3) (𝓡 3).tangent ∞
    fun x => (⟨x, v x⟩ : TangentBundle (𝓡 3) M.carrier)
  /-- It has no zeros. -/
  ne_zero : ∀ x, v x ≠ 0
  /-- Its direction on the collars. -/
  direction_seamRegion : ∀ x ∈ C.seamRegion d 1,
    direction N.isFrame v x = direction N.isFrame N.field x
  /-- Its directions on the pieces. -/
  direction_pushed : ∀ a z,
    direction N.isFrame v (C.pushed d a z) = direction (N.isFrame_piece a) (w a) z
  /-- The fields of the pieces are fields of the data. -/
  isEndField : ∀ a, IsEndField (d a).isFrame (d a).endField (w a)
  /-- They have the directions of the data beyond height one. -/
  direction_end : ∀ a z, 1 < (d a).exhaustion z →
    direction (d a).isFrame (w a) z = direction (d a).isFrame (d a).endField z

namespace IsGluedField

variable {w w' : ∀ a, (P a).Field} {v v' : M.Field}

/-- A glued field is a relative field. -/
theorem isRelative (hv : N.IsGluedField w v) :
    SmoothEulerStructure.IsRelativeVectorField (𝓡 3) v :=
  isRelativeVectorField_of_contMDiff hv.contMDiff hv.ne_zero

/-- **The representative** is the combination of the frame by the direction. -/
theorem exists_normalised (hv : N.IsGluedField w v) :
    ∃ (u : M.Field) (hu : N.IsGluedField w u),
      (∀ x, (u x : EuclideanSpace ℝ (Fin 3)) =
        ∑ i, direction N.isFrame v x i • (N.frame i x : EuclideanSpace ℝ (Fin 3))) ∧
      SmoothEulerStructure.mk u hu.isRelative = SmoothEulerStructure.mk v hv.isRelative := by
  set u : M.Field := fun x => ∑ i, direction N.isFrame v x i • N.frame i x
  have hdir : ∀ x, direction N.isFrame u x = direction N.isFrame v x := fun x =>
    direction_sum_direction_smul N.isFrame N.isFrame v x rfl
  have hus : ContMDiff (𝓡 3) (𝓡 3).tangent ∞
      fun x => (⟨x, u x⟩ : TangentBundle (𝓡 3) M.carrier) :=
    ContMDiff.sum_section fun i _ =>
      ((contMDiff_pi_space.1 (SeibergWitten.contMDiff_direction N.isFrame v hv.contMDiff
        hv.ne_zero)) i).smul_section fun x =>
          (N.isFrame.contMDiffOn i).contMDiffAt Filter.univ_mem
  set k : M.carrier → ℝ := fun x => (Real.sqrt (∑ j, N.isFrame.coeff j x (v x) ^ 2))⁻¹
  have hk : ∀ x, 0 < k x := fun x => inv_pos.2 (Real.sqrt_pos.2
    (lt_of_le_of_ne (Finset.sum_nonneg fun j _ => sq_nonneg _)
      (sum_sq_coeff_ne_zero N.isFrame (hv.ne_zero x)).symm))
  have huv : ∀ x, u x = k x • v x := fun x => by
    conv_rhs => rw [N.isFrame.coeff_sum_eq v (mem_univ x), Finset.smul_sum]
    exact Finset.sum_congr rfl fun i _ => by simp [k, direction, smul_smul]
  have hu0 : ∀ x, u x ≠ 0 := fun x => by
    rw [huv]
    exact smul_ne_zero (hk x).ne' (hv.ne_zero x)
  refine ⟨u, ⟨hus, hu0, fun x hx => (hdir x).trans (hv.direction_seamRegion x hx),
    fun a z => (hdir _).trans (hv.direction_pushed a z), hv.isEndField, hv.direction_end⟩,
    fun x => rfl, Quotient.sound ?_⟩
  refine fun _ => ⟨fun t x => (1 - t) • u x + t • v x, ContinuousOn.mono ?_
    (prod_mono_right (subset_univ _)), fun t ht x _ => ⟨?_, fun hx => absurd hx
      (by simp [ModelWithCorners.Boundaryless.boundary_eq_empty])⟩,
    fun x _ => ⟨by simp, by simp⟩⟩
  · exact (continuous_tangent_smul_add_smul (hus.continuous.comp continuous_snd)
      (hv.contMDiff.continuous.comp continuous_snd) (a := fun p : ℝ × M.carrier => 1 - p.1)
      (b := fun p : ℝ × M.carrier => p.1) (continuous_const.sub continuous_fst)
      continuous_fst).continuousOn
  · show (1 - t) • u x + t • v x ≠ 0
    rw [huv, smul_smul, ← add_smul, smul_ne_zero_iff]
    refine ⟨?_, hv.ne_zero x⟩
    rcases ht.2.eq_or_lt with rfl | h1
    · norm_num
    · nlinarith [ht.1, mul_pos (sub_pos.2 h1) (hk x)]

/-- **Where two glued fields have one direction**: off the images of the parts below height one
of the pieces where the tuples differ. -/
theorem direction_eq_of_eq (hv : N.IsGluedField w v) (hv' : N.IsGluedField w' v') (x : M.carrier)
    (h : ∀ a z, C.pushed d a z = x → (d a).exhaustion z ≤ 1 → w a = w' a) :
    direction N.isFrame v x = direction N.isFrame v' x := by
  by_cases hx : x ∈ C.seamRegion d 1
  · rw [hv.direction_seamRegion x hx, hv'.direction_seamRegion x hx]
  obtain ⟨a, z, rfl⟩ := exists_pushed_eq_of_notMem hx
  rw [hv.direction_pushed, hv'.direction_pushed]
  rcases le_or_gt ((d a).exhaustion z) 1 with hz | hz
  · rw [h a z rfl hz]
  · rw [direction_eq_mulVec (d a).isFrame (N.isFrame_piece a) (N.frameMatrix_mul_transpose a z),
      direction_eq_mulVec (d a).isFrame (N.isFrame_piece a) (N.frameMatrix_mul_transpose a z),
      hv.direction_end a z hz, hv'.direction_end a z hz]

/-- **Fields glued from one tuple have one structure.** -/
theorem mk_eq_mk (hv : N.IsGluedField w v) (hv' : N.IsGluedField w v') :
    SmoothEulerStructure.mk v hv.isRelative = SmoothEulerStructure.mk v' hv'.isRelative := by
  obtain ⟨u, hu, hue, hum⟩ := hv.exists_normalised
  obtain ⟨u', hu', hue', hum'⟩ := hv'.exists_normalised
  rw [← hum, ← hum']
  have : u = u' := funext fun x => by
    refine (hue x).trans (Eq.trans ?_ (hue' x).symm)
    rw [hv.direction_eq_of_eq hv' x fun a _ _ _ => rfl]
  subst this
  rfl

end IsGluedField

variable [Fintype ι]

/-- **A map of the structures is additive in the pieces** when it changes by a map of the fields
of a piece when that piece alone changes. -/
theorem sub_eq_sum_of_update (h : C.IsMatched d r) {A : Type*} [AddCommGroup A]
    (D : SmoothEulerStructure (𝓡 3) M.carrier → A) (cls : ∀ a, (P a).Field → A)
    (hstep : ∀ (a : ι) (w w' : ∀ a, (P a).Field) (v v' : M.Field) (hv : N.IsGluedField w v)
      (hv' : N.IsGluedField w' v'), (∀ c, c ≠ a → w c = w' c) →
        D (SmoothEulerStructure.mk v hv.isRelative) -
          D (SmoothEulerStructure.mk v' hv'.isRelative) = cls a (w a) - cls a (w' a))
    {w w' : ∀ a, (P a).Field} {v v' : M.Field} (hv : N.IsGluedField w v)
    (hv' : N.IsGluedField w' v') :
    D (SmoothEulerStructure.mk v hv.isRelative) - D (SmoothEulerStructure.mk v' hv'.isRelative) =
      ∑ a, (cls a (w a) - cls a (w' a)) := by
  classical
  suffices H : ∀ (s : Finset ι) (w : ∀ a, (P a).Field) (v : M.Field)
      (hv : N.IsGluedField w v), (∀ a, a ∉ s → w a = w' a) →
      D (SmoothEulerStructure.mk v hv.isRelative) -
          D (SmoothEulerStructure.mk v' hv'.isRelative) =
        ∑ a ∈ s, (cls a (w a) - cls a (w' a)) from
    H Finset.univ w v hv fun a ha => absurd (Finset.mem_univ a) ha
  intro s
  induction s using Finset.induction_on with
  | empty =>
    intro w v hv hw
    obtain rfl : w = w' := funext fun a => hw a (Finset.notMem_empty a)
    rw [hv.mk_eq_mk hv', sub_self, Finset.sum_empty]
  | insert a s ha ih =>
    intro w v hv hw
    have hwe : ∀ c, IsEndField (d c).isFrame (d c).endField (update w a (w' a) c) ∧
        ∀ z, 1 < (d c).exhaustion z → direction (d c).isFrame (update w a (w' a) c) z =
          direction (d c).isFrame (d c).endField z := fun c => by
      rcases eq_or_ne c a with rfl | hc
      · rw [update_self]
        exact ⟨hv'.isEndField c, hv'.direction_end c⟩
      · rw [update_of_ne hc]
        exact ⟨hv.isEndField c, hv.direction_end c⟩
    obtain ⟨u, hu, hu0, huU, hup⟩ := N.exists_gluedField h (update w a (w' a))
      (fun c => (hwe c).1) fun c => (hwe c).2
    have hug : N.IsGluedField (update w a (w' a)) u :=
      ⟨hu, hu0, huU, hup, fun c => (hwe c).1, fun c => (hwe c).2⟩
    have h1 := hstep a w _ v u hv hug fun c hc => (update_of_ne hc _ _).symm
    have h2 := ih _ u hug fun c hc => by
      rcases eq_or_ne c a with rfl | hca
      · rw [update_self]
      · rw [update_of_ne hca]
        exact hw c fun hm => (Finset.mem_insert.1 hm).elim hca hc
    rw [Finset.sum_insert ha, ← sub_add_sub_cancel _ (D (SmoothEulerStructure.mk u hug.isRelative)),
      h1, h2, update_self]
    refine congrArg (_ + ·) (Finset.sum_congr rfl fun c hc => ?_)
    rw [update_of_ne (ne_of_mem_of_not_mem hc ha)]

end SeibergWitten.TorsionSide.TorusCut.Neck

end
