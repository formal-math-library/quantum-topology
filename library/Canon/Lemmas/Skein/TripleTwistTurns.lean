/-
Full turns and tilts of the bands of the three strips of the full twist.
-/
import Canon.Lemmas.Skein.TripleTwistMoves

/-!
# Turns and tilts of the bands of three strips

Two steps of the computation of the full twist of three strands which change only the band
angles of the pictures, in the setting `Skein.TripleTwist.IsTripleSetting`.

## Main results

* `Skein.TripleTwist.IsTripleSetting.mk_axis_turns`: in the picture in which `inn` goes once
  round the axis, one full turn of each of the three bands below the twist multiplies the class
  of the framed link by `(-A³)³`.
* `Skein.TripleTwist.IsTripleSetting.mk_pair_tilt`: the class of the picture with the pairs
  turned about their midpoints does not depend on the tilts of the bands.
-/

open Set Function
open Complex (I exp)
open scoped Manifold ContDiff

noncomputable section

namespace Skein.TripleTwist

open StripTube

variable {U : TopologicalSpace.Opens (EuclideanSpace ℝ (Fin 3))}
  {c : EuclideanSpace ℝ (Fin 3) → U} {c' : U → EuclideanSpace ℝ (Fin 3)}
  {Z : Set (EuclideanSpace ℝ (Fin 3))} {O : Set U} {n : ℕ} {b : Fin n → ℝ × ℝ → U} {s w δ : ℝ}

namespace IsTripleSetting

/-- **One more full turn of a band below the twist.**  For the strips turned about the axis, if
the `k`-th band makes one full turn below the twist instead of none, the other bands being the
same, the class of the framed link is multiplied by `-A³`. -/
theorem mk_axis_turn (hS : IsTripleSetting c c' Z O b s w δ) (R : Type*) [CommRing R] (A : Rˣ)
    {a : ℝ} (ha : 0 < a) (haδ : a < δ) {e : Fin 3 → ℝ} (he : ∀ k, e k = 0 ∨ e k = 1)
    (h01 : e 0 = e 1) {m m' : Fin 3 → ℤ} (k : Fin 3) (hk : m k = 0) (hk' : m' k = 1)
    (hj : ∀ j, j ≠ k → m' j = m j) {L L' : FramedLink (𝓡 3) U}
    (hL : (L : Set U) = O ∪ c '' triPic w δ (axisPos s a e) (axisAngle a δ e m))
    (hL' : (L' : Set U) = O ∪ c '' triPic w δ (axisPos s a e) (axisAngle a δ e m')) :
    SkeinModule.mk ((Manifold.Orientation.euclidean 3).restrictOpens U) R A L' =
      (((-(A ^ 3)) ^ (1 : ℤ) : Rˣ) : R) •
        SkeinModule.mk ((Manifold.Orientation.euclidean 3).restrictOpens U) R A L := by
  refine hS.mk_turn R A ha haδ (isTripleData_axis hS.s_pos ha haδ he h01 m) k (fun j y hy => ?_)
    (fun y hy => ?_) (fun y => ?_) (fun j hjk => ?_) hL hL'
  · rw [axisPos, Surface.twistAngle_of_le ha hy.2]
    simp
  · rw [axisAngle, Surface.twistAngle_of_le ha hy.2, hk]
    simp
  · rw [axisAngle, axisAngle, hk, hk']
    push_cast
    ring
  · funext y
    rw [axisAngle, axisAngle, hj j hjk]

/-- **Three full turns below the twist.**  In the picture in which `inn` goes once round the
axis, past the static pair `out`, `far`, if each of the three bands makes one full turn below
the twist instead of none, the class of the framed link is multiplied by `(-A³)³`. -/
theorem mk_axis_turns (hS : IsTripleSetting c c' Z O b s w δ) (R : Type*) [CommRing R] (A : Rˣ)
    {a : ℝ} (ha : 0 < a) (haδ : a < δ) {L L' : FramedLink (𝓡 3) U}
    (hL : (L : Set U) = O ∪ c '' triPic w δ (axisPos s a ![0, 0, 1])
      (axisAngle a δ ![0, 0, 1] 0))
    (hL' : (L' : Set U) = O ∪ c '' triPic w δ (axisPos s a ![0, 0, 1])
      (axisAngle a δ ![0, 0, 1] fun _ => 1)) :
    SkeinModule.mk ((Manifold.Orientation.euclidean 3).restrictOpens U) R A L' =
      (((-(A ^ 3)) ^ (3 : ℤ) : Rˣ) : R) •
        SkeinModule.mk ((Manifold.Orientation.euclidean 3).restrictOpens U) R A L := by
  have he : ∀ k : Fin 3, (![0, 0, 1] : Fin 3 → ℝ) k = 0 ∨ (![0, 0, 1] : Fin 3 → ℝ) k = 1 := by
    intro k
    fin_cases k <;> simp
  have h01 : (![0, 0, 1] : Fin 3 → ℝ) 0 = (![0, 0, 1] : Fin 3 → ℝ) 1 := rfl
  obtain ⟨L₁, hL₁⟩ := hS.exists_framedLink (isTripleData_axis hS.s_pos ha haδ he h01 ![1, 0, 0])
  obtain ⟨L₂, hL₂⟩ := hS.exists_framedLink (isTripleData_axis hS.s_pos ha haδ he h01 ![1, 1, 0])
  have s0 := hS.mk_axis_turn R A ha haδ he h01 (m := 0) (m' := ![1, 0, 0]) 0 rfl rfl
    (fun j hj => by fin_cases j <;> simp at hj ⊢) hL hL₁
  have s1 := hS.mk_axis_turn R A ha haδ he h01 (m := ![1, 0, 0]) (m' := ![1, 1, 0]) 1 rfl rfl
    (fun j hj => by fin_cases j <;> simp at hj ⊢) hL₁ hL₂
  have s2 := hS.mk_axis_turn R A ha haδ he h01 (m := ![1, 1, 0]) (m' := fun _ => 1) 2 rfl rfl
    (fun j hj => by fin_cases j <;> simp at hj ⊢) hL₂ hL'
  rw [s2, s1, s0, smul_smul, smul_smul, ← Units.val_mul, ← Units.val_mul, ← zpow_add, ← zpow_add]
  norm_num

/-- **The tilts of the bands are free.**  For the pairs turned about their midpoints, the
classes of the framed links do not depend on the factors `εA`, `εB` of the tilts of the bands
over the two zones. -/
theorem mk_pair_tilt (hS : IsTripleSetting c c' Z O b s w δ) (R : Type*) [CommRing R] (A : Rˣ)
    {a : ℝ} (ha : 0 < a) (haδ : a < δ) {θA θB : ℝ → ℝ} (hθA : ContDiff ℝ ∞ θA)
    (hθB : ContDiff ℝ ∞ θB) (hA : ∀ y, y ∉ Ioo (-a) 0 → exp (θA y * I) = 1)
    (hB : ∀ y, y ∉ Ioo 0 a → exp (θB y * I) = 1) (εA εB εA' εB' : ℝ)
    {L L' : FramedLink (𝓡 3) U}
    (hL : (L : Set U) = O ∪ c '' triPic w δ (pairPos s θA θB) (pairAngle a εA εB θA θB))
    (hL' : (L' : Set U) = O ∪ c '' triPic w δ (pairPos s θA θB) (pairAngle a εA' εB' θA θB)) :
    SkeinModule.mk ((Manifold.Orientation.euclidean 3).restrictOpens U) R A L =
      SkeinModule.mk ((Manifold.Orientation.euclidean 3).restrictOpens U) R A L' := by
  have hD := fun e₁ e₂ : ℝ => isTripleData_pair hS.s_pos ha haδ e₁ e₂ hθA hθB hA hB
  have hu : ContDiff ℝ ∞ fun p : ℝ × ℝ => p.1 := contDiff_fst
  have hbA : ContDiff ℝ ∞ fun p : ℝ × ℝ => tilt * bumpA a p.2 :=
    contDiff_const.mul ((contDiff_bumpA a).comp contDiff_snd)
  have hbB : ContDiff ℝ ∞ fun p : ℝ × ℝ => tilt * bumpB a p.2 :=
    contDiff_const.mul ((contDiff_bumpB a).comp contDiff_snd)
  have hA' : ContDiff ℝ ∞ fun p : ℝ × ℝ => θA p.2 := hθA.comp contDiff_snd
  have hB' : ContDiff ℝ ∞ fun p : ℝ × ℝ => θB p.2 := hθB.comp contDiff_snd
  have hεA : ContDiff ℝ ∞ fun p : ℝ × ℝ => (1 - p.1) * εA + p.1 * εA' :=
    ((contDiff_const.sub hu).mul contDiff_const).add (hu.mul contDiff_const)
  have hεB : ContDiff ℝ ∞ fun p : ℝ × ℝ => (1 - p.1) * εB + p.1 * εB' :=
    ((contDiff_const.sub hu).mul contDiff_const).add (hu.mul contDiff_const)
  refine hS.mk_eq_of_family R A (q := fun _ => pairPos s θA θB)
    (φ := fun u => pairAngle a ((1 - u) * εA + u * εA') ((1 - u) * εB + u * εB') θA θB)
    (fun k => ((hD 0 0).contDiff_pos k).comp contDiff_snd) (fun k => ?_)
    (fun u _ => hD _ _) ?_ ?_
  · fin_cases k
    · exact (hεA.mul hbA).add hA'
    · exact (hεB.mul hbB).neg.add hB'
    · exact ((hεA.mul hbA).add hA').add ((hεB.mul hbB).neg.add hB')
  · rw [hL]
    simp
  · rw [hL']
    simp

end IsTripleSetting

end Skein.TripleTwist
