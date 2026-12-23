/-
The classes of webs with level legs plugged at a wall.
-/
import Canon.Lemmas.Skein.SLnCut.Staged
import Canon.Lemmas.Skein.SLnCut.PlugFamily
import Canon.Lemmas.Skein.SLnCut.Descent

/-!
# The classes of webs with staged legs

Staged legs whose interpolations stay tangles give isotopic webs.  So the class of a web with
level legs depends only on the states and on the order of the heights of the legs.

## Main results

* `Skein.WallTangle.IsBase.mk_plug_staged_congr`: interpolated staged legs.
* `Skein.WallTangle.IsBase.mk_plug_level_congr`: level legs with the same order of heights.
-/

open scoped Manifold ContDiff Topology
open Set Real

universe u

noncomputable section

namespace Skein

namespace WallTangle

open WebPicture

variable {n k : ℕ}

/-- Interpolations of two families in the same order stay injective. -/
theorem injective_of_same_order {a b : Fin k → ℝ} (ha : Function.Injective a)
    (hab : ∀ i j, a i < a j → b i < b j) {u : ℝ} (hu : u ∈ Icc (0 : ℝ) 1) :
    Function.Injective fun i => (1 - u) * a i + u * b i := by
  intro i j h
  by_contra hij
  simp only at h
  rcases (ha.ne hij).lt_or_gt with h1 | h1
  · have h2 := hab i j h1
    rcases hu.1.lt_or_eq with h0 | h0
    · nlinarith [mul_lt_mul_of_pos_left h2 h0, mul_nonneg (sub_nonneg.2 hu.2) (sub_nonneg.2 h1.le)]
    · subst h0
      linarith
  · have h2 := hab j i h1
    rcases hu.1.lt_or_eq with h0 | h0
    · nlinarith [mul_lt_mul_of_pos_left h2 h0, mul_nonneg (sub_nonneg.2 hu.2) (sub_nonneg.2 h1.le)]
    · subst h0
      linarith

/-- Interpolating keeps a bound on the absolute values. -/
theorem abs_interp_le {a b u c : ℝ} (ha : |a| ≤ c) (hb : |b| ≤ c) (hu : u ∈ Icc (0 : ℝ) 1) :
    |(1 - u) * a + u * b| ≤ c := by
  rw [abs_le] at *
  constructor <;> nlinarith [hu.1, hu.2]

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {S : Type u} [TopologicalSpace S] [ChartedSpace H S] [IsManifold I ∞ S] {nC nE : ℕ}
  {o : Manifold.Orientation I S} {ψ : EuclideanHalfSpace 2 → S} {f : ℝ → ℝ}
  {c : Fin nC → ℝ → TangentBundle (I.prod 𝓘(ℝ, ℝ)) (S × ℝ)}
  {e : Fin nE → ℝ → TangentBundle (I.prod 𝓘(ℝ, ℝ)) (S × ℝ)}
  {loc : Fin k → Fin nE × Bool} {δ : Fin k → ℝ} {line : Fin k → ℝ}
  {R : Type*} [CommRing R] {v : Rˣ}

/-- Staged legs joined by staged legs through their convex combinations give isotopic webs. -/
theorem IsBase.mk_plug_staged_congr (hB : IsBase o ψ f n c e loc δ line)
    (s : Fin nE → Bool → Fin n) {Y G Y' G' : Fin k → ℝ → ℝ} {st : Fin k → Fin n}
    (hY : ∀ i, ContDiff ℝ ∞ (Y i)) (hG : ∀ i, ContDiff ℝ ∞ (G i))
    (hY' : ∀ i, ContDiff ℝ ∞ (Y' i)) (hG' : ∀ i, ContDiff ℝ ∞ (G' i))
    (hl : ∀ i, |line i| ≤ 3) (hline : Function.Injective line)
    (hYb : ∀ i, ∀ x ∈ Icc (0 : ℝ) 2, |Y i x| ≤ 3 ∧ |Y' i x| ≤ 3)
    (hGb : ∀ i, ∀ x ∈ Icc (0 : ℝ) 3, |G i x| ≤ 3 ∧ |G' i x| ≤ 3)
    (hwall : ∀ r ∈ Icc (0 : ℝ) 1, Function.Injective fun i => (1 - r) * G i 0 + r * G' i 0)
    (hsep : ∀ r ∈ Icc (0 : ℝ) 1, ∀ i j, i ≠ j → ∀ x ∈ Icc (0 : ℝ) 2,
      (1 - r) * G i x + r * G' i x ≠ (1 - r) * G j x + r * G' j x ∨
        0 < ((1 - r) * Y i x + r * Y' i x - ((1 - r) * Y j x + r * Y' j x)) * (line i - line j))
    (hT : IsTangle (fun i => (loc i).2) line (stagedTangle (fun i => (loc i).2) line Y G st))
    (hT' : IsTangle (fun i => (loc i).2) line (stagedTangle (fun i => (loc i).2) line Y' G' st)) :
    StatedSLnSkein.mk o R v (hB.plug s hT) = StatedSLnSkein.mk o R v (hB.plug s hT') := by
  let Yu : ℝ → Fin k → ℝ → ℝ := fun r i x => (1 - r) * Y i x + r * Y' i x
  let Gu : ℝ → Fin k → ℝ → ℝ := fun r i x => (1 - r) * G i x + r * G' i x
  let T : ℝ → Data n k 0 := fun r =>
    stagedTangle (fun i => (loc i).2) line (Yu r) (Gu r) st
  have hTu : ∀ r ∈ Icc (0 : ℝ) 1, IsTangle (fun i => (loc i).2) line (T r) := fun r hr =>
    isTangle_staged (fun i => (contDiff_const.mul (hY i)).add (contDiff_const.mul (hY' i)))
      (fun i => (contDiff_const.mul (hG i)).add (contDiff_const.mul (hG' i))) hl
      (fun i x hx => abs_interp_le (hYb i x hx).1 (hYb i x hx).2 hr)
      (fun i x hx => abs_interp_le (hGb i x hx).1 (hGb i x hx).2 hr) hline (hwall r hr)
      (hsep r hr)
  have h := hB.deformation_plug s hTu (fun a => ?_) (fun a => continuousOn_const) rfl
  · have h0 : stagedTangle (fun i => (loc i).2) line Y G st = T 0 := by simp [T, Yu, Gu]
    have h1 : stagedTangle (fun i => (loc i).2) line Y' G' st = T 1 := by simp [T, Yu, Gu]
    refine StatedSLnSkein.mk_eq_of_isotopic (.rel _ _ ?_)
    convert h using 2
  · rcases a with i | a
    · refine ContDiff.contDiffOn ?_
      have hx : ContDiff ℝ ∞ fun p : ℝ × ℝ => 4 * depth ((fun i => (loc i).2) i) p.2 := by
        refine contDiff_const.mul ?_
        cases hb : (loc i).2 <;> simp only [depth, hb, cond_true, cond_false] <;> fun_prop
      have hst : ContDiff ℝ ∞ fun q : ℝ × ℝ => stagePoint (Yu q.1 i) (Gu q.1 i) (line i) q.2 := by
        have hY0 := (hY i).comp (contDiff_snd (E := ℝ) (F := ℝ))
        have hY1 := (hY' i).comp (contDiff_snd (E := ℝ) (F := ℝ))
        have hG0 := (hG i).comp (contDiff_snd (E := ℝ) (F := ℝ))
        have hG1 := (hG' i).comp (contDiff_snd (E := ℝ) (F := ℝ))
        have hu : ContDiff ℝ ∞ fun q : ℝ × ℝ => 1 - q.1 := contDiff_const.sub contDiff_fst
        have hyu : ContDiff ℝ ∞ fun q : ℝ × ℝ => Yu q.1 i q.2 :=
          (hu.mul hY0).add (contDiff_fst.mul hY1)
        have hgu : ContDiff ℝ ∞ fun q : ℝ × ℝ => Gu q.1 i q.2 :=
          (hu.mul hG0).add (contDiff_fst.mul hG1)
        refine ContDiff.prodMk ?_ (hgu.mul
          (smoothTransition.contDiff.comp (contDiff_const.sub contDiff_snd)))
        rw [contDiff_euclidean]
        intro l
        fin_cases l
        · exact contDiff_snd
        · exact hyu.add ((contDiff_const.sub hyu).mul
            (smoothTransition.contDiff.comp (contDiff_snd.sub contDiff_const)))
      exact hst.comp (contDiff_fst.prodMk hx)
    · exact a.elim0

/-- The class of a web with level legs depends only on the order of their heights. -/
theorem IsBase.mk_plug_level_congr (hB : IsBase o ψ f n c e loc δ line)
    (s : Fin nE → Bool → Fin n) {a h a' h' : Fin k → ℝ} {st : Fin k → Fin n}
    (hl : ∀ i, |line i| ≤ 3) (hline : Function.Injective line)
    (ha : ∀ i, |a i| ≤ 3 ∧ |a' i| ≤ 3) (hh : ∀ i, |h i| ≤ 3 ∧ |h' i| ≤ 3)
    (hinj : Function.Injective h) (hord : ∀ i j, h i < h j → h' i < h' j)
    (hT : IsTangle (fun i => (loc i).2) line (levelTangle (fun i => (loc i).2) line a h st))
    (hT' : IsTangle (fun i => (loc i).2) line (levelTangle (fun i => (loc i).2) line a' h' st)) :
    StatedSLnSkein.mk o R v (hB.plug s hT) = StatedSLnSkein.mk o R v (hB.plug s hT') :=
  hB.mk_plug_staged_congr s (fun _ => contDiff_const) (fun _ => contDiff_const)
    (fun _ => contDiff_const) (fun _ => contDiff_const) hl hline (fun i _ _ => ha i)
    (fun i _ _ => hh i) (fun _ hr => injective_of_same_order hinj hord hr)
    (fun _ hr _ _ hij _ _ => .inl ((injective_of_same_order hinj hord hr).ne hij)) hT hT'

/-- Level legs with different heights form a tangle. -/
theorem isTangle_level {side : Fin k → Bool} {line a h : Fin k → ℝ} {st : Fin k → Fin n}
    (hl : ∀ i, |line i| ≤ 3) (hline : Function.Injective line) (ha : ∀ i, |a i| ≤ 3)
    (hh : ∀ i, |h i| ≤ 3) (hinj : Function.Injective h) :
    IsTangle side line (levelTangle side line a h st) :=
  isTangle_staged (fun _ => contDiff_const) (fun _ => contDiff_const) hl (fun i _ _ => ha i)
    (fun i _ _ => hh i) hline hinj fun _ _ hij _ _ => .inl (hinj.ne hij)

end WallTangle

end Skein
