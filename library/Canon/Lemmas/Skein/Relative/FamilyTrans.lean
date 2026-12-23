/-
Change of the time, reversal and concatenation of families of relative framed links.
-/
import Canon.Lemmas.Skein.Relative.EndCollar
import Canon.Lemmas.Skein.Wall.FamilyTrans

/-!
# Operations on families of relative framed links

A smooth family of parametrised relative framed links (`Skein.IsRelFamily`) can be run through
by a smooth change of the time which carries `[0, 1]` into itself, in particular backwards, and
two families can be run through one after the other when the second begins where the first
ends: with the same closed bands, and with rectangles which agree on the rectangle
`[0, 1] × [-1, 1]`.

## Main results

* `Skein.IsRelFamily.comp`: a change of the time.
* `Skein.IsRelFamily.symm`: a family run backwards.
* `Skein.IsRelFamily.trans`: concatenation, by `Skein.KRel.timeConcat`.
* `Skein.KRel.timeConcat_mem`: what holds along two families holds along their concatenation.
-/

open scoped Manifold ContDiff Topology
open Set

noncomputable section

namespace Skein

/-- What holds for the members of two families at the times of `[0, 1]` holds for every member
of their concatenation. -/
theorem KRel.timeConcat_mem {α : Type*} {F G : ℝ → α} {P : α → Prop}
    (hF : ∀ u ∈ Icc (0 : ℝ) 1, P (F u)) (hG : ∀ u ∈ Icc (0 : ℝ) 1, P (G u)) (u : ℝ) :
    P (KRel.timeConcat F G u) := by
  by_cases hu : u ≤ 1 / 2
  · rw [KRel.timeConcat_of_le hu]
    exact hF _ (Fibred.step_mem_Icc _)
  · rw [KRel.timeConcat_of_not_le hu]
    exact hG _ (Fibred.step_mem_Icc _)

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {W : Type*} [TopologicalSpace W] [ChartedSpace H W]
  [T2Space W] [IsManifold I ∞ W] {N : Set W} {k n m : ℕ} {ξ : Fin k → ℝ → W}

/-- A family of relative framed links, run through by a smooth change of the time which carries
`[0, 1]` into itself, is a family of relative framed links. -/
theorem IsRelFamily.comp {b : ℝ → Fin n → ℝ × ℝ → W} {a : ℝ → Fin m → ℝ × ℝ → W}
    (h : IsRelFamily I N ξ b a) {τ : ℝ → ℝ} (hτ : ContDiff ℝ ∞ τ)
    (hτm : ∀ u ∈ Icc (0 : ℝ) 1, τ u ∈ Icc (0 : ℝ) 1) :
    IsRelFamily I N ξ (fun u => b (τ u)) fun u => a (τ u) := by
  have hρ : ContMDiff 𝓘(ℝ, ℝ × ℝ × ℝ) 𝓘(ℝ, ℝ × ℝ × ℝ) ∞
      fun q : ℝ × ℝ × ℝ => ((τ q.1, q.2) : ℝ × ℝ × ℝ) :=
    ((hτ.comp contDiff_fst).prodMk contDiff_snd).contMDiff
  refine ⟨fun i => (h.1 i).comp hρ, fun j => ?_, fun u hu => h.2.2 _ (hτm u hu)⟩
  exact (h.2.1 j).comp hρ.contMDiffOn fun q hq => ⟨mem_univ _, hq.2⟩

/-- A family of relative framed links, run backwards, is a family of relative framed links. -/
theorem IsRelFamily.symm {b : ℝ → Fin n → ℝ × ℝ → W} {a : ℝ → Fin m → ℝ × ℝ → W}
    (h : IsRelFamily I N ξ b a) : IsRelFamily I N ξ (fun u => b (1 - u)) fun u => a (1 - u) :=
  h.comp (contDiff_const.sub contDiff_id) fun u hu => ⟨by linarith [hu.2], by linarith [hu.1]⟩

/-- **Concatenation of families of relative framed links.**  Let two families of relative framed
links be given, the second beginning where the first ends: the closed bands are the same maps
and the rectangles agree on the rectangle `[0, 1] × [-1, 1]`.  Then the two families, run
through one after the other (`Skein.KRel.timeConcat`: the first at the times up to `1/2`, the
second after `1/2`, both slowed down to a halt near `1/2`), are a family of relative framed
links. -/
theorem IsRelFamily.trans {b b' : ℝ → Fin n → ℝ × ℝ → W} {a a' : ℝ → Fin m → ℝ × ℝ → W}
    (h : IsRelFamily I N ξ b a) (h' : IsRelFamily I N ξ b' a') (hb : b 1 = b' 0)
    (ha : ∀ j, ∀ p ∈ Icc (0 : ℝ) 1 ×ˢ Icc (-1 : ℝ) 1, a 1 j p = a' 0 j p) :
    IsRelFamily I N ξ (KRel.timeConcat b b') (KRel.timeConcat a a') := by
  have h1 := h.comp (τ := fun u => Fibred.step (2 * u))
    (Fibred.contDiff_step.comp (by fun_prop)) fun u _ => Fibred.step_mem_Icc _
  have h2 := h'.comp (τ := fun u => Fibred.step (2 * u - 1))
    (Fibred.contDiff_step.comp (by fun_prop)) fun u _ => Fibred.step_mem_Icc _
  have hlt : ∀ (c : ℝ) (q : ℝ × ℝ × ℝ), q.1 < c → {p : ℝ × ℝ × ℝ | p.1 < c} ∈ 𝓝 q :=
    fun c q hq => (isOpen_lt continuous_fst continuous_const).mem_nhds hq
  have hgt : ∀ q : ℝ × ℝ × ℝ, 3 / 8 < q.1 → {p : ℝ × ℝ × ℝ | 3 / 8 < p.1} ∈ 𝓝 q := fun q hq =>
    (isOpen_lt continuous_const continuous_fst).mem_nhds hq
  -- after the time `3/8` the rectangles of the concatenation are those of the second family
  have key : ∀ (j : Fin m) (u : ℝ), 3 / 8 < u → ∀ p ∈ Icc (0 : ℝ) 1 ×ˢ Icc (-1 : ℝ) 1,
      KRel.timeConcat a a' u j p = a' (Fibred.step (2 * u - 1)) j p := by
    intro j u hu p hp
    by_cases hu' : u ≤ 1 / 2
    · rw [KRel.timeConcat_of_le hu', Fibred.step_eq_one (by linarith),
        Fibred.step_eq_zero (by linarith), ha j p hp]
    · rw [KRel.timeConcat_of_not_le hu']
  refine ⟨fun i q => ?_, fun j q hq => ?_, fun u _ => ?_⟩
  · -- the closed bands: near every time the family is one of two smooth families
    rcases lt_or_ge q.1 (5 / 8) with hq | hq
    · refine (h1.1 i q).congr_of_eventuallyEq ?_
      filter_upwards [hlt _ q hq] with p hp
      rw [KRel.timeConcat_of_lt hb hp]
    · refine (h2.1 i q).congr_of_eventuallyEq ?_
      filter_upwards [hgt q (by linarith)] with p hp
      rw [KRel.timeConcat_of_gt hb hp]
  · -- the rectangles
    rcases lt_or_ge q.1 (1 / 2) with hq' | hq'
    · refine (h1.2.1 j q hq).congr_of_eventuallyEq ?_ (by rw [KRel.timeConcat_of_le hq'.le])
      filter_upwards [mem_nhdsWithin_of_mem_nhds (hlt _ q hq')] with p hp
      rw [KRel.timeConcat_of_le (le_of_lt hp)]
    · refine (h2.2.1 j q hq).congr_of_eventuallyEq ?_ (key j q.1 (by linarith) q.2 hq.2)
      filter_upwards [inter_mem_nhdsWithin _ (hgt q (by linarith))] with p hp
      exact key j p.1 hp.2 p.2 hp.1.2
  · -- every member is a member of one of the two families
    by_cases hu : u ≤ 1 / 2
    · rw [KRel.timeConcat_of_le hu, KRel.timeConcat_of_le hu]
      exact h.2.2 _ (Fibred.step_mem_Icc _)
    · rw [KRel.timeConcat_of_not_le hu, KRel.timeConcat_of_not_le hu]
      exact h'.2.2 _ (Fibred.step_mem_Icc _)

end Skein
