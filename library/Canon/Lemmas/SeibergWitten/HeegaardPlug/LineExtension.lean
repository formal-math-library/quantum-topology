/-
Functions on the lines behind the pages of an aligned field.
-/
import Canon.Lemmas.SeibergWitten.HeegaardPlug.AlignedField
import Canon.Lemmas.SeibergWitten.HeegaardPlug.MovingForm

/-!
# Functions on the lines behind the pages

A function of the number of the line and of the time on it, with compact support, is a function on
the manifold.

## Main results

* `SeibergWitten.HeegaardPlug.AlignedField.isCompact_lines`: compact sets of lines.
* `SeibergWitten.HeegaardPlug.AlignedField.exists_function` and
  `SeibergWitten.HeegaardPlug.AlignedField.exists_function_of_lines`: these functions.
-/

open Complex Filter Set Topology
open scoped ContDiff Manifold

namespace SeibergWitten.HeegaardPlug.AlignedField

variable {M S : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  [IsManifold (𝓡 3) ∞ M] [TopologicalSpace S] [ChartedSpace ℂ S] {g : ℕ}
  {o : Manifold.Orientation (𝓡 3) M} {ι : S → M} {a b : Fin g → Circle → S}
  {c : OpenPartialHomeomorph S ℂ} {thin : Set (S × ℝ)} {T L w d : ℝ}
  {F : PlugField o ι a b c thin T L} {A : Set M} {H : Handle w d}
  {P : Fin g ⊕ Fin g → ℂ → S} {ν : Fin g ⊕ Fin g → ℂ × ℝ → ℂ} {ε δ μ B : ℝ}

/-- The lines behind the pages whose coordinates are in a compact set make a compact set. -/
theorem isCompact_lines (N : AlignedField F A H P ν ε δ μ B) (hw : 0 < w) (j : Fin g ⊕ Fin g)
    {C : Set (ℝ × ℝ)} (hC : IsCompact C)
    (hCD : ∀ q ∈ C, (((q.1 : ℂ) * I, q.2) : ℂ × ℝ) ∈ lineDomain δ μ (-δ) (N.delay j)) :
    IsCompact {x | ∃ p ∈ lineDomain δ μ (-δ) (N.delay j), (p.1.im, p.2) ∈ C ∧ N.line j p = x} := by
  have hn := N.isLineStrip j
  have h0 {p : ℂ × ℝ} (hp : (p.1.im, p.2) ∈ C) : p ∈ lineDomain δ μ (-δ) (N.delay j) := by
    simpa [lineDomain] using hCD _ hp
  -- one period of the lines is enough
  let E : Set (ℂ × ℝ) := (fun q : ℝ × ℝ × ℝ => ((q.1 + q.2.1 * I, q.2.2) : ℂ × ℝ)) '' Icc 0 w ×ˢ C
  have hEC {p : ℂ × ℝ} (hp : p ∈ E) : (p.1.im, p.2) ∈ C := by
    obtain ⟨q, hq, rfl⟩ := hp
    simpa using hq.2
  have hE : IsCompact (N.line j '' E) :=
    ((isCompact_Icc.prod hC).image (by fun_prop)).image_of_continuousOn fun p hp =>
      (hn.contMDiffAt p (h0 (hEC hp))).continuousAt.continuousWithinAt
  convert hE using 1
  ext x
  refine ⟨?_, fun ⟨p, hp, hx⟩ => ⟨p, h0 (hEC hp), hEC hp, hx⟩⟩
  rintro ⟨p, hp, hpC, rfl⟩
  have h1 : ((p.1.re - ⌊p.1.re / w⌋ * w : ℝ) + p.1.im * I, p.2) ∈ E := by
    refine ⟨(p.1.re - ⌊p.1.re / w⌋ * w, p.1.im, p.2), ⟨⟨?_, ?_⟩, hpC⟩, rfl⟩
    · have h1 := mul_le_mul_of_nonneg_right (Int.floor_le (p.1.re / w)) hw.le
      rw [div_mul_cancel₀ _ hw.ne'] at h1
      linarith
    · have h1 := mul_le_mul_of_nonneg_right (Int.lt_floor_add_one (p.1.re / w)).le hw.le
      rw [div_mul_cancel₀ _ hw.ne'] at h1
      linarith
  refine ⟨_, h1, ((hn.eq_iff _ _ hp (h0 (hEC h1))).2 ⟨-⌊p.1.re / w⌋, Prod.ext ?_ rfl⟩).symm⟩
  apply Complex.ext <;> simp [sub_eq_add_neg]

/-- A function of the lines behind the pages and the time on them, extended by zero. -/
theorem exists_function [T2Space M] (N : AlignedField F A H P ν ε δ μ B) (hw : 0 < w)
    (j : Fin g ⊕ Fin g) {φ : ℝ × ℝ → ℝ} (hφ : ContDiff ℝ ∞ φ) {C : Set (ℝ × ℝ)} (hC : IsCompact C)
    (hCD : ∀ q ∈ C, (((q.1 : ℂ) * I, q.2) : ℂ × ℝ) ∈ lineDomain δ μ (-δ) (N.delay j))
    (h0 : ∀ q ∉ C, φ q = 0) :
    ∃ u : M → ℝ, ContMDiff (𝓡 3) 𝓘(ℝ, ℝ) ∞ u ∧
      (∀ p ∈ lineDomain δ μ (-δ) (N.delay j), u (N.line j p) = φ (p.1.im, p.2)) ∧
      ∀ x, (∀ p ∈ lineDomain δ μ (-δ) (N.delay j), (p.1.im, p.2) ∈ C → N.line j p ≠ x) →
        u x = 0 := by
  classical
  have hn := N.isLineStrip j
  set D := lineDomain δ μ (-δ) (N.delay j)
  have hτ : (-zeroSign j : ℝ) ≠ 0 := by cases j <;> simp [zeroSign]
  let u (x : M) : ℝ := if h : ∃ p ∈ D, N.line j p = x then φ (h.choose.1.im, h.choose.2) else 0
  have hu (p : ℂ × ℝ) (hp : p ∈ D) : u (N.line j p) = φ (p.1.im, p.2) := by
    have h : ∃ q ∈ D, N.line j q = N.line j p := ⟨p, hp, rfl⟩
    obtain ⟨k, hk⟩ := (hn.eq_iff _ _ h.choose_spec.1 hp).1 h.choose_spec.2
    have h1 := congrArg (fun q : ℂ × ℝ => (q.1.im, q.2)) hk
    refine (dif_pos h).trans (congrArg φ (h1.trans ?_).symm)
    simp
  have hu0 (x : M) (hx : ∀ p ∈ D, (p.1.im, p.2) ∈ C → N.line j p ≠ x) : u x = 0 := by
    by_cases h : ∃ p ∈ D, N.line j p = x
    · obtain ⟨p, hp, rfl⟩ := h
      exact (hu p hp).trans (h0 _ fun h => hx p hp h rfl)
    · exact dif_neg h
  refine ⟨u, ?_, hu, hu0⟩
  exact (contMDiff_of_comp_eq (J := Unit) (D := fun _ => D) (n := fun _ => N.line j)
    (fun _ p hp => hn.isLocalDiffeomorphAt hτ hp) (fun _ => hn.isOpen)
    (N.isCompact_lines hw j hC hCD).isClosed
    (fun x ⟨p, hp, _, hx⟩ => mem_iUnion.2 ⟨(), p, hp, hx⟩) (g := fun _ q => φ (q.2.1.im, q.2.2))
    (fun _ => (hφ.comp ((imCLM.contDiff.comp contDiff_snd.fst).prodMk
      contDiff_snd.snd)).contDiffOn) (G := fun _ => u) (fun _ _ => hu)
    fun _ x hx => hu0 x fun p hp hpC h => hx ⟨p, hp, hpC, h⟩).comp
      ((contMDiff_const (c := (0 : ℝ))).prodMk contMDiff_id)

/-- A function of the lines behind all pages and the time on them, extended by zero. -/
theorem exists_function_of_lines [T2Space M] (N : AlignedField F A H P ν ε δ μ B) (hw : 0 < w)
    {φ : Fin g ⊕ Fin g → ℝ × ℝ → ℝ} (hφ : ∀ j, ContDiff ℝ ∞ (φ j))
    {C : Fin g ⊕ Fin g → Set (ℝ × ℝ)} (hC : ∀ j, IsCompact (C j))
    (hCD : ∀ j, ∀ q ∈ C j, (((q.1 : ℂ) * I, q.2) : ℂ × ℝ) ∈ lineDomain δ μ (-δ) (N.delay j))
    (h0 : ∀ j, ∀ q ∉ C j, φ j q = 0) :
    ∃ u : M → ℝ, ContMDiff (𝓡 3) 𝓘(ℝ, ℝ) ∞ u ∧
      (∀ j, ∀ p ∈ lineDomain δ μ (-δ) (N.delay j), u (N.line j p) = φ j (p.1.im, p.2)) ∧
      ∀ x, (∀ j, ∀ p ∈ lineDomain δ μ (-δ) (N.delay j), (p.1.im, p.2) ∈ C j → N.line j p ≠ x) →
        u =ᶠ[𝓝 x] 0 := by
  choose u hu huφ hu0 using fun j => N.exists_function hw j (hφ j) (hC j) (hCD j) (h0 j)
  refine ⟨fun x => ∑ j, u j x, contMDiff_finsetSum fun j _ => hu j, fun j p hp => ?_,
    fun x hx => ?_⟩
  · refine (Finset.sum_eq_single j (fun i _ hij => hu0 i _ fun q hq _ h => ?_) (by simp)).trans
      (huφ j p hp)
    exact (N.disjoint hij).le_bot ⟨Or.inr ⟨q, hq, rfl⟩, Or.inr ⟨p, hp, h.symm⟩⟩
  · have h1 (j : Fin g ⊕ Fin g) := (N.isCompact_lines hw j (hC j) (hCD j)).isClosed.isOpen_compl
      |>.mem_nhds fun ⟨p, hp, hpC, h⟩ => hx j p hp hpC h
    filter_upwards [eventually_all.2 h1] with y hy
    exact Finset.sum_eq_zero fun j _ => hu0 j y fun p hp hpC h => hy j ⟨p, hp, hpC, h⟩

end SeibergWitten.HeegaardPlug.AlignedField
