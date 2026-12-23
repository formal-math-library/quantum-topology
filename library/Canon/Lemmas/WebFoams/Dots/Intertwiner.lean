/-
Connections with conjugate holonomies: the parallel change of frames between them.
-/
import Canon.Lemmas.WebFoams.Dots.Carry
import Canon.Lemmas.WebFoams.Dots.Curves
import Canon.Lemmas.WebFoams.Dots.LineDerivative

/-!
# Parallel changes between two systems of frames

Two systems of frames lie over one manifold, each with a potential.  Suppose that in each class of
points of an open set which smooth curves join there is a base point with frames such that a unitary
factor carries the holonomies of the first potential around its closed curves to those of the
second.  Then these factors extend to a change of frames over the open set that is parallel along
all curves, and it is smooth.

## Main definitions

* `GaugeAnalysis.FrameSystem.IsParallelChange`: parallel changes of frames.
* `GaugeAnalysis.FrameSystem.IsIntertwiner`: factors that carry holonomies to holonomies.

## Main results

* `GaugeAnalysis.FrameSystem.exists_isParallelChange`: existence.
* `GaugeAnalysis.FrameSystem.IsParallelChange.contDiffOn`: smoothness and the derivative.
-/

open scoped Manifold ContDiff Real Topology
open Set Filter InstantonWeb WebFoams Real

noncomputable section

namespace GaugeAnalysis.FrameSystem

variable {n : ℕ} {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*}
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M]
  [ChartedSpace H M] {ι ι' : Type*} {𝔸 : Type} [NormedRing 𝔸] [NormedAlgebra ℝ 𝔸] [StarRing 𝔸]

/-- The factors `w` from the frames of `F` to those of `F'` over `O` are parallel along all smooth
curves in `O`. -/
def IsParallelChange (F : FrameSystem n I M ι 𝔸) (F' : FrameSystem n I M ι' 𝔸)
    (α : ι → Coord n → Coord n →L[ℝ] 𝔸) (α' : ι' → Coord n → Coord n →L[ℝ] 𝔸) (O : Set M)
    (w : ι × Coord n → ι' × Coord n → 𝔸) : Prop :=
  ∀ c : ℝ → M, ContMDiff 𝓘(ℝ) I ∞ c → (∀ t, c t ∈ O) → ∀ s t p q p' q', F.IsOver (c s) p →
    F.IsOver (c t) q → F'.IsOver (c s) p' → F'.IsOver (c t) q' →
      w q q' = F'.carry α' c s t p' q' * w p p' * star (F.carry α c s t p q)

/-- The unitary factor `g` from the frame `p` of `F` to the frame `p'` of `F'` over the point `m`
carries the holonomies of the first potential around closed curves in `O` to those of the
second. -/
def IsIntertwiner (F : FrameSystem n I M ι 𝔸) (F' : FrameSystem n I M ι' 𝔸)
    (α : ι → Coord n → Coord n →L[ℝ] 𝔸) (α' : ι' → Coord n → Coord n →L[ℝ] 𝔸) (O : Set M) (m : M)
    (p : ι × Coord n) (p' : ι' × Coord n) (g : 𝔸) : Prop :=
  F.IsOver m p ∧ F'.IsOver m p' ∧ g ∈ unitary 𝔸 ∧ ∀ c : ℝ → M, ContMDiff 𝓘(ℝ) I ∞ c →
    (∀ t, c t ∈ O) → c 0 = m → Function.Periodic c (2 * π) →
      F'.carry α' c 0 (2 * π) p' p' * g = g * F.carry α c 0 (2 * π) p p

variable {F : FrameSystem n I M ι 𝔸} {F' : FrameSystem n I M ι' 𝔸}
  {α : ι → Coord n → Coord n →L[ℝ] 𝔸} {α' : ι' → Coord n → Coord n →L[ℝ] 𝔸} {O : Set M}
  [ContinuousStar 𝔸] [StarModule ℝ 𝔸] [FiniteDimensional ℝ 𝔸] [NormOneClass 𝔸] [CompleteSpace 𝔸]

section Curves

variable {c e : ℝ → M} {p q o : ι × Coord n} (hα : F.IsPotential α)
  (hc : ContMDiff 𝓘(ℝ) I ∞ c) (he : ContMDiff 𝓘(ℝ) I ∞ e) (hcO : ∀ t, c t ∈ O)
  (heO : ∀ t, e t ∈ O) (hO : ∀ m ∈ O, ∃ p, F.IsOver m p)

include hα hc he hcO heO hO

/-- Transport along one curve and then another. -/
theorem carry_concat (h : c 1 = e 0) (hp : F.IsOver (c 0) p) (hq : F.IsOver (c 1) q)
    (ho : F.IsOver (e 1) o) :
    F.carry α (concat c e) 0 1 p o = F.carry α e 0 1 q o * F.carry α c 0 1 p q := by
  have hC := contMDiff_concat hc he h
  have hCO (t : ℝ) := hO _ (concat_mem hcO heO t)
  have hφ (a : ℝ) : ContDiff ℝ ∞ fun t : ℝ => smoothTransition (3 * t - a) :=
    smoothTransition.contDiff.comp (by fun_prop)
  have h₁ : EqOn (concat c e) (c ∘ fun t => smoothTransition (3 * t - 0)) (uIcc 0 (1 / 2)) :=
    fun t ht => by
      rw [uIcc_of_le (by norm_num)] at ht
      simp [concat_of_le ht.2]
  have h₂ : EqOn (concat c e) (e ∘ fun t => smoothTransition (3 * t - 2)) (uIcc (1 / 2) 1) :=
    fun t ht => by
      rw [uIcc_of_le (by norm_num)] at ht
      exact concat_of_ge h ht.1
  have e0 : concat c e 0 = c 0 := by simpa using h₁ left_mem_uIcc
  have e1 : concat c e (1 / 2) = c 1 := by
    simpa [smoothTransition.one_of_one_le (show (1 : ℝ) ≤ 3 * 2⁻¹ by norm_num)] using
      h₁ right_mem_uIcc
  have e2 : concat c e 1 = e 1 := by
    simpa [smoothTransition.one_of_one_le (show (1 : ℝ) ≤ 3 - 2 by norm_num)] using
      h₂ right_mem_uIcc
  rw [← e0] at hp
  rw [← e1] at hq
  rw [← e2] at ho
  rw [← carry_mul_carry hα hC hCO hp hq ho,
    carry_of_eqOn hα hc (fun t => hO _ (hcO t)) hC hCO (hφ 0) h₁ hp hq,
    carry_of_eqOn hα he (fun t => hO _ (heO t)) hC hCO (hφ 2) h₂ hq ho]
  norm_num [smoothTransition.one_of_one_le, smoothTransition.zero_of_nonpos]

/-- Transport along one curve and back along another. -/
theorem carry_thereAndBack (h : c 0 = e 0) (h' : c 1 = e 1) (hp : F.IsOver (c 0) p)
    (hq : F.IsOver (c 1) q) : F.carry α (thereAndBack c e) 0 (2 * π) p p =
      star (F.carry α e 0 1 p q) * F.carry α c 0 1 p q := by
  have hC := contMDiff_thereAndBack hc he h h'
  have hCO (t : ℝ) := hO _ (thereAndBack_mem hcO heO t)
  have hφ : ContDiff ℝ ∞ fun t : ℝ => smoothTransition (1 / 2 - cos t) :=
    smoothTransition.contDiff.comp (contDiff_const.sub contDiff_cos)
  have h₁ : EqOn (thereAndBack c e) (c ∘ fun t => smoothTransition (1 / 2 - cos t)) (uIcc 0 π) :=
    fun t ht => thereAndBack_of_le (by rwa [uIcc_of_le pi_pos.le] at ht)
  have h₂ : EqOn (thereAndBack c e) (e ∘ fun t => smoothTransition (1 / 2 - cos t))
      (uIcc π (2 * π)) := fun t ht =>
    thereAndBack_of_ge h h' (by rwa [uIcc_of_le (by linarith [pi_pos])] at ht)
  have f0 : smoothTransition (1 / 2 - cos 0) = 0 :=
    smoothTransition.zero_of_nonpos (by norm_num)
  have f1 : smoothTransition (1 / 2 - cos π) = 1 :=
    smoothTransition.one_of_one_le (by norm_num)
  have f2 : smoothTransition (1 / 2 - cos (2 * π)) = 0 :=
    smoothTransition.zero_of_nonpos (by norm_num)
  have e0 : thereAndBack c e 0 = c 0 := (h₁ left_mem_uIcc).trans (congrArg c f0)
  have e1 : thereAndBack c e π = c 1 := (h₁ right_mem_uIcc).trans (congrArg c f1)
  have e2 : thereAndBack c e (2 * π) = c 0 :=
    ((h₂ right_mem_uIcc).trans (congrArg e f2)).trans h.symm
  have hp' := hp
  have hq' := hq
  rw [← e0] at hp
  rw [← e1] at hq
  rw [← e2] at hp'
  rw [← carry_mul_carry hα hC hCO hp hq hp',
    carry_of_eqOn hα hc (fun t => hO _ (hcO t)) hC hCO hφ h₁ hp hq,
    carry_of_eqOn hα he (fun t => hO _ (heO t)) hC hCO hφ h₂ hq hp', f0, f1, f2,
    star_carry hα he (fun t => hO _ (heO t)) (by rwa [← h, ← e0]) (by rwa [← h'])]

end Curves

variable (hα : F.IsPotential α) (hα' : F'.IsPotential α') (hO : ∀ m ∈ O, ∃ p, F.IsOver m p)
  (hO' : ∀ m ∈ O, ∃ p, F'.IsOver m p)

include hα hα' hO hO'

/-- The factor at the end of a curve does not depend on the curve. -/
theorem IsIntertwiner.eq_of_curves {m : M} {p q : ι × Coord n} {p' q' : ι' × Coord n} {g : 𝔸}
    (h : IsIntertwiner F F' α α' O m p p' g) {c e : ℝ → M} (hc : ContMDiff 𝓘(ℝ) I ∞ c)
    (he : ContMDiff 𝓘(ℝ) I ∞ e) (hcO : ∀ t, c t ∈ O) (heO : ∀ t, e t ∈ O) (hc0 : c 0 = m)
    (he0 : e 0 = m) (h1 : c 1 = e 1) (hq : F.IsOver (c 1) q) (hq' : F'.IsOver (c 1) q') :
    F'.carry α' c 0 1 p' q' * g * star (F.carry α c 0 1 p q) =
      F'.carry α' e 0 1 p' q' * g * star (F.carry α e 0 1 p q) := by
  obtain ⟨hp, hp', -, hloop⟩ := h
  have h0 := hc0.trans he0.symm
  have k := hloop _ (contMDiff_thereAndBack hc he h0 h1) (thereAndBack_mem hcO heO)
    (by rw [thereAndBack_of_le ⟨le_rfl, pi_pos.le⟩, smoothTransition.zero_of_nonpos (by norm_num),
      hc0]) periodic_thereAndBack
  rw [← hc0] at hp hp'
  rw [carry_thereAndBack hα hc he hcO heO hO h0 h1 hp hq,
    carry_thereAndBack hα' hc he hcO heO hO' h0 h1 hp' hq'] at k
  have u := carry_mem_unitary hα hc (fun t => hO _ (hcO t)) hp hq
  rw [h0] at hp'
  rw [h1] at hq'
  have u' := carry_mem_unitary hα' he (fun t => hO' _ (heO t)) hp' hq'
  calc F'.carry α' c 0 1 p' q' * g * star (F.carry α c 0 1 p q)
      = F'.carry α' e 0 1 p' q' * (star (F'.carry α' e 0 1 p' q') * F'.carry α' c 0 1 p' q' * g) *
          star (F.carry α c 0 1 p q) := by simp only [← mul_assoc, u'.2, one_mul]
    _ = F'.carry α' e 0 1 p' q' * g * star (F.carry α e 0 1 p q) := by
        rw [k]
        simp only [mul_assoc, u.2, mul_one]

/-- **Parallel changes of frames exist** if each point of `O` is the end of a smooth curve in `O`
from a point where a factor `g` with the property `Q` carries holonomies to holonomies. -/
theorem exists_isParallelChange {Q : ι × Coord n → ι' × Coord n → 𝔸 → Prop}
    (h : ∀ m ∈ O, ∃ c : ℝ → M, ContMDiff 𝓘(ℝ) I ∞ c ∧ (∀ t, c t ∈ O) ∧ c 1 = m ∧
      ∃ p p' g, Q p p' g ∧ IsIntertwiner F F' α α' O (c 0) p p' g) :
    ∃ w, IsParallelChange F F' α α' O w ∧ (∀ m ∈ O, ∀ p p', F.IsOver m p → F'.IsOver m p' →
      w p p' ∈ unitary 𝔸) ∧ ∀ m ∈ O, ∃ c : ℝ → M, ContMDiff 𝓘(ℝ) I ∞ c ∧ (∀ t, c t ∈ O) ∧
        c 1 = m ∧ ∃ p p', F.IsOver (c 0) p ∧ F'.IsOver (c 0) p' ∧ Q p p' (w p p') := by
  -- the points with factors which curves join to a point
  let D (m : M) : Set (M × (ι × Coord n) × (ι' × Coord n) × 𝔸) :=
    {d | (∃ c : ℝ → M, ContMDiff 𝓘(ℝ) I ∞ c ∧ (∀ t, c t ∈ O) ∧ c 0 = d.1 ∧ c 1 = m) ∧
      Q d.2.1 d.2.2.1 d.2.2.2 ∧ IsIntertwiner F F' α α' O d.1 d.2.1 d.2.2.1 d.2.2.2}
  have hD (m : M) (hm : m ∈ O) : (D m).Nonempty := by
    obtain ⟨c, hc, hcO, hc1, p, p', g, hQ, hg⟩ := h m hm
    exact ⟨(c 0, p, p', g), ⟨c, hc, hcO, rfl, hc1⟩, hQ, hg⟩
  have haff (e : ℝ → M) (he : ContMDiff 𝓘(ℝ) I ∞ e) (s t : ℝ) :
      ContMDiff 𝓘(ℝ) I ∞ fun r => e (s + (t - s) * r) :=
    he.comp (by fun_prop : ContDiff ℝ ∞ fun r => s + (t - s) * r).contMDiff
  have hDD (e : ℝ → M) (he : ContMDiff 𝓘(ℝ) I ∞ e) (heO : ∀ t, e t ∈ O) (s t : ℝ) :
      D (e s) ⊆ D (e t) := by
    rintro d ⟨⟨c, hc, hcO, hc0, hc1⟩, hd⟩
    refine ⟨⟨concat c fun r => e (s + (t - s) * r), contMDiff_concat hc (haff e he s t) (by simpa),
      concat_mem hcO fun _ => heO _, ?_, ?_⟩, hd⟩
    · rw [concat_of_le (by norm_num), smoothTransition.zero_of_nonpos (by norm_num), hc0]
    · rw [concat_of_ge (by simpa) (by norm_num), smoothTransition.one_of_one_le (by norm_num)]
      simp
  -- one of these points for each class of points which curves join
  obtain ⟨σ, hσ⟩ : ∃ σ : {A : Set (M × (ι × Coord n) × (ι' × Coord n) × 𝔸) // A.Nonempty} →
      M × (ι × Coord n) × (ι' × Coord n) × 𝔸, ∀ A, σ A ∈ A.1 :=
    ⟨fun A => A.2.some, fun A => A.2.some_mem⟩
  have key (p : ι × Coord n) (p' : ι' × Coord n) : ∃ g, ∀ (m : M) (hm : m ∈ O), F.IsOver m p →
      F'.IsOver m p' → ∀ c : ℝ → M, ContMDiff 𝓘(ℝ) I ∞ c → (∀ t, c t ∈ O) →
        c 0 = (σ ⟨D m, hD m hm⟩).1 → c 1 = m →
          g = F'.carry α' c 0 1 (σ ⟨D m, hD m hm⟩).2.2.1 p' * (σ ⟨D m, hD m hm⟩).2.2.2 *
            star (F.carry α c 0 1 (σ ⟨D m, hD m hm⟩).2.1 p) := by
    by_cases hp : F.chart p.1 p.2 ∈ O
    · obtain ⟨⟨e, he, heO, he0, he1⟩, -, hd⟩ := hσ ⟨_, hD _ hp⟩
      refine ⟨F'.carry α' e 0 1 (σ ⟨D _, hD _ hp⟩).2.2.1 p' * (σ ⟨D _, hD _ hp⟩).2.2.2 *
        star (F.carry α e 0 1 (σ ⟨D _, hD _ hp⟩).2.1 p), fun m hm hpm hpm' c hc hcO hc0 hc1 => ?_⟩
      obtain rfl := hpm.2
      exact hd.eq_of_curves hα hα' hO hO' he hc heO hcO he0 hc0 (he1.trans hc1.symm)
        (by rwa [he1]) (by rwa [he1])
    · exact ⟨0, fun m hm hpm => absurd (hpm.2 ▸ hm) hp⟩
  choose w hw using key
  have hσσ (e : ℝ → M) (he : ContMDiff 𝓘(ℝ) I ∞ e) (heO : ∀ t, e t ∈ O) (s t : ℝ) :
      σ ⟨D (e s), hD _ (heO s)⟩ = σ ⟨D (e t), hD _ (heO t)⟩ :=
    congrArg σ (Subtype.ext ((hDD e he heO s t).antisymm (hDD e he heO t s)))
  refine ⟨w, fun e he heO s t p q p' q' hp hq hp' hq' => ?_, fun m hm p p' hp hp' => ?_,
    fun m hm => ?_⟩
  · obtain ⟨⟨c, hc, hcO, hc0, hc1⟩, -, hd⟩ := hσ ⟨D (e s), hD _ (heO s)⟩
    have ha := haff e he s t
    have haO (r : ℝ) : e (s + (t - s) * r) ∈ O := heO _
    have h1 : c 1 = e (s + (t - s) * 0) := by simpa
    have e0 : concat c (fun r => e (s + (t - s) * r)) 0 = c 0 := by
      rw [concat_of_le (by norm_num), smoothTransition.zero_of_nonpos (by norm_num)]
    have e1 : concat c (fun r => e (s + (t - s) * r)) 1 = e t := by
      rw [concat_of_ge h1 (by norm_num), smoothTransition.one_of_one_le (by norm_num)]
      simp
    rw [hw p p' _ (heO s) hp hp' c hc hcO hc0 hc1,
      hw q q' _ (heO t) hq hq' _ (contMDiff_concat hc ha h1) (concat_mem hcO haO)
        (by rw [e0, hc0, hσσ e he heO s t]) e1, ← hσσ e he heO s t]
    have hp₀ := hd.1
    have hp₀' := hd.2.1
    rw [← hc0] at hp₀ hp₀'
    have hφ : ContDiff ℝ ∞ fun r => s + (t - s) * r := by fun_prop
    rw [← hc1] at hp hp'
    rw [carry_concat hα hc ha hcO haO hO h1 hp₀ hp (by simpa using hq),
      carry_concat hα' hc ha hcO haO hO' h1 hp₀' hp' (by simpa using hq'),
      carry_of_eqOn hα he (fun _ => hO _ (heO _)) ha (fun _ => hO _ (haO _)) hφ (fun _ _ => rfl)
        (by rwa [← h1]) (by simpa using hq),
      carry_of_eqOn hα' he (fun _ => hO' _ (heO _)) ha (fun _ => hO' _ (haO _)) hφ (fun _ _ => rfl)
        (by rwa [← h1]) (by simpa using hq')]
    simp [mul_assoc]
  · obtain ⟨⟨c, hc, hcO, hc0, hc1⟩, -, hd⟩ := hσ ⟨D m, hD m hm⟩
    have hp₀ := hd.1
    have hp₀' := hd.2.1
    rw [hw p p' m hm hp hp' c hc hcO hc0 hc1]
    rw [← hc0] at hp₀ hp₀'
    rw [← hc1] at hp hp'
    exact mul_mem (mul_mem (carry_mem_unitary hα' hc (fun _ => hO' _ (hcO _)) hp₀' hp') hd.2.2.1)
      (Unitary.star_mem (carry_mem_unitary hα hc (fun _ => hO _ (hcO _)) hp₀ hp))
  · obtain ⟨⟨c, hc, hcO, hc0, hc1⟩, hQ, hd⟩ := hσ ⟨D m, hD m hm⟩
    have hp₀ := hd.1
    have hp₀' := hd.2.1
    rw [← hc0] at hp₀ hp₀'
    refine ⟨c, hc, hcO, hc1, _, _, hp₀, hp₀', ?_⟩
    have hσ0 : σ ⟨D (c 0), hD _ (hcO 0)⟩ = σ ⟨D m, hD m hm⟩ := by
      subst hc1
      exact hσσ c hc hcO 0 1
    rw [hw _ _ (c 0) (hcO 0) hp₀ hp₀' (fun _ => c 0) contMDiff_const (fun _ => hcO 0)
      (by rw [hσ0, hc0]) rfl, hσ0,
      carry_of_eqOn hα hc (fun _ => hO _ (hcO _)) contMDiff_const (fun _ => hO _ (hcO 0))
        (φ := fun _ => 0) contDiff_const (fun _ _ => rfl) hp₀ hp₀,
      carry_of_eqOn hα' hc (fun _ => hO' _ (hcO _)) contMDiff_const (fun _ => hO' _ (hcO 0))
        (φ := fun _ => 0) contDiff_const (fun _ _ => rfl) hp₀' hp₀',
      carry_self hα hc (fun _ => hO _ (hcO _)) hp₀ hp₀, trans_self hp₀.1,
      carry_self hα' hc (fun _ => hO' _ (hcO _)) hp₀' hp₀', trans_self hp₀'.1]
    simpa using hQ

omit hO hO' in
/-- **Parallel changes of frames are smooth** along changes of pieces, and the potentials give their
derivatives. -/
theorem IsParallelChange.contDiffOn [CStarRing 𝔸] {w : ι × Coord n → ι' × Coord n → 𝔸}
    (hw : IsParallelChange F F' α α' O w)
    (hu : ∀ m ∈ O, ∀ p p', F.IsOver m p → F'.IsOver m p' → w p p' ∈ unitary 𝔸) {i : ι} {j : ι'}
    {U : Set (Coord n)} {ψ : Coord n → Coord n} (hU : IsOpen U)
    (hs : ContMDiffOn 𝓘(ℝ, Coord n) I ∞ (F.chart i) U) (hψ : ContDiffOn ℝ ∞ ψ U)
    (hUO : ∀ x ∈ U, F.chart i x ∈ O ∧ x ∈ F.dom i ∧ F'.IsOver (F.chart i x) (j, ψ x)) :
    ContDiffOn ℝ ∞ (fun x => w (i, x) (j, ψ x)) U ∧ ∀ x ∈ U, ∀ v,
      fderiv ℝ (fun x => w (i, x) (j, ψ x)) x v = w (i, x) (j, ψ x) * α i x v -
        α' j (ψ x) (fderiv ℝ ψ x v) * w (i, x) (j, ψ x) := by
  refine contDiffOn_of_hasLineDerivAt (b := fun z => (α' j (ψ z)).comp (fderiv ℝ ψ z)) (C := 1) hU
    ((hα.1 i).mono fun x hx => (hUO x hx).2.1) ?_ (fun z hz => ?_) fun z hz v => ?_
  · exact ((hα'.1 j).comp hψ fun x hx => (hUO x hx).2.2.1).clm_comp
      (hψ.fderiv_of_isOpen hU (by simp))
  · have : Nontrivial 𝔸 := NormOneClass.nontrivial
    exact (CStarRing.norm_of_mem_unitary (hu _ (hUO z hz).1 (i, z) (j, ψ z)
      ⟨(hUO z hz).2.1, rfl⟩ (hUO z hz).2.2)).le
  · -- a smooth curve in `U` which near the time `0` is the line
    obtain ⟨r, hr, hball⟩ := Metric.nhds_basis_closedBall.mem_iff.1 (hU.mem_nhds hz)
    have hδ : 0 < r / (‖v‖ + 1) := by positivity
    let χ : ContDiffBump (0 : ℝ) := ⟨r / (‖v‖ + 1) / 2, r / (‖v‖ + 1), half_pos hδ, half_lt_self hδ⟩
    let γ : ℝ → Coord n := fun s => z + (χ s * s) • v
    have hγ : ContDiff ℝ ∞ γ :=
      contDiff_const.add ((χ.contDiff.mul contDiff_id).smul contDiff_const)
    have hγU (s : ℝ) : γ s ∈ U := hball (by
      rw [Metric.mem_closedBall, dist_eq_norm, add_sub_cancel_left, norm_smul, norm_mul,
        Real.norm_of_nonneg χ.nonneg]
      rcases lt_or_ge |s| (r / (‖v‖ + 1)) with h | h
      · calc χ s * ‖s‖ * ‖v‖ ≤ 1 * (r / (‖v‖ + 1)) * (‖v‖ + 1) := by
              gcongr
              exacts [χ.le_one, h.le, by linarith]
          _ = r := by field_simp
      · rw [χ.zero_of_le_dist (by rwa [Real.dist_0_eq_abs])]
        simpa using hr.le)
    have hγ0 : γ =ᶠ[𝓝 0] fun s => z + s • v := by
      filter_upwards [χ.eventuallyEq_one] with s hs
      simp [γ, hs]
    have hz0 : γ 0 = z := by simp [γ]
    have hd : deriv γ 0 = v := by
      rw [hγ0.deriv_eq]
      simpa using ((hasDerivAt_id (0 : ℝ)).smul_const v).const_add z |>.deriv
    have he : ContMDiff 𝓘(ℝ) I ∞ (F.chart i ∘ γ) := hs.comp_contMDiff hγ.contMDiff hγU
    have heO (s : ℝ) : (F.chart i ∘ γ) s ∈ O := (hUO _ (hγU s)).1
    have hp (s : ℝ) : F.IsOver ((F.chart i ∘ γ) s) (i, γ s) := ⟨(hUO _ (hγU s)).2.1, rfl⟩
    have hp' (s : ℝ) : F'.IsOver ((F.chart i ∘ γ) s) (j, ψ (γ s)) := (hUO _ (hγU s)).2.2
    have hψγ : ContDiff ℝ 1 fun s => ψ (γ s) := (hψ.comp_contDiff hγ hγU).of_le (by simp)
    have k := hasDerivAt_carry hα he (fun s => ⟨_, hp s⟩) (hp 0) (t := 0)
      (hγ.contDiffAt.of_le (by simp)) (.of_forall hp)
    have k' := hasDerivAt_carry hα' he (fun s => ⟨_, hp' s⟩) (hp' 0) (t := 0) hψγ.contDiffAt
      (.of_forall hp')
    have hall : (fun s => w (i, γ s) (j, ψ (γ s))) = fun s =>
        F'.carry α' (F.chart i ∘ γ) 0 s (j, ψ (γ 0)) (j, ψ (γ s)) * w (i, γ 0) (j, ψ (γ 0)) *
          star (F.carry α (F.chart i ∘ γ) 0 s (i, γ 0) (i, γ s)) :=
      funext fun s => hw _ he heO 0 s _ _ _ _ (hp 0) (hp s) (hp' 0) (hp' s)
    have hψd : deriv (fun s => ψ (γ s)) 0 = fderiv ℝ ψ z v := by
      have h1 := ((hψ.contDiffAt (hU.mem_nhds hz)).differentiableAt (by simp)).hasFDerivAt
      rw [← hz0] at h1
      have h2 := (h1.comp_hasDerivAt 0 (hγ.differentiable (by simp) 0).hasDerivAt).deriv
      rwa [hd, hz0] at h2
    have hD : HasDerivAt (fun s => w (i, γ s) (j, ψ (γ s))) (w (i, z) (j, ψ z) * α i z v -
        α' j (ψ z) (fderiv ℝ ψ z v) * w (i, z) (j, ψ z)) 0 := by
      rw [hall]
      refine ((k'.mul_const _).mul k.star).congr_deriv ?_
      rw [carry_self hα he (fun s => ⟨_, hp s⟩) (hp 0) (hp 0), trans_self (hp 0).1,
        carry_self hα' he (fun s => ⟨_, hp' s⟩) (hp' 0) (hp' 0), trans_self (hp' 0).1, hψd, hd, hz0,
        mul_one, mul_one, star_one, mul_one, one_mul, star_neg, hα.2.1 i z (hUO z hz).2.1, neg_neg]
      noncomm_ring
    refine hD.congr_of_eventuallyEq ?_
    filter_upwards [hγ0] with s hs
    rw [hs]

end GaugeAnalysis.FrameSystem
