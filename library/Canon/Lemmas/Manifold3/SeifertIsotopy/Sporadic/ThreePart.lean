/-
Homotopies of paths made of two ends in discs and a middle.
-/
import Canon.Lemmas.Manifold3.SeifertIsotopy.Sporadic.CurveReparam

/-!
# Paths in three parts

Homotopies of three parts of a path that agree at the joins give a homotopy of the whole path. A
part in a punctured disc is moved in logarithmic coordinates: its last point along a given track
and the part to a given one.

## Main definitions

* `Manifold3.SeifertIsotopy.threePart`

## Main results

* `Manifold3.SeifertIsotopy.exists_log_path`
* `Manifold3.SeifertIsotopy.IsLevelDisc.exists_end_family`
* `Manifold3.SeifertIsotopy.homotopicWithin_threePart`
-/

open Set Function Filter Topology Metric
open scoped Manifold ContDiff unitInterval

noncomputable section

namespace Manifold3.SeifertIsotopy

/-- A continuous logarithm of a path of the plane without the origin, with a given start. -/
theorem exists_log_path {z : ℝ → ℂ} {b : ℝ} (hb : 0 < b) (hz : ContinuousOn z (Icc 0 b))
    (h0 : ∀ s ∈ Icc 0 b, z s ≠ 0) {L₀ : ℂ} (hL : Complex.exp L₀ = z 0) :
    ∃ L : ℝ → ℂ, ContinuousOn L (Icc 0 b) ∧ L 0 = L₀ ∧
      ∀ s ∈ Icc 0 b, Complex.exp (L s) = z s := by
  have hmem : ∀ s : I, b * (s : ℝ) ∈ Icc 0 b := fun s =>
    ⟨mul_nonneg hb.le s.2.1, mul_le_of_le_one_right hb.le s.2.2⟩
  let f : C(I, {w : ℂ // w ≠ 0}) := ⟨fun s => ⟨z (b * s), h0 _ (hmem s)⟩,
    (hz.comp_continuous (by fun_prop) hmem).subtype_mk _⟩
  obtain ⟨Γ, hΓ, hΓ0⟩ := Complex.isCoveringMap_exp.exists_path_lifts f L₀
    (Subtype.ext (show z (b * ((0 : I) : ℝ)) = Complex.exp L₀ by simp [hL]))
  refine ⟨fun s => Γ (projIcc 0 1 zero_le_one (s / b)), Continuous.continuousOn (by fun_prop),
    by simp [hΓ0], fun s hs => ?_⟩
  have := congrArg Subtype.val (congrFun hΓ (projIcc 0 1 zero_le_one (s / b)))
  simp only [comp_apply] at this
  rw [this]
  show z (b * (projIcc 0 1 zero_le_one (s / b) : ℝ)) = z s
  rw [projIcc_of_mem _ ⟨div_nonneg hs.1 hb.le, (div_le_one hb).2 hs.2⟩]
  exact congrArg z (by field_simp)

section ThreePart

variable {X : Type*}

/-- The path over `[a, b]` through `f`, `g` and `k`, each run over `[0, 1]`. -/
def threePart (a b : ℝ) (f g k : ℝ → X) (r : ℝ) : X :=
  if 3 * (r - a) / (b - a) ≤ 1 then f (3 * (r - a) / (b - a))
  else if 3 * (r - a) / (b - a) ≤ 2 then g (3 * (r - a) / (b - a) - 1)
  else k (3 * (r - a) / (b - a) - 2)

theorem threePart_cases {a b : ℝ} (hab : a < b) {r : ℝ} (hr : r ∈ Icc a b) (f g k : ℝ → X) :
    (∃ u ∈ Icc (0 : ℝ) 1, threePart a b f g k r = f u) ∨
      (∃ u ∈ Icc (0 : ℝ) 1, threePart a b f g k r = g u) ∨
      ∃ u ∈ Icc (0 : ℝ) 1, threePart a b f g k r = k u := by
  have h0 : 0 ≤ 3 * (r - a) / (b - a) := div_nonneg (by linarith [hr.1]) (by linarith)
  have h3 : 3 * (r - a) / (b - a) ≤ 3 := by
    rw [div_le_iff₀ (by linarith)]
    linarith [hr.2]
  rw [threePart]
  split_ifs with h1 h2
  · exact Or.inl ⟨_, ⟨h0, h1⟩, rfl⟩
  · exact Or.inr (Or.inl ⟨_, ⟨by linarith, by linarith⟩, rfl⟩)
  · exact Or.inr (Or.inr ⟨_, ⟨by linarith, by linarith⟩, rfl⟩)

theorem threePart_comp {Y : Type*} (φ : X → Y) (a b : ℝ) (f g k : ℝ → X) :
    φ ∘ threePart a b f g k = threePart a b (φ ∘ f) (φ ∘ g) (φ ∘ k) := by
  funext r
  simp only [comp_apply, threePart, apply_ite φ]

theorem threePart_congr {a b : ℝ} (hab : a < b) {f f' g g' k k' : ℝ → X}
    (hf : EqOn f f' (Icc 0 1)) (hg : EqOn g g' (Icc 0 1)) (hk : EqOn k k' (Icc 0 1)) :
    EqOn (threePart a b f g k) (threePart a b f' g' k') (Icc a b) := fun r hr => by
  have h0 : 0 ≤ 3 * (r - a) / (b - a) := div_nonneg (by linarith [hr.1]) (by linarith)
  have h3 : 3 * (r - a) / (b - a) ≤ 3 := by
    rw [div_le_iff₀ (by linarith)]
    linarith [hr.2]
  simp only [threePart]
  split_ifs with h1 h2
  exacts [hf ⟨h0, h1⟩, hg ⟨by linarith, by linarith⟩, hk ⟨by linarith, by linarith⟩]

theorem threePart_left {a b : ℝ} (f g k : ℝ → X) : threePart a b f g k a = f 0 := by
  simp [threePart]

theorem threePart_right {a b : ℝ} (hab : a < b) (f g k : ℝ → X) :
    threePart a b f g k b = k 1 := by
  have h3 : 3 * (b - a) / (b - a) = 3 := by
    field_simp [(sub_pos.2 hab).ne']
  norm_num [threePart, h3]

variable [TopologicalSpace X]

/-- Three families that agree at the joins give a continuous family. -/
theorem continuousOn_threePart {a b : ℝ} (hab : a < b) {f g k : ℝ × ℝ → X} {S : Set ℝ}
    (hS : IsClosed S) (hf : ContinuousOn f (S ×ˢ Icc 0 1)) (hg : ContinuousOn g (S ×ˢ Icc 0 1))
    (hk : ContinuousOn k (S ×ˢ Icc 0 1)) (hfg : ∀ s ∈ S, f (s, 1) = g (s, 0))
    (hgk : ∀ s ∈ S, g (s, 1) = k (s, 0)) :
    ContinuousOn (fun z : ℝ × ℝ => threePart a b (fun u => f (z.1, u)) (fun u => g (z.1, u))
      (fun u => k (z.1, u)) z.2) (S ×ˢ Icc a b) := by
  set v : ℝ → ℝ := fun r => 3 * (r - a) / (b - a)
  have hv : Continuous v := by fun_prop
  set F := fun z : ℝ × ℝ => threePart a b (fun u => f (z.1, u)) (fun u => g (z.1, u))
      (fun u => k (z.1, u)) z.2
  have hsub : ∀ z ∈ S ×ˢ Icc a b, 0 ≤ v z.2 ∧ v z.2 ≤ 3 := fun z hz => by
    refine ⟨div_nonneg (by linarith [hz.2.1]) (by linarith), ?_⟩
    simp only [v]
    rw [div_le_iff₀ (by linarith)]
    linarith [hz.2.2]
  set P₁ := (S ×ˢ Icc a b) ∩ {z | v z.2 ≤ 1}
  set P₂ := (S ×ˢ Icc a b) ∩ {z | 1 ≤ v z.2 ∧ v z.2 ≤ 2}
  set P₃ := (S ×ˢ Icc a b) ∩ {z | 2 ≤ v z.2}
  have hP : IsClosed (S ×ˢ Icc a b) := hS.prod isClosed_Icc
  have hv2 : Continuous fun z : ℝ × ℝ => v z.2 := hv.comp continuous_snd
  have hU : S ×ˢ Icc a b ⊆ P₁ ∪ P₂ ∪ P₃ := fun z hz => by
    rcases le_total (v z.2) 1 with h1 | h1
    · exact Or.inl (Or.inl ⟨hz, h1⟩)
    rcases le_total (v z.2) 2 with h2 | h2
    · exact Or.inl (Or.inr ⟨hz, h1, h2⟩)
    · exact Or.inr ⟨hz, h2⟩
  have e₁ : EqOn F (fun z => f (z.1, v z.2)) P₁ := fun z hz => by
    obtain ⟨-, h1⟩ := hz
    simp only [F, threePart, v, mem_ofPred_eq] at h1 ⊢
    rw [if_pos h1]
  have e₂ : EqOn F (fun z => g (z.1, v z.2 - 1)) P₂ := fun z hz => by
    obtain ⟨hz0, h1, h2⟩ := hz
    simp only [F, threePart, v] at h1 h2 ⊢
    rcases h1.eq_or_lt with he | he
    · rw [if_pos he.ge, ← he, sub_self]
      exact hfg _ hz0.1
    · rw [if_neg he.not_ge, if_pos h2]
  have e₃ : EqOn F (fun z => k (z.1, v z.2 - 2)) P₃ := fun z hz => by
    obtain ⟨hz0, h2⟩ := hz
    simp only [F, threePart, v, mem_ofPred_eq] at h2 ⊢
    rw [if_neg (by linarith)]
    rcases h2.eq_or_lt with he | he
    · rw [if_pos he.ge, ← he, sub_self, show (2 : ℝ) - 1 = 1 by norm_num]
      exact hgk _ hz0.1
    · rw [if_neg he.not_ge]
  refine ContinuousOn.mono ((ContinuousOn.union_of_isClosed ?_ ?_ ?_ ?_).union_of_isClosed
    ?_ ?_ ?_) hU
  · exact (hf.comp (continuous_fst.prodMk hv2).continuousOn
      fun z hz => ⟨hz.1.1, (hsub z hz.1).1, hz.2⟩).congr e₁
  · exact (hg.comp (continuous_fst.prodMk (hv2.sub continuous_const)).continuousOn
      fun z hz => ⟨hz.1.1, sub_nonneg.2 hz.2.1, show v z.2 - 1 ≤ 1 by linarith [hz.2.2]⟩).congr e₂
  · exact hP.inter (isClosed_le hv2 continuous_const)
  · exact hP.inter ((isClosed_le continuous_const hv2).inter (isClosed_le hv2 continuous_const))
  · exact (hk.comp (continuous_fst.prodMk (hv2.sub continuous_const)).continuousOn
      fun z hz => ⟨hz.1.1, sub_nonneg.2 hz.2,
        show v z.2 - 2 ≤ 1 by linarith [(hsub z hz.1).2]⟩).congr e₃
  · exact (hP.inter (isClosed_le hv2 continuous_const)).union
      (hP.inter ((isClosed_le continuous_const hv2).inter (isClosed_le hv2 continuous_const)))
  · exact hP.inter (isClosed_le continuous_const hv2)

/-- Three homotopies that agree at the joins and keep the ends give a homotopy within the set. -/
theorem homotopicWithin_threePart {M : Type} [TopologicalSpace M] {W : Set M} {a b : ℝ}
    (hab : a < b) {f g k : ℝ × ℝ → M} (hf : ContinuousOn f (Icc 0 1 ×ˢ Icc 0 1))
    (hg : ContinuousOn g (Icc 0 1 ×ˢ Icc 0 1)) (hk : ContinuousOn k (Icc 0 1 ×ˢ Icc 0 1))
    (hfW : MapsTo f (Icc 0 1 ×ˢ Icc 0 1) W) (hgW : MapsTo g (Icc 0 1 ×ˢ Icc 0 1) W)
    (hkW : MapsTo k (Icc 0 1 ×ˢ Icc 0 1) W)
    (hfg : ∀ s ∈ Icc (0 : ℝ) 1, f (s, 1) = g (s, 0))
    (hgk : ∀ s ∈ Icc (0 : ℝ) 1, g (s, 1) = k (s, 0))
    (hf0 : ∀ s ∈ Icc (0 : ℝ) 1, f (s, 0) = f (0, 0))
    (hk1 : ∀ s ∈ Icc (0 : ℝ) 1, k (s, 1) = k (0, 1)) :
    HomotopicWithin W a b
      (threePart a b (fun u => f (0, u)) (fun u => g (0, u)) fun u => k (0, u))
      (threePart a b (fun u => f (1, u)) (fun u => g (1, u)) fun u => k (1, u)) := by
  refine ⟨fun z => threePart a b (fun u => f (z.1, u)) (fun u => g (z.1, u))
    (fun u => k (z.1, u)) z.2, continuousOn_threePart hab isClosed_Icc hf hg hk hfg hgk,
    fun z hz => ?_, fun r _ => rfl, fun r _ => rfl, fun s hs => ⟨?_, ?_⟩⟩
  · rcases threePart_cases hab hz.2 (fun u => f (z.1, u)) (fun u => g (z.1, u))
      (fun u => k (z.1, u)) with ⟨u, hu, he⟩ | ⟨u, hu, he⟩ | ⟨u, hu, he⟩ <;> simp only [he]
    exacts [hfW ⟨hz.1, hu⟩, hgW ⟨hz.1, hu⟩, hkW ⟨hz.1, hu⟩]
  · simp only [threePart_left]
    exact hf0 s hs
  · simp only [threePart_right hab]
    exact hk1 s hs

end ThreePart

variable {M : Type} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  {h : M → ℝ} {T R : ℝ} {q : ℂ → M} {Q : M → ℂ} {O : Set M}

/-- The points of a disc other than the centre, in logarithmic coordinates. -/
theorem IsLevelDisc.exp_mem (hq : IsLevelDisc h T q Q O R) {z : ℂ} (hz : z.re < Real.log R) :
    Complex.exp z ∈ ball (0 : ℂ) R := by
  rw [mem_ball_zero_iff, Complex.norm_exp]
  exact (Real.lt_log_iff_exp_lt hq.pos).1 hz

/-- **An end moved in a disc.** The segment from `e` to the start of the track `L`, in logarithmic
coordinates, is moved with its last point along the track, and then to the path `Λ`. -/
theorem IsLevelDisc.exists_end_family (hq : IsLevelDisc h T q Q O R) {L Λ : ℝ → ℂ} {e : ℂ}
    (hL : ContinuousOn L (Icc 0 3)) (hLR : ∀ s ∈ Icc (0 : ℝ) 3, (L s).re < Real.log R)
    (hΛ : ContinuousOn Λ (Icc 0 1)) (hΛR : ∀ u ∈ Icc (0 : ℝ) 1, (Λ u).re < Real.log R)
    (he : e.re < Real.log R) (hΛ0 : Λ 0 = e) (hΛ1 : Λ 1 = L 3) :
    ∃ E : ℝ × ℝ → M, ContinuousOn E (Icc 0 1 ×ˢ Icc 0 1) ∧
      (∀ p ∈ Icc (0 : ℝ) 1 ×ˢ Icc (0 : ℝ) 1, ∃ z : ℂ, z.re < Real.log R ∧
        E p = q (Complex.exp z)) ∧
      (∀ s ∈ Icc (0 : ℝ) 1, E (s, 0) = q (Complex.exp e)) ∧
      (∀ u, E (0, u) = q (Complex.exp ((1 - u) • e + u • L 0))) ∧
      (∀ s ∈ Icc (0 : ℝ) 1, E (s, 1) = q (Complex.exp (L (3 * min (2 * s) 1)))) ∧
      ∀ u, E (1, u) = q (Complex.exp (Λ u)) := by
  set m : ℝ → ℝ := fun s => 3 * min (2 * s) 1
  set θ : ℝ → ℝ := fun s => max (2 * s - 1) 0
  have hm : ∀ s ∈ Icc (0 : ℝ) 1, m s ∈ Icc (0 : ℝ) 3 := fun s hs => by
    constructor <;> simp only [m]
    · have := le_min (by linarith [hs.1] : (0 : ℝ) ≤ 2 * s) zero_le_one
      linarith
    · linarith [min_le_right (2 * s) 1]
  have hθ : ∀ s ∈ Icc (0 : ℝ) 1, θ s ∈ Icc (0 : ℝ) 1 := fun s hs =>
    ⟨le_max_right _ _, max_le (by linarith [hs.2]) zero_le_one⟩
  set Z : ℝ × ℝ → ℂ := fun p =>
    (1 - θ p.1) • ((1 - p.2) • e + p.2 • L (m p.1)) + θ p.1 • Λ p.2
  have hZR : ∀ p ∈ Icc (0 : ℝ) 1 ×ˢ Icc (0 : ℝ) 1, (Z p).re < Real.log R := fun p hp => by
    have hc : Convex ℝ {w : ℂ | w.re < Real.log R} :=
      convex_halfSpace_lt Complex.reLm.isLinear _
    exact hc (hc he (hLR _ (hm _ hp.1)) (by linarith [hp.2.2]) hp.2.1 (by ring)) (hΛR _ hp.2)
      (by linarith [(hθ _ hp.1).2]) (hθ _ hp.1).1 (by ring)
  have hZc : ContinuousOn Z (Icc 0 1 ×ˢ Icc 0 1) := by
    have h1 : ContinuousOn (fun p : ℝ × ℝ => L (m p.1)) (Icc 0 1 ×ˢ Icc 0 1) :=
      hL.comp (by fun_prop) fun p hp => hm _ hp.1
    have h2 : ContinuousOn (fun p : ℝ × ℝ => Λ p.2) (Icc 0 1 ×ˢ Icc 0 1) :=
      hΛ.comp continuous_snd.continuousOn fun p hp => hp.2
    have h3 : Continuous fun p : ℝ × ℝ => θ p.1 := by fun_prop
    exact (((continuous_const.sub h3).continuousOn).smul
      ((Continuous.continuousOn (by fun_prop)).add (continuous_snd.continuousOn.smul h1))).add
      (h3.continuousOn.smul h2)
  refine ⟨fun p => q (Complex.exp (Z p)), hq.continuousOn.comp
    (Complex.continuous_exp.comp_continuousOn hZc) fun p hp => hq.exp_mem (hZR p hp),
    fun p hp => ⟨Z p, hZR p hp, rfl⟩, fun s _ => ?_, fun u => ?_, fun s hs => ?_, fun u => ?_⟩
  · simp only [Z, hΛ0]
    rw [sub_zero, one_smul, zero_smul, add_zero, ← add_smul, sub_add_cancel, one_smul]
  · norm_num [Z, θ, m]
  · simp only [Z, hΛ1, sub_self, zero_smul, zero_add, one_smul]
    rcases le_or_gt (2 * s) 1 with h1 | h1
    · simp [θ, m, max_eq_right (by linarith : 2 * s - 1 ≤ 0)]
    · rw [show m s = 3 by simp [m, min_eq_right h1.le], ← add_smul, sub_add_cancel, one_smul,
        min_eq_right h1.le, mul_one]
  · norm_num [Z, θ]

end Manifold3.SeifertIsotopy
