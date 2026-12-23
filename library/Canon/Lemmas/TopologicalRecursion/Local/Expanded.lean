/-
Germs known through the expansion of their even part.
-/
import Canon.Lemmas.TopologicalRecursion.Local.LocalFrame

/-!
# Expanded germs and the diagonal

A germ is expanded when its odd part is holomorphic and its even part is approximated by a given
function.  A symmetric sum of products of expanded germs at `ζ` and `-ζ` is the sum of the
products of their approximations up to a germ that vanishes at `0`.  In a frame the bidifferential
at conjugate points and the differential of the mode `0` have constant terms with the same value.

## Main definitions

* `TopologicalRecursion.Local.IsExpanded`, `TopologicalRecursion.Local.IsJet`.

## Main results

* `TopologicalRecursion.Local.IsExpanded.vanishesAt_sum_mul`: symmetric sums of products.
* `TopologicalRecursion.Local.IsLocalFrame.vanishesAt_diagonal`: the diagonal.
-/

noncomputable section

namespace TopologicalRecursion.Local

open Filter
open scoped Topology

/-- The odd part of `f` is holomorphic at `0` and `P` approximates the even part. -/
def IsExpanded (L : ℕ) (f P : ℂ → ℂ) : Prop :=
  IsApprox L (evenPart f) P ∧
    ∃ o, AnalyticAt ℂ o 0 ∧ ∀ᶠ ζ in 𝓝[≠] (0 : ℂ), f ζ - f (-ζ) = o ζ

theorem tendsto_neg_nhdsNE : Tendsto (fun ζ : ℂ => -ζ) (𝓝[≠] 0) (𝓝[≠] 0) := by
  refine tendsto_nhdsWithin_iff.2 ⟨?_, ?_⟩
  · simpa using (continuous_neg.tendsto (0 : ℂ)).mono_left nhdsWithin_le_nhds
  · filter_upwards [self_mem_nhdsWithin] with ζ hζ
    exact neg_ne_zero.2 hζ

variable {L : ℕ} {f f' P P' : ℂ → ℂ}

theorem IsExpanded.congr (h : IsExpanded L f P) (he : f =ᶠ[𝓝[≠] 0] f') : IsExpanded L f' P := by
  obtain ⟨h1, o, ho, hoe⟩ := h
  refine ⟨h1.congr ?_, o, ho, ?_⟩
  · filter_upwards [he, tendsto_neg_nhdsNE.eventually he] with ζ a b
    simp only [evenPart, a, b]
  · filter_upwards [hoe, he, tendsto_neg_nhdsNE.eventually he] with ζ a b c
    rw [← b, ← c, a]

theorem IsExpanded.add (h : IsExpanded L f P) (h' : IsExpanded L f' P') :
    IsExpanded L (fun ζ => f ζ + f' ζ) fun ζ => P ζ + P' ζ := by
  obtain ⟨h1, o, ho, hoe⟩ := h
  obtain ⟨h1', o', ho', hoe'⟩ := h'
  refine ⟨(h1.add h1').congr (Eventually.of_forall fun ζ => by simp only [evenPart]; ring),
    fun ζ => o ζ + o' ζ, ho.fun_add ho', ?_⟩
  filter_upwards [hoe, hoe'] with ζ a b
  linear_combination a + b

theorem IsExpanded.const_mul (h : IsExpanded L f P) (c : ℂ) :
    IsExpanded L (fun ζ => c * f ζ) fun ζ => c * P ζ := by
  obtain ⟨h1, o, ho, hoe⟩ := h
  refine ⟨(h1.const_mul c).congr (Eventually.of_forall fun ζ => by simp only [evenPart]; ring),
    fun ζ => c * o ζ, analyticAt_const.fun_mul ho, ?_⟩
  filter_upwards [hoe] with ζ a
  linear_combination c * a

theorem IsExpanded.zero (L : ℕ) : IsExpanded L (fun _ => 0) fun _ => 0 :=
  ⟨(IsApprox.refl L _).congr (Eventually.of_forall fun ζ => by simp [evenPart]),
    fun _ => 0, analyticAt_const, Eventually.of_forall fun ζ => sub_self _⟩

theorem IsExpanded.sum {ι : Type*} (s : Finset ι) {F G : ι → ℂ → ℂ}
    (h : ∀ i ∈ s, IsExpanded L (F i) (G i)) :
    IsExpanded L (fun ζ => ∑ i ∈ s, F i ζ) fun ζ => ∑ i ∈ s, G i ζ := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using IsExpanded.zero L
  | insert i s hi ih =>
    simp only [Finset.sum_insert hi]
    exact (h i (Finset.mem_insert_self i s)).add (ih fun j hj => h j (Finset.mem_insert_of_mem hj))

/-- The holomorphic odd part vanishes at `0`. -/
theorem IsExpanded.exists_odd (h : IsExpanded L f P) :
    ∃ o, AnalyticAt ℂ o 0 ∧ o 0 = 0 ∧ ∀ᶠ ζ in 𝓝[≠] (0 : ℂ), f ζ - f (-ζ) = o ζ := by
  obtain ⟨-, o, ho, hoe⟩ := h
  refine ⟨o, ho, ?_, hoe⟩
  have h1 : Tendsto o (𝓝[≠] 0) (𝓝 (o 0)) := ho.continuousAt.tendsto.mono_left nhdsWithin_le_nhds
  have h2 : Tendsto (fun ζ => -o ζ) (𝓝[≠] 0) (𝓝 (-o 0)) := h1.neg
  have he : (fun ζ => o (-ζ)) =ᶠ[𝓝[≠] 0] fun ζ => -o ζ := by
    filter_upwards [hoe, tendsto_neg_nhdsNE.eventually hoe] with ζ a b
    rw [← a, ← b, neg_neg, neg_sub]
  have := tendsto_nhds_unique (h1.comp tendsto_neg_nhdsNE) (h2.congr' he.symm)
  linear_combination this / 2

/-- **A symmetric sum of products at opposite points.** -/
theorem IsExpanded.vanishesAt_sum_mul {ι : Type*} (s : Finset ι) (w : ι → ℂ) (τ : ι → ι)
    (hs : ∀ i ∈ s, τ i ∈ s) (hinv : ∀ i ∈ s, τ (τ i) = i) (hw : ∀ i ∈ s, w (τ i) = w i)
    {F G : ι → ℂ → ℂ} (h : ∀ i ∈ s, IsExpanded L (F i) (G i)) {M : ℕ} (hML : M < L)
    (hG : ∀ i ∈ s, ∃ q, AnalyticAt ℂ q 0 ∧ ∀ᶠ ζ in 𝓝[≠] (0 : ℂ), ζ ^ M * G i ζ = q ζ) :
    VanishesAt (fun ζ => ∑ i ∈ s, w i * (F i ζ * F (τ i) (-ζ)) -
      ∑ i ∈ s, w i * (G i ζ * G (τ i) ζ)) 0 := by
  classical
  choose! o ho ho0 hoe using fun i (hi : i ∈ s) => (h i hi).exists_odd
  choose! q hq hqe using hG
  set E : ι → ℂ → ℂ := fun i => evenPart (F i) with hE
  have hev : ∀ i ∈ s, VanishesAt (fun ζ => w i * (E i ζ * E (τ i) ζ - G i ζ * G (τ i) ζ)) 0 := by
    intro i hi
    obtain ⟨p, hp, hpe⟩ := (h i hi).1
    obtain ⟨p', hp', hpe'⟩ := (h _ (hs i hi)).1
    obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_lt hML
    refine ⟨fun ζ => w i * (ζ ^ (d + 1) * (q i ζ * p' ζ + q (τ i) ζ * p ζ) +
      ζ ^ (M + d + 1 + (M + d + 1)) * (p ζ * p' ζ)),
      analyticAt_const.fun_mul (((analyticAt_id.pow _).fun_mul
        (((hq i hi).fun_mul hp').fun_add ((hq _ (hs i hi)).fun_mul hp))).fun_add
          ((analyticAt_id.pow _).fun_mul (hp.fun_mul hp'))), by simp, ?_⟩
    filter_upwards [hpe, hpe', hqe i hi, hqe _ (hs i hi)] with ζ a b c d'
    rw [show E i ζ = evenPart (F i) ζ from rfl, show E (τ i) ζ = evenPart (F (τ i)) ζ from rfl,
      a, b, ← c, ← d']
    ring
  have hodd : ∀ i ∈ s, VanishesAt (fun ζ => -(w i * (o i ζ * o (τ i) ζ) / 4)) 0 := fun i hi =>
    ⟨_, ((analyticAt_const.fun_mul ((ho i hi).fun_mul (ho _ (hs i hi)))).fun_div analyticAt_const
      (by norm_num : (4 : ℂ) ≠ 0)).fun_neg, by simp [ho0 i hi], EventuallyEq.rfl⟩
  refine ((VanishesAt.sum s hev).add (VanishesAt.sum s hodd)).congr ?_
  have hall : ∀ᶠ ζ in 𝓝[≠] (0 : ℂ), ∀ i ∈ s, F i ζ - F i (-ζ) = o i ζ :=
    (eventually_all_finset s).2 hoe
  filter_upwards [hall] with ζ hζ
  have hterm : ∀ i ∈ s, w i * (F i ζ * F (τ i) (-ζ)) =
      w i * (E i ζ * E (τ i) ζ) + -(w i * (o i ζ * o (τ i) ζ) / 4) +
        (w i * (o i ζ * E (τ i) ζ) / 2 - w i * (E i ζ * o (τ i) ζ) / 2) := by
    intro i hi
    rw [← hζ i hi, ← hζ _ (hs i hi)]
    simp only [hE, evenPart]
    ring
  have hcross : ∑ i ∈ s, w i * (o i ζ * E (τ i) ζ) / 2 =
      ∑ i ∈ s, w i * (E i ζ * o (τ i) ζ) / 2 := by
    refine Finset.sum_bij' (fun i _ => τ i) (fun i _ => τ i) (fun i hi => hs i hi)
      (fun i hi => hs i hi) (fun i hi => hinv i hi) (fun i hi => hinv i hi) fun i hi => ?_
    rw [hw i hi, hinv i hi]
    ring
  rw [Finset.sum_congr rfl hterm]
  simp only [Finset.sum_add_distrib, Finset.sum_sub_distrib, hcross, mul_sub]
  ring

/-- The `2`-jet of a germ at `0` is `c₀, c₁, c₂`. -/
def IsJet (f : ℂ → ℂ) (c₀ c₁ c₂ : ℂ) : Prop :=
  ∃ h, AnalyticAt ℂ h 0 ∧ ∀ᶠ ζ in 𝓝 (0 : ℂ), f ζ = c₀ + c₁ * ζ + c₂ * ζ ^ 2 + ζ ^ 3 * h ζ

theorem IsJet.mul {c₀ c₁ c₂ d₀ d₁ d₂ : ℂ} (h : IsJet f c₀ c₁ c₂) (h' : IsJet f' d₀ d₁ d₂) :
    IsJet (fun ζ => f ζ * f' ζ) (c₀ * d₀) (c₀ * d₁ + c₁ * d₀)
      (c₀ * d₂ + c₁ * d₁ + c₂ * d₀) := by
  obtain ⟨g, hg, e⟩ := h
  obtain ⟨g', hg', e'⟩ := h'
  have hpoly : ∀ a b c : ℂ, AnalyticAt ℂ (fun ζ : ℂ => a + b * ζ + c * ζ ^ 2) 0 := fun a b c =>
    ((analyticAt_const.fun_add (analyticAt_const.fun_mul analyticAt_id)).fun_add
      (analyticAt_const.fun_mul (analyticAt_id.pow 2)))
  refine ⟨fun ζ => c₁ * d₂ + c₂ * d₁ + c₂ * d₂ * ζ +
    (c₀ + c₁ * ζ + c₂ * ζ ^ 2) * g' ζ + (d₀ + d₁ * ζ + d₂ * ζ ^ 2) * g ζ +
      ζ ^ 3 * (g ζ * g' ζ),
    (((analyticAt_const.fun_add (analyticAt_const.fun_mul analyticAt_id)).fun_add
      ((hpoly _ _ _).fun_mul hg')).fun_add ((hpoly _ _ _).fun_mul hg)).fun_add
        ((analyticAt_id.pow 3).fun_mul (hg.fun_mul hg')), ?_⟩
  filter_upwards [e, e'] with ζ a b
  rw [a, b]
  ring

theorem IsJet.comp_neg {c₀ c₁ c₂ : ℂ} (h : IsJet f c₀ c₁ c₂) :
    IsJet (fun ζ => f (-ζ)) c₀ (-c₁) c₂ := by
  obtain ⟨g, hg, e⟩ := h
  have hneg : Tendsto (fun ζ : ℂ => -ζ) (𝓝 0) (𝓝 0) := by
    simpa using (continuous_neg.tendsto (0 : ℂ))
  refine ⟨fun ζ => -g (-ζ),
    (AnalyticAt.fun_comp (by simpa using hg) analyticAt_id.neg).fun_neg, ?_⟩
  filter_upwards [hneg.eventually e] with ζ a
  rw [a]
  ring

theorem IsJet.sub {c₀ c₁ c₂ d₀ d₁ d₂ : ℂ} (h : IsJet f c₀ c₁ c₂) (h' : IsJet f' d₀ d₁ d₂) :
    IsJet (fun ζ => f ζ - f' ζ) (c₀ - d₀) (c₁ - d₁) (c₂ - d₂) := by
  obtain ⟨g, hg, e⟩ := h
  obtain ⟨g', hg', e'⟩ := h'
  refine ⟨fun ζ => g ζ - g' ζ, hg.fun_sub hg', ?_⟩
  filter_upwards [e, e'] with ζ a b
  rw [a, b]
  ring

/-- A germ with vanishing jet, over `ζ ^ 2` and a unit, vanishes at `0`. -/
theorem IsJet.vanishesAt_div (h : IsJet f 0 0 0) {u : ℂ → ℂ} (hu : AnalyticAt ℂ u 0)
    (hu0 : u 0 ≠ 0) : VanishesAt (fun ζ => f ζ / (ζ ^ 2 * u ζ)) 0 := by
  obtain ⟨g, hg, e⟩ := h
  refine ⟨fun ζ => ζ * g ζ / u ζ, (analyticAt_id.fun_mul hg).fun_div hu hu0, by simp, ?_⟩
  filter_upwards [mem_nhdsWithin_of_mem_nhds e, self_mem_nhdsWithin] with ζ a (hζ : ζ ≠ 0)
  rw [a]
  field_simp
  ring

/-- A constant that vanishes at `0` is zero. -/
theorem eq_zero_of_vanishesAt_const {c : ℂ} {a : ℂ} (h : VanishesAt (fun _ => c) a) : c = 0 := by
  obtain ⟨t, ht, ht0, he⟩ := h
  have h1 : Tendsto (fun _ : ℂ => c) (𝓝[≠] a) (𝓝 (t a)) :=
    (ht.continuousAt.tendsto.mono_left nhdsWithin_le_nhds).congr' he.symm
  rw [ht0] at h1
  exact tendsto_nhds_unique tendsto_const_nhds h1

variable {dx dy σ : ℂ → ℂ} {a κ : ℂ} {ρ τ : ℂ → ℂ}

/-- **The diagonal**: the bidifferential at conjugate points and with one point at `a`. -/
theorem IsLocalFrame.vanishesAt_diagonal (hF : IsLocalFrame dx dy σ a ρ τ κ) :
    ∃ A : ℂ,
      VanishesAt (fun ζ => deriv τ ζ * deriv τ (-ζ) / (τ ζ - τ (-ζ)) ^ 2 -
        (1 / (4 * ζ ^ 2) + A)) 0 ∧
      VanishesAt (fun ζ => deriv τ 0 * deriv τ ζ / (τ ζ - a) ^ 2 - (1 / ζ ^ 2 + A)) 0 := by
  set b₁ := taylorCoeff 0 1 τ with hb₁
  set b₂ := taylorCoeff 0 2 τ with hb₂
  set b₃ := taylorCoeff 0 3 τ with hb₃
  have hb : b₁ = deriv τ 0 := by simp [hb₁, taylorCoeff]
  have hb0 : b₁ ≠ 0 := hb ▸ hF.deriv_inv_ne
  set A := (b₁ * b₃ - b₂ ^ 2) / b₁ ^ 2 with hA
  obtain ⟨h4, hh4, he4⟩ := exists_eq_sum_taylorCoeff hF.analyticAt_inv 4
  have hexp : ∀ ζ, τ ζ = a + b₁ * ζ + b₂ * ζ ^ 2 + b₃ * ζ ^ 3 + ζ ^ 4 * h4 ζ := fun ζ => by
    rw [he4 ζ]
    simp [Finset.sum_range_succ, taylorCoeff_zero, hF.inv_zero, hb₁, hb₂, hb₃]
  obtain ⟨e, hea, hee⟩ : ∃ e, AnalyticAt ℂ e 0 ∧
      ∀ ζ, deriv τ ζ = b₁ + 2 * b₂ * ζ + 3 * b₃ * ζ ^ 2 + ζ ^ 3 * e ζ := by
    obtain ⟨e, hea, hee⟩ := exists_eq_sum_taylorCoeff hF.analyticAt_inv.deriv 3
    refine ⟨e, hea, fun ζ => ?_⟩
    rw [hee ζ]
    simp [Finset.sum_range_succ, taylorCoeff_deriv, hb₁, hb₂, hb₃]
    ring
  set D : ℂ → ℂ := fun ζ => b₁ + b₂ * ζ + b₃ * ζ ^ 2 + ζ ^ 3 * h4 ζ with hD
  have hDan : AnalyticAt ℂ D 0 :=
    (((analyticAt_const.fun_add (analyticAt_const.fun_mul analyticAt_id)).fun_add
      (analyticAt_const.fun_mul (analyticAt_id.pow 2))).fun_add
        ((analyticAt_id.pow 3).fun_mul hh4))
  have hneg4 : AnalyticAt ℂ (fun ζ => h4 (-ζ)) 0 :=
    AnalyticAt.fun_comp (by rwa [neg_zero]) analyticAt_id.neg
  set U : ℂ → ℂ := fun ζ => b₁ + b₃ * ζ ^ 2 + ζ ^ 3 * ((h4 ζ - h4 (-ζ)) / 2) with hU
  have hUan : AnalyticAt ℂ U 0 :=
    (analyticAt_const.fun_add (analyticAt_const.fun_mul (analyticAt_id.pow 2))).fun_add
      ((analyticAt_id.pow 3).fun_mul ((hh4.fun_sub hneg4).fun_div analyticAt_const two_ne_zero))
  have jd : IsJet (deriv τ) b₁ (2 * b₂) (3 * b₃) := ⟨e, hea, Eventually.of_forall hee⟩
  have jD : IsJet D b₁ b₂ b₃ := ⟨h4, hh4, Eventually.of_forall fun ζ => rfl⟩
  have jU : IsJet U b₁ 0 b₃ := ⟨fun ζ => (h4 ζ - h4 (-ζ)) / 2,
    (hh4.fun_sub hneg4).fun_div analyticAt_const two_ne_zero,
    Eventually.of_forall fun ζ => by simp only [hU]; ring⟩
  have jc : ∀ c : ℂ, IsJet (fun ζ => 1 + c * ζ ^ 2) 1 0 c := fun c =>
    ⟨fun _ => 0, analyticAt_const, Eventually.of_forall fun ζ => by ring⟩
  have jk : ∀ c : ℂ, IsJet (fun _ => c) c 0 0 := fun c =>
    ⟨fun _ => 0, analyticAt_const, Eventually.of_forall fun ζ => by ring⟩
  have hD0 : D 0 ^ 2 ≠ 0 := by simp [hD, hb0]
  have hU0 : U 0 ^ 2 ≠ 0 := by simp [hU, hb0]
  have j1 : IsJet (fun ζ => deriv τ ζ * deriv τ (-ζ) - U ζ * U ζ * (1 + 4 * A * ζ ^ 2)) 0 0 0 := by
    have h := (jd.mul jd.comp_neg).sub ((jU.mul jU).mul (jc (4 * A)))
    convert h using 1 <;> first | rfl | ring1 | (simp only [hA]; field_simp; ring)
  have j2 : IsJet (fun ζ => deriv τ 0 * deriv τ ζ - D ζ * D ζ * (1 + A * ζ ^ 2)) 0 0 0 := by
    have h := ((jk b₁).mul jd).sub ((jD.mul jD).mul (jc A))
    rw [← hb]
    convert h using 1 <;> first | rfl | ring1 | (simp only [hA]; field_simp; ring)
  refine ⟨A, ?_, ?_⟩
  · refine ((j1.vanishesAt_div (analyticAt_const.fun_mul (hUan.fun_pow 2))
      (u := fun ζ => 4 * U ζ ^ 2) (mul_ne_zero (by norm_num : (4 : ℂ) ≠ 0) hU0))).congr ?_
    filter_upwards [self_mem_nhdsWithin,
      mem_nhdsWithin_of_mem_nhds (hUan.continuousAt.eventually_ne (show U 0 ≠ 0 from fun h => hU0 (by simp [h])))]
      with ζ (hζ : ζ ≠ 0) hUζ
    rw [show τ ζ - τ (-ζ) = 2 * ζ * U ζ by rw [hexp ζ, hexp (-ζ), hU]; ring]
    field_simp
    ring
  · refine (j2.vanishesAt_div (hDan.fun_pow 2) hD0).congr ?_
    filter_upwards [self_mem_nhdsWithin,
      mem_nhdsWithin_of_mem_nhds (hDan.continuousAt.eventually_ne (show D 0 ≠ 0 from fun h => hD0 (by simp [h])))]
      with ζ (hζ : ζ ≠ 0) hDζ
    rw [show τ ζ - a = ζ * D ζ by rw [hexp ζ, hD]; ring]
    field_simp

end TopologicalRecursion.Local
