/-
The changed form extended over the new solid tori.
-/
import Canon.Lemmas.Manifold3.KKT.Universality.Normalised.ChangedForm
import Canon.Lemmas.Manifold3.KKT.Universality.Normalised.PairExtension

/-!
# The changed form on the result of a surgery

Let a two-form be in normal form along the solid tori of the changed components, with respect to
one-forms with tube values there.  The changed form then extends to the pairs of distinct finite
points of the result of the surgery which are not both in one of the closed new solid tori, smooth,
closed and antisymmetric.  So does every such form which equals it where one point is on a solid
torus and the other far from it, as one turned near the diagonal.

## Main definitions and results

* `Manifold3.TubeNormalForm`: the hypotheses.
* `Manifold3.ParallelGluing.exists_changedExtension`: **the extension**.

This file contains lemmas and auxiliary definitions only.
-/

open Set Function Filter Manifold
open scoped Manifold ContDiff Topology Real

set_option maxSynthPendingDepth 3

noncomputable section

namespace Manifold

/-- Three-space. -/
private abbrev E₃ : Type := EuclideanSpace ℝ (Fin 3)

variable {M : Type*} [TopologicalSpace M] [ChartedSpace E₃ M] {A : Type*} [Fintype A]
  {s : A → ℝ} {k : A → A → ℝ} {φ ψ : A → (x : M) → TangentSpace (𝓡 3) x [⋀^Fin 1]→L[ℝ] ℝ}

/-- The values on a solid torus of the form which goes with given coefficients. -/
theorem hasTubeValues_tubeRest {f : ℝ × ℂ → M} {r : ℝ} {m l m' l' : A → ℝ} (c c' : A → ℝ)
    (hφ : ∀ a, HasTubeValues f r (φ a) (m a) (l a))
    (hψ : ∀ a, HasTubeValues f r (ψ a) (m' a) (l' a)) :
    HasTubeValues f r (tubeRest s k φ ψ c c')
      ((∑ a, ∑ b, s a * s b * k a b * c a * m b) - ∑ a, s a * (c a * m' a + c' a * m a))
      ((∑ a, ∑ b, s a * s b * k a b * c a * l b) - ∑ a, s a * (c a * l' a + c' a * l a)) := by
  intro t w hw hwr u
  rw [tubeRest_apply]
  simp only [hφ _ t w hw hwr u, hψ _ t w hw hwr u, sub_div, Finset.sum_div, sub_mul,
    Finset.sum_mul, mul_add, add_div, add_mul, Finset.sum_add_distrib]
  simp only [mul_div_assoc, mul_assoc]
  ring

variable [IsManifold (𝓡 3) ∞ M] {U : Set M}

/-- The form which goes with given coefficients is smooth and closed where the one-forms are. -/
theorem isSmoothFormOn_closed_tubeRest (hφ : ∀ a, IsSmoothFormOn (𝓡 3) U (φ a))
    (hψ : ∀ a, IsSmoothFormOn (𝓡 3) U (ψ a)) (hdφ : ∀ a, ∀ x ∈ U, extDeriv (𝓡 3) (φ a) x = 0)
    (hdψ : ∀ a, ∀ x ∈ U, extDeriv (𝓡 3) (ψ a) x = 0) (m m' : A → ℝ) :
    IsSmoothFormOn (𝓡 3) U (tubeRest s k φ ψ m m') ∧
      ∀ x ∈ U, extDeriv (𝓡 3) (tubeRest s k φ ψ m m') x = 0 := by
  have h1 : ∀ a b, IsSmoothFormOn (𝓡 3) U ((s a * s b * k a b * m a) • φ b) := fun a b =>
    (hφ b).smul _
  have h2 : ∀ a, IsSmoothFormOn (𝓡 3) U (s a • (m a • ψ a + m' a • φ a)) := fun a =>
    (((hψ a).smul _).add ((hφ a).smul _)).smul _
  have h3 : IsSmoothFormOn (𝓡 3) U (∑ a, ∑ b, (s a * s b * k a b * m a) • φ b) :=
    isSmoothFormOn_sum _ fun a _ => isSmoothFormOn_sum _ fun b _ => h1 a b
  refine ⟨h3.sub (isSmoothFormOn_sum _ fun a _ => h2 a), fun x hx => ?_⟩
  rw [tubeRest, h3.extDeriv_sub (isSmoothFormOn_sum _ fun a _ => h2 a) hx,
    extDeriv_sum_apply _ (fun a _ => isSmoothFormOn_sum _ fun b _ => h1 a b) hx,
    extDeriv_sum_apply _ (fun a _ => h2 a) hx, Finset.sum_eq_zero fun a _ => ?_,
    Finset.sum_eq_zero fun a _ => ?_, sub_zero]
  · rw [Manifold.extDeriv_smul, Pi.smul_apply, ((hψ a).smul _).extDeriv_add ((hφ a).smul _) hx,
      Manifold.extDeriv_smul, Manifold.extDeriv_smul, Pi.smul_apply, Pi.smul_apply, hdψ a x hx,
      hdφ a x hx, smul_zero, smul_zero, add_zero, smul_zero]
  · rw [extDeriv_sum_apply _ (fun b _ => h1 a b) hx]
    refine Finset.sum_eq_zero fun b _ => ?_
    rw [Manifold.extDeriv_smul, Pi.smul_apply, hdφ b x hx, smul_zero]

end Manifold

namespace Manifold3

/-- Three-space. -/
private abbrev E₃ : Type := EuclideanSpace ℝ (Fin 3)
/-- The model of pairs of points. -/
private abbrev I₂ : ModelWithCorners ℝ (E₃ × E₃) (ModelProd E₃ E₃) := (𝓡 3).prod (𝓡 3)

variable {M : Type*} [TopologicalSpace M] [ChartedSpace E₃ M] [IsManifold (𝓡 3) ∞ M]
  {ι : Type*} {A : Type*} [Fintype A]

/-- The finite points off the cores. -/
def finiteComplement (κ : ι → ℝ × ℂ → M) (I : Set ι) (p : M) : Set M :=
  (coresOn κ I ∪ {p})ᶜ

/-- The finite points off the cores and off the solid torus `c` of radius `2r`. -/
def farRegion (κ : ι → ℝ × ℂ → M) (I : Set ι) (p : M) (r : ℝ) (c : ι) : Set M :=
  finiteComplement κ I p \ κ c '' {q | ‖q.2‖ ≤ 2 * r}

/-- The two-form `η` is in normal form along the solid tori `κ c`, `c ∈ I`, of radius `r`, with
respect to the one-forms `φ a`, `ψ a` with coefficients `mφ`, `lφ`, `mψ`, `lψ` there: with the
first point on the torus `c` it is the angular form of the core wedge `γ c` plus `b c`, and the
core terms cancel. -/
structure TubeNormalForm (κ : ι → ℝ × ℂ → M) (I : Set ι) (p : M) (r : ℝ)
    (η : (q : M × M) → TangentSpace I₂ q [⋀^Fin 2]→L[ℝ] ℝ) (s : A → ℝ) (k : A → A → ℝ)
    (φ ψ : A → (x : M) → TangentSpace (𝓡 3) x [⋀^Fin 1]→L[ℝ] ℝ)
    (mφ lφ mψ lψ : A → ι → ℝ) (γ : ι → (x : M) → TangentSpace (𝓡 3) x [⋀^Fin 1]→L[ℝ] ℝ)
    (b : ι → (x : M) → TangentSpace (𝓡 3) x [⋀^Fin 2]→L[ℝ] ℝ) : Prop where
  /-- The radius is positive. -/
  pos : 0 < r
  /-- Infinity is off the cores. -/
  infinity : p ∉ coresOn κ I
  /-- The matrix is symmetric. -/
  symm : ∀ a a', k a a' = k a' a
  /-- The form is smooth at pairs of distinct finite points off the cores. -/
  smooth : IsSmoothFormOn I₂
    (finiteComplement κ I p ×ˢ finiteComplement κ I p \ {q | q.1 = q.2}) η
  /-- It is closed there. -/
  closed : ∀ q ∈ finiteComplement κ I p ×ˢ finiteComplement κ I p \ {q | q.1 = q.2},
    extDeriv I₂ η q = 0
  /-- It changes sign with the exchange. -/
  anti : ∀ q ∈ finiteComplement κ I p ×ˢ finiteComplement κ I p \ {q | q.1 = q.2},
    pullback I₂ I₂ Prod.swap η q = -η q
  /-- The first one-forms are smooth. -/
  smooth_φ : ∀ a, IsSmoothFormOn (𝓡 3) (finiteComplement κ I p) (φ a)
  /-- The second one-forms are smooth. -/
  smooth_ψ : ∀ a, IsSmoothFormOn (𝓡 3) (finiteComplement κ I p) (ψ a)
  /-- The first one-forms are closed. -/
  closed_φ : ∀ a, ∀ x ∈ finiteComplement κ I p, extDeriv (𝓡 3) (φ a) x = 0
  /-- The second one-forms are closed. -/
  closed_ψ : ∀ a, ∀ x ∈ finiteComplement κ I p, extDeriv (𝓡 3) (ψ a) x = 0
  /-- The tube values of the first one-forms. -/
  values_φ : ∀ a, ∀ c ∈ I, HasTubeValues (κ c) r (φ a) (mφ a c) (lφ a c)
  /-- The tube values of the second one-forms. -/
  values_ψ : ∀ a, ∀ c ∈ I, HasTubeValues (κ c) r (ψ a) (mψ a c) (lψ a c)
  /-- The part in the second point is smooth. -/
  smooth_part : ∀ c ∈ I, IsSmoothFormOn (𝓡 3) (farRegion κ I p r c) (b c)
  /-- The part in the second point is closed. -/
  closed_part : ∀ c ∈ I, ∀ x ∈ farRegion κ I p r c, extDeriv (𝓡 3) (b c) x = 0
  /-- The part in the second point vanishes on the other solid tori. -/
  part_eq_zero : ∀ c ∈ I, ∀ d ∈ I, c ≠ d → ∀ (θ : ℝ) (z : ℂ), z ≠ 0 → ‖z‖ < r →
    b c (κ d (θ, z)) = 0
  /-- The normal form. -/
  normal : ∀ c ∈ I, ∀ (θ : ℝ) (z : ℂ), z ≠ 0 → ‖z‖ < r → ∀ y ∈ farRegion κ I p r c,
    ∀ (u u' : ℝ × ℂ) (a a' : E₃),
      η (κ c (θ, z), y) ![(tubeDeriv (κ c) (θ, z) u, a), (tubeDeriv (κ c) (θ, z) u', a')] =
        b c y ![a, a'] + (u.1 / (2 * π) * γ c y ![a'] - u'.1 / (2 * π) * γ c y ![a])
  /-- The terms in the angle of the core cancel. -/
  cancel : ∀ c ∈ I, ∀ y ∈ farRegion κ I p r c, ∀ a : E₃,
    γ c y ![a] + tubeRest s k φ ψ (fun a => lφ a c) (fun a => lψ a c) y ![a] = 0
  /-- What remains has no part in the angle of another core. -/
  rest_core : ∀ c ∈ I, ∀ d ∈ I, c ≠ d →
    (∑ a, ∑ a', s a * s a' * k a a' * mφ a c * lφ a' d) -
      ∑ a, s a * (mφ a c * lψ a d + mψ a c * lφ a d) = 0

namespace ParallelGluing

variable {N : Type*} [TopologicalSpace N] [ChartedSpace E₃ N]
  [IsManifold (𝓡 3) ∞ N] {oM : Manifold.Orientation (𝓡 3) M} {κ : ι → ℝ × ℂ → M} {I : Set ι}
  {oN : Manifold.Orientation (𝓡 3) N} (G : ParallelGluing oM κ I oN)

/-- A closed new solid torus. -/
def closedTorus (c : ι) (ρ : ℝ) : Set N := G.tube c '' {q | ‖q.2‖ ≤ ρ}

/-- A closed new solid torus is closed. -/
theorem isClosed_closedTorus [T2Space N] {c : ι} (hc : c ∈ I) (ρ : ℝ) : IsClosed (G.closedTorus c ρ) := by
  have he : G.closedTorus c ρ =
      G.tube c '' (uIcc 0 (2 * π) ×ˢ Metric.closedBall (0 : ℂ) ρ) := by
    refine Subset.antisymm ?_ (image_mono fun q hq => by simpa using hq.2)
    rintro _ ⟨⟨t, w⟩, hw, rfl⟩
    obtain ⟨t', ht', he⟩ := (show Function.Periodic (fun t => G.tube c (t, w)) (2 * π) from
      fun t => G.tube_periodic c hc t w).exists_mem_Ico₀ Real.two_pi_pos t
    exact ⟨(t', w), ⟨(uIcc_of_le Real.two_pi_pos.le).symm ▸ ⟨ht'.1, ht'.2.le⟩,
      by simpa using hw⟩, he.symm⟩
  rw [he]
  exact ((isCompact_uIcc.prod (isCompact_closedBall 0 ρ)).image
    (G.contMDiff_tube c hc).continuous).isClosed

/-- A point of an old solid torus off the core goes into the new one of the same radius. -/
theorem map_mem_closedTorus {c : ι} (hc : c ∈ I) (θ : ℝ) {z : ℂ} (hz : z ≠ 0) {ρ : ℝ}
    (hρ : ‖z‖ ≤ ρ) : G.map (κ c (θ, z)) ∈ G.closedTorus c ρ := by
  have h := G.map_old c hc (-z.arg) θ (Real.log ‖z‖)
  have e : Complex.exp ((Real.log ‖z‖ : ℂ) - ((-z.arg : ℝ) : ℂ) * Complex.I) = z := by
    rw [Complex.ofReal_neg, neg_mul, sub_neg_eq_add]
    exact Complex.exp_log hz
  rw [e] at h
  refine h ▸ mem_image_of_mem _ ?_
  simpa [Complex.norm_exp, Real.exp_log (norm_pos_iff.2 hz)] using hρ

/-- The pairs of distinct finite points not both in one closed new solid torus of radius `2r`. -/
def separatedPairs (p : M) (r : ℝ) : Set (N × N) :=
  {q | q.1 ≠ q.2 ∧ q.1 ≠ G.map p ∧ q.2 ≠ G.map p ∧
    ∀ c ∈ I, ¬(q.1 ∈ G.closedTorus c (2 * r) ∧ q.2 ∈ G.closedTorus c (2 * r))}

/-- The set of these pairs is open for finitely many components. -/
theorem isOpen_separatedPairs [T2Space N] (hI : I.Finite) (p : M) (r : ℝ) :
    IsOpen (G.separatedPairs p r) := by
  have h : G.separatedPairs p r = ({q : N × N | q.1 ≠ q.2} ∩ ({G.map p}ᶜ ×ˢ {G.map p}ᶜ)) ∩
      ⋂ c ∈ I, (G.closedTorus c (2 * r) ×ˢ G.closedTorus c (2 * r))ᶜ := by
    ext q
    simp [separatedPairs, and_assoc]
  rw [h]
  exact ((isOpen_ne_fun continuous_fst continuous_snd).inter
    (isOpen_compl_singleton.prod isOpen_compl_singleton)).inter (hI.isOpen_biInter fun c hc =>
      ((G.isClosed_closedTorus hc _).prod (G.isClosed_closedTorus hc _)).isOpen_compl)

variable {p : M} {r : ℝ} {η : (q : M × M) → TangentSpace I₂ q [⋀^Fin 2]→L[ℝ] ℝ}
  {s : A → ℝ} {k : A → A → ℝ} {φ ψ : A → (x : M) → TangentSpace (𝓡 3) x [⋀^Fin 1]→L[ℝ] ℝ}
  {mφ lφ mψ lψ : A → ι → ℝ} {γ : ι → (x : M) → TangentSpace (𝓡 3) x [⋀^Fin 1]→L[ℝ] ℝ}
  {b : ι → (x : M) → TangentSpace (𝓡 3) x [⋀^Fin 2]→L[ℝ] ℝ}

/-- A point whose image is finite and outside the closed new torus is far from the old one. -/
theorem mem_farRegion_of_map {c : ι} (hc : c ∈ I) {x : M} (hx : x ∉ coresOn κ I)
    (hxZ : G.map x ∈ (G.closedTorus c (2 * r) ∪ {G.map p})ᶜ) : x ∈ farRegion κ I p r c := by
  refine ⟨fun hx' => hx'.elim hx fun e => hxZ (Or.inr ((show x = p from e) ▸ rfl)), ?_⟩
  rintro ⟨⟨θ, z⟩, hz, rfl⟩
  refine hxZ (Or.inl (G.map_mem_closedTorus hc θ ?_ hz))
  rintro rfl
  exact hx (mem_coresOn.2 ⟨c, hc, θ, rfl⟩)

/-- The parts of the changed form with the first point on a changed solid torus, on the finite
points of the result of the surgery outside the closed new torus. -/
theorem exists_changedParts [T2Space N] (h : TubeNormalForm κ I p r η s k φ ψ mφ lφ mψ lψ γ b) {c : ι}
    (hc : c ∈ I) :
    ∃ (b' : (y : N) → TangentSpace (𝓡 3) y [⋀^Fin 2]→L[ℝ] ℝ)
      (β' : (y : N) → TangentSpace (𝓡 3) y [⋀^Fin 1]→L[ℝ] ℝ),
      IsSmoothFormOn (𝓡 3) (G.closedTorus c (2 * r) ∪ {G.map p})ᶜ b' ∧
      IsSmoothFormOn (𝓡 3) (G.closedTorus c (2 * r) ∪ {G.map p})ᶜ β' ∧
      G.HasTubeParts (changedForm η s k φ ψ)
        (finiteComplement κ I p ×ˢ finiteComplement κ I p \ {q | q.1 = q.2}) r c
        (G.closedTorus c (2 * r) ∪ {G.map p})ᶜ b' β' := by
  set Z := (G.closedTorus c (2 * r) ∪ {G.map p})ᶜ
  have hZ : IsOpen Z := ((G.isClosed_closedTorus hc _).union isClosed_singleton).isOpen_compl
  have hfar : ∀ x ∉ coresOn κ I, G.map x ∈ Z → x ∈ farRegion κ I p r c := fun x hx =>
    G.mem_farRegion_of_map hc hx
  have hd : ∀ d ∈ I, (∃ t, G.tube d (t, 0) ∈ Z) → c ≠ d := by
    rintro d - ⟨t, ht⟩ rfl
    exact ht (Or.inl ⟨(t, 0), by simp [h.pos.le], rfl⟩)
  obtain ⟨b', hb', -, hbe⟩ := G.exists_zeroExtension hZ h.pos (α := b c)
    (fun x hx hxZ => ⟨(h.smooth_part c hc).mono (singleton_subset_iff.2 (hfar x hx hxZ)),
      h.closed_part c hc x (hfar x hx hxZ)⟩)
    fun d hdI ht θ z hz hzr => h.part_eq_zero c hc d hdI (hd d hdI ht) θ z hz hzr
  have hrest := isSmoothFormOn_closed_tubeRest (s := s) (k := k) h.smooth_φ h.smooth_ψ h.closed_φ
    h.closed_ψ (fun a => mφ a c) (fun a => mψ a c)
  obtain ⟨β', hβ', -, hβe⟩ := G.exists_oneFormExtension hZ h.pos
    (fun x hx hxZ => ⟨hrest.1.mono (singleton_subset_iff.2 (hfar x hx hxZ).1),
      hrest.2 x (hfar x hx hxZ).1⟩)
    (m := fun d => (∑ a, ∑ a', s a * s a' * k a a' * mφ a c * mφ a' d) -
      ∑ a, s a * (mφ a c * mψ a d + mψ a c * mφ a d))
    fun d hdI ht => by
      have hv := hasTubeValues_tubeRest (s := s) (k := k) (fun a => mφ a c) (fun a => mψ a c)
        (fun a => h.values_φ a d hdI) (fun a => h.values_ψ a d hdI)
      rwa [h.rest_core c hc d hdI (hd d hdI ht)] at hv
  refine ⟨b', β', hb', hβ', fun θ z hz hzr _ y hy hyZ _ u u' a a' => ?_⟩
  have hyf := hfar y hy hyZ
  have hy' : G.map y ∈ G.oldImage := mem_image_of_mem _ hy
  refine (changedForm_tube_apply (fun a => h.values_φ a c hc) (fun a => h.values_ψ a c hc) hz hzr
    u u' a a' (h.normal c hc θ z hz hzr y hyf u u' a a') (h.cancel c hc y hyf a)
    (h.cancel c hc y hyf a')).trans ?_
  rw [hbe _ hyZ hy', hβe _ hyZ hy']
  have e1 : ∀ v : E₃, G.pushForm (tubeRest s k φ ψ (fun a => mφ a c) fun a => mψ a c) (G.map y)
      ![mfderiv (𝓡 3) (𝓡 3) G.map y v] =
        tubeRest s k φ ψ (fun a => mφ a c) (fun a => mψ a c) y ![v] := fun v =>
    (congrArg (G.pushForm _ (G.map y)) (funext fun i => by fin_cases i; rfl)).trans
      (G.pushForm_map _ hy ![v])
  have e2 : G.pushForm (b c) (G.map y)
      ![mfderiv (𝓡 3) (𝓡 3) G.map y a, mfderiv (𝓡 3) (𝓡 3) G.map y a'] = b c y ![a, a'] :=
    (congrArg (G.pushForm _ (G.map y)) (funext fun i => by fin_cases i <;> rfl)).trans
      (G.pushForm_map _ hy ![a, a'])
  rw [e1, e1, e2]

/-- **Extension over the new solid tori.**  A smooth closed antisymmetric form on pairs off the
cores which equals the changed form where the first point is on a changed solid torus and the
second far from it extends to the pairs of distinct finite points not both in one closed new
torus, smooth, closed and antisymmetric. -/
theorem exists_changedExtension [T2Space M] [T2Space N] (hI : I.Finite)
    (h : TubeNormalForm κ I p r η s k φ ψ mφ lφ mψ lψ γ b)
    {α : (q : M × M) → TangentSpace I₂ q [⋀^Fin 2]→L[ℝ] ℝ}
    (hα : IsSmoothFormOn I₂
      (finiteComplement κ I p ×ˢ finiteComplement κ I p \ {q | q.1 = q.2}) α)
    (hdα : ∀ q ∈ finiteComplement κ I p ×ˢ finiteComplement κ I p \ {q | q.1 = q.2},
      extDeriv I₂ α q = 0)
    (hanti : ∀ q ∈ finiteComplement κ I p ×ˢ finiteComplement κ I p \ {q | q.1 = q.2},
      pullback I₂ I₂ Prod.swap α q = -α q)
    (heq : ∀ c ∈ I, ∀ (θ : ℝ) (z : ℂ), z ≠ 0 → ‖z‖ < r → ∀ y ∈ farRegion κ I p r c,
      α (κ c (θ, z), y) = changedForm η s k φ ψ (κ c (θ, z), y)) :
    ∃ θ : (q : N × N) → TangentSpace I₂ q [⋀^Fin 2]→L[ℝ] ℝ,
      IsSmoothFormOn I₂ (G.separatedPairs p r) θ ∧
      (∀ q ∈ G.separatedPairs p r, extDeriv I₂ θ q = 0) ∧
      (∀ q ∈ G.separatedPairs p r, pullback I₂ I₂ Prod.swap θ q = -θ q) ∧
      ∀ q ∈ G.separatedPairs p r, q.1 ∈ G.oldImage → q.2 ∈ G.oldImage →
        θ q = G.pushPairs α q := by
  have hFo : IsOpen (finiteComplement κ I p) :=
    (G.isClosed_cores.union isClosed_singleton).isOpen_compl
  refine G.exists_pairExtension
    ((hFo.prod hFo).sdiff (isClosed_eq continuous_fst continuous_snd)) hα hdα hanti
    (G.isOpen_separatedPairs hI p r)
    (fun q hq => ⟨Ne.symm hq.1, hq.2.2.1, hq.2.1, fun c hc hq' => hq.2.2.2 c hc ⟨hq'.2, hq'.1⟩⟩)
    (fun x y hx hy hq => ⟨⟨fun e => e.elim hx fun e => hq.2.1 (congrArg G.map e),
      fun e => e.elim hy fun e => hq.2.2.1 (congrArg G.map e)⟩,
      fun e => hq.1 (congrArg G.map e)⟩) h.pos fun c hc t z hz => ?_
  obtain ⟨b', β', hb', hβ', hparts⟩ := G.exists_changedParts h hc
  refine ⟨_, b', β', ((G.isClosed_closedTorus hc _).union isClosed_singleton).isOpen_compl,
    fun hz' => ?_, hb', hβ', fun θ z hz hzr hnm y hy hyZ hW u u' a a' => ?_⟩
  · exact hz'.elim (fun hz' => hz.2.2.2 c hc ⟨⟨(t, 0), by simp [h.pos.le], rfl⟩, hz'⟩) hz.2.2.1
  · rw [heq c hc θ z hz hzr y (G.mem_farRegion_of_map hc hy hyZ)]
    exact hparts θ z hz hzr hnm y hy hyZ hW u u' a a'

end ParallelGluing

end Manifold3

end
