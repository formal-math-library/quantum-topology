/-
Lemmas only: families of variations of a disc from variations of its points.
-/
import Canon.Lemmas.FloerAnalysis.NICE.RegularSlots
import Canon.Lemmas.FloerAnalysis.NICE.VariationFamily
import Canon.Lemmas.HeegaardFloer.MultiplicityPositive

/-!
# Variations of the points of a disc

The points of a disc in the symmetric product that meets the diagonal nowhere are strips of the
surface.  When each of them has a holomorphic family of variations with one complex parameter, that
is tangent to the curves at the edges and of moderate growth at the ends, these make up a family of
variations of the disc.

## Main definitions

* `RefinedNotions.OpenBookClass.IsSlotEnd`: the growth at an end.
* `RefinedNotions.OpenBookClass.IsSlotVariation`: the families of variations of a point.

## Main results

* `RefinedNotions.OpenBookClass.isVariationFamily_mk`: the family of variations of the disc.
-/

open Set Metric Filter SymmetricProductSpace
open HeegaardFloer FloerAnalysis FloerAnalysis.NICE
open scoped Manifold ContDiff Topology Real

noncomputable section

namespace RefinedNotions.OpenBookClass

variable {S : Type*} [TopologicalSpace S] [ChartedSpace ℂ S]

/-- Along the filter `l` the strip `v` tends to `p` and the derivative of its variations `w` in the
chart there grows at most like `1 + exp (-π t)`. -/
def IsSlotEnd (v : ℂ → S) (w : ℂ → ℂ → S) (p : S) (l : Filter (ℝ × ℝ)) : Prop :=
  Tendsto (fun q => v (planePoint q)) l (𝓝 p) ∧ ∃ C : ℝ, ∀ᶠ q in l,
    ‖fderiv ℝ (fun s => chartAt ℂ p (w (planePoint q) s)) 0‖ ≤ C * (1 + Real.exp (-(π * q.2)))

/-- The maps `w` are a *family of variations* of the strip `v` of the surface, with edges in `B` and
`A` and ends at `x` and `y`: they are holomorphic and immersed at `0` over the open strip, near an
edge their derivative in a chart extends smoothly, at the edge its real multiples are velocities of
curves in `B` and `A`, and it has moderate growth at the ends. -/
structure IsSlotVariation (A B : Set S) (x y : S) (v : ℂ → S) (w : ℂ → ℂ → S) : Prop where
  holomorphic : ∀ ζ : ℂ, ζ.re ∈ Ioo (0 : ℝ) 1 →
    ContMDiffAt 𝓘(ℂ, ℂ × ℂ) 𝓘(ℂ) ω (fun a => w a.1 a.2) (ζ, 0)
  value : ∀ ζ : ℂ, ζ.re ∈ Ioo (0 : ℝ) 1 → w ζ 0 = v ζ
  deriv_ne_zero : ∀ ζ : ℂ, ζ.re ∈ Ioo (0 : ℝ) 1 → deriv (fun s => chartAt ℂ (v ζ) (w ζ s)) 0 ≠ 0
  edge : ∀ q ∈ strip, q ∉ openStrip → ∃ N ∈ 𝓝[strip] q, ∃ ν : ℝ × ℝ → ℂ,
    ContDiffOn ℝ ∞ ν N ∧
    (∀ q' ∈ N, v (planePoint q') ∈ (chartAt ℂ (v (planePoint q))).source) ∧
    ContDiffOn ℝ ∞ (fun q' => chartAt ℂ (v (planePoint q)) (v (planePoint q'))) N ∧
    (∀ q' ∈ N ∩ openStrip, HasDerivAt
      (fun s => chartAt ℂ (v (planePoint q)) (w (planePoint q') s)) (ν q') 0) ∧
    ∀ s : ℝ, ∃ γ : ℝ → S, γ 0 = v (planePoint q) ∧ MDifferentiableAt 𝓘(ℝ, ℝ) 𝓘(ℝ, ℂ) γ 0 ∧
      HasDerivAt (fun ε => chartAt ℂ (v (planePoint q)) (γ ε)) (s * ν q) 0 ∧
      ∀ᶠ ε in 𝓝 0, (q.1 = 0 → γ ε ∈ B) ∧ (q.1 = 1 → γ ε ∈ A)
  top : IsSlotEnd v w y (comap Prod.snd atTop ⊓ 𝓟 openStrip)
  bottom : IsSlotEnd v w x (comap Prod.snd atBot ⊓ 𝓟 openStrip)

variable [RiemannSurface S] [Nonempty S] {d : ℕ}

/-- A map into a symmetric product with holomorphic slots is holomorphic. -/
theorem contMDiffAt_mk {V : Type*} [NormedAddCommGroup V] [NormedSpace ℂ V] {g : V → Fin d → S}
    {a : V} (hg : ∀ k, ContMDiffAt 𝓘(ℂ, V) 𝓘(ℂ) ω (fun b => g b k) a) :
    ContMDiffAt 𝓘(ℂ, V) 𝓘(ℂ, Fin d → ℂ) ω (fun b => (mk (g b) : SymmetricProductSpace S d)) a := by
  refine contMDiffAt_iff_target.2 ⟨mk.continuous.continuousAt.comp
    (continuousAt_pi.2 fun k => (hg k).continuousAt), ?_⟩
  obtain ⟨hφ, hsrc⟩ :=
    Classical.choose_spec (exists_mem_maximalAtlas_forall_mem_source (mk (g a)))
  set φ := Classical.choose (exists_mem_maximalAtlas_forall_mem_source (mk (g a)))
  refine contMDiffAt_iff_contDiffAt.2 ?_
  have hslot : ContDiffAt ℂ ω (fun b k => φ (g b k)) a := contDiffAt_pi.2 fun k =>
    contMDiffAt_iff_contDiffAt.1 ((contMDiffAt_of_mem_maximalAtlas hφ
      (hsrc _ (mem_points_mk.2 ⟨k, rfl⟩))).comp a (hg k))
  exact ((contDiff_coefficients_id_mk (r := ω)).contDiffAt.comp a hslot).congr_of_eventuallyEq
    (Eventually.of_forall fun b => coefficients_mk_eq φ (g b))

omit [RiemannSurface S] [Nonempty S] in
/-- A holomorphic map into the surface is smooth for the real structures. -/
theorem contMDiffAt_real {V : Type*} [NormedAddCommGroup V] [NormedSpace ℂ V] {g : V → S} {a : V}
    (hg : ContMDiffAt 𝓘(ℂ, V) 𝓘(ℂ) ω g a) : ContMDiffAt 𝓘(ℝ, V) 𝓘(ℝ, ℂ) ∞ g a :=
  ⟨hg.1, (hg.2.restrict_scalars ℝ).of_le le_top⟩

/-- A family of tuples with one parameter for each of its distinct points is immersed in the
symmetric product when the points are. -/
theorem injective_flatDeriv_mk {p : Fin d → S} (hp : Function.Injective p) {g : Fin d → ℂ → S}
    (hg : ∀ k, ContMDiffAt 𝓘(ℂ) 𝓘(ℂ) ω (g k) 0) (h0 : ∀ k, g k 0 = p k)
    (hd : ∀ k, deriv (fun s => chartAt ℂ (p k) (g k s)) 0 ≠ 0) :
    Function.Injective (GLUB.flatDeriv (fun z : Fin d → ℂ =>
      (mk fun k => g k (z k) : SymmetricProductSpace S d)) 0 : (Fin d → ℂ) →L[ℝ] (Fin d → ℂ)) := by
  have hr : ∀ k, MDifferentiableAt 𝓘(ℝ, Fin d → ℂ) 𝓘(ℝ, ℂ) (fun z : Fin d → ℂ => g k (z k)) 0 :=
    fun k => ((contMDiffAt_real (hg k)).mdifferentiableAt (by simp)).comp (0 : Fin d → ℂ)
      (differentiableAt_apply (𝕜 := ℝ) k (0 : Fin d → ℂ)).mdifferentiableAt
  have hp0 : (fun k => g k ((0 : Fin d → ℂ) k)) = p := funext h0
  rw [flatDeriv_mk_eq hr, hp0]
  intro v v' hv
  funext k
  obtain ⟨F, U, W, hU, hpU, hW, hpW, hF, hFe⟩ :=
    MultiplicityPositive.exists_analyticAt_entry (p₀ := p) (k₀ := k) rfl fun j hj => hp hj
  have hcont : ContinuousAt (fun z : Fin d → ℂ => (mk fun k => g k (z k) :
      SymmetricProductSpace S d)) 0 :=
    mk.continuous.continuousAt.comp (continuousAt_pi.2 fun k => (hr k).continuousAt)
  have hev : (fun z : Fin d → ℂ => chartAt ℂ (p k) (g k (z k))) =ᶠ[𝓝 0]
      F ∘ fun z => extChartAt 𝓘(ℝ, Fin d → ℂ) (mk p : SymmetricProductSpace S d)
        (mk fun k => g k (z k)) := by
    filter_upwards [hcont.preimage_mem_nhds (hW.mem_nhds (by rwa [hp0])),
      (hr k).continuousAt.preimage_mem_nhds (hU.mem_nhds (by
        show g k ((0 : Fin d → ℂ) k) ∈ U
        rwa [Pi.zero_apply, h0]))] with z hz hzk
    exact (hFe _ hz k hzk).symm
  have hf : DifferentiableAt ℝ (fun z : Fin d → ℂ =>
      extChartAt 𝓘(ℝ, Fin d → ℂ) (mk p : SymmetricProductSpace S d) (mk fun k => g k (z k))) 0 := by
    refine mdifferentiableAt_iff_differentiableAt.1 (MDifferentiableAt.comp (0 : Fin d → ℂ)
      ?_ (mdifferentiableAt_mk hr))
    rw [hp0]
    exact (contMDiffAt_extChartAt (n := 1)).mdifferentiableAt one_ne_zero
  have hF' : DifferentiableAt ℝ F (extChartAt 𝓘(ℝ, Fin d → ℂ) (mk p : SymmetricProductSpace S d)
      (mk fun k => g k ((0 : Fin d → ℂ) k))) := by
    rw [hp0]
    exact hF.differentiableAt.restrictScalars ℝ
  have hk : HasFDerivAt (fun z : Fin d → ℂ => chartAt ℂ (p k) (g k (z k)))
      ((deriv (fun s => chartAt ℂ (p k) (g k s)) 0 •
        (ContinuousLinearMap.proj k : (Fin d → ℂ) →L[ℂ] ℂ)).restrictScalars ℝ) 0 := by
    have h1 := (differentiableAt_of_deriv_ne_zero (hd k)).hasDerivAt
    have h2 := HasDerivAt.comp_hasFDerivAt (0 : Fin d → ℂ)
      (h₂ := fun s => chartAt ℂ (p k) (g k s)) (f := fun z : Fin d → ℂ => z k) h1
      (hasFDerivAt_apply (𝕜 := ℂ) k (0 : Fin d → ℂ))
    exact h2.restrictScalars ℝ
  have he := (hk.congr_of_eventuallyEq hev.symm).unique (HasFDerivAt.comp (0 : Fin d → ℂ)
    (g := F) hF'.hasFDerivAt hf.hasFDerivAt)
  have h3 := (congrArg (fun L : (Fin d → ℂ) →L[ℝ] ℂ => L v) he).trans ((congrArg
    (fderiv ℝ F _) hv).trans (congrArg (fun L : (Fin d → ℂ) →L[ℝ] ℂ => L v') he).symm)
  exact mul_left_cancel₀ (hd k) h3

variable {A B : Fin d → Set S} {px py : Fin d → S} {v : Fin d → ℂ → S} {w : Fin d → ℂ → ℂ → S}

omit [Nonempty S] in
/-- One slot of a family of tuples with one parameter for each point. -/
theorem hasFDerivAt_chart_slot {φ : OpenPartialHomeomorph S ℂ}
    (hφ : φ ∈ IsManifold.maximalAtlas 𝓘(ℂ) ω S) {g : ℂ → S} (hg : ContMDiffAt 𝓘(ℂ) 𝓘(ℂ) ω g 0)
    (hs : g 0 ∈ φ.source) (k : Fin d) :
    MDifferentiableAt 𝓘(ℝ, Fin d → ℂ) 𝓘(ℝ, ℂ) (fun z : Fin d → ℂ => g (z k)) 0 ∧
      ∀ z, fderiv ℝ (fun z : Fin d → ℂ => φ (g (z k))) 0 z =
        fderiv ℝ (fun s => φ (g s)) 0 (z k) := by
  have h1 := (contMDiffAt_real hg).mdifferentiableAt (by simp)
  have h2 := differentiableAt_chart_comp hφ h1 hs
  refine ⟨h1.comp (0 : Fin d → ℂ)
    (differentiableAt_apply (𝕜 := ℝ) k (0 : Fin d → ℂ)).mdifferentiableAt, fun z => ?_⟩
  have h3 : HasFDerivAt (fun z : Fin d → ℂ => φ (g (z k))) _ 0 :=
    HasFDerivAt.comp (0 : Fin d → ℂ) (g := fun s => φ (g s)) (f := fun z : Fin d → ℂ => z k)
      h2.hasFDerivAt (hasFDerivAt_apply (𝕜 := ℝ) k (0 : Fin d → ℂ))
  rw [h3.fderiv]
  rfl

/-- **The growth at an end.** -/
theorem exists_end_bound_mk {p : Fin d → S} {l : Filter (ℝ × ℝ)} (hl : l ≤ 𝓟 openStrip)
    (hw : ∀ k, ∀ ζ : ℂ, ζ.re ∈ Ioo (0 : ℝ) 1 →
      ContMDiffAt 𝓘(ℂ) 𝓘(ℂ) ω (w k ζ) 0 ∧ w k ζ 0 = v k ζ)
    (h : ∀ k, IsSlotEnd (v k) (w k) (p k) l) :
    ∃ C : ℝ, ∀ᶠ q in l, ‖fderiv ℝ (fun z : Fin d → ℂ => extChartAt 𝓘(ℝ, Fin d → ℂ)
      (mk p : SymmetricProductSpace S d) (mk fun k => w k (planePoint q) (z k))) 0‖ ≤
        C * (1 + Real.exp (-(π * q.2))) := by
  choose ht C hC using h
  obtain ⟨K, hK, N, hN, hbound⟩ := exists_norm_fderiv_mk_le (Fin d → ℂ) (p₀ := p)
    (φ := fun k => chartAt ℂ (p k)) (fun k => IsManifold.chart_mem_maximalAtlas _)
    fun k => mem_chart_source ℂ _
  refine ⟨K * ∑ k, |C k|, ?_⟩
  filter_upwards [hl (mem_principal_self _), eventually_all.2 hC,
    (tendsto_pi_nhds.2 ht).eventually hN, eventually_all.2 fun k =>
      (ht k).eventually ((chartAt ℂ (p k)).open_source.mem_nhds (mem_chart_source ℂ _))]
    with q hq hCq hqN hqs
  have hζ : (planePoint q).re ∈ Ioo (0 : ℝ) 1 := by simpa [planePoint] using hq.1
  have hv0 : (fun k => w k (planePoint q) ((0 : Fin d → ℂ) k)) = fun k => v k (planePoint q) :=
    funext fun k => (hw k _ hζ).2
  have hslot := fun k => hasFDerivAt_chart_slot (IsManifold.chart_mem_maximalAtlas (p k))
    (hw k _ hζ).1 ((hw k _ hζ).2.symm ▸ hqs k) k
  have hpos : 0 ≤ 1 + Real.exp (-(π * q.2)) := by positivity
  have hsum : 0 ≤ ∑ k, |C k| := Finset.sum_nonneg fun k _ => abs_nonneg _
  rw [mul_assoc]
  refine hbound (fun z k => w k (planePoint q) (z k)) 0 (by rw [hv0]; exact hqN)
    (fun k => (hslot k).1) _ (mul_nonneg hsum hpos) fun k => ?_
  refine ContinuousLinearMap.opNorm_le_bound _ (mul_nonneg hsum hpos) fun z => ?_
  rw [(hslot k).2]
  refine (ContinuousLinearMap.le_opNorm _ _).trans (mul_le_mul ((hCq k).trans
    (mul_le_mul_of_nonneg_right ((le_abs_self _).trans
      (Finset.single_le_sum (fun k _ => abs_nonneg (C k)) (Finset.mem_univ k))) hpos))
    (norm_le_pi_norm z k) (norm_nonneg _) (mul_nonneg hsum hpos))

/-- **The family near an edge.** -/
theorem exists_edge_mk {σ : Equiv.Perm (Fin d)}
    (h : ∀ k, IsSlotVariation (A k) (B (σ k)) (px k) (py k) (v k) (w k)) {q : ℝ × ℝ}
    (hq : q ∈ strip) (hq' : q ∉ openStrip) :
    ∃ N ∈ 𝓝[strip] q, ∃ r > 0, ∃ Q : ℝ × ℝ → (Fin d → ℂ) → SymmetricProductSpace S d,
      ContMDiffOn 𝓘(ℝ, (ℝ × ℝ) × (Fin d → ℂ)) 𝓘(ℝ, Fin d → ℂ) ∞ (fun a => Q a.1 a.2)
        (N ×ˢ ball 0 r) ∧
      (∀ q' ∈ N, Q q' 0 = mk fun k => v k (planePoint q')) ∧
      (∀ q' ∈ N ∩ openStrip, (GLUB.flatDeriv (Q q') 0 : (Fin d → ℂ) →L[ℝ] (Fin d → ℂ)) =
        GLUB.flatDeriv (fun z : Fin d → ℂ =>
          (mk fun k => w k (planePoint q') (z k) : SymmetricProductSpace S d)) 0) ∧
      ∀ z ∈ realVectors d, ∃ γ : ℝ → SymmetricProductSpace S d,
        MDifferentiableAt 𝓘(ℝ, ℝ) 𝓘(ℝ, Fin d → ℂ) γ 0 ∧
        γ 0 = mk (fun k => v k (planePoint q)) ∧
        (∀ᶠ ε in 𝓝 0, (q.1 = 0 → γ ε ∈ torus B) ∧ (q.1 = 1 → γ ε ∈ torus A)) ∧
        (GLUB.flatDeriv γ 0 1 : Fin d → ℂ) = GLUB.flatDeriv (Q q) 0 z := by
  choose N hN ν hν hsrc hG hder htan using fun k => (h k).edge q hq hq'
  set e : Fin d → OpenPartialHomeomorph S ℂ := fun k => chartAt ℂ (v k (planePoint q)) with he
  set M := ⋂ k, N k
  have hM : M ∈ 𝓝[strip] q := Filter.iInter_mem.2 hN
  have hqM : q ∈ M := mem_of_mem_nhdsWithin hq hM
  have hMN : ∀ k, M ⊆ N k := iInter_subset N
  set G : Fin d → ℝ × ℝ → ℂ := fun k q' => e k (v k (planePoint q')) with hGdef
  set F : Fin d → (ℝ × ℝ) × (Fin d → ℂ) → ℂ := fun k x => G k x.1 + x.2 k * ν k x.1 with hFdef
  have hF : ∀ k, ContDiffOn ℝ ∞ (F k) (M ×ˢ univ) := fun k =>
    ((hG k).comp contDiffOn_fst fun y hy => hMN k hy.1).add
      (((contDiff_apply ℝ ℂ k).comp contDiff_snd).contDiffOn.mul
        ((hν k).comp contDiffOn_fst fun y hy => hMN k hy.1))
  have hF0 : ∀ k q', F k (q', 0) = G k q' := fun k q' => by simp [hFdef]
  have hFt : ∀ k, ∀ᶠ x in 𝓝[M ×ˢ univ] (q, 0), F k x ∈ (e k).target := fun k =>
    ((hF k).continuousOn (q, 0) ⟨hqM, trivial⟩).preimage_mem_nhdsWithin
      ((e k).open_target.mem_nhds (by
        rw [hF0]
        exact (e k).map_source (hsrc k q (hMN k hqM))))
  obtain ⟨O, hOo, hqO, hO⟩ := mem_nhdsWithin.1 (eventually_all.2 hFt)
  obtain ⟨δ, hδ, hδO⟩ := Metric.isOpen_iff.1 hOo (q, 0) hqO
  have hNt : ∀ x ∈ (M ∩ ball q δ) ×ˢ ball (0 : Fin d → ℂ) δ, ∀ k, F k x ∈ (e k).target :=
    fun x hx => hO ⟨hδO (by rw [← ball_prod_same]; exact ⟨hx.1.2, hx.2⟩), hx.1.1, trivial⟩
  set qs : ℝ × ℝ → (Fin d → ℂ) → Fin d → S := fun q' z k => (e k).symm (F k (q', z)) with hqs
  have hqs0 : ∀ q' ∈ M, qs q' 0 = fun k => v k (planePoint q') := fun q' hq' => funext fun k => by
    rw [hqs]
    simp only [hF0]
    exact (e k).left_inv (hsrc k q' (hMN k hq'))
  have hqsd : ∀ q' ∈ M ∩ ball q δ, ∀ k,
      MDifferentiableAt 𝓘(ℝ, Fin d → ℂ) 𝓘(ℝ, ℂ) (fun z => qs q' z k) 0 ∧
      ∀ z, fderiv ℝ (fun z => e k (qs q' z k)) 0 z = z k * ν k q' := by
    intro q' hq' k
    have hd : HasFDerivAt (fun z : Fin d → ℂ => F k (q', z)) (((ContinuousLinearMap.proj k :
        (Fin d → ℂ) →L[ℂ] ℂ).smulRight (ν k q')).restrictScalars ℝ) 0 :=
      ((((ContinuousLinearMap.proj k : (Fin d → ℂ) →L[ℂ] ℂ).smulRight
        (ν k q')).restrictScalars ℝ).hasFDerivAt).const_add (G k q')
    have hev : (fun z => e k (qs q' z k)) =ᶠ[𝓝 0] fun z => F k (q', z) := by
      filter_upwards [hd.continuousAt.preimage_mem_nhds ((e k).open_target.mem_nhds
        (hNt (q', 0) ⟨hq', mem_ball_self hδ⟩ k))] with z hz
      exact (e k).right_inv hz
    refine ⟨?_, fun v => by rw [hev.fderiv_eq, hd.fderiv]; rfl⟩
    exact (((contMDiffOn_chart_symm (I := 𝓘(ℝ, ℂ)) (n := ∞)).contMDiffAt
      ((e k).open_target.mem_nhds
        (hNt (q', 0) ⟨hq', mem_ball_self hδ⟩ k))).mdifferentiableAt (by simp)).comp 0
      (mdifferentiableAt_iff_differentiableAt.2 hd.differentiableAt)
  refine ⟨M ∩ ball q δ, inter_mem hM (nhdsWithin_le_nhds (ball_mem_nhds q hδ)), δ, hδ,
    fun q' z => mk (qs q' z), fun x hx => contMDiffWithinAt_mk fun k => ?_,
    fun q' hq' => congrArg mk (hqs0 q' hq'.1), fun q' hq' => ?_, fun z hz => ?_⟩
  · exact ((contMDiffOn_chart_symm (I := 𝓘(ℝ, ℂ)) (n := ∞)).comp
      (((hF k).mono (prod_mono inter_subset_left (subset_univ _))).contMDiffOn)
      fun y hy => hNt y hy k) x hx
  · have hζ : (planePoint q').re ∈ Ioo (0 : ℝ) 1 := by simpa [planePoint] using hq'.2.1
    have hw : ∀ k, ContMDiffAt 𝓘(ℂ) 𝓘(ℂ) ω (w k (planePoint q')) 0 := fun k =>
      ((h k).holomorphic _ hζ).comp (0 : ℂ)
        (contMDiffAt_iff_contDiffAt.2 (contDiffAt_const.prodMk contDiffAt_id))
    have hslot := fun k => hasFDerivAt_chart_slot (IsManifold.chart_mem_maximalAtlas
      (v k (planePoint q))) (hw k) ((h k).value _ hζ ▸ hsrc k q' (hMN k hq'.1.1)) k
    refine ContinuousLinearMap.ext fun z => flatDeriv_mk_apply_eq (fun k => (hqsd q' hq'.1 k).1)
      (fun k => (hslot k).1) (by
        rw [hqs0 q' hq'.1.1]; exact funext fun k => ((h k).value _ hζ).symm) fun k => ?_
    refine ⟨e k, IsManifold.chart_mem_maximalAtlas _,
      (congrFun (hqs0 q' hq'.1.1) k).symm ▸ hsrc k q' (hMN k hq'.1.1), ?_⟩
    rw [(hqsd q' hq'.1 k).2, (hslot k).2]
    have := (hder k q' ⟨hMN k hq'.1.1, hq'.2⟩).hasFDerivAt.restrictScalars ℝ
    rw [this.fderiv]
    simp
  · have hqN : q ∈ M ∩ ball q δ := ⟨hqM, mem_ball_self hδ⟩
    choose γ hγ0 hγd hγv hγm using fun k => htan k (z k).re
    refine ⟨fun ε => mk fun k => γ k ε, mdifferentiableAt_mk hγd, congrArg mk (funext hγ0), ?_, ?_⟩
    · filter_upwards [eventually_all.2 hγm] with ε hε
      refine ⟨fun h0 => ⟨(fun k => γ k ε) ∘ σ.symm, fun k => ?_,
        ((mk_eq_mk_iff _ _).2 ⟨σ.symm, rfl⟩).symm⟩, fun h1 => ⟨_, fun k => (hε k).2 h1, rfl⟩⟩
      have := (hε (σ.symm k)).1 h0
      rwa [σ.apply_symm_apply] at this
    · refine flatDeriv_mk_apply_eq hγd (fun k => (hqsd q hqN k).1)
        (by rw [hqs0 q hqM]; exact funext hγ0) fun k => ?_
      refine ⟨e k, IsManifold.chart_mem_maximalAtlas _, (hγ0 k).symm ▸ mem_chart_source ℂ _, ?_⟩
      rw [(hqsd q hqN k).2, show z k = ((z k).re : ℂ) from Complex.ext rfl (by simpa using hz k),
        ← (hγv k).deriv]
      exact fderiv_apply_one_eq_deriv

/-- **The family of variations of a disc** from those of its points. -/
theorem isVariationFamily_mk {σ : Equiv.Perm (Fin d)}
    (h : ∀ k, IsSlotVariation (A k) (B (σ k)) (px k) (py k) (v k) (w k))
    {u : C(closedBall (0 : ℂ) 1, SymmetricProductSpace S d)}
    (hu : ∀ q ∈ strip, stripForm u q = mk fun k => v k (planePoint q))
    (hinj : ∀ ζ : ℂ, ζ.re ∈ Ioo (0 : ℝ) 1 → Function.Injective fun k => v k ζ) :
    IsVariationFamily (torus A) (torus B) (mk px) (mk py) u fun ζ z => mk fun k => w k ζ (z k) := by
  have hw : ∀ k, ∀ ζ : ℂ, ζ.re ∈ Ioo (0 : ℝ) 1 →
      ContMDiffAt 𝓘(ℂ) 𝓘(ℂ) ω (w k ζ) 0 ∧ w k ζ 0 = v k ζ := fun k ζ hζ =>
    ⟨((h k).holomorphic _ hζ).comp (0 : ℂ)
      (contMDiffAt_iff_contDiffAt.2 (contDiffAt_const.prodMk contDiffAt_id)), (h k).value ζ hζ⟩
  refine
    { holomorphic := fun ζ hζ => contMDiffAt_mk fun k => ?_
      value := fun ζ hζ => ?_
      injective := fun ζ hζ => injective_flatDeriv_mk (hinj ζ hζ) (fun k => (hw k ζ hζ).1)
        (fun k => (hw k ζ hζ).2) fun k => (h k).deriv_ne_zero ζ hζ
      edge := fun q hq hq' => ?_
      end_top := ?_
      end_bottom := ?_ }
  · exact ContMDiffAt.comp (g := fun a : ℂ × ℂ => w k a.1 a.2)
      (f := fun a : ℂ × (Fin d → ℂ) => (a.1, a.2 k)) (ζ, (0 : Fin d → ℂ)) ((h k).holomorphic ζ hζ)
      (contMDiffAt_iff_contDiffAt.2 (contDiffAt_fst.prodMk
        ((contDiff_apply ℂ ℂ k).comp contDiff_snd).contDiffAt))
  · rw [hu _ ⟨Ioo_subset_Icc_self hζ, trivial⟩]
    refine congrArg mk (funext fun k => ?_)
    rw [show planePoint (ζ.re, ζ.im) = ζ from Complex.re_add_im ζ]
    exact (h k).value ζ hζ
  · obtain ⟨N, hN, r, hr, Q, h1, h2, h3, h4⟩ := exists_edge_mk h hq hq'
    refine ⟨N ∩ strip, inter_mem hN self_mem_nhdsWithin, r, hr, Q,
      h1.mono (prod_mono inter_subset_left Subset.rfl), fun q' hq' => (h2 q' hq'.1).trans
        (hu q' hq'.2).symm, fun q' hq' => h3 q' ⟨hq'.1.1, hq'.2⟩, fun z hz => ?_⟩
    rw [hu q hq]
    exact h4 z hz
  · obtain ⟨C, hC⟩ := exists_end_bound_mk inf_le_right hw fun k => (h k).top
    rw [eventually_inf_principal, eventually_comap, eventually_atTop] at hC
    obtain ⟨R, hR⟩ := hC
    exact ⟨R, C, fun q hq hqR => hR q.2 hqR q rfl hq⟩
  · obtain ⟨C, hC⟩ := exists_end_bound_mk inf_le_right hw fun k => (h k).bottom
    rw [eventually_inf_principal, eventually_comap, eventually_atBot] at hC
    obtain ⟨R, hR⟩ := hC
    exact ⟨R, C, fun q hq hqR => hR q.2 hqR q rfl hq⟩

end RefinedNotions.OpenBookClass

end
