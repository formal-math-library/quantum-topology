import Canon.Other.Proofs.Lemmas.Analysis.BranchCoordinates
import Canon.Other.Proofs.Lemmas.Knot.SurfaceReidemeister.Windows
import Canon.Other.Proofs.Lemmas.Manifold.GraphSplitting.Squash
import Mathlib.Geometry.Manifold.PartitionOfUnity

/-!
# Extending values given along transversal curves

Values given along closed curves in a surface, which may cross each other transversally, extend
to a smooth function on the surface, smoothly in a parameter, whenever they agree at the
crossings.
-/

noncomputable section

open Set Filter Function
open scoped Manifold ContDiff Topology

namespace Canon

/-- A smooth function that is the identity near `0` and takes values in a given neighbourhood. -/
lemma exists_contDiff_squash {δ : ℝ} (hδ : 0 < δ) :
    ∃ θ : ℝ → ℝ, ContDiff ℝ ∞ θ ∧ (∀ᶠ s in 𝓝 0, θ s = s) ∧ ∀ s, |θ s| < δ := by
  refine ⟨GraphSplitting.squashTo (δ / 4) (δ / 8), GraphSplitting.contDiff_squashTo, ?_,
    fun s => (GraphSplitting.abs_squashTo_lt (by positivity) (by positivity) s).trans (by linarith)⟩
  filter_upwards [Metric.closedBall_mem_nhds (0 : ℝ) (show (0 : ℝ) < δ / 4 by positivity)] with s hs
  exact GraphSplitting.squashTo_eq_self (by positivity) (by simpa using hs)

/-- Two vectors of the plane with vanishing cross product are linearly dependent. -/
lemma planeCross_ne_zero_of_linearIndependent {v w : ℝ × ℝ}
    (h : LinearIndependent ℝ ![v, w]) : Link.planeCross v w ≠ 0 := by
  intro h0
  rw [Link.planeCross] at h0
  have key := LinearIndependent.pair_iff.1 h
  obtain ⟨h₁, h₁'⟩ := key w.2 (-v.2)
    (Prod.ext (by simp; linarith) (by simp; ring))
  obtain ⟨h₂, h₂'⟩ := key w.1 (-v.1)
    (Prod.ext (by simp; ring) (by simp; linarith))
  exact one_ne_zero (key 1 0 (Prod.ext (by simpa using h₂') (by simpa using h₁'))).1

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {F : Type*} [TopologicalSpace F] [T2Space F] [ChartedSpace H F] [IsManifold I ∞ F]
  {n : ℕ}

omit [T2Space F] [IsManifold I ∞ F] in
/-- The velocity of a curve is the image of its velocity in the coordinates of a window. -/
lemma IsSurfaceWindow.mfderiv_windowVelocity {φ : ℝ × ℝ → F} (hφ : IsSurfaceWindow I φ)
    (hE : Module.finrank ℝ E = 2) {γ : ℝ → F} {t : ℝ} (hγ : MDifferentiableAt 𝓘(ℝ) I γ t)
    (ht : γ t ∈ range φ) :
    (mfderiv 𝓘(ℝ, ℝ × ℝ) I φ (invFun φ (γ t)) (windowVelocity φ γ t) : E) =
      curveVelocity I γ t := by
  have hd : MDifferentiableAt 𝓘(ℝ) 𝓘(ℝ, ℝ × ℝ) (fun u => invFun φ (γ u)) t :=
    ((hφ.contMDiffAt_invFun hE ht).mdifferentiableAt (by simp)).comp t hγ
  have heq : γ =ᶠ[𝓝 t] φ ∘ fun u => invFun φ (γ u) := by
    filter_upwards [hγ.continuousAt.preimage_mem_nhds ((hφ.isOpen_range hE).mem_nhds ht)] with u hu
    exact (IsSurfaceWindow.apply_invFun hu).symm
  rw [curveVelocity, heq.mfderiv_eq, mfderiv_comp t (hφ.1.mdifferentiable (by simp) _) hd,
    windowVelocity, ← fderiv_apply_one_eq_deriv, ← mfderiv_eq_fderiv]
  rfl

omit [T2Space F] [IsManifold I ∞ F] in
/-- Independent velocities stay independent in the coordinates of a window. -/
lemma IsSurfaceWindow.planeCross_windowVelocity_ne_zero {φ : ℝ × ℝ → F}
    (hφ : IsSurfaceWindow I φ) (hE : Module.finrank ℝ E = 2) {γ γ' : ℝ → F} {t t' : ℝ}
    (hγ : MDifferentiableAt 𝓘(ℝ) I γ t) (hγ' : MDifferentiableAt 𝓘(ℝ) I γ' t')
    (heq : γ t = γ' t') (ht : γ t ∈ range φ)
    (h : LinearIndependent ℝ (M := E) ![curveVelocity I γ t, curveVelocity I γ' t']) :
    Link.planeCross (windowVelocity φ γ t) (windowVelocity φ γ' t') ≠ 0 := by
  refine planeCross_ne_zero_of_linearIndependent (LinearIndependent.pair_iff.2 fun a b hab => ?_)
  refine LinearIndependent.pair_iff.1 h a b ?_
  let L : ℝ × ℝ →L[ℝ] E := mfderiv 𝓘(ℝ, ℝ × ℝ) I φ (invFun φ (γ t))
  rw [← hφ.mfderiv_windowVelocity hE hγ ht, ← hφ.mfderiv_windowVelocity hE hγ' (heq ▸ ht), ← heq]
  exact ((map_add L (a • _) (b • _)).trans
    (congrArg₂ (· + ·) (map_smul L a _) (map_smul L b _))).symm.trans
    ((congrArg L hab).trans (map_zero L))

omit [FiniteDimensional ℝ E] [ChartedSpace H F] in
/-- The chosen parameters over points near a point are near those over it. -/
lemma eventually_exists_near {g : Fin n → ℝ → F} (hg : ∀ i, Continuous (g i))
    (hgper : ∀ i, Periodic (g i) 1) {A : Set (Fin n × ℝ)} (hA : IsClosed A)
    (hAper : ∀ p ∈ A, ∀ k : ℤ, (p.1, p.2 + k) ∈ A) {S : Set (Fin n × ℝ)} {y₀ : F}
    (hS : ∀ p ∈ A, g p.1 p.2 = y₀ → ∃ r ∈ S, SameParam r p) {δ : ℝ} (hδ : 0 < δ) :
    ∀ᶠ y in 𝓝 y₀, ∀ p ∈ A, g p.1 p.2 = y →
      ∃ r ∈ S, r.1 = p.1 ∧ ∃ k : ℤ, |p.2 + k - r.2| < δ := by
  let B : Fin n → Set ℝ := fun i => Icc (0 : ℝ) 1 ∩ (Prod.mk i ⁻¹' A ∩
    (⋃ r ∈ {r ∈ S | r.1 = i}, ⋃ k : ℤ, (fun t : ℝ => t + k - r.2) ⁻¹' Ioo (-δ) δ)ᶜ)
  have hB : ∀ i, IsCompact (B i) := fun i => isCompact_Icc.inter_right
    ((hA.preimage (by fun_prop)).inter (isOpen_biUnion fun r _ => isOpen_iUnion fun k =>
      isOpen_Ioo.preimage (by fun_prop)).isClosed_compl)
  have hBc : IsCompact (⋃ i, g i '' B i) := isCompact_iUnion fun i => (hB i).image (hg i)
  have hy : y₀ ∉ ⋃ i, g i '' B i := by
    simp only [mem_iUnion, mem_image]
    rintro ⟨i, t, ⟨-, htA, ht⟩, he⟩
    simp only [mem_compl_iff, mem_iUnion, mem_preimage, not_exists] at ht
    obtain ⟨r, hr, h₁, k, hk⟩ := hS (i, t) htA he
    refine ht r ⟨hr, h₁⟩ (-k) ?_
    simp only at hk
    rw [hk]
    push_cast
    constructor <;> linarith
  filter_upwards [hBc.isClosed.isOpen_compl.mem_nhds hy] with y hy p hp he
  by_contra hno
  refine hy (mem_iUnion.2 ⟨p.1, Int.fract p.2,
    ⟨⟨Int.fract_nonneg _, (Int.fract_lt_one _).le⟩, ?_, ?_⟩, ?_⟩)
  · show (p.1, Int.fract p.2) ∈ A
    rw [← Int.self_sub_floor, show p.2 - (⌊p.2⌋ : ℝ) = p.2 + ((-⌊p.2⌋ : ℤ) : ℝ) by push_cast; ring]
    exact hAper p hp _
  · simp only [mem_compl_iff, mem_iUnion, mem_preimage, not_exists]
    intro r hr k hk
    refine hno ⟨r, hr.1, hr.2, k - ⌊p.2⌋, ?_⟩
    rw [abs_lt]
    rw [← Int.self_sub_floor] at hk
    push_cast
    constructor <;> linarith [hk.1, hk.2]
  · show g p.1 (Int.fract p.2) = y
    rw [← Int.self_sub_floor, show (⌊p.2⌋ : ℝ) = ⌊p.2⌋ * 1 by ring, (hgper p.1).sub_int_mul_eq]
    exact he

/-- The listed pairs are crossings of the chosen parameters of closed curves: the velocities
there are independent, and every meeting of chosen parameters is listed. -/
structure IsCrossingSystem (I : ModelWithCorners ℝ E H) {C : Type*} (g : Fin n → ℝ → F)
    (A : Set (Fin n × ℝ)) (a : C × Bool → Fin n × ℝ) : Prop where
  closed : IsClosed A
  periodic : ∀ p ∈ A, ∀ k : ℤ, (p.1, p.2 + k) ∈ A
  smooth : ∀ i, ContMDiff 𝓘(ℝ) I ∞ (g i)
  curve_periodic : ∀ i, Periodic (g i) 1
  interior : ∀ p ∈ A, I.IsInteriorPoint (g p.1 p.2)
  velocity_ne_zero : ∀ p ∈ A, curveVelocity I (g p.1) p.2 ≠ 0
  transverse : ∀ p ∈ A, ∀ q ∈ A, g p.1 p.2 = g q.1 q.2 → ¬ SameParam p q →
    LinearIndependent ℝ (M := E) ![curveVelocity I (g p.1) p.2, curveVelocity I (g q.1) q.2]
  no_triple : ∀ p ∈ A, ∀ q ∈ A, ∀ r ∈ A, g p.1 p.2 = g q.1 q.2 → g p.1 p.2 = g r.1 r.2 →
    SameParam p q ∨ SameParam p r ∨ SameParam q r
  listed : ∀ p ∈ A, ∀ q ∈ A, g p.1 p.2 = g q.1 q.2 → ¬ SameParam p q →
    ∃ c b, SameParam (a (c, b)) p ∧ SameParam (a (c, !b)) q

/-- Values given along the curves of a crossing system, vanishing at the parameter `z₀`, extend
smoothly to the surface for every parameter at which they agree at the listed crossings. -/
theorem IsCrossingSystem.exists_extension [SecondCountableTopology F] {C : Type*} [Finite C]
    {g : Fin n → ℝ → F} {A : Set (Fin n × ℝ)} {a : C × Bool → Fin n × ℝ}
    (hsys : IsCrossingSystem I g A a) (hE : Module.finrank ℝ E = 2) {Z : Type*}
    [NormedAddCommGroup Z] [NormedSpace ℝ Z] [FiniteDimensional ℝ Z] {z₀ : Z}
    {f : Fin n → Z × ℝ → ℝ × ℝ} (hf : ∀ i, ContDiff ℝ ∞ (f i))
    (hfper : ∀ i z (t : ℝ) (k : ℤ), f i (z, t + k) = f i (z, t))
    (hf₀ : ∀ i t, f i (z₀, t) = 0) :
    ∃ X : Z × F → ℝ × ℝ, ContMDiff (𝓘(ℝ, Z).prod I) 𝓘(ℝ, ℝ × ℝ) ∞ X ∧
      (∀ x, X (z₀, x) = 0) ∧ ∀ z, (∀ c, f (a (c, true)).1 (z, (a (c, true)).2) =
        f (a (c, false)).1 (z, (a (c, false)).2)) →
        ∀ p ∈ A, X (z, g p.1 p.2) = f p.1 (z, p.2) := by
  have : LocallyCompactSpace F := Manifold.locallyCompact_of_finiteDimensional (M := F) I
  have : ProperSpace Z := FiniteDimensional.proper ℝ Z
  have hfsame : ∀ z, ∀ {p q : Fin n × ℝ}, SameParam p q → f q.1 (z, q.2) = f p.1 (z, p.2) := by
    rintro z ⟨i, s⟩ ⟨j, t⟩ ⟨h₁, k, hk⟩
    simp only at h₁ hk
    subst h₁ hk
    exact hfper _ _ _ _
  let Good : Z → Prop := fun z => ∀ c,
    f (a (c, true)).1 (z, (a (c, true)).2) = f (a (c, false)).1 (z, (a (c, false)).2)
  let T : Z × F → Set (ℝ × ℝ) := fun q => {v | (q.1 = z₀ → v = 0) ∧
    (Good q.1 → ∀ p ∈ A, g p.1 p.2 = q.2 → v = f p.1 (q.1, p.2))}
  have hT : ∀ q, Convex ℝ (T q) := fun q v hv w hw α β _ _ hαβ =>
    ⟨fun h => by rw [hv.1 h, hw.1 h]; simp,
      fun hg p hp he => by rw [hv.2 hg p hp he, hw.2 hg p hp he, ← add_smul, hαβ, one_smul]⟩
  have hcont : ∀ i, Continuous (g i) := fun i => (hsys.smooth i).continuous
  have hloc : ∀ q, ∃ U ∈ 𝓝 q, ∃ G : Z × F → ℝ × ℝ,
      ContMDiffOn (𝓘(ℝ, Z).prod I) 𝓘(ℝ, ℝ × ℝ) ∞ G U ∧ ∀ x ∈ U, G x ∈ T x := by
    rintro ⟨z₁, y₀⟩
    by_cases hex : ∃ p ∈ A, g p.1 p.2 = y₀
    swap
    · push Not at hex
      have hev := eventually_exists_near hcont hsys.curve_periodic hsys.closed hsys.periodic
        (S := ∅) (fun p hp he => absurd he (hex p hp)) one_pos
      exact ⟨Prod.snd ⁻¹' {y | ∀ p ∈ A, g p.1 p.2 = y →
          ∃ r ∈ (∅ : Set (Fin n × ℝ)), r.1 = p.1 ∧ ∃ k : ℤ, |p.2 + k - r.2| < 1},
        continuous_snd.continuousAt hev, fun _ => 0, contMDiffOn_const,
        fun x hx => ⟨fun _ => rfl, fun _ p hp he => absurd (hx p hp he) (by simp)⟩⟩
    obtain ⟨p₀, hp₀, rfl⟩ := hex
    obtain ⟨φ, hφ, hφ0, -⟩ := exists_isSurfaceWindow hE (hsys.interior p₀ hp₀) univ_mem
    have hy₀ : g p₀.1 p₀.2 ∈ range φ := ⟨0, hφ0⟩
    -- a branch in coordinates, continued to the whole line
    have hbranch : ∀ p : Fin n × ℝ, g p.1 p.2 ∈ range φ → ∃ P : ℝ → ℝ × ℝ, ContDiff ℝ ∞ P ∧
        (∀ᶠ s in 𝓝 p.2, P s = invFun φ (g p.1 s)) ∧ deriv P p.2 = windowVelocity φ (g p.1) p.2 := by
      intro p hp
      obtain ⟨δ, hδ, hball⟩ := Metric.mem_nhds_iff.1
        ((hcont p.1).continuousAt.preimage_mem_nhds ((hφ.isOpen_range hE).mem_nhds hp))
      obtain ⟨θ, hθ, hθid, hθlt⟩ := exists_contDiff_squash hδ
      have hev : ∀ᶠ s in 𝓝 p.2,
          invFun φ (g p.1 (p.2 + θ (s - p.2))) = invFun φ (g p.1 s) := by
        have h : Tendsto (fun s => s - p.2) (𝓝 p.2) (𝓝 0) :=
          (continuous_id.sub continuous_const).tendsto' _ _ (sub_self _)
        filter_upwards [h.eventually hθid] with s hs
        rw [hs, add_sub_cancel]
      refine ⟨fun s => invFun φ (g p.1 (p.2 + θ (s - p.2))), ?_, hev,
        Filter.EventuallyEq.deriv_eq hev⟩
      rw [← contMDiff_iff_contDiff]
      intro s
      exact (hφ.contMDiffAt_invFun hE (hball (show dist (p.2 + θ (s - p.2)) p.2 < δ by
        rw [Real.dist_eq, add_sub_cancel_left]; exact hθlt _))).comp s
        ((hsys.smooth p.1).comp (contDiff_const.add
          (hθ.comp (contDiff_id.sub contDiff_const))).contMDiff).contMDiffAt
    obtain ⟨P, hP, hPeq, hPd⟩ := hbranch p₀ hy₀
    -- a neighbourhood on which coordinates along a branch give the parameters
    have key : ∀ (U : Set (ℝ × ℝ)), U ∈ 𝓝 (P p₀.2) → ∀ (S : Set (Fin n × ℝ)),
        (∀ p ∈ A, g p.1 p.2 = g p₀.1 p₀.2 → ∃ r ∈ S, SameParam r p) → ∀ δ > 0, ∀ G : Z × F → ℝ × ℝ,
        ContMDiffOn (𝓘(ℝ, Z).prod I) 𝓘(ℝ, ℝ × ℝ) ∞ G {x | x.2 ∈ φ '' U} →
        (∀ y, G (z₀, y) = 0) → (∀ z, Good z → ∀ y, ∀ r ∈ S, ∀ s : ℝ, |s - r.2| < δ →
          g r.1 s = y → y ∈ φ '' U → G (z, y) = f r.1 (z, s)) →
        ∃ U' ∈ 𝓝 ((z₁, g p₀.1 p₀.2) : Z × F), ∃ G : Z × F → ℝ × ℝ,
          ContMDiffOn (𝓘(ℝ, Z).prod I) 𝓘(ℝ, ℝ × ℝ) ∞ G U' ∧ ∀ x ∈ U', G x ∈ T x := by
      intro U hU S hS δ hδ G hG hG₀ hval
      have hev := eventually_exists_near hcont hsys.curve_periodic hsys.closed hsys.periodic hS hδ
      have hU' : φ '' U ∈ 𝓝 (g p₀.1 p₀.2) := by
        rw [← IsSurfaceWindow.apply_invFun hy₀, ← (hφ.isOpenEmbedding hE).map_nhds_eq]
        exact image_mem_map (hPeq.self_of_nhds ▸ hU)
      refine ⟨Prod.snd ⁻¹' (φ '' U ∩ {y | ∀ p ∈ A, g p.1 p.2 = y →
          ∃ r ∈ S, r.1 = p.1 ∧ ∃ k : ℤ, |p.2 + k - r.2| < δ}),
        continuous_snd.continuousAt (inter_mem hU' hev), G, hG.mono fun x hx => hx.1, ?_⟩
      rintro ⟨z, y⟩ hx
      refine ⟨fun h => ?_, fun hg p hp he => ?_⟩
      · rw [show z = z₀ from h]
        exact hG₀ y
      obtain ⟨r, hr, hr₁, k, hk⟩ := hx.2 p hp he
      have he' : g r.1 (p.2 + k) = y := by
        rw [hr₁, show p.2 + (k : ℝ) = p.2 + k * 1 by ring, (hsys.curve_periodic p.1).int_mul k]
        exact he
      rw [hval z hg y r hr _ hk he' hx.1, hr₁, hfper]
    have hcoord : ∀ {u : ℝ × ℝ → ℝ} {U : Set (ℝ × ℝ)}, ContDiffOn ℝ ∞ u U →
        ∀ i, ContMDiffOn (𝓘(ℝ, Z).prod I) 𝓘(ℝ, ℝ × ℝ) ∞
          (fun x : Z × F => f i (x.1, u (invFun φ x.2))) {x | x.2 ∈ φ '' U} :=
        fun {u U} hu i => by
      have h₁ : ContMDiffOn (𝓘(ℝ, Z).prod I) 𝓘(ℝ, ℝ × ℝ) ∞ (fun x : Z × F => invFun φ x.2)
          {x | x.2 ∈ φ '' U} :=
        (hφ.contMDiffOn_invFun hE).comp contMDiffOn_snd fun x hx => image_subset_range _ _ hx
      refine (hf i).contMDiff.comp_contMDiffOn (contMDiffOn_fst.prodMk_space
        (hu.contMDiffOn.comp h₁ fun x ⟨w, hw, e⟩ => ?_))
      rw [mem_preimage, ← e, hφ.invFun_apply]
      exact hw
    have hrw : ∀ {p : Fin n × ℝ} {Q : ℝ → ℝ × ℝ}, (∀ᶠ s in 𝓝 p.2, Q s = invFun φ (g p.1 s)) →
        ∀ {u v : ℝ × ℝ → ℝ} {s₁ : ℝ}, (∀ᶠ s in 𝓝 p.2, u (Q s) = s ∧ v (Q s) = s₁) →
        ∃ δ > 0, ∀ s, |s - p.2| < δ → u (invFun φ (g p.1 s)) = s ∧ v (invFun φ (g p.1 s)) = s₁ := by
      intro p Q hQ u v s₁ h
      obtain ⟨δ, hδ, hb⟩ := Metric.eventually_nhds_iff.1 (hQ.and h)
      exact ⟨δ, hδ, fun s hs => by
        obtain ⟨e, h⟩ := hb (show dist s p.2 < δ by rwa [Real.dist_eq])
        rwa [← e]⟩
    by_cases hm : ∃ q ∈ A, g p₀.1 p₀.2 = g q.1 q.2 ∧ ¬ SameParam p₀ q
    · obtain ⟨q₀, hq₀, heq, hne⟩ := hm
      obtain ⟨c, b, hc₁, hc₂⟩ := hsys.listed p₀ hp₀ q₀ hq₀ heq hne
      obtain ⟨Q, hQ, hQeq, hQd⟩ := hbranch q₀ (heq ▸ hy₀)
      have hdet : Link.planeCross (deriv P p₀.2) (deriv Q q₀.2) ≠ 0 := by
        rw [hPd, hQd]
        exact hφ.planeCross_windowVelocity_ne_zero hE
          ((hsys.smooth _).mdifferentiable (by simp) _)
          ((hsys.smooth _).mdifferentiable (by simp) _) heq hy₀
          (hsys.transverse p₀ hp₀ q₀ hq₀ heq hne)
      obtain ⟨U, hU, u, v, hu, hv, huA, hvB⟩ := exists_branch_coordinates hP hQ
        (a := p₀.2) (b := q₀.2) (by rw [hPeq.self_of_nhds, hQeq.self_of_nhds, heq]) hdet
      obtain ⟨δ₁, hδ₁, hA⟩ := hrw hPeq huA
      obtain ⟨δ₂, hδ₂, hB⟩ := hrw hQeq (v := u) (u := v) (hvB.mono fun s h => h.symm)
      refine key U hU {p₀, q₀} (fun p hp he => ?_) (min δ₁ δ₂) (lt_min hδ₁ hδ₂)
        (fun x => f p₀.1 (x.1, u (invFun φ x.2)) + f q₀.1 (x.1, v (invFun φ x.2)) -
          f p₀.1 (x.1, p₀.2))
        (((hcoord hu p₀.1).add (hcoord hv q₀.1)).sub ((hf p₀.1).contMDiff.comp_contMDiffOn
          (contMDiffOn_fst.prodMk_space contMDiffOn_const)))
        (fun y => by simp [hf₀]) (fun z hg y r hr s hs he hy => ?_)
      · rcases hsys.no_triple p₀ hp₀ q₀ hq₀ p hp heq he.symm with h | h | h
        · exact absurd h hne
        · exact ⟨_, Or.inl rfl, h⟩
        · exact ⟨_, Or.inr rfl, h⟩
      have hagree : f p₀.1 (z, p₀.2) = f q₀.1 (z, q₀.2) := by
        rw [hfsame z hc₁, hfsame z hc₂]
        cases b
        exacts [(hg c).symm, hg c]
      rcases hr with rfl | rfl <;> subst he
      · obtain ⟨e₁, e₂⟩ := hA s (hs.trans_le (min_le_left _ _))
        simp only [e₁, e₂, hagree, add_sub_cancel_right]
      · obtain ⟨e₁, e₂⟩ := hB s (hs.trans_le (min_le_right _ _))
        simp only [e₁, e₂, hagree, add_sub_cancel_left]
    · push Not at hm
      set w := deriv P p₀.2
      have hw : w ≠ 0 := fun h0 => by
        refine hsys.velocity_ne_zero p₀ hp₀ ?_
        have h := hφ.mfderiv_windowVelocity hE
          ((hsys.smooth p₀.1).mdifferentiable (by simp) p₀.2) hy₀
        rw [← hPd, h0] at h
        exact h.symm.trans (map_zero _)
      set m : ℝ × ℝ := (-w.2, w.1)
      have hm' : ∀ t : ℝ, deriv (fun s : ℝ => P p₀.2 + s • m) t = m := fun t =>
        (((hasDerivAt_id t).smul_const m).const_add _).deriv.trans (one_smul _ _)
      obtain ⟨U, hU, u, v, hu, -, huA, -⟩ := exists_branch_coordinates hP
        (show ContDiff ℝ ∞ fun s : ℝ => P p₀.2 + s • m from
          contDiff_const.add (contDiff_id.smul contDiff_const)) (a := p₀.2) (b := 0)
        (by simp) (by
          rw [hm']
          simp only [Link.planeCross, m]
          intro h0
          refine hw (Prod.ext ?_ ?_) <;> show _ = (0 : ℝ) <;>
            nlinarith [sq_nonneg w.1, sq_nonneg w.2])
      obtain ⟨δ, hδ, hA⟩ := hrw hPeq huA
      refine key U hU {p₀} (fun p hp he => ⟨_, rfl, hm p hp he.symm⟩) δ hδ
        (fun x => f p₀.1 (x.1, u (invFun φ x.2))) (hcoord hu p₀.1) (fun y => hf₀ _ _)
        (fun z _ y r hr s hs he _ => ?_)
      obtain rfl := hr
      subst he
      simp only [(hA s hs).1]
  obtain ⟨X, hX⟩ := exists_contMDiffMap_forall_mem_convex_of_local (𝓘(ℝ, Z).prod I) (n := ⊤) hT
    hloc
  exact ⟨X, X.contMDiff, fun x => (hX (z₀, x)).1 rfl, fun z hz p hp => (hX _).2 hz p hp rfl⟩

end Canon
