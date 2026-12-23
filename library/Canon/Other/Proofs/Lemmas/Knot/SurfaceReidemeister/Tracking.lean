import Canon.Other.Proofs.Lemmas.Analysis.TransversalMeeting
import Canon.Other.Proofs.Lemmas.Knot.SurfaceReidemeister.BranchExtension
import Canon.Other.Proofs.Lemmas.Knot.SurfaceReidemeister.Family

/-!
# Crossings of moving links over a surface

In a window the projection of a moving link is a moving plane curve. So immersion, transversality
and the absence of triple points persist for a short time, and transversal meetings, finitely
many, are followed by unique nearby ones.
-/

noncomputable section

open Set Filter Function
open scoped Manifold ContDiff Topology

namespace Canon

/-- A plane curve moving with the time is injective near a parameter where it is immersed. -/
lemma eventually_eq_of_partialParam_ne_zero {P : ℝ × ℝ → ℝ × ℝ} (hP : ContDiff ℝ ∞ P)
    {z₀ : ℝ × ℝ} (h : partialParam P z₀ ≠ 0) :
    ∀ᶠ z : ℝ × ℝ × ℝ in 𝓝 (z₀.1, z₀.2, z₀.2),
      P (z.1, z.2.1) = P (z.1, z.2.2) → z.2.2 = z.2.1 := by
  obtain ⟨L, hL⟩ : ∃ L : ℝ × ℝ →L[ℝ] ℝ, L (partialParam P z₀) ≠ 0 := by
    by_cases h1 : (partialParam P z₀).1 = 0
    · exact ⟨.snd ℝ ℝ ℝ, fun h2 => h (Prod.ext h1 h2)⟩
    · exact ⟨.fst ℝ ℝ ℝ, h1⟩
  have hc : Continuous fun q => L (partialParam P q) :=
    L.continuous.comp (contDiff_partialParam hP).continuous
  obtain ⟨r, hr, hball⟩ := Metric.eventually_nhds_iff_ball.1 (hc.continuousAt.eventually_ne hL)
  have hmap : Tendsto (fun z : ℝ × ℝ × ℝ => ((z.1, z.2.1), (z.1, z.2.2)))
      (𝓝 (z₀.1, z₀.2, z₀.2)) (𝓝 (z₀, z₀)) :=
    ((continuous_fst.prodMk (continuous_fst.comp continuous_snd)).prodMk
      (continuous_fst.prodMk (continuous_snd.comp continuous_snd))).tendsto _
  filter_upwards [hmap.eventually (prod_mem_nhds (Metric.ball_mem_nhds _ hr)
    (Metric.ball_mem_nhds _ hr))] with z ⟨h₁, h₂⟩ heq
  have key : ∀ a b, (z.1, a) ∈ Metric.ball z₀ r → (z.1, b) ∈ Metric.ball z₀ r →
      a < b → P (z.1, a) ≠ P (z.1, b) := by
    intro a b ha hb hab hne
    have hd : ∀ u, HasDerivAt (fun v => L (P (z.1, v))) (L (partialParam P (z.1, u))) u := fun u =>
      L.hasFDerivAt.comp_hasDerivAt u (hasDerivAt_param (hP.differentiable (by simp) _))
    obtain ⟨u, hu, hu0⟩ := exists_hasDerivAt_eq_zero hab
      (fun u _ => (hd u).continuousAt.continuousWithinAt) (congrArg L hne) fun u _ => hd u
    refine hball (z.1, u) ?_ hu0
    rw [← Prod.mk.eta (p := z₀), ← ball_prod_same] at ha hb ⊢
    exact ⟨ha.1, (convex_ball _ r).ordConnected.out ha.2 hb.2 (Ioo_subset_Icc_self hu)⟩
  rcases lt_trichotomy z.2.1 z.2.2 with hlt | heq' | hlt
  · exact absurd heq (key _ _ h₁ h₂ hlt)
  · exact heq'.symm
  · exact absurd heq.symm (key _ _ h₂ h₁ hlt)

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {F : Type*} [TopologicalSpace F] [T2Space F] [ChartedSpace H F] [IsManifold I ∞ F]
  {E' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E'] [FiniteDimensional ℝ E']
  {H' : Type*} [TopologicalSpace H'] {J : ModelWithCorners ℝ E' H'}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H' M] [IsManifold J 1 M]
  {hM : Module.finrank ℝ E' = 3} {o : ManifoldOrientation J M} {p : M → F}
  {A : FibreAtlas I J hM o p}

omit [FiniteDimensional ℝ E] [T2Space F] [IsManifold I ∞ F] in
/-- The base of a fibre atlas is a surface. -/
lemma FibreAtlas.finrank_eq_two (A : FibreAtlas I J hM o p) : Module.finrank ℝ E = 2 := by
  rw [A.model.toLinearEquiv.finrank_eq, Module.finrank_prod, Module.finrank_self]

namespace SurfaceFamily

variable (G : SurfaceFamily A)

omit [FiniteDimensional ℝ E] [T2Space F] [IsManifold I ∞ F] in
/-- The projection of a moving component is smooth. -/
lemma contMDiff_shadow (i : Fin G.numComponents) : ContMDiff 𝓘(ℝ, ℝ × ℝ) I ∞ (G.shadow i) :=
  A.contMDiff_proj.comp (G.contMDiff i)

omit [FiniteDimensional ℝ E] [T2Space F] [IsManifold I ∞ F] in
/-- The projection has period one in the parameter. -/
lemma shadow_add_int (i : Fin G.numComponents) (τ t : ℝ) (k : ℤ) :
    G.shadow i (τ, t + k) = G.shadow i (τ, t) := by
  have h : Periodic (fun u => G.shadow i (τ, u)) 1 := fun u => congrArg p (G.periodic i τ u)
  simpa using h.int_mul k t

omit [FiniteDimensional ℝ E] [T2Space F] [IsManifold I ∞ F] in
/-- The velocity has period one in the parameter. -/
lemma velocity_add_int (i : Fin G.numComponents) (τ t : ℝ) (k : ℤ) :
    G.velocity τ (i, t + k) = G.velocity τ (i, t) := by
  have hd : MDifferentiableAt 𝓘(ℝ) I (fun u => G.shadow i (τ, u)) (t + k) :=
    ((G.contMDiff_shadow i).comp (contDiff_const.prodMk contDiff_id).contMDiff).mdifferentiable
      (by simp) _
  have h := mfderiv_comp t (f := fun u : ℝ => u + k) hd
    ((differentiableAt_id.add_const (k : ℝ)).mdifferentiableAt)
  rw [show (fun u => G.shadow i (τ, u)) ∘ (fun u : ℝ => u + k) = fun u => G.shadow i (τ, u) from
    funext fun u => G.shadow_add_int i τ u k, mfderiv_eq_fderiv] at h
  refine ((DFunLike.congr_fun h (1 : ℝ)).trans ?_).symm
  show mfderiv 𝓘(ℝ) I (fun u => G.shadow i (τ, u)) (t + k) (fderiv ℝ (fun u : ℝ => u + k) t 1) = _
  rw [fderiv_add_const, fderiv_fun_id]
  rfl

variable {G}

omit [FiniteDimensional ℝ E] [T2Space F] [IsManifold I ∞ F] in
/-- Equivalent parameters lie over one point. -/
lemma shadow_eq_of_sameParam {a b : Fin G.numComponents × ℝ} (h : SameParam a b) (τ : ℝ) :
    G.shadow b.1 (τ, b.2) = G.shadow a.1 (τ, a.2) := by
  obtain ⟨h₁, k, hk⟩ := h
  rw [← h₁, hk, shadow_add_int]

omit [FiniteDimensional ℝ E] [T2Space F] [IsManifold I ∞ F] in
/-- Equivalent parameters have one velocity. -/
lemma velocity_eq_of_sameParam {a b : Fin G.numComponents × ℝ} (h : SameParam a b) (τ : ℝ) :
    G.velocity τ b = G.velocity τ a := by
  obtain ⟨i, s⟩ := a
  obtain ⟨j, t⟩ := b
  obtain ⟨h₁, k, hk⟩ := h
  simp only at h₁ hk
  subst h₁ hk
  exact G.velocity_add_int i τ s k

omit [FiniteDimensional ℝ E] [T2Space F] [IsManifold I ∞ F] in
/-- Meetings are symmetric. -/
lemma IsMeeting.symm {τ : ℝ} {a b : Fin G.numComponents × ℝ} (h : G.IsMeeting τ a b) :
    G.IsMeeting τ b a :=
  ⟨h.1.symm, fun h' => h.2 h'.symm⟩

omit [FiniteDimensional ℝ E] [T2Space F] [IsManifold I ∞ F] in
/-- Meetings depend on the parameters up to periods only. -/
lemma IsMeeting.congr {τ : ℝ} {a a' b b' : Fin G.numComponents × ℝ} (h : G.IsMeeting τ a b)
    (ha : SameParam a a') (hb : SameParam b b') : G.IsMeeting τ a' b' :=
  ⟨(shadow_eq_of_sameParam ha τ).trans (h.1.trans (shadow_eq_of_sameParam hb τ).symm),
    fun h' => h.2 (ha.trans (h'.trans hb.symm))⟩

variable (G) {φ : ℝ × ℝ → F}

omit [T2Space F] [IsManifold I ∞ F] in
/-- Near a time and parameter over a window a moving component is a moving plane curve. -/
lemma exists_planeRep (i : Fin G.numComponents) {z₀ : ℝ × ℝ} (hφ : IsSurfaceWindow I φ)
    (hz : G.shadow i z₀ ∈ range φ) :
    ∃ P : ℝ × ℝ → ℝ × ℝ, ContDiff ℝ ∞ P ∧ ∀ᶠ z : ℝ × ℝ in 𝓝 z₀, G.shadow i z ∈ range φ ∧
      P z = invFun φ (G.shadow i z) ∧
      partialParam P z = windowVelocity φ (fun u => G.shadow i (z.1, u)) z.2 := by
  have hO : IsOpen (G.shadow i ⁻¹' range φ) :=
    (hφ.isOpen_range A.finrank_eq_two).preimage (G.contMDiff_shadow i).continuous
  obtain ⟨δ, hδ, hball⟩ := Metric.isOpen_iff.1 hO z₀ hz
  obtain ⟨θ, hθ, hθid, hθlt⟩ := exists_contDiff_squash hδ
  let q : ℝ × ℝ → ℝ × ℝ := fun z => (z₀.1 + θ (z.1 - z₀.1), z₀.2 + θ (z.2 - z₀.2))
  have hq : ContDiff ℝ ∞ q :=
    (contDiff_const.add (hθ.comp (contDiff_fst.sub contDiff_const))).prodMk
      (contDiff_const.add (hθ.comp (contDiff_snd.sub contDiff_const)))
  have hqmem : ∀ z, G.shadow i (q z) ∈ range φ := fun z => hball (by
    show dist (q z) z₀ < δ
    rw [Prod.dist_eq, Real.dist_eq, Real.dist_eq]
    simp only [q, add_sub_cancel_left]
    exact max_lt (hθlt _) (hθlt _))
  have hP : ContDiff ℝ ∞ fun z => invFun φ (G.shadow i (q z)) := contMDiff_iff_contDiff.1 fun z =>
    (hφ.contMDiffAt_invFun A.finrank_eq_two (hqmem z)).comp z
      ((G.contMDiff_shadow i).comp hq.contMDiff).contMDiffAt
  refine ⟨_, hP, ?_⟩
  have hev : ∀ᶠ z : ℝ × ℝ in 𝓝 z₀, q z = z := by
    have h₁ : Tendsto (fun z : ℝ × ℝ => z.1 - z₀.1) (𝓝 z₀) (𝓝 0) :=
      (continuous_fst.sub continuous_const).tendsto' _ _ (sub_self _)
    have h₂ : Tendsto (fun z : ℝ × ℝ => z.2 - z₀.2) (𝓝 z₀) (𝓝 0) :=
      (continuous_snd.sub continuous_const).tendsto' _ _ (sub_self _)
    filter_upwards [h₁.eventually hθid, h₂.eventually hθid] with z e₁ e₂
    simp [q, e₁, e₂]
  filter_upwards [hev.eventually_nhds] with z hnear
  have hz' := hnear.self_of_nhds
  refine ⟨hz' ▸ hqmem z, by rw [hz'], ?_⟩
  refine (hasDerivAt_param (hP.differentiable (by simp) z)).deriv.symm.trans
    (EventuallyEq.deriv_eq ?_)
  filter_upwards [(Continuous.prodMk_right z.1).continuousAt.eventually hnear] with u hu
  rw [hu]

variable {G}

omit [T2Space F] [IsManifold I ∞ F] in
/-- The velocity is the image of that in the coordinates of a window. -/
lemma velocity_eq (hφ : IsSurfaceWindow I φ) {τ : ℝ} {a : Fin G.numComponents × ℝ}
    (ha : G.shadow a.1 (τ, a.2) ∈ range φ) :
    G.velocity τ a = (mfderiv 𝓘(ℝ, ℝ × ℝ) I φ (invFun φ (G.shadow a.1 (τ, a.2)))
      (windowVelocity φ (fun u => G.shadow a.1 (τ, u)) a.2) : E) :=
  (hφ.mfderiv_windowVelocity A.finrank_eq_two
    (((G.contMDiff_shadow a.1).comp (contDiff_const.prodMk contDiff_id).contMDiff).mdifferentiable
      (by simp) _) ha).symm

omit [T2Space F] [IsManifold I ∞ F] in
/-- The velocity vanishes exactly when it does in the coordinates of a window. -/
lemma velocity_eq_zero_iff (hφ : IsSurfaceWindow I φ) {τ : ℝ} {a : Fin G.numComponents × ℝ}
    (ha : G.shadow a.1 (τ, a.2) ∈ range φ) :
    G.velocity τ a = 0 ↔ windowVelocity φ (fun u => G.shadow a.1 (τ, u)) a.2 = 0 := by
  rw [velocity_eq hφ ha]
  exact map_eq_zero_iff _ (hφ.2.2 _).2

omit [T2Space F] [IsManifold I ∞ F] in
/-- The velocities at a common point are independent exactly when they are so in the coordinates
of a window. -/
lemma linearIndependent_velocity_iff (hφ : IsSurfaceWindow I φ) {τ : ℝ}
    {a b : Fin G.numComponents × ℝ} (hab : G.shadow a.1 (τ, a.2) = G.shadow b.1 (τ, b.2))
    (ha : G.shadow a.1 (τ, a.2) ∈ range φ) :
    LinearIndependent ℝ ![G.velocity τ a, G.velocity τ b] ↔
      Link.planeCross (windowVelocity φ (fun u => G.shadow a.1 (τ, u)) a.2)
        (windowVelocity φ (fun u => G.shadow b.1 (τ, u)) b.2) ≠ 0 := by
  have hd : ∀ c : Fin G.numComponents × ℝ,
      MDifferentiableAt 𝓘(ℝ) I (fun u => G.shadow c.1 (τ, u)) c.2 := fun c =>
    ((G.contMDiff_shadow c.1).comp (contDiff_const.prodMk contDiff_id).contMDiff).mdifferentiable
      (by simp) _
  refine ⟨fun h => hφ.planeCross_windowVelocity_ne_zero A.finrank_eq_two (hd a) (hd b) hab ha h,
    fun h => LinearIndependent.pair_iff.2 fun x y hxy => ?_⟩
  rw [velocity_eq hφ ha, velocity_eq hφ (hab ▸ ha), ← hab] at hxy
  set v := windowVelocity φ (fun u => G.shadow a.1 (τ, u)) a.2
  set w := windowVelocity φ (fun u => G.shadow b.1 (τ, u)) b.2
  let L : ℝ × ℝ →L[ℝ] E := mfderiv 𝓘(ℝ, ℝ × ℝ) I φ (invFun φ (G.shadow a.1 (τ, a.2)))
  have h0 : x • v + y • w = 0 := (hφ.2.2 _).2 <| show L (x • v + y • w) = L 0 from
    (((map_add L _ _).trans (congrArg₂ (· + ·) (map_smul L x v) (map_smul L y w))).trans hxy).trans
      (map_zero L).symm
  have h₁ : x * v.1 + y * w.1 = 0 := congrArg Prod.fst h0
  have h₂ : x * v.2 + y * w.2 = 0 := congrArg Prod.snd h0
  simp only [Link.planeCross] at h
  exact ⟨(mul_eq_zero.1 (by linear_combination w.2 * h₁ - w.1 * h₂ :
      x * (v.1 * w.2 - v.2 * w.1) = 0)).resolve_right h,
    (mul_eq_zero.1 (by linear_combination v.1 * h₂ - v.2 * h₁ :
      y * (v.1 * w.2 - v.2 * w.1) = 0)).resolve_right h⟩

section Persistence

variable {τ₀ : ℝ} (hτ₀ : τ₀ ∈ Icc (0 : ℝ) 1)
include hτ₀

omit [T2Space F] in
/-- Immersion at a parameter persists nearby. -/
lemma eventually_velocity_ne_zero {a : Fin G.numComponents × ℝ} (ha : G.velocity τ₀ a ≠ 0) :
    ∀ᶠ z : ℝ × ℝ in 𝓝 (τ₀, a.2), G.velocity z.1 (a.1, z.2) ≠ 0 := by
  obtain ⟨φ, hφ, h0, -⟩ := exists_isSurfaceWindow A.finrank_eq_two
    (G.isInteriorPoint τ₀ hτ₀ a.1 a.2) univ_mem
  obtain ⟨P, hP, hev⟩ := G.exists_planeRep (z₀ := (τ₀, a.2)) a.1 hφ ⟨0, h0⟩
  obtain ⟨hr, -, hv⟩ := hev.self_of_nhds
  have hne : partialParam P (τ₀, a.2) ≠ 0 := fun h =>
    ha ((velocity_eq_zero_iff hφ hr).2 (hv.symm.trans h))
  filter_upwards [hev, (contDiff_partialParam hP).continuous.continuousAt.eventually_ne hne]
    with z hz' hz h
  obtain ⟨hr', -, hv'⟩ := hz'
  exact hz (hv'.trans ((velocity_eq_zero_iff (a := (a.1, z.2)) hφ hr').1 h))

omit [T2Space F] in
/-- Where the projection is immersed it is injective for parameters and times nearby. -/
lemma eventually_eq_of_shadow_eq {i : Fin G.numComponents} {s : ℝ} (k : ℤ)
    (h : G.velocity τ₀ (i, s) ≠ 0) :
    ∀ᶠ z : ℝ × ℝ × ℝ in 𝓝 (τ₀, s, s + k),
      G.shadow i (z.1, z.2.1) = G.shadow i (z.1, z.2.2) → z.2.2 = z.2.1 + k := by
  obtain ⟨φ, hφ, h0, -⟩ := exists_isSurfaceWindow A.finrank_eq_two
    (G.isInteriorPoint τ₀ hτ₀ i s) univ_mem
  obtain ⟨P, hP, hev⟩ := G.exists_planeRep (z₀ := (τ₀, s)) i hφ ⟨0, h0⟩
  obtain ⟨hr, -, hv⟩ := hev.self_of_nhds
  have hne : partialParam P (τ₀, s) ≠ 0 := fun h' =>
    h ((velocity_eq_zero_iff (a := (i, s)) hφ hr).2 (hv.symm.trans h'))
  have hmap : Tendsto (fun z : ℝ × ℝ × ℝ => (z.1, z.2.1, z.2.2 - (k : ℝ))) (𝓝 (τ₀, s, s + k))
      (𝓝 (τ₀, s, s)) := by
    have : Continuous fun z : ℝ × ℝ × ℝ => (z.1, z.2.1, z.2.2 - (k : ℝ)) := by fun_prop
    simpa using this.tendsto (τ₀, s, s + k)
  have h₁ : Tendsto (fun z : ℝ × ℝ × ℝ => (z.1, z.2.1)) (𝓝 (τ₀, s, s)) (𝓝 (τ₀, s)) :=
    (continuous_fst.prodMk (continuous_fst.comp continuous_snd)).tendsto _
  have h₂ : Tendsto (fun z : ℝ × ℝ × ℝ => (z.1, z.2.2)) (𝓝 (τ₀, s, s)) (𝓝 (τ₀, s)) :=
    (continuous_fst.prodMk (continuous_snd.comp continuous_snd)).tendsto _
  filter_upwards [hmap.eventually ((eventually_eq_of_partialParam_ne_zero hP hne).and
    ((h₁.eventually hev).and (h₂.eventually hev)))] with z hz heq
  obtain ⟨hinj, ⟨-, e₁, -⟩, -, e₂, -⟩ := hz
  rw [← hinj (by
    rw [e₁, e₂, ← G.shadow_add_int i z.1 (z.2.2 - k) k, sub_add_cancel, heq]), sub_add_cancel]

omit [T2Space F] in
/-- Transversality at a meeting persists at the meetings nearby. -/
lemma eventually_linearIndependent {a b : Fin G.numComponents × ℝ}
    (hab : G.shadow a.1 (τ₀, a.2) = G.shadow b.1 (τ₀, b.2))
    (h : LinearIndependent ℝ ![G.velocity τ₀ a, G.velocity τ₀ b]) :
    ∀ᶠ z : ℝ × ℝ × ℝ in 𝓝 (τ₀, a.2, b.2),
      G.shadow a.1 (z.1, z.2.1) = G.shadow b.1 (z.1, z.2.2) →
        LinearIndependent ℝ ![G.velocity z.1 (a.1, z.2.1), G.velocity z.1 (b.1, z.2.2)] := by
  obtain ⟨φ, hφ, h0, -⟩ := exists_isSurfaceWindow A.finrank_eq_two
    (G.isInteriorPoint τ₀ hτ₀ a.1 a.2) univ_mem
  obtain ⟨P, hP, hPev⟩ := G.exists_planeRep (z₀ := (τ₀, a.2)) a.1 hφ ⟨0, h0⟩
  obtain ⟨Q, hQ, hQev⟩ := G.exists_planeRep (z₀ := (τ₀, b.2)) b.1 hφ ⟨0, h0.trans hab⟩
  obtain ⟨hr, -, hv⟩ := hPev.self_of_nhds
  obtain ⟨-, -, hw⟩ := hQev.self_of_nhds
  have hne : Link.planeCross (partialParam P (τ₀, a.2)) (partialParam Q (τ₀, b.2)) ≠ 0 := by
    rw [hv, hw]
    exact (linearIndependent_velocity_iff hφ hab hr).1 h
  have h₁ : Tendsto (fun z : ℝ × ℝ × ℝ => (z.1, z.2.1)) (𝓝 (τ₀, a.2, b.2)) (𝓝 (τ₀, a.2)) :=
    (continuous_fst.prodMk (continuous_fst.comp continuous_snd)).tendsto _
  have h₂ : Tendsto (fun z : ℝ × ℝ × ℝ => (z.1, z.2.2)) (𝓝 (τ₀, a.2, b.2)) (𝓝 (τ₀, b.2)) :=
    (continuous_fst.prodMk (continuous_snd.comp continuous_snd)).tendsto _
  have hc : Continuous fun z : ℝ × ℝ × ℝ =>
      Link.planeCross (partialParam P (z.1, z.2.1)) (partialParam Q (z.1, z.2.2)) := by
    have := (contDiff_partialParam hP).continuous
    have := (contDiff_partialParam hQ).continuous
    simp only [Link.planeCross]
    fun_prop
  filter_upwards [h₁.eventually hPev, h₂.eventually hQev, hc.continuousAt.eventually_ne hne]
    with z hz₁ hz₂ hz heq
  obtain ⟨hr', -, e₁⟩ := hz₁
  obtain ⟨-, -, e₂⟩ := hz₂
  rw [e₁, e₂] at hz
  exact (linearIndependent_velocity_iff (a := (a.1, z.2.1)) (b := (b.1, z.2.2)) hφ heq hr').2 hz

omit [T2Space F] in
/-- Transversal meetings are followed by unique nearby meetings. -/
theorem exists_meeting_track {a b : Fin G.numComponents × ℝ}
    (hab : G.shadow a.1 (τ₀, a.2) = G.shadow b.1 (τ₀, b.2))
    (h : LinearIndependent ℝ ![G.velocity τ₀ a, G.velocity τ₀ b]) :
    ∃ S T : ℝ → ℝ, S τ₀ = a.2 ∧ T τ₀ = b.2 ∧ DifferentiableAt ℝ S τ₀ ∧ DifferentiableAt ℝ T τ₀ ∧
      (∀ᶠ τ in 𝓝 τ₀, G.shadow a.1 (τ, S τ) = G.shadow b.1 (τ, T τ)) ∧
      ∀ᶠ z : ℝ × ℝ × ℝ in 𝓝 (τ₀, a.2, b.2),
        G.shadow a.1 (z.1, z.2.1) = G.shadow b.1 (z.1, z.2.2) →
          z.2.1 = S z.1 ∧ z.2.2 = T z.1 := by
  obtain ⟨φ, hφ, h0, -⟩ := exists_isSurfaceWindow A.finrank_eq_two
    (G.isInteriorPoint τ₀ hτ₀ a.1 a.2) univ_mem
  obtain ⟨P, hP, hPev⟩ := G.exists_planeRep (z₀ := (τ₀, a.2)) a.1 hφ ⟨0, h0⟩
  obtain ⟨Q, hQ, hQev⟩ := G.exists_planeRep (z₀ := (τ₀, b.2)) b.1 hφ ⟨0, h0.trans hab⟩
  obtain ⟨hr, eP, hv⟩ := hPev.self_of_nhds
  obtain ⟨-, eQ, hw⟩ := hQev.self_of_nhds
  have hne := (linearIndependent_velocity_iff hφ hab hr).1 h
  rw [← hv, ← hw] at hne
  obtain ⟨S, T, hS, hT, hSd, hTd, hmeet, huniq⟩ :=
    exists_meeting_continuation hP hQ (eP.trans ((congrArg _ hab).trans eQ.symm)) hne
  refine ⟨S, T, hS, hT, hSd, hTd, ?_, ?_⟩
  · have hS' : Tendsto (fun τ => (τ, S τ)) (𝓝 τ₀) (𝓝 (τ₀, a.2)) :=
      hS ▸ (continuousAt_id.prodMk hSd.continuousAt)
    have hT' : Tendsto (fun τ => (τ, T τ)) (𝓝 τ₀) (𝓝 (τ₀, b.2)) :=
      hT ▸ (continuousAt_id.prodMk hTd.continuousAt)
    filter_upwards [hmeet, hS'.eventually hPev, hT'.eventually hQev]
      with τ hτ hτ₁ hτ₂
    obtain ⟨r₁, e₁, -⟩ := hτ₁
    obtain ⟨r₂, e₂, -⟩ := hτ₂
    rw [e₁, e₂] at hτ
    rw [← IsSurfaceWindow.apply_invFun r₁, hτ, IsSurfaceWindow.apply_invFun r₂]
  · have h₁ : Tendsto (fun z : ℝ × ℝ × ℝ => (z.1, z.2.1)) (𝓝 (τ₀, a.2, b.2)) (𝓝 (τ₀, a.2)) :=
      (continuous_fst.prodMk (continuous_fst.comp continuous_snd)).tendsto _
    have h₂ : Tendsto (fun z : ℝ × ℝ × ℝ => (z.1, z.2.2)) (𝓝 (τ₀, a.2, b.2)) (𝓝 (τ₀, b.2)) :=
      (continuous_fst.prodMk (continuous_snd.comp continuous_snd)).tendsto _
    filter_upwards [huniq, h₁.eventually hPev, h₂.eventually hQev]
      with z hz hz₁ hz₂ heq
    obtain ⟨-, e₁, -⟩ := hz₁
    obtain ⟨-, e₂, -⟩ := hz₂
    exact hz (by rw [e₁, e₂, heq])

end Persistence

end SurfaceFamily

end Canon
