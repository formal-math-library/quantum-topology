/-
The dimension of a moduli space of monopole trajectories in Coulomb gauge.
-/
import Canon.Lemmas.MonopoleFloer.DimensionRank
import Canon.Lemmas.MonopoleFloer.Push.RigidClock

/-!
# The dimension of a moduli space in Coulomb gauge

Along a regular trajectory in a given Coulomb gauge the linearised equation is onto in every order
of the scale of Hilbert spaces.  The dimension of its kernel is the dimension of the moduli space,
and the kernel has no solutions along the circles.

## Main result

* `MonopoleFloer.IsCoulombFlow.exists_finrank_eq`
-/

open scoped Manifold ContDiff BoundedContinuousFunction
open Set Manifold UniformSpace Module
open FarTopology.InstantonClosed (FrameFields)
open InstantonFloer.Closed (OrientedFrame)
open SpectralFlow (SolvableOperator)
open SeibergWitten (direction)
open SemilinearFlow (IsLinearSolution rotate)
open FurtherProofs.MonopoleKnot hiding IsFlowLine

noncomputable section

namespace MonopoleFloer

/-- A linear relation between vectors and elements of a set modulo a subspace, which is one-to-one,
is an isomorphism. -/
private theorem exists_linearEquiv_span {A P : Type*} [AddCommGroup A] [Module ℝ A]
    [AddCommGroup P] [Module ℝ P] {G : Submodule ℝ P} {S : Set P} {R : A → P → Prop}
    (hR : ∀ {a a' p p'}, R a p → R a' p' → ∀ r r' : ℝ, R (r • a + r' • a') (r • p + r' • p'))
    (h0 : ∀ {p}, R 0 p → p = 0) (hG : ∀ {a p}, R a p → p ∈ G → a = 0)
    {K : A → Prop} (hK : ∀ {a p}, R a p → K a) (hKS : ∀ {a}, K a → ∃ p ∈ S, R a p) (hK0 : K 0)
    (hS : ∀ p ∈ S, ∃ a, ∃ g ∈ G, R a (p + g)) :
    ∃ B : Submodule ℝ A, Nonempty (B ≃ₗ[ℝ] Submodule.span ℝ (G.mkQ '' S)) ∧ ∀ a, a ∈ B ↔ K a := by
  let T : Submodule ℝ (A × P) :=
    { carrier := {x | R x.1 x.2}
      add_mem' := fun hx hy => by simpa using hR hx hy 1 1
      zero_mem' := by
        obtain ⟨p, -, hp⟩ := hKS hK0
        rwa [h0 hp] at hp
      smul_mem' := fun r x hx => by simpa using hR hx hx r 0 }
  let f : T →ₗ[ℝ] A := LinearMap.fst ℝ A P ∘ₗ T.subtype
  let g : T →ₗ[ℝ] P ⧸ G := G.mkQ ∘ₗ LinearMap.snd ℝ A P ∘ₗ T.subtype
  have hf : Function.Injective f := (injective_iff_map_eq_zero f).2 fun ⟨⟨a, p⟩, hx⟩ ha => by
    obtain rfl : a = 0 := ha
    obtain rfl := h0 hx
    rfl
  have hg : Function.Injective g := (injective_iff_map_eq_zero g).2 fun ⟨⟨a, p⟩, hx⟩ ha =>
    (injective_iff_map_eq_zero f).1 hf _ (hG hx ((Submodule.Quotient.mk_eq_zero _).1 ha))
  have hr : LinearMap.range g = Submodule.span ℝ (G.mkQ '' S) := by
    refine le_antisymm ?_ (Submodule.span_le.2 ?_)
    · rintro _ ⟨⟨⟨a, p⟩, hx⟩, rfl⟩
      obtain ⟨p', hp', hx'⟩ := hKS (hK hx)
      have h2 : p + -p' = 0 := h0 (by simpa using hR hx hx' 1 (-1))
      rw [← sub_eq_add_neg, sub_eq_zero] at h2
      exact Submodule.subset_span ⟨p', hp', congrArg _ h2.symm⟩
    · rintro _ ⟨p, hp, rfl⟩
      obtain ⟨a, c, hc, hx⟩ := hS p hp
      exact ⟨⟨(a, p + c), hx⟩, (Submodule.Quotient.eq _).2 (by simpa using hc)⟩
  refine ⟨LinearMap.range f, ⟨(LinearEquiv.ofInjective f hf).symm ≪≫ₗ
    LinearEquiv.ofInjective g hg ≪≫ₗ LinearEquiv.ofEq _ _ hr⟩, fun a => ⟨?_, fun ha => ?_⟩⟩
  · rintro ⟨⟨x, hx⟩, rfl⟩
    exact hK hx
  · obtain ⟨p, -, hp⟩ := hKS ha
    exact ⟨⟨(a, p), hp⟩, rfl⟩

variable {Y : Type} [TopologicalSpace Y] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) Y]
  [IsManifold (𝓡 3) ∞ Y] [MeasurableSpace Y] [BorelSpace Y] [CompactSpace Y] [T2Space Y]
  [ConnectedSpace Y] {o : Manifold.Orientation (𝓡 3) Y} {e : OrientedFrame o}
  {u : (x : Y) → TangentSpace (𝓡 3) x}
  {hn : ContMDiff (𝓡 3) 𝓘(ℝ, Fin 3 → ℝ) ∞ (direction e.isFrame u)}
  {hT : SolvableOperator (freeOperator (he := e.isFrame) hn)}
  {J : Completion (FrameFields e.isFrame SpinorPair) →L[ℝ]
    Completion (FrameFields e.isFrame SpinorPair)}
  {ι P : Type*} [NormedAddCommGroup P] [NormedSpace ℝ P]
  {b : HilbertBasis ι ℝ (Completion (FrameFields e.isFrame SpinorPair))} {lam : ι → ℝ} {s : ℝ}
  {q : P → Field Y → Field Y}
  {N : ℕ → P → Completion (FrameFields e.isFrame SpinorPair) →
    Completion (FrameFields e.isFrame SpinorPair)} (h : IsCoulombFlow hT b lam J s q N)

omit [T2Space Y] [ConnectedSpace Y] in
/-- The solution zero belongs to the variation zero. -/
private theorem eq_zero_of_isCoulombVariation_zero (hu0 : ∀ x, u x ≠ 0) {γ : ℝ → BlownUp Y}
    (hγ : ∀ t, IsConfiguration e.toFun (γ t)) {θ : ℝ → Y → ℝ}
    {v : ℝ → FrameFields e.isFrame SpinorPair} (hv : IsCoulombPath u γ θ v) {V : ℝ → Tangent Y}
    (hV : ∀ t, IsTangent e.toFun (γ t) (V t))
    (h : IsCoulombVariation hT J γ θ v 0 V) : V = 0 := by
  obtain ⟨g, F, hg, -, hF0, -, hFd, hgF⟩ := h
  have hg0 (t : ℝ) : g t = 0 := hT.embed_injective 2 ((hg t).trans (map_zero _).symm)
  have hF (t : ℝ) : F t = 0 := funext fun y => by
    refine (is_const_of_deriv_eq_zero (fun s => (hFd s y).differentiableAt) (fun s => ?_) t 0).trans
      (congrFun hF0 y)
    rw [(hFd s y).deriv, hg0, FrameFields.coe_zero, map_zero]
    simp
  funext t
  refine eq_of_turnedVariation_eq (he := e.isFrame) hu0 (hγ t)
    (FarTopology.InstantonClosed.contMDiff_slice hv.contMDiff t) (hV t)
    ⟨⟨contMDiff_const, contMDiff_const⟩, by simp⟩ ?_
  rw [← hgF, hg0, hF, orbitDirection_zero, FrameFields.coe_zero, map_zero, add_zero]
  exact (show turnedVariation e.isFrame u (γ t) (θ t) 0 = 0 by
    simpa using turnedVariation_add (he := e.isFrame) (u := u) (γ t) (θ t) 0 0).symm

/-- A solution of the linearised equation in an order, and its variation on the blow-up. -/
private def HasVariation (hT : SolvableOperator (freeOperator (he := e.isFrame) hn))
    (b : HilbertBasis ι ℝ (Completion (FrameFields e.isFrame SpinorPair))) (lam : ι → ℝ)
    (J : Completion (FrameFields e.isFrame SpinorPair) →L[ℝ]
      Completion (FrameFields e.isFrame SpinorPair))
    (N : ℕ → Completion (FrameFields e.isFrame SpinorPair) →
      Completion (FrameFields e.isFrame SpinorPair)) (γ : ℝ → BlownUp Y) (θ : ℝ → Y → ℝ)
    (v : ℝ → FrameFields e.isFrame SpinorPair) (n : ℕ)
    (w : ℝ →ᵇ Completion (FrameFields e.isFrame SpinorPair)) (V : ℝ → Tangent Y) : Prop :=
  IsLinearSolution b lam J (N n) (fun t => hT.embed (2 + n) (v t)) (fun _ => 0) w ∧
    (∀ t, IsTangent e.toFun (γ t) (V t)) ∧
    ∃ (z : ℝ →ᵇ Completion (FrameFields e.isFrame SpinorPair)) (τ : ℝ → ℝ),
      IsLinearSolution b lam J (N 0) (fun t => hT.embed 2 (v t)) (fun _ => 0) z ∧
      (∀ t, z t = (hT.inclusion ^ n) (w t) + τ t • J (hT.embed 2 (v t))) ∧
      IsCoulombVariation hT J γ θ v z V

omit [T2Space Y] [ConnectedSpace Y] in
/-- Solutions and their variations are linear. -/
private theorem HasVariation.smul_add_smul
    {N : ℕ → Completion (FrameFields e.isFrame SpinorPair) →
      Completion (FrameFields e.isFrame SpinorPair)} {γ : ℝ → BlownUp Y}
    (hγ : ∀ t, IsConfiguration e.toFun (γ t)) {θ : ℝ → Y → ℝ}
    {v : ℝ → FrameFields e.isFrame SpinorPair} {n : ℕ}
    {w w' : ℝ →ᵇ Completion (FrameFields e.isFrame SpinorPair)} {V V' : ℝ → Tangent Y}
    (h : HasVariation hT b lam J N γ θ v n w V) (h' : HasVariation hT b lam J N γ θ v n w' V')
    (r r' : ℝ) : HasVariation hT b lam J N γ θ v n (r • w + r' • w') (r • V + r' • V') := by
  obtain ⟨h1, h2, z, τ, h3, h4, h5⟩ := h
  obtain ⟨h1', h2', z', τ', h3', h4', h5'⟩ := h'
  refine ⟨SemilinearFlow.isLinearSolution_smul_add_smul h1 h1' fun _ => by simp, fun t => ?_,
    r • z + r' • z', fun t => r * τ t + r' * τ' t,
    SemilinearFlow.isLinearSolution_smul_add_smul h3 h3' fun _ => by simp, fun t => ?_,
    h5.smul_add_smul h5' r r'⟩
  · have h6 := isTangent_add_smul e.isFrame (hγ t) (isTangent_add_smul e.isFrame (hγ t)
      (v := 0) ⟨⟨contMDiff_const, contMDiff_const⟩, by simp⟩ (h2 t) r) (h2' t) r'
    rwa [zero_add] at h6
  · show r • z t + r' • z' t = (hT.inclusion ^ n) (r • w t + r' • w' t) + _
    rw [h4, h4', map_add, map_smul, map_smul]
    module

variable (hu : ContMDiff (𝓡 3) ((𝓡 3).prod 𝓘(ℝ, EuclideanSpace ℝ (Fin 3))) ∞
    (fun x => (⟨x, u x⟩ : TangentBundle (𝓡 3) Y))) (hu0 : ∀ x, u x ≠ 0)
  (hq : ∀ ε, IsTame e.isFrame u (q ε)) {ε : P}
  {a a' : CriticalClass e.isFrame u (q ε)} (hc : ∀ c, a.IsRepresentedBy e.isFrame u (q ε) c ∨
    a'.IsRepresentedBy e.isFrame u (q ε) c → IsNondegenerate e.isFrame u (q ε) c)
  {γ : ℝ → BlownUp Y} (hγ : IsTrajectory e.isFrame u (q ε) a a' γ) {T : Set (ℝ → Tangent Y)}
  (hs : s = 1 ∧ T = univ ∨ s = 0 ∧ (∀ t, (γ t).radius = 0) ∧ T = boundaryVariations)
  (hr : IsRegularWithin e.isFrame u (q ε) T γ) {θ : ℝ → Y → ℝ}
  {v : ℝ → FrameFields e.isFrame SpinorPair} (hv : IsCoulombPath u γ θ v)
  (hθ : IsCoulombGauge e.isFrame u γ θ) (n : ℕ)
  {y : ℝ →ᵇ Completion (FrameFields e.isFrame SpinorPair)} (hy : ∀ t, hT.embed (n + 2) (v t) = y t)

include hu hu0 hq h hc hγ hs hr hv hθ hy

/-- **The dimension of a moduli space** at a regular trajectory is that of the kernel of the
linearised equation in Coulomb gauge, which is onto. -/
theorem IsCoulombFlow.exists_finrank_eq {d : ℕ}
    (hd : HasDimensionWithin e.isFrame u (q ε) T γ d) :
    (∀ g : ℝ →ᵇ Completion (FrameFields e.isFrame SpinorPair),
      ∃ w : ℝ →ᵇ Completion (FrameFields e.isFrame SpinorPair),
        IsLinearSolution b lam J (N n ε) y g w) ∧
    ∃ K : Submodule ℝ (ℝ →ᵇ Completion (FrameFields e.isFrame SpinorPair)),
      FiniteDimensional ℝ K ∧ finrank ℝ K = d ∧
      (∀ w, w ∈ K ↔ IsLinearSolution b lam J (N n ε) y 0 w) ∧
      ∀ w ∈ K, (∀ t, ∃ r : ℝ, w t = r • J (y t)) → w = 0 := by
  obtain ⟨⟨θ₀, θ₁, hθ₀, hθ₁, hl₀, hl₁⟩, c₀, c₁, x, x', -, -, -, -, hl, hx, hx'⟩ :=
    h.exists_isFlowLine_of_isCoulombGauge hu hu0 hq hc hγ (hs.imp And.left fun h => ⟨h.1, h.2.1⟩) hθ
      hv
  have hyv (t : ℝ) : hT.embed (2 + n) (v t) = y t := by rw [← hy, add_comm]
  have hon := h.exists_isLinearSolution_embed hu hu0 hq hγ hs hv hl hx hx' hr n
  simp only [hyv] at hon
  refine ⟨hon, ?_⟩
  obtain ⟨hJ, hNJ, hJR, -, -⟩ := h.isCircleAction hu hu0 hq
  have hUJ (θ : ℝ) (x : Completion (FrameFields e.isFrame SpinorPair)) (hx : J x ≠ 0) :
      J (rotate J θ x) ≠ 0 := fun h0 => hx (norm_eq_zero.1 (by
    rw [← hJ.norm_rotate θ, hJ.rotate_comm, h0, norm_zero]))
  have hyU := h.apply_embed_path_ne_zero hu0 hγ.2.1 hv 2
  have hsc := h.isScaleField ε
  -- solutions along the circles
  have hcirc (m : ℕ) {w : ℝ →ᵇ Completion (FrameFields e.isFrame SpinorPair)}
      (hw : IsLinearSolution b lam J (N m ε) (fun t => hT.embed (2 + m) (v t)) (fun _ => 0) w)
      {r : ℝ → ℝ} (hwr : ∀ t, w t = r t • J (hT.embed (2 + m) (v t))) : w = 0 := by
    obtain ⟨z₀, -, z₁, -, -, -, hU, hl', -⟩ := hsc.isFlowLine hl hyU hx.2.1 hx'.2.1 m
    obtain ⟨K, hKU, hK, hyK⟩ := hsc.exists_isCompact hl hyU hx.2.1 hx'.2.1 m
    obtain ⟨δ, hδ, hδK⟩ := SemilinearFlow.exists_le_norm_apply hK fun x hx => hKU hx
    exact hJ.eq_zero_of_smul h.exists_finset hsc.isOpen (hsc.contDiffOn m)
      (fun θ x hx => ⟨hUJ θ x hx, hNJ m ε θ x hx⟩) hl'.isSolution hU hδ (fun t => hδK _ (hyK t))
      hw hwr
  -- solutions and their variations
  have hex {w : ℝ →ᵇ Completion (FrameFields e.isFrame SpinorPair)}
      (hw : IsLinearSolution b lam J (N n ε) (fun t => hT.embed (2 + n) (v t)) (fun _ => 0) w) :
      ∃ V ∈ decayingSolutions e.isFrame u (q ε) T γ,
        HasVariation hT b lam J (fun n => N n ε) γ θ v n w V := by
    obtain ⟨V, hVT, hV, hV0, z, τ, hz, hzw, hzV⟩ :=
      h.exists_isCoulombVariation_order hu hu0 hq hγ hs hv hl hx hx' hw
    exact ⟨V, ⟨hVT, hV, hV0⟩, hw, hV.1.2, z, τ, hz, hzw, hzV⟩
  have hzero {V : ℝ → Tangent Y}
      (hV : HasVariation hT b lam J (fun n => N n ε) γ θ v n 0 V) : V = 0 := by
    obtain ⟨-, h2, z, τ, h3, h4, h5⟩ := hV
    obtain rfl := hcirc 0 h3 (r := τ) fun t => by
      rw [h4]
      exact (congrArg (· + _) (map_zero (hT.inclusion ^ n))).trans (zero_add _)
    exact eq_zero_of_isCoulombVariation_zero hu0 hγ.2.1 hv h2 h5
  have hgauge {w : ℝ →ᵇ Completion (FrameFields e.isFrame SpinorPair)} {V : ℝ → Tangent Y}
      (hw : HasVariation hT b lam J (fun n => N n ε) γ θ v n w V)
      (hV : V ∈ gaugePaths e.isFrame u γ) : w = 0 := by
    obtain ⟨φ, hφ, hV⟩ := hV
    obtain ⟨h1, -, z, τ, h3, h4, h5⟩ := hw
    obtain rfl := funext hV
    exact h.eq_zero_of_gaugeDirection_order hu hu0 hq hγ hv hl hx hx' h1 h3 h4 hφ h5
  have hon' (V : ℝ → Tangent Y) (hV : V ∈ decayingSolutions e.isFrame u (q ε) T γ) :
      ∃ w, ∃ g ∈ gaugePaths e.isFrame u γ,
        HasVariation hT b lam J (fun n => N n ε) γ θ v n w (V + g) := by
    obtain ⟨hVT, hV, hV0⟩ := hV
    obtain ⟨z, φ, hφ, hz, hzV⟩ := h.exists_isLinearSolution_of_isDecaying hu hu0 hq hγ hv hl
      hx.2.1 hx'.2.1 (hs.imp And.left fun h => ⟨h.1, h.2.1, h.2.2 ▸ hVT⟩) hθ₀ hθ₁ hl₀ hl₁ hV hV0
    obtain ⟨w, τ, hw, hwz⟩ := hsc.exists_isLinearSolution_lift hl hyU hx.2.1 hx'.2.1 hJR hJ
      h.exists_finset (fun x hx => hx) (fun n θ x hx => ⟨hUJ θ x hx, hNJ n ε θ x hx⟩) hz n
    refine ⟨w, fun t => gaugeDirection (e := e.toFun) e.isFrame u (γ t) φ, ⟨φ, hφ, fun _ => rfl⟩,
      hw, fun t => ?_, z, fun t => -τ t, hz, fun t => ?_, hzV⟩
    · have h1 := isTangent_add_smul e.isFrame (hγ.2.1 t) (hV.1.2 t)
        ⟨isSmoothField_gaugeDirection e.isFrame hn (hγ.2.1 t).1 hφ,
          integral_inner_gaugeDirection _ _⟩ 1
      rwa [one_smul] at h1
    · rw [hwz]
      module
  obtain ⟨K, ⟨E⟩, hK⟩ := exists_linearEquiv_span (fun h h' => h.smul_add_smul hγ.2.1 h') hzero
    hgauge And.left hex (fun k t => by simpa using hasDerivAt_const t (0 : ℝ)) hon'
  obtain ⟨hfin, hrank⟩ := hasDimensionWithin_iff.1 hd
  have hKf : Module.Finite ℝ K := (Module.Finite.equiv_iff E).2 hfin
  refine ⟨K, hKf, E.finrank_eq.trans hrank, fun w => (hK w).trans (by simp only [hyv]; rfl),
    fun w hw hwr => ?_⟩
  choose r hr using hwr
  exact hcirc n ((hK w).1 hw) (r := r) fun t => by rw [hr, hyv]

end MonopoleFloer
