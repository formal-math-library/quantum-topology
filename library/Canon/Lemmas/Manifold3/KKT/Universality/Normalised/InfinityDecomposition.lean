/-
The local decomposition of the changed form at a new core and infinity.
-/
import Canon.Lemmas.Manifold.Propagator.AntisymmetricPrimitive
import Canon.Lemmas.Manifold.Propagator.Existence
import Canon.Lemmas.Manifold3.KKT.Universality.Normalised.InfinityModel

/-!
# The decomposition at a new core and infinity

Near a new core and the point at infinity the extended changed form is the solid angle of a
direction map which there depends on the second point only, plus a smooth form vanishing along the
line at infinity, as soon as `b` is singular there as the solid angle of that map.  The exchange of
the points gives the decomposition at infinity and a new core.

## Main results

* `Manifold.exists_decomposition_swap`: local decompositions at the exchanged point.
* `Manifold3.ParallelGluing.exists_infinityDecomposition`: **the decomposition**.

This file contains lemmas and auxiliary definitions only.
-/

open Set Function Filter Manifold
open scoped Manifold ContDiff Topology Real

set_option maxSynthPendingDepth 3

noncomputable section

namespace Manifold

/-- Three-space. -/
private abbrev E₃ : Type := EuclideanSpace ℝ (Fin 3)
/-- The model of pairs of points. -/
private abbrev I₂ : ModelWithCorners ℝ (E₃ × E₃) (ModelProd E₃ E₃) := (𝓡 3).prod (𝓡 3)

variable {M : Type*} [TopologicalSpace M] [ChartedSpace E₃ M] [IsManifold (𝓡 3) ∞ M]

/-- **Exchange of a local decomposition.**  For an antisymmetric form and an antisymmetric
direction map the exchange turns a decomposition near a point into one near the exchanged point. -/
theorem exists_decomposition_swap
    {η β : (q : M × M) → TangentSpace I₂ q [⋀^Fin 2]→L[ℝ] ℝ} {G : M × M → E₃} {S V : Set (M × M)}
    (hV : IsOpen V) (hβ : IsSmoothFormOn I₂ V β) (hSswap : ∀ q ∈ S, q.swap ∈ S)
    (hη : ∀ q ∈ S, pullback I₂ I₂ Prod.swap η q = -η q)
    (hG : ∀ q : M × M, G q.swap = -G q)
    (hGs : ∀ q ∈ V ∩ S, MDifferentiableAt I₂ 𝓘(ℝ, E₃) G q)
    (he : ∀ q ∈ V, q ∈ S → η q = directionAngle I₂ G q + β q) :
    ∃ (V' : Set (M × M)) (β' : (q : M × M) → TangentSpace I₂ q [⋀^Fin 2]→L[ℝ] ℝ),
      V' = Prod.swap ⁻¹' V ∧ IsOpen V' ∧ IsSmoothFormOn I₂ V' β' ∧
      (∀ q ∈ V', q ∈ S → η q = directionAngle I₂ G q + β' q) ∧
      ∀ (x y : M), (x, y) ∈ V' → ∀ a b a' b' : E₃,
        β' (x, y) ![(a, b), (a', b')] = -β (y, x) ![(b, a), (b', a')] := by
  refine ⟨_, (-1 : ℝ) • pullback I₂ I₂ Prod.swap β, rfl, hV.preimage continuous_swap,
    (hβ.pullback (hV.preimage continuous_swap) (fun z _ => contMDiff_swap z)
      fun _ hz => hz).smul _, fun q hq hqS => ?_, fun x y _ a b a' b' => ?_⟩
  · obtain ⟨x, y⟩ := q
    have hS' : (y, x) ∈ S := hSswap _ hqS
    refine ext_pairs fun a b a' b' => ?_
    have h1 := congrArg (fun A : TangentSpace I₂ (y, x) [⋀^Fin 2]→L[ℝ] ℝ =>
      A ![(b, a), (b', a')]) (he _ hq hS')
    have h2 := congrArg (fun A : TangentSpace I₂ (x, y) [⋀^Fin 2]→L[ℝ] ℝ =>
      A ![(a, b), (a', b')]) (hη _ hqS)
    have h3 : pullback I₂ I₂ Prod.swap (directionAngle I₂ G) (x, y) =
        -directionAngle I₂ G (x, y) := by
      rw [pullback_directionAngle_apply (hGs _ ⟨hq, hS'⟩)
          ((contMDiff_swap (x, y)).mdifferentiableAt (by simp)),
        show G ∘ Prod.swap = fun p => -G p from funext hG, directionAngle_neg]
    have h4 := congrArg (fun A : TangentSpace I₂ (x, y) [⋀^Fin 2]→L[ℝ] ℝ =>
      A ![(a, b), (a', b')]) h3
    simp only [pullback_swap_apply_pair, ContinuousAlternatingMap.neg_apply] at h2 h4
    rw [ContinuousAlternatingMap.add_apply] at h1
    show _ = directionAngle I₂ G (x, y) ![(a, b), (a', b')] +
      (-1 : ℝ) * pullback I₂ I₂ Prod.swap β (x, y) ![(a, b), (a', b')]
    rw [pullback_swap_apply_pair]
    linarith
  · show (-1 : ℝ) * pullback I₂ I₂ Prod.swap β (x, y) ![(a, b), (a', b')] = _
    rw [pullback_swap_apply_pair, neg_one_mul]

end Manifold

namespace Manifold3.ParallelGluing

/-- Three-space. -/
private abbrev E₃ : Type := EuclideanSpace ℝ (Fin 3)
/-- The model of pairs of points. -/
private abbrev I₂ : ModelWithCorners ℝ (E₃ × E₃) (ModelProd E₃ E₃) := (𝓡 3).prod (𝓡 3)

variable {M : Type*} [TopologicalSpace M] [T2Space M] [ChartedSpace E₃ M]
  [IsManifold (𝓡 3) ∞ M] {ι : Type*} {A : Type*} [Fintype A] {N : Type*} [TopologicalSpace N]
  [T2Space N] [ChartedSpace E₃ N] [IsManifold (𝓡 3) ∞ N]
  {oM : Manifold.Orientation (𝓡 3) M} {κ : ι → ℝ × ℂ → M} {I : Set ι}
  {oN : Manifold.Orientation (𝓡 3) N} (G : ParallelGluing oM κ I oN)
  {p : M} {r : ℝ} {η α : (q : M × M) → TangentSpace I₂ q [⋀^Fin 2]→L[ℝ] ℝ}
  {s : A → ℝ} {k : A → A → ℝ} {φ ψ : A → (x : M) → TangentSpace (𝓡 3) x [⋀^Fin 1]→L[ℝ] ℝ}
  {mφ lφ mψ lψ : A → ι → ℝ} {γ : ι → (x : M) → TangentSpace (𝓡 3) x [⋀^Fin 1]→L[ℝ] ℝ}
  {b : ι → (x : M) → TangentSpace (𝓡 3) x [⋀^Fin 2]→L[ℝ] ℝ}
  {b₀ : (x : M) → TangentSpace (𝓡 3) x [⋀^Fin 2]→L[ℝ] ℝ} {Z₀ : Set M}

/-- **The decomposition at a new core and infinity** of a form with the values of the changed one.
The direction map `D` is near that pair `F` of the second point and `b` is near infinity the solid
angle of `F` on the manifold plus a smooth form. -/
theorem exists_infinityDecomposition (hI : I.Finite)
    (h : TubeNormalForm κ I p r η s k φ ψ mφ lφ mψ lψ γ b)
    (heq : ∀ c ∈ I, ∀ (θ : ℝ) (z : ℂ), z ≠ 0 → ‖z‖ < r → ∀ y ∈ farRegion κ I p r c,
      α (κ c (θ, z), y) = changedForm η s k φ ψ (κ c (θ, z), y))
    {c : ι} (hc : c ∈ I) (t₀ : ℝ) (hZ : IsOpen Z₀) (hpZ : p ∈ Z₀)
    (hsub : Z₀ ⊆ insert p (farRegion κ I p r c))
    (hφ : ∀ a, IsSmoothFormOn (𝓡 3) Z₀ (φ a)) (hψ : ∀ a, IsSmoothFormOn (𝓡 3) Z₀ (ψ a))
    (hb₀ : IsSmoothFormOn (𝓡 3) Z₀ b₀) {F : N → E₃}
    (hF : ∀ y ∈ Z₀, y ≠ p → ContMDiffAt (𝓡 3) 𝓘(ℝ, E₃) ∞ F (G.map y))
    (hσ : IsSmoothFormOn (𝓡 3) (Z₀ \ {p}) (directionAngle (𝓡 3) (F ∘ G.map)))
    (hb : ∀ y ∈ Z₀, y ≠ p → b c y = directionAngle (𝓡 3) (F ∘ G.map) y + b₀ y)
    (hpt : ∀ d ∈ I, G.map p ∉ G.closedTorus d (2 * r))
    {D : N × N → E₃} {R : Set (N × N)} (hR : IsOpen R) (hR₀ : (G.tube c (t₀, 0), G.map p) ∈ R)
    (hD : ∀ q ∈ R, D q = F q.2)
    {θ : (q : N × N) → TangentSpace I₂ q [⋀^Fin 2]→L[ℝ] ℝ}
    (hθ : IsSmoothFormOn I₂ (G.separatedPairs p r) θ)
    (hθe : ∀ q ∈ G.separatedPairs p r, q.1 ∈ G.oldImage → q.2 ∈ G.oldImage →
      θ q = G.pushPairs α q) :
    ∃ (V : Set (N × N)) (β : (q : N × N) → TangentSpace I₂ q [⋀^Fin 2]→L[ℝ] ℝ),
      IsOpen V ∧ (G.tube c (t₀, 0), G.map p) ∈ V ∧ IsSmoothFormOn I₂ V β ∧
      (∀ q ∈ V, q.1 ≠ q.2 ∧ q.1 ≠ G.map p) ∧
      (∀ q ∈ V, q.2 ≠ G.map p → q ∈ G.separatedPairs p r ∧
        θ q = directionAngle I₂ D q + β q) ∧
      ∀ x : N, (x, G.map p) ∈ V →
        pullback (𝓡 3) I₂ (fun x : N => (x, G.map p)) β x = 0 := by
  obtain ⟨V, Z, μ, hV, hZo, htV, hpV, hμ, hμe, hμ0⟩ := G.exists_infinityModel hI h heq hc t₀ hZ hpZ
    hsub hσ hb₀ hb hφ hψ hθ hθe
  set T := G.closedTorus c (2 * r)
  set B := G.tube c '' {q : ℝ × ℂ | ‖q.2‖ < r}
  have hB : IsOpen B :=
    G.isOpen_image_tube hc (isOpen_lt continuous_snd.norm continuous_const)
  set C := (⋃ d ∈ I, G.closedTorus d (2 * r))ᶜ
  have hC : IsOpen C := (hI.isClosed_biUnion fun d hd => G.isClosed_closedTorus hd _).isOpen_compl
  have hBT : B ⊆ T := image_mono fun q hq => by
    have : ‖q.2‖ < r := hq
    show ‖q.2‖ ≤ 2 * r
    linarith [h.pos]
  have hpC : G.map p ∈ C := by simpa [C] using hpt
  set U := ((V ∩ B) ×ˢ ((Z ∩ G.map '' Z₀) ∩ C)) ∩ R
  have hZc : Z₀ ⊆ (coresOn κ I)ᶜ := fun y hy => (hsub hy).elim (fun e => e ▸ h.infinity)
    fun hy' hyc => hy'.1 (Or.inl hyc)
  have hU : IsOpen U :=
    ((hV.inter hB).prod ((hZo.inter (G.isOpen_image_map hZ hZc)).inter hC)).inter hR
  have hne : ∀ q ∈ U, q.1 ≠ q.2 ∧ q.1 ≠ G.map p := by
    refine fun q hq => ⟨fun e => hq.1.2.2 (mem_iUnion₂.2 ⟨c, hc, e ▸ hBT hq.1.1.2⟩),
      fun e => hpt c hc (e ▸ hBT hq.1.1.2)⟩
  have hsep : ∀ q ∈ U, q.2 ≠ G.map p → q ∈ G.separatedPairs p r := fun q hq hq2 =>
    ⟨(hne q hq).1, (hne q hq).2, hq2, fun d hd hqd => hq.1.2.2 (mem_iUnion₂.2 ⟨d, hd, hqd.2⟩)⟩
  refine ⟨U, μ, hU,
    ⟨⟨⟨htV, (t₀, 0), by simpa using h.pos, rfl⟩, ⟨hpV, mem_image_of_mem _ hpZ⟩, hpC⟩, hR₀⟩,
    hμ.mono fun q hq => ⟨hq.1.1.1, hq.1.2.1.1⟩, hne, fun q hq hq2 => ⟨hsep q hq hq2, ?_⟩,
    fun x hx => ?_⟩
  · rw [hμe q ⟨⟨hq.1.1.1, hq.1.2.1.1⟩, hsep q hq hq2⟩]
    refine congrArg (· + μ q) ?_
    obtain ⟨y, hy, e⟩ := hq.1.2.1.2
    have hyp : y ≠ p := fun e' => hq2 (e' ▸ e.symm)
    have hFy : MDifferentiableAt (𝓡 3) 𝓘(ℝ, E₃) F (G.map y) :=
      (hF y hy hyp).mdifferentiableAt (by simp)
    have hev : D =ᶠ[𝓝 q] F ∘ Prod.snd := eventually_of_mem (hR.mem_nhds hq.2) hD
    have hpush : G.pushForm (directionAngle (𝓡 3) (F ∘ G.map)) (G.map y) =
        directionAngle (𝓡 3) F (G.map y) := by
      refine eqOn_image_of_pullback_eqOn (D := {y}) (η' := directionAngle (𝓡 3) F)
        (fun z hz => G.isLocalDiffeomorphAt_map (hZc ((show z = y from hz) ▸ hy))) (fun z hz => ?_)
        ⟨y, rfl, rfl⟩
      obtain rfl : z = y := hz
      rw [G.pullback_pushForm _ (hZc hy), pullback_directionAngle_apply hFy
        ((G.contMDiffAt_map (hZc hy)).mdifferentiableAt (by simp))]
    rw [directionAngle_congr hev, ← pullback_directionAngle_apply (e ▸ hFy) mdifferentiableAt_snd]
    refine ContinuousAlternatingMap.ext fun v => ?_
    rw [pullback_apply, pullback_apply, ← e, hpush]
  · refine ContinuousAlternatingMap.ext fun v => ?_
    rw [pullback_apply, mfderiv_prod_left]
    refine Eq.trans (congrArg (μ (x, G.map p)) (funext fun i => ?_)) (hμ0 x hx.1.1.1 (v 0) (v 1))
    fin_cases i <;> rfl

end Manifold3.ParallelGluing

end
