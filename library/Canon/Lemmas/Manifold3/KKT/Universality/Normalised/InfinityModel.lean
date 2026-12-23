/-
The changed form towards the point at infinity at a new core.
-/
import Canon.Lemmas.Manifold3.KKT.Universality.Normalised.ChangedExtension

/-!
# The changed form near a new core and infinity

Where the first point is near a new core and the second near infinity, the extended form is the
pull-back from the second point of the singular part of `b` plus a form smooth also at infinity,
which vanishes on pairs of vectors along the line at infinity.

## Main results

* `Manifold3.ParallelGluing.exists_infinityModel`: **the model**.

This file contains lemmas and auxiliary definitions only.
-/

open Set Function Filter Manifold
open scoped Manifold ContDiff Topology Real

set_option maxSynthPendingDepth 3

noncomputable section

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
  {σ b₀ : (x : M) → TangentSpace (𝓡 3) x [⋀^Fin 2]→L[ℝ] ℝ} {Z₀ : Set M}

omit [T2Space M] [T2Space N] [IsManifold (𝓡 3) ∞ M] [IsManifold (𝓡 3) ∞ N] in
/-- The pull-back from the second point on pairs of vectors. -/
theorem pullback_snd_apply_pair (σ : (x : N) → TangentSpace (𝓡 3) x [⋀^Fin 2]→L[ℝ] ℝ)
    (x y : N) (u a u' a' : E₃) :
    pullback I₂ (𝓡 3) Prod.snd σ (x, y) ![(u, a), (u', a')] = σ y ![a, a'] := by
  rw [pullback_apply, mfderiv_snd]
  exact congrArg (σ y) (funext fun i => by fin_cases i <;> rfl)

/-- **The model near a new core and infinity**, for any form `θ` smooth on the separated pairs
with the values of the form carried over off the new cores. -/
theorem exists_infinityModel (hI : I.Finite)
    (h : TubeNormalForm κ I p r η s k φ ψ mφ lφ mψ lψ γ b)
    (heq : ∀ c ∈ I, ∀ (θ : ℝ) (z : ℂ), z ≠ 0 → ‖z‖ < r → ∀ y ∈ farRegion κ I p r c,
      α (κ c (θ, z), y) = changedForm η s k φ ψ (κ c (θ, z), y))
    {c : ι} (hc : c ∈ I) (t₀ : ℝ) (hZ : IsOpen Z₀) (hpZ : p ∈ Z₀)
    (hsub : Z₀ ⊆ insert p (farRegion κ I p r c))
    (hσ : IsSmoothFormOn (𝓡 3) (Z₀ \ {p}) σ) (hb₀ : IsSmoothFormOn (𝓡 3) Z₀ b₀)
    (hb : ∀ y ∈ Z₀, y ≠ p → b c y = σ y + b₀ y)
    (hφ : ∀ a, IsSmoothFormOn (𝓡 3) Z₀ (φ a)) (hψ : ∀ a, IsSmoothFormOn (𝓡 3) Z₀ (ψ a))
    {θ : (q : N × N) → TangentSpace I₂ q [⋀^Fin 2]→L[ℝ] ℝ}
    (hθ : IsSmoothFormOn I₂ (G.separatedPairs p r) θ)
    (hθe : ∀ q ∈ G.separatedPairs p r, q.1 ∈ G.oldImage → q.2 ∈ G.oldImage →
      θ q = G.pushPairs α q) :
    ∃ (V Z : Set N) (μ : (q : N × N) → TangentSpace I₂ q [⋀^Fin 2]→L[ℝ] ℝ), IsOpen V ∧
      IsOpen Z ∧ G.tube c (t₀, 0) ∈ V ∧ G.map p ∈ Z ∧ IsSmoothFormOn I₂ (V ×ˢ Z) μ ∧
      (∀ q ∈ V ×ˢ Z ∩ G.separatedPairs p r,
        θ q = pullback I₂ (𝓡 3) Prod.snd (G.pushForm σ) q + μ q) ∧
      ∀ q ∈ V, ∀ a a' : E₃, μ (q, G.map p) ![(a, 0), (a', 0)] = 0 := by
  have hpc : p ∉ coresOn κ I := h.infinity
  have hZc : Z₀ ⊆ (coresOn κ I)ᶜ := fun y hy => (hsub hy).elim (fun e => e ▸ hpc)
    fun hy' hyc => hy'.1 (Or.inl hyc)
  have hfar : ∀ y ∈ Z₀, y ≠ p → y ∈ farRegion κ I p r c := fun y hy hyp =>
    (hsub hy).resolve_left hyp
  set F := finiteComplement κ I p with hF
  set α' : (q : M × M) → TangentSpace I₂ q [⋀^Fin 2]→L[ℝ] ℝ :=
    α - pullback I₂ (𝓡 3) Prod.snd σ with hα'
  set rest := tubeRest s k φ ψ (fun a => mφ a c) (fun a => mψ a c)
  have hrest : IsSmoothFormOn (𝓡 3) Z₀ rest :=
    (isSmoothFormOn_sum _ fun a _ => isSmoothFormOn_sum _ fun a' _ => (hφ a').smul _).sub
      (isSmoothFormOn_sum _ fun a _ => (((hψ a).smul _).add ((hφ a).smul _)).smul _)
  set W := F ×ˢ F \ {q : M × M | q.1 = q.2}
  have hparts : G.HasTubeParts α' W r c (G.map '' Z₀) (G.pushForm b₀) (G.pushForm rest) := by
    intro t z hz hzr hnm y hy hyZ hW u u' a a'
    obtain ⟨y', hy', e⟩ := hyZ
    obtain rfl := G.injOn_map (hZc hy') hy e
    have hyp : y' ≠ p := fun e => hW.1.2 (Or.inr e)
    have hyf := hfar y' hy' hyp
    rw [hα', Pi.sub_apply, ContinuousAlternatingMap.sub_apply, heq c hc t z hz hzr y' hyf]
    have e0 : pullback I₂ (𝓡 3) Prod.snd σ (κ c (t, z), y')
        ![(tubeDeriv (κ c) (t, z) u, a), (tubeDeriv (κ c) (t, z) u', a')] = σ y' ![a, a'] := by
      rw [pullback_apply, mfderiv_snd]
      exact congrArg (σ y') (funext fun i => by fin_cases i <;> rfl)
    have e1 : ∀ v : E₃, G.pushForm rest (G.map y') ![mfderiv (𝓡 3) (𝓡 3) G.map y' v] =
        rest y' ![v] := fun v =>
      (congrArg (G.pushForm _ (G.map y')) (funext fun i => by fin_cases i; rfl)).trans
        (G.pushForm_map _ hy ![v])
    have e2 : G.pushForm b₀ (G.map y')
        ![mfderiv (𝓡 3) (𝓡 3) G.map y' a, mfderiv (𝓡 3) (𝓡 3) G.map y' a'] = b₀ y' ![a, a'] :=
      (congrArg (G.pushForm _ (G.map y')) (funext fun i => by fin_cases i <;> rfl)).trans
        (G.pushForm_map _ hy ![a, a'])
    rw [changedForm_tube_apply (fun a => h.values_φ a c hc) (fun a => h.values_ψ a c hc) hz hzr
      u u' a a' (h.normal c hc t z hz hzr y' hyf u u' a a') (h.cancel c hc y' hyf a)
      (h.cancel c hc y' hyf a'), e0, e1, e1, e2, hb y' hy' hyp,
      ContinuousAlternatingMap.add_apply]
    ring
  obtain ⟨V, μ, hV, htV, hμ, hμe, hμv⟩ := G.exists_pairModel hc t₀ h.pos
    (G.isOpen_image_map hZ hZc) (G.isSmoothFormOn_pushForm hZ hZc hb₀)
    (G.isSmoothFormOn_pushForm hZ hZc hrest) hparts
  have hVZ := hV.prod (G.isOpen_image_map hZ hZc)
  refine ⟨V, G.map '' Z₀, μ, hV, G.isOpen_image_map hZ hZc, htV, mem_image_of_mem _ hpZ, hμ,
    fun q hq => ?_, fun q hq a a' => ?_⟩
  · set U := V ×ˢ (G.map '' Z₀) ∩ G.separatedPairs p r
    have hU : IsOpen U := hVZ.inter (G.isOpen_separatedPairs hI p r)
    have hσ' : IsSmoothFormOn I₂ U (pullback I₂ (𝓡 3) Prod.snd (G.pushForm σ)) :=
      (G.isSmoothFormOn_pushForm (hZ.sdiff isClosed_singleton) (sdiff_subset.trans hZc) hσ).pullback
        hU (fun _ _ => contMDiffAt_snd) fun z hz => by
          obtain ⟨y, hy, e⟩ := hz.1.2
          exact ⟨y, ⟨hy, fun ey => hz.2.2.2.1 (e.symm.trans (congrArg G.map ey))⟩, e⟩
    refine (hθ.mono inter_subset_right).eqOn_of_dense
      (η' := pullback I₂ (𝓡 3) Prod.snd (G.pushForm σ) + μ) (hσ'.add (hμ.mono inter_subset_left))
      hU (K := (G.oldImage ×ˢ G.oldImage)ᶜ)
      (by rw [compl_compl]; exact G.dense_oldImage.prod G.dense_oldImage) (fun z hz => ?_) hq
    obtain ⟨⟨x, hx, ex⟩, ⟨y, hy, ey⟩⟩ := not_not.1 hz.2
    obtain ⟨z₁, z₂⟩ := z
    obtain rfl : G.map x = z₁ := ex
    obtain rfl : G.map y = z₂ := ey
    have hW : (x, y) ∈ W := ⟨⟨fun e => e.elim hx fun e => hz.1.2.2.1 (congrArg G.map e),
      fun e => e.elim hy fun e => hz.1.2.2.2.1 (congrArg G.map e)⟩,
      fun e => hz.1.2.1 (congrArg G.map e)⟩
    rw [hθe _ hz.1.2 (mem_image_of_mem _ hx) (mem_image_of_mem _ hy), Pi.add_apply,
      hμe x y hx hy hW hz.1.1]
    refine ext_pairs fun u v u' v' => ?_
    obtain ⟨u, rfl⟩ := (G.bijective_mfderiv_map hx).2 u
    obtain ⟨v, rfl⟩ := (G.bijective_mfderiv_map hy).2 v
    obtain ⟨u', rfl⟩ := (G.bijective_mfderiv_map hx).2 u'
    obtain ⟨v', rfl⟩ := (G.bijective_mfderiv_map hy).2 v'
    have eσ : G.pushForm σ (G.map y)
        ![mfderiv (𝓡 3) (𝓡 3) G.map y v, mfderiv (𝓡 3) (𝓡 3) G.map y v'] = σ y ![v, v'] :=
      (congrArg (G.pushForm _ (G.map y)) (funext fun i => by fin_cases i <;> rfl)).trans
        (G.pushForm_map _ hy ![v, v'])
    have es : pullback I₂ (𝓡 3) Prod.snd σ (x, y) ![(u, v), (u', v')] = σ y ![v, v'] := by
      rw [pullback_apply, mfderiv_snd]
      exact congrArg (σ y) (funext fun i => by fin_cases i <;> rfl)
    refine Eq.trans ?_ (ContinuousAlternatingMap.add_apply _ _ _).symm
    have e1 := G.pushPairs_pair (α := α) hx hy u v u' v'
    have e2 := G.pushPairs_pair (α := α') hx hy u v u' v'
    have e3 := pullback_snd_apply_pair (G.pushForm σ) (G.map x) (G.map y)
      (mfderiv (𝓡 3) (𝓡 3) G.map x u) (mfderiv (𝓡 3) (𝓡 3) G.map y v)
      (mfderiv (𝓡 3) (𝓡 3) G.map x u') (mfderiv (𝓡 3) (𝓡 3) G.map y v')
    refine e1.trans (Eq.trans ?_ (congrArg₂ (· + ·) (e3.trans eσ) e2).symm)
    rw [hα', Pi.sub_apply, ContinuousAlternatingMap.sub_apply]
    linarith [es]
  · obtain ⟨t, w, -, ht, hv⟩ := hμv q hq _ (mem_image_of_mem _ hpZ)
    obtain ⟨v, rfl⟩ := (G.bijective_mfderiv_tube hc (t, w)).2 a
    obtain ⟨v', rfl⟩ := (G.bijective_mfderiv_tube hc (t, w)).2 a'
    refine (hv v v' 0 0).trans ?_
    rw [(G.pushForm b₀ (G.map p)).map_coord_zero 0 rfl,
      (G.pushForm rest (G.map p)).map_coord_zero 0 rfl]
    ring

end Manifold3.ParallelGluing

end
