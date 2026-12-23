/-
The outer form on the result of a surgery with its decompositions.
-/
import Canon.Lemmas.Manifold3.KKT.Universality.Normalised.InfinityDecomposition
import Canon.Lemmas.Manifold3.KKT.Universality.Normalised.OuterPairs
import Canon.Lemmas.Manifold3.KKT.Universality.Normalised.Split

/-!
# The outer form on the result of a surgery

The changed form, extended to the pairs of distinct finite points not both in one small new solid
torus, is near the diagonal outside these tori and near the lines at infinity the solid angle of
the direction map carried over plus a smooth form vanishing on the three.

## Main results

* `Manifold3.ParallelGluing.exists_outerForm`: **the outer form**.
-/

open Set Function Filter Manifold
open scoped Manifold ContDiff Topology Real

set_option maxSynthPendingDepth 3

noncomputable section

namespace Manifold3

/-- Three-space. -/
private abbrev E₃ : Type := EuclideanSpace ℝ (Fin 3)
/-- The model of pairs of points. -/
private abbrev I₂ : ModelWithCorners ℝ (E₃ × E₃) (ModelProd E₃ E₃) := (𝓡 3).prod (𝓡 3)

variable {M : Type*} [TopologicalSpace M] [T2Space M] [ChartedSpace E₃ M]
  [IsManifold (𝓡 3) ∞ M] {ι : Type*} {A : Type*} [Fintype A] {N : Type*} [TopologicalSpace N]
  [T2Space N] [ChartedSpace E₃ N] [IsManifold (𝓡 3) ∞ N]
  {oM : Manifold.Orientation (𝓡 3) M} {κ : ι → ℝ × ℂ → M} {I : Set ι}
  {oN : Manifold.Orientation (𝓡 3) N} (G : ParallelGluing oM κ I oN)

/-- Two-forms agree if they agree on pairs of vectors. -/
theorem ext_of_pairs {X : Type*} [TopologicalSpace X] [ChartedSpace E₃ X] {x : X}
    {η η' : TangentSpace (𝓡 3) x [⋀^Fin 2]→L[ℝ] ℝ}
    (h : ∀ a b : E₃, η ![a, b] = η' ![a, b]) : η = η' :=
  ContinuousAlternatingMap.ext fun v => by
    rw [show v = ![v 0, v 1] from funext fun i => by fin_cases i <;> rfl]
    exact h _ _

/-- The values on a line of pairs with fixed first point. -/
theorem pullback_left_apply {X : Type*} [TopologicalSpace X] [ChartedSpace E₃ X]
    (η : (q : X × X) → TangentSpace I₂ q [⋀^Fin 2]→L[ℝ] ℝ) (p y : X) (a b : E₃) :
    pullback (𝓡 3) I₂ (fun y : X => (p, y)) η y ![a, b] =
      η (p, y) ![((0 : E₃), a), ((0 : E₃), b)] := by
  rw [pullback_apply, mfderiv_prod_right]
  exact congrArg (η (p, y)) (funext fun i => by fin_cases i <;> rfl)

/-- The values on a line of pairs with fixed second point. -/
theorem pullback_right_apply {X : Type*} [TopologicalSpace X] [ChartedSpace E₃ X]
    (η : (q : X × X) → TangentSpace I₂ q [⋀^Fin 2]→L[ℝ] ℝ) (p x : X) (a b : E₃) :
    pullback (𝓡 3) I₂ (fun x : X => (x, p)) η x ![a, b] =
      η (x, p) ![(a, (0 : E₃)), (b, (0 : E₃))] := by
  rw [pullback_apply, mfderiv_prod_left]
  exact congrArg (η (x, p)) (funext fun i => by fin_cases i <;> rfl)

/-- The values on the diagonal. -/
theorem pullback_diag_apply {X : Type*} [TopologicalSpace X] [ChartedSpace E₃ X]
    (η : (q : X × X) → TangentSpace I₂ q [⋀^Fin 2]→L[ℝ] ℝ) (x : X) (a b : E₃) :
    pullback (𝓡 3) I₂ (fun x : X => (x, x)) η x ![a, b] = η (x, x) ![(a, a), (b, b)] := by
  rw [pullback_apply]
  have h : ∀ w : E₃, mfderiv (𝓡 3) I₂ (fun z : X => (z, z)) x w = ((w, w) : E₃ × E₃) := fun w =>
    congrArg (fun L : E₃ →L[ℝ] E₃ × E₃ => L w)
      (((hasMFDerivAt_id (I := 𝓡 3) x).prodMk (hasMFDerivAt_id (I := 𝓡 3) x)).mfderiv :)
  exact congrArg (η (x, x)) (funext fun i => by fin_cases i <;> exact h _)

/-- **The outer form**: the changed form on the result of the surgery with its decompositions at
the diagonal outside the small new tori and at all points of the lines at infinity. -/
theorem ParallelGluing.exists_outerForm (hI : I.Finite)
    {e : E₃ → M} {r : ℝ} {τ : (p : M) → E₃ ≃ₗ[ℝ] TangentSpace (𝓡 3) p}
    {σ : (p : N) → E₃ ≃ₗ[ℝ] TangentSpace (𝓡 3) p}
    (hstdN : IsStandardAtInfinity oN (G.map ∘ e) r σ)
    (heI : ∀ c ∈ I, ∀ (θ : ℝ) (z : ℂ), ‖z‖ ≤ 1 → ∀ w, κ c (θ, z) ≠ e w)
    {S β : (q : M × M) → TangentSpace I₂ q [⋀^Fin 2]→L[ℝ] ℝ} {G₀ : M × M → E₃} {N₀ : Set (M × M)}
    (h : SplitPropagator oM e r τ S β G₀ N₀)
    {ρ : ℝ} (hρ : 2 * ρ ≤ 1) {s : A → ℝ} {k : A → A → ℝ}
    {φ ψ : A → (x : M) → TangentSpace (𝓡 3) x [⋀^Fin 1]→L[ℝ] ℝ}
    {mφ lφ mψ lψ : A → ι → ℝ} {γ : ι → (x : M) → TangentSpace (𝓡 3) x [⋀^Fin 1]→L[ℝ] ℝ}
    {b : ι → (x : M) → TangentSpace (𝓡 3) x [⋀^Fin 2]→L[ℝ] ℝ}
    (hn : TubeNormalForm κ I (e 0) ρ (S + β) s k φ ψ mφ lφ mψ lψ γ b)
    (hφ : ∀ a, IsSmoothFormOn (𝓡 3) (coresOn κ I)ᶜ (φ a))
    (hψ : ∀ a, IsSmoothFormOn (𝓡 3) (coresOn κ I)ᶜ (ψ a))
    {α : (q : M × M) → TangentSpace I₂ q [⋀^Fin 2]→L[ℝ] ℝ}
    (hα : IsSmoothFormOn I₂
      (finiteComplement κ I (e 0) ×ˢ finiteComplement κ I (e 0) \ {q | q.1 = q.2}) α)
    (hαd : ∀ q ∈ finiteComplement κ I (e 0) ×ˢ finiteComplement κ I (e 0) \ {q | q.1 = q.2},
      extDeriv I₂ α q = 0 ∧ pullback I₂ I₂ Prod.swap α q = -α q)
    (heq : ∀ c ∈ I, ∀ (θ : ℝ) (z : ℂ), z ≠ 0 → ‖z‖ < ρ → ∀ y ∈ farRegion κ I (e 0) ρ c,
      α (κ c (θ, z), y) = changedForm (S + β) s k φ ψ (κ c (θ, z), y))
    {H : M × M → E₃} (hH : ∀ q : M × M, H q.swap = -H q)
    (hHend : ∀ x y : M, x ∈ e '' Metric.ball 0 (r / 16) ∨ y ∈ e '' Metric.ball 0 (r / 16) →
      H (x, y) = invertedEndField e r y - invertedEndField e r x)
    (hdec : ∀ q : M × M, q.1 = q.2 ∨ q.1 = e 0 ∨ q.2 = e 0 →
      q.1 ∉ coresOn κ I → q.2 ∉ coresOn κ I →
      ∃ (V : Set (M × M)) (γ' : (q : M × M) → TangentSpace I₂ q [⋀^Fin 2]→L[ℝ] ℝ),
        IsOpen V ∧ q ∈ V ∧
        (∀ z ∈ V, z.1 ∉ coresOn κ I ∧ z.2 ∉ coresOn κ I) ∧
        (∀ z ∈ V, z.1 ≠ e 0 → z.2 ≠ e 0 → ContMDiffAt I₂ 𝓘(ℝ, E₃) ∞ H z) ∧
        IsSmoothFormOn I₂ V γ' ∧
        (∀ z ∈ V, z ∈ finitePairs e → α z = directionAngle I₂ H z + γ' z) ∧
        (∀ y, (e 0, y) ∈ V → pullback (𝓡 3) I₂ (fun y : M => (e 0, y)) γ' y = 0) ∧
        (∀ x, (x, e 0) ∈ V → pullback (𝓡 3) I₂ (fun x : M => (x, e 0)) γ' x = 0) ∧
        ∀ x, (x, x) ∈ V → pullback (𝓡 3) I₂ (fun x : M => (x, x)) γ' x = 0)
    {σ₀ : (p : M) → E₃ ≃ₗ[ℝ] TangentSpace (𝓡 3) p}
    (hHd : ∀ x ∈ finiteComplement κ I (e 0), ∀ v : E₃,
      mfderiv (𝓡 3) 𝓘(ℝ, E₃) (fun y => H (x, y)) x (σ₀ x v) = v) :
    ∃ θ : (q : N × N) → TangentSpace I₂ q [⋀^Fin 2]→L[ℝ] ℝ,
      IsSmoothFormOn I₂ (G.separatedPairs (e 0) ρ) θ ∧
      (∀ q ∈ G.separatedPairs (e 0) ρ, extDeriv I₂ θ q = 0) ∧
      (∀ q ∈ G.separatedPairs (e 0) ρ, pullback I₂ I₂ Prod.swap θ q = -θ q) ∧
      (∀ q ∈ G.separatedPairs (e 0) ρ, q.1 ∈ G.oldImage → q.2 ∈ G.oldImage →
        θ q = G.pushPairs α q) ∧
      (∀ x y : N, x ∈ (G.map ∘ e) '' Metric.ball 0 (r / 16) ∨
          y ∈ (G.map ∘ e) '' Metric.ball 0 (r / 16) →
        G.pushDirection e r H (x, y) =
          invertedEndField (G.map ∘ e) r y - invertedEndField (G.map ∘ e) r x) ∧
      (∀ x ∈ finiteComplement κ I (e 0), ∀ v : E₃,
        mfderiv (𝓡 3) 𝓘(ℝ, E₃) (fun y => G.pushDirection e r H (G.map x, y)) (G.map x)
          (mfderiv (𝓡 3) (𝓡 3) G.map x (σ₀ x v)) = v) ∧
      ∀ q : N × N, q.1 = q.2 ∨ q.1 = G.map (e 0) ∨ q.2 = G.map (e 0) →
        (q.1 = q.2 → ∀ c ∈ I, q.1 ∉ G.closedTorus c (2 * ρ)) →
        ∃ (W : Set (N × N)) (β' : (q : N × N) → TangentSpace I₂ q [⋀^Fin 2]→L[ℝ] ℝ),
          IsOpen W ∧ q ∈ W ∧ IsSmoothFormOn I₂ W β' ∧
          (∀ z ∈ W, z.1 ≠ G.map (e 0) → z.2 ≠ G.map (e 0) →
            ContMDiffAt I₂ 𝓘(ℝ, E₃) ∞ (G.pushDirection e r H) z) ∧
          (∀ z ∈ W, z ∈ finitePairs (G.map ∘ e) → z ∈ G.separatedPairs (e 0) ρ ∧
            θ z = directionAngle I₂ (G.pushDirection e r H) z + β' z) ∧
          (∀ y, (G.map (e 0), y) ∈ W →
            pullback (𝓡 3) I₂ (fun y : N => (G.map (e 0), y)) β' y = 0) ∧
          (∀ x, (x, G.map (e 0)) ∈ W →
            pullback (𝓡 3) I₂ (fun x : N => (x, G.map (e 0))) β' x = 0) ∧
          ∀ x, (x, x) ∈ W → pullback (𝓡 3) I₂ (fun x : N => (x, x)) β' x = 0 := by
  
  have heI' : ∀ c ∈ I, ∀ (θ : ℝ) (z : ℂ), ‖z‖ ≤ 1 → ∀ w, κ c (θ, z) ≠ e w := heI
  have hec : ∀ w, e w ∉ coresOn κ I := fun w hw => by
    obtain ⟨c, hc, t, ht⟩ := mem_coresOn.1 hw
    exact heI c hc t 0 (by simp) w ht
  have hpc : e 0 ∉ coresOn κ I := hec 0
  have hr := h.standard.2.1
  have hpP : G.map (e 0) = (G.map ∘ e) 0 := rfl
  obtain ⟨θ, hθ, hdθ, hsθ, hθe⟩ := G.exists_changedExtension hI hn hα (fun q hq => (hαd q hq).1)
    (fun q hq => (hαd q hq).2) heq
  set D := G.pushDirection e r H with hD
  set Jn := invertedEndField (G.map ∘ e) r with hJn
  have hJ : ∀ {x : M}, x ∉ coresOn κ I → Jn (G.map x) = invertedEndField e r x := fun hx =>
    G.invertedEndField_map h.standard hstdN hec hx
  have hend : ∀ x y : N, x ∈ (G.map ∘ e) '' Metric.ball 0 (r / 16) ∨
      y ∈ (G.map ∘ e) '' Metric.ball 0 (r / 16) → D (x, y) = Jn y - Jn x := by
    intro x y hxy
    by_cases hold : x ∈ G.oldImage ∧ y ∈ G.oldImage
    · obtain ⟨⟨x, hx, rfl⟩, ⟨y, hy, rfl⟩⟩ := hold
      rw [hD, G.pushDirection_map e r H hx hy, hJ hx, hJ hy]
      refine hHend x y (hxy.imp ?_ ?_) <;>
        exact fun ⟨w, hw, he⟩ => ⟨w, hw, G.injOn_map (hec w) (by assumption) he⟩
    · exact G.pushDirection_of_notMem e r H (not_and_or.1 hold)
  have hswap : ∀ q : N × N, D q.swap = -D q := G.pushDirection_swap e r H hH
  have hHd' : ∀ x ∈ finiteComplement κ I (e 0), ContMDiffAt I₂ 𝓘(ℝ, E₃) ∞ H (x, x) := by
    intro x hx
    obtain ⟨V, γ', -, hxV, -, hs, -⟩ := hdec (x, x) (Or.inl rfl) (fun e' => hx (Or.inl e'))
      fun e' => hx (Or.inl e')
    exact hs _ hxV (fun e' => hx (Or.inr e')) fun e' => hx (Or.inr e')
  refine ⟨θ, hθ, hdθ, hsθ, hθe, hend, fun x hx v => ?_, fun q hq hqd => ?_⟩
  · have hxc : x ∉ coresOn κ I := fun e' => hx (Or.inl e')
    exact (congrArg _ (G.pushFraming_map σ₀ hxc v)).symm.trans
      (G.mfderiv_pushDirection hxc (hHd' x hx) (hHd x hx) v)
  by_cases hold : q.1 ∈ G.oldImage ∧ q.2 ∈ G.oldImage
  · -- at an old pair
    obtain ⟨q₁, q₂⟩ := q
    obtain ⟨⟨x, hx, rfl⟩, ⟨y, hy, rfl⟩⟩ := hold
    obtain ⟨V, γ', hV, hxV, hVc, hs, hγ, he, hl, hrr, hdd⟩ :=
      hdec (x, y) (hq.imp (G.injOn_map hx hy) (Or.imp (G.injOn_map hx hpc) (G.injOn_map hy hpc)))
        hx hy
    obtain ⟨W, β', rfl, hW, hβ, hWe, hval⟩ :=
      G.exists_pairDecomposition (e := e) (r := r) (H := H) (α := α) hV hVc hγ
    have hT : IsOpen (⋂ c ∈ I, (G.closedTorus c (2 * ρ) ×ˢ G.closedTorus c (2 * ρ))ᶜ) :=
      hI.isOpen_biInter fun c hc =>
        ((G.isClosed_closedTorus hc _).prod (G.isClosed_closedTorus hc _)).isOpen_compl
    refine ⟨_, β', hW.inter hT, ⟨⟨(x, y), hxV, rfl⟩, mem_iInter₂.2 fun c hc hxy => ?_⟩,
      hβ.mono inter_subset_left, ?_, ?_, ?_, ?_, ?_⟩
    · rcases hq with hq | hq | hq
      · exact hqd hq c hc hxy.1
      · exact G.map_end_notMem_closedTorus hc hec (heI' c hc) hρ 0 (hq ▸ hxy.1)
      · exact G.map_end_notMem_closedTorus hc hec (heI' c hc) hρ 0 (hq ▸ hxy.2)
    · rintro _ ⟨⟨⟨u, v⟩, huv, rfl⟩, -⟩ hu hv
      exact G.contMDiffAt_pushDirection (p := (u, v)) (hVc _ huv)
        (hs _ huv (fun e' => hu (congrArg G.map e')) fun e' => hv (congrArg G.map e'))
    · rintro _ ⟨⟨⟨u, v⟩, huv, rfl⟩, hT'⟩ ⟨hne, hu, hv⟩
      have hs' : (G.map u, G.map v) ∈ G.separatedPairs (e 0) ρ :=
        ⟨hne, hu, hv, fun c hc hc' => mem_iInter₂.1 hT' c hc hc'⟩
      have hu' : u ≠ e 0 := fun e' => hu (congrArg G.map e')
      have hv' : v ≠ e 0 := fun e' => hv (congrArg G.map e')
      refine ⟨hs', (hθe _ hs' (mem_image_of_mem _ (hVc _ huv).1)
        (mem_image_of_mem _ (hVc _ huv).2)).trans (hWe u v huv (hs _ huv hu' hv') ?_)⟩
      exact he _ huv ⟨fun e' => hne (congrArg G.map e'), hu', hv'⟩
    · rintro z ⟨⟨⟨u, v⟩, huv, e'⟩, -⟩
      obtain ⟨e1, rfl⟩ : G.map u = G.map (e 0) ∧ G.map v = z := Prod.ext_iff.1 e'
      obtain rfl : u = e 0 := G.injOn_map (hVc _ huv).1 hpc e1
      refine ext_of_pairs fun a b => ?_
      obtain ⟨a, rfl⟩ := (G.bijective_mfderiv_map (hVc _ huv).2).2 a
      obtain ⟨b, rfl⟩ := (G.bijective_mfderiv_map (hVc _ huv).2).2 b
      refine (pullback_left_apply _ _ _ _ _).trans ?_
      refine Eq.trans ?_ ((hval _ _ huv 0 a 0 b).trans ((pullback_left_apply _ _ _ _ _).symm.trans
        (congrArg (fun L : TangentSpace (𝓡 3) v [⋀^Fin 2]→L[ℝ] ℝ => L ![a, b]) (hl v huv))))
      exact congrArg (β' _) (funext fun i => by
        fin_cases i <;> exact Prod.ext (map_zero _).symm rfl)
    · rintro z ⟨⟨⟨u, v⟩, huv, e'⟩, -⟩
      obtain ⟨rfl, e2⟩ : G.map u = z ∧ G.map v = G.map (e 0) := Prod.ext_iff.1 e'
      obtain rfl : v = e 0 := G.injOn_map (hVc _ huv).2 hpc e2
      refine ext_of_pairs fun a b => ?_
      obtain ⟨a, rfl⟩ := (G.bijective_mfderiv_map (hVc _ huv).1).2 a
      obtain ⟨b, rfl⟩ := (G.bijective_mfderiv_map (hVc _ huv).1).2 b
      refine (pullback_right_apply _ _ _ _ _).trans ?_
      refine Eq.trans ?_ ((hval _ _ huv a 0 b 0).trans ((pullback_right_apply _ _ _ _ _).symm.trans
        (congrArg (fun L : TangentSpace (𝓡 3) u [⋀^Fin 2]→L[ℝ] ℝ => L ![a, b]) (hrr u huv))))
      exact congrArg (β' _) (funext fun i => by
        fin_cases i <;> exact Prod.ext rfl (map_zero _).symm)
    · rintro z ⟨⟨⟨u, v⟩, huv, e'⟩, -⟩
      obtain ⟨rfl, e2⟩ : G.map u = z ∧ G.map v = z := Prod.ext_iff.1 e'
      obtain rfl : v = u := G.injOn_map (hVc _ huv).2 (hVc _ huv).1 e2
      refine ext_of_pairs fun a b => ?_
      obtain ⟨a, rfl⟩ := (G.bijective_mfderiv_map (hVc _ huv).1).2 a
      obtain ⟨b, rfl⟩ := (G.bijective_mfderiv_map (hVc _ huv).1).2 b
      exact (pullback_diag_apply _ _ _ _).trans
        ((hval _ _ huv a a b b).trans ((pullback_diag_apply _ _ _ _).symm.trans
          (congrArg (fun L : TangentSpace (𝓡 3) v [⋀^Fin 2]→L[ℝ] ℝ => L ![a, b]) (hdd v huv))))
  · -- at a new core and infinity
    have hcore : ∀ y : N, y ∉ G.oldImage → ∀ c ∈ I, ∀ t : ℝ, G.tube c (t, 0) = y →
        y ∈ G.closedTorus c (2 * ρ) := fun y _ c _ t ht =>
      ⟨(t, 0), by simp [hn.pos.le], ht⟩
    have hPold : G.map (e 0) ∈ G.oldImage := mem_image_of_mem _ hpc
    have hkey : ∀ c ∈ I, ∀ t : ℝ, ∃ (W : Set (N × N))
        (β' : (q : N × N) → TangentSpace I₂ q [⋀^Fin 2]→L[ℝ] ℝ),
        IsOpen W ∧ (G.tube c (t, 0), G.map (e 0)) ∈ W ∧ IsSmoothFormOn I₂ W β' ∧
        (∀ z ∈ W, z.1 ≠ z.2 ∧ z.1 ≠ G.map (e 0)) ∧
        (∀ z ∈ W, z.2 ≠ G.map (e 0) → ContMDiffAt I₂ 𝓘(ℝ, E₃) ∞ D z ∧
          z ∈ G.separatedPairs (e 0) ρ ∧ θ z = directionAngle I₂ D z + β' z) ∧
        ∀ x, (x, G.map (e 0)) ∈ W →
          pullback (𝓡 3) I₂ (fun x : N => (x, G.map (e 0))) β' x = 0 := fun c hc t => by
      set x₁ := κ c (0, ((ρ / 2 : ℝ) : ℂ))
      have hz0 : ((ρ / 2 : ℝ) : ℂ) ≠ 0 := by simpa using hn.pos.ne'
      have hzn : ‖((ρ / 2 : ℝ) : ℂ)‖ = ρ / 2 := by
        rw [Complex.norm_real, Real.norm_of_nonneg (by linarith [hn.pos])]
      have hx₁ : x₁ ∉ e '' Metric.closedBall 0 (r / 2) := fun ⟨w, _, hw⟩ =>
        heI c hc 0 _ (by rw [hzn]; linarith [hn.pos]) w hw.symm
      obtain ⟨U, hUe, hU, hxU⟩ := _root_.eventually_nhds_iff.1 (h.singular_eq_snd hx₁)
      set B := e '' Metric.ball 0 (r / 16)
      have hB : IsOpen B := h.standard.isOpen_image_ball (by linarith)
      have hpB : e 0 ∈ B := mem_image_of_mem e (Metric.mem_ball_self (by positivity))
      set Z₀ := (fun y => (x₁, y)) ⁻¹' U ∩ B
      have hZ₀ : IsOpen Z₀ := (hU.preimage (continuous_const.prodMk continuous_id)).inter hB
      have hZc : Z₀ ⊆ (coresOn κ I)ᶜ := by
        rintro _ ⟨-, w, -, rfl⟩
        exact hec w
      have hsub : Z₀ ⊆ insert (e 0) (farRegion κ I (e 0) ρ c) := fun y hy =>
        (eq_or_ne y (e 0)).imp id fun hy0 => ⟨fun e' => e'.elim (hZc hy) hy0, fun ⟨q, hq, e'⟩ => by
          obtain ⟨w, -, rfl⟩ := hy.2
          exact heI c hc q.1 q.2 ((show ‖q.2‖ ≤ 2 * ρ from hq).trans hρ) w e'⟩
      have hJsm : ∀ y ∈ Z₀, y ≠ e 0 →
          ContMDiffAt (𝓡 3) 𝓘(ℝ, E₃) ∞ Jn (G.map y) := fun y hy hy0 =>
        hstdN.contMDiffAt_invertedEndField fun e' => hy0 (G.injOn_map (hZc hy) hpc e')
      have hev : ∀ {y : M}, y ∉ coresOn κ I → Jn ∘ G.map =ᶠ[𝓝 y] invertedEndField e r :=
        fun hy => eventually_of_mem (G.isClosed_cores.isOpen_compl.mem_nhds hy) fun z hz => hJ hz
      have hσ : IsSmoothFormOn (𝓡 3) (Z₀ \ {e 0}) (directionAngle (𝓡 3) (Jn ∘ G.map)) := by
        refine isSmoothFormOn_directionAngle (hZ₀.sdiff isClosed_singleton) (fun y hy =>
          (hJsm y hy.1 hy.2).comp y (G.contMDiffAt_map (hZc hy.1))) fun y hy => ?_
        rw [Function.comp_apply, hJ (hZc hy.1)]
        obtain ⟨w, hw, rfl⟩ := hy.1.2
        rw [h.standard.invertedEndField_apply (by linarith [mem_ball_zero_iff.1 hw])]
        refine fun h0 => hy.2 (congrArg e ?_)
        exact EuclideanGeometry.inversion_injective (0 : E₃) one_ne_zero
          (h0.trans (EuclideanGeometry.inversion_self 0 1).symm)
      set b₀ := pullback (𝓡 3) I₂ (fun y : M => (x₁, y)) β
      have hb₀ : IsSmoothFormOn (𝓡 3) Z₀ b₀ :=
        (h.smooth.isSmoothFormOn univ).pullback hZ₀
          (fun _ _ => contMDiffAt_const.prodMk contMDiffAt_id) fun _ _ => mem_univ _
      have hb : ∀ y ∈ Z₀, y ≠ e 0 →
          b c y = directionAngle (𝓡 3) (Jn ∘ G.map) y + b₀ y := by
        intro y hy hy0
        have hyf := (hsub hy).resolve_left hy0
        have hfp : (x₁, y) ∈ finitePairs e := by
          obtain ⟨w, -, rfl⟩ := hy.2
          exact ⟨heI c hc 0 _ (by rw [hzn]; linarith [hn.pos]) w,
            heI c hc 0 _ (by rw [hzn]; linarith [hn.pos]) 0, hy0⟩
        refine ext_of_pairs fun a a' => ?_
        have h1 := hn.normal c hc 0 _ hz0 (by rw [hzn]; linarith [hn.pos]) y hyf 0 0 a a'
        rw [show tubeDeriv (κ c) (0, ((ρ / 2 : ℝ) : ℂ)) 0 = 0 from map_zero _] at h1
        simp only [ Prod.fst_zero, zero_div, zero_mul, sub_zero, add_zero] at h1
        rw [ContinuousAlternatingMap.add_apply, directionAngle_congr (hev (hZc hy)),
          pullback_left_apply, ← h1, Pi.add_apply, ContinuousAlternatingMap.add_apply,
          hUe _ hy.1 hfp, pullback_apply, mfderiv_snd]
        refine congrArg₂ (· + ·) (Eq.symm ?_) rfl
        exact congrArg (directionAngle (𝓡 3) (invertedEndField e r) y)
          (funext fun i => by fin_cases i <;> rfl)
      set R := (G.tube c '' {q : ℝ × ℂ | ‖q.2‖ < 1}) ×ˢ (G.map '' B)
      have hR : IsOpen R := (G.isOpen_image_tube hc (isOpen_lt continuous_snd.norm
        continuous_const)).prod (G.isOpen_image_map hB fun _ ⟨w, _, e'⟩ => e' ▸ hec w)
      have hRD : ∀ z ∈ R, D z = Jn z.2 := by
        rintro ⟨u, v⟩ ⟨⟨q, hq, rfl⟩, ⟨_, ⟨w, hw, rfl⟩, rfl⟩⟩
        refine (hend _ _ (Or.inr ⟨w, hw, rfl⟩)).trans ?_
        rw [hJn, G.invertedEndField_closedTorus hc hec (heI' c hc)
          (mem_image_of_mem _ (show ‖q.2‖ ≤ 1 from le_of_lt hq)), sub_zero]
        rfl
      have hR₀ : (G.tube c (t, 0), G.map (e 0)) ∈ R :=
        ⟨⟨(t, 0), by simp, rfl⟩, mem_image_of_mem _ hpB⟩
      obtain ⟨V, β', hV, htV, hβ, hne, hVe, hVl⟩ :=
        G.exists_infinityDecomposition hI hn heq hc t hZ₀ ⟨hxU, hpB⟩ hsub
          (fun a => (hφ a).mono hZc) (fun a => (hψ a).mono hZc) hb₀ hJsm hσ hb
          (fun d hd => G.map_end_notMem_closedTorus hd hec (heI' d hd) hρ 0)
          hR hR₀ hRD hθ hθe
      refine ⟨V ∩ R, β', hV.inter hR, ⟨htV, hR₀⟩, hβ.mono inter_subset_left,
        fun z hz => hne z hz.1, fun z hz hz2 => ⟨?_, hVe z hz.1 hz2⟩, fun x hx => hVl x hx.1⟩
      exact ((hstdN.contMDiffAt_invertedEndField hz2).comp z contMDiffAt_snd).congr_of_eventuallyEq
        (eventually_of_mem (hR.mem_nhds hz.2) hRD)
    rcases hq with hq | hq | hq
    · exfalso
      have hq1 : q.1 ∉ G.oldImage := fun h1 => hold ⟨h1, hq ▸ h1⟩
      obtain ⟨c, hc, t, ht⟩ := G.exists_core_eq hq1
      exact hqd hq c hc (hcore _ hq1 c hc t ht)
    · -- infinity first: exchange the points
      obtain ⟨c, hc, t, ht⟩ := G.exists_core_eq (y := q.2) fun h2 => hold ⟨hq ▸ hPold, h2⟩
      obtain ⟨W, β', hW, hqW, hβ, hne, hWe, hWl⟩ := hkey c hc t
      have hsep : ∀ z ∈ G.separatedPairs (e 0) ρ, z.swap ∈ G.separatedPairs (e 0) ρ :=
        fun z hz => ⟨Ne.symm hz.1, hz.2.2.1, hz.2.1, fun c hc hc' => hz.2.2.2 c hc ⟨hc'.2, hc'.1⟩⟩
      obtain ⟨W', β'', rfl, hW', hβ', hWe', hval⟩ := exists_decomposition_swap hW hβ hsep hsθ
        hswap (fun z hz => ((hWe z hz.1 hz.2.2.2.1).1.mdifferentiableAt (by simp)))
        fun z hz hz' => (hWe z hz hz'.2.2.1).2.2
      refine ⟨_, β'', hW', ?_, hβ', fun z hz h1 h2 => ?_, fun z hz hzf => ?_, fun y hy => ?_,
        fun x hx => absurd rfl (hne _ hx).2, fun x hx => absurd rfl (hne _ hx).1⟩
      · show q.swap ∈ W
        rw [show q.swap = (G.tube c (t, 0), G.map (e 0)) from Prod.ext ht.symm hq]
        exact hqW
      · refine (((hWe _ hz h1).1.comp z (contMDiff_swap z)).neg).congr_of_eventuallyEq ?_
        refine Eventually.of_forall fun z' => ?_
        show D z' = -D z'.swap
        rw [hswap, neg_neg]
      · have hs' : z ∈ G.separatedPairs (e 0) ρ := by
          simpa using hsep _ (hWe z.swap hz hzf.2.1).2.1
        exact ⟨hs', hWe' z hz hs'⟩
      · refine ext_of_pairs fun a b => ?_
        rw [pullback_left_apply, hval _ _ hy]
        have h0 := congrArg (fun L : TangentSpace (𝓡 3) y [⋀^Fin 2]→L[ℝ] ℝ => L ![a, b]) (hWl y hy)
        rw [pullback_right_apply] at h0
        simpa using h0
    · obtain ⟨c, hc, t, ht⟩ := G.exists_core_eq (y := q.1) fun h1 => hold ⟨h1, hq ▸ hPold⟩
      obtain ⟨W, β', hW, hqW, hβ, hne, hWe, hWl⟩ := hkey c hc t
      refine ⟨W, β', hW, ?_, hβ, fun z hz _ h2 => (hWe z hz h2).1,
        fun z hz hzf => (hWe z hz hzf.2.2).2, fun y hy => absurd rfl (hne _ hy).2, hWl,
        fun x hx => absurd rfl (hne _ hx).1⟩
      rw [show q = (G.tube c (t, 0), G.map (e 0)) from Prod.ext ht.symm hq]
      exact hqW

end Manifold3

end
