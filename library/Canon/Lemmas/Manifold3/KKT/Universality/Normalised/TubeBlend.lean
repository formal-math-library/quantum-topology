/-
A form on the result of a surgery is continued over the pairs of points of one new solid torus.
-/
import Canon.Lemmas.Manifold3.KKT.Universality.Normalised.ChangedExtension
import Canon.Lemmas.Manifold3.KKT.Universality.Normalised.DiagonalDecomposition
import Canon.Lemmas.Manifold3.KKT.Universality.Normalised.SelfBlend
import Canon.Lemmas.Manifold3.OrientedSurgeryLink
import Mathlib.Analysis.InnerProductSpace.Calculus

/-!
# The blend on all new solid tori

A closed antisymmetric form at the pairs of finite points of the result of a surgery which are
not both in one small new solid torus, near the diagonal outside the new solid tori of radius one
half the solid angle of a direction map of a framing plus a form vanishing there, is continued to
all pairs of distinct finite points.  The blend is done in the coordinates of the new solid tori
of radius one, read as maps of the whole plane, and changes nothing outside their radius `19/20`.

## Main results

* `Manifold3.ParallelGluing.exists_squeezedTube`: the new solid tori as a tube of a link.
* `Manifold3.ParallelGluing.exists_tubeBlend`: **the blend**.
-/

open Set Function Filter Metric Manifold
open scoped Manifold ContDiff Topology Real

set_option maxSynthPendingDepth 3

noncomputable section

namespace Manifold3.ParallelGluing

/-- Three-space. -/
private abbrev E₃ : Type := EuclideanSpace ℝ (Fin 3)
/-- The model of pairs of points. -/
private abbrev I₂ : ModelWithCorners ℝ (E₃ × E₃) (ModelProd E₃ E₃) := (𝓡 3).prod (𝓡 3)

variable {M : Type*} [TopologicalSpace M] [ChartedSpace E₃ M]
  [IsManifold (𝓡 3) ∞ M] {ι : Type*} {N : Type*} [TopologicalSpace N]
  [ChartedSpace E₃ N] [IsManifold (𝓡 3) ∞ N]
  {oM : Manifold.Orientation (𝓡 3) M} {κ : ι → ℝ × ℂ → M} {I : Set ι}
  {oN : Manifold.Orientation (𝓡 3) N} (G : ParallelGluing oM κ I oN)

open OpenPartialHomeomorph in
/-- **The new solid tori as a tube**: the radius `s` goes to `s / √(1 + s²)`. -/
theorem exists_squeezedTube [T2Space N] (hI : I.Finite) :
    ∃ (n : ℕ) (c : Fin n → ι) (L : Knot.Link (𝓡 3) N n) (T : Knot.Tube L),
      (∀ j, c j ∈ I) ∧ (∀ d ∈ I, ∃ j, c j = d) ∧ Injective c ∧
      ∀ j t w, T j (t, w) = G.tube (c j) (t, univUnitBall w) := by
  have := hI.to_subtype
  obtain ⟨n, ⟨f⟩⟩ := Finite.exists_equiv_fin I
  let c : Fin n → ι := fun j => f.symm j
  have hc : ∀ j, c j ∈ I := fun j => (f.symm j).2
  let g : Fin n → ℝ × ℂ → N := fun j q => G.tube (c j) (q.1, univUnitBall q.2)
  have hu : ContDiff ℝ ∞ fun q : ℝ × ℂ => ((q.1, univUnitBall q.2) : ℝ × ℂ) :=
    contDiff_fst.prodMk (contDiff_univUnitBall.comp contDiff_snd)
  have hs : ∀ j, ContMDiff (𝓘(ℝ, ℝ).prod 𝓘(ℝ, ℂ)) (𝓡 3) ∞ (g j) := fun j => by
    have h : ContMDiff 𝓘(ℝ, ℝ × ℂ) (𝓡 3) ∞ (g j) :=
      (G.contMDiff_tube _ (hc j)).comp hu.contMDiff
    rw [modelWithCornersSelf_prod, ← chartedSpaceSelf_prod] at h
    exact h
  have hinj : ∀ j x, Injective (mfderiv (𝓘(ℝ, ℝ).prod 𝓘(ℝ, ℂ)) (𝓡 3) (g j) x) := by
    intro j x
    suffices h : Injective (mfderiv 𝓘(ℝ, ℝ × ℂ) (𝓡 3) (g j) x) by
      rw [modelWithCornersSelf_prod, ← chartedSpaceSelf_prod] at h
      exact h
    rw [show g j = G.tube (c j) ∘ fun q : ℝ × ℂ => (q.1, univUnitBall q.2) from rfl,
      mfderiv_comp x ((G.contMDiff_tube _ (hc j)).mdifferentiableAt (by simp))
        (hu.contMDiff.mdifferentiableAt (n := ∞) (by simp)), mfderiv_eq_fderiv]
    refine (G.bijective_mfderiv_tube (hc j) _).1.comp ?_
    let v : ℝ × ℂ → ℝ × ℂ := fun q => (q.1, univUnitBall.symm q.2)
    have hx : univUnitBall x.2 ∈ ball (0 : ℂ) 1 :=
      univUnitBall.map_source (mem_univ x.2)
    have hv : DifferentiableAt ℝ v (x.1, univUnitBall x.2) :=
      differentiableAt_fst.prodMk ((((contDiffOn_univUnitBall_symm (n := 1)).contDiffAt
        (isOpen_ball.mem_nhds hx)).differentiableAt (by simp)).comp
        (x.1, univUnitBall x.2) differentiableAt_snd)
    have hd := fderiv_comp x hv (hu.differentiable (by simp) x)
    rw [show v ∘ (fun q : ℝ × ℂ => (q.1, univUnitBall q.2)) = id from funext fun q =>
      Prod.ext rfl (univUnitBall.left_inv (mem_univ q.2)), fderiv_id] at hd
    intro a b hab
    have h' := congrArg (fun A : ℝ × ℂ →L[ℝ] ℝ × ℂ => A a) hd
    have h'' := congrArg (fun A : ℝ × ℂ →L[ℝ] ℝ × ℂ => A b) hd
    exact (h'.trans ((congrArg (fderiv ℝ v _) hab).trans h''.symm) :)
  have heq : ∀ i j t t' w w', g i (t, w) = g j (t', w') →
      i = j ∧ w = w' ∧ ∃ k : ℤ, t - t' = k * (2 * Real.pi) := fun i j t t' w w' h => by
    obtain ⟨h1, h2, h3⟩ := G.tube_injective _ (hc i) _ (hc j) _ _ _ _ h
    exact ⟨f.symm.injective (Subtype.ext h1), univUnitBall.injOn (mem_univ w) (mem_univ w') h2, h3⟩
  exact ⟨n, c, _, SurgeryData.coreTube g hs (fun j t w => G.tube_periodic _ (hc j) t _) hinj heq,
    hc, fun d hd => ⟨f ⟨d, hd⟩, by simp [c]⟩,
    fun i j h => f.symm.injective (Subtype.ext h), fun j t w => rfl⟩

/-- **The blend on all new tori**: an outer form is continued over the pairs of points of one new
torus, with a direction map of the framing everywhere. -/
theorem exists_tubeBlend [T2Space N] [CompactSpace N] (hI : I.Finite) {p : M}
    {σ : (y : N) → E₃ ≃ₗ[ℝ] TangentSpace (𝓡 3) y}
    (hσ : IsLocalFrameOn (𝓡 3) E₃ ∞ (fun j y => σ y (EuclideanSpace.single j 1)) {G.map p}ᶜ)
    (hp : ∀ c ∈ I, ∀ (t : ℝ) (w : ℂ), ‖w‖ ≤ 1 → G.tube c (t, w) ≠ G.map p)
    {ρ : ℝ} (hρ1 : ρ < 1 / 4)
    {θ : (q : N × N) → TangentSpace I₂ q [⋀^Fin 2]→L[ℝ] ℝ}
    (hθ : IsSmoothFormOn I₂ (G.separatedPairs p ρ) θ)
    (hdθ : ∀ q ∈ G.separatedPairs p ρ, extDeriv I₂ θ q = 0)
    (hsθ : ∀ q ∈ G.separatedPairs p ρ, pullback I₂ I₂ Prod.swap θ q = -θ q)
    {D : N × N → E₃} (hD : ∀ q : N × N, D q.swap = -D q)
    (hloc : ∀ x : N, (∀ c ∈ I, ∀ (t : ℝ) (w : ℂ), ‖w‖ < 1 / 2 → G.tube c (t, w) ≠ x) →
      ∃ (W : Set (N × N)) (β : (q : N × N) → TangentSpace I₂ q [⋀^Fin 2]→L[ℝ] ℝ),
        IsOpen W ∧ (x, x) ∈ W ∧ IsSmoothFormOn I₂ W β ∧
        (∀ z ∈ W, z.1 ≠ G.map p → z.2 ≠ G.map p → ContMDiffAt I₂ 𝓘(ℝ, E₃) ∞ D z) ∧
        (∀ z ∈ W, z ∈ G.separatedPairs p ρ → θ z = directionAngle I₂ D z + β z) ∧
        ∀ y, (y, y) ∈ W → pullback (𝓡 3) I₂ (fun y : N => (y, y)) β y = 0)
    (hDd : ∀ x : N, x ≠ G.map p →
      (∀ c ∈ I, ∀ (t : ℝ) (w : ℂ), ‖w‖ < 1 / 2 → G.tube c (t, w) ≠ x) →
      ∀ v : E₃, mfderiv (𝓡 3) 𝓘(ℝ, E₃) (fun y => D (x, y)) x (σ x v) = v) :
    ∃ (ν : (q : N × N) → TangentSpace I₂ q [⋀^Fin 2]→L[ℝ] ℝ) (D' : N × N → E₃),
      IsSmoothFormOn I₂ {q | q.1 ≠ q.2 ∧ q.1 ≠ G.map p ∧ q.2 ≠ G.map p} ν ∧
      (∀ q : N × N, q.1 ≠ q.2 → q.1 ≠ G.map p → q.2 ≠ G.map p → extDeriv I₂ ν q = 0) ∧
      (∀ q : N × N, q.1 ≠ q.2 → q.1 ≠ G.map p → q.2 ≠ G.map p →
        pullback I₂ I₂ Prod.swap ν q = -ν q) ∧
      (∀ q : N × N, (∀ c ∈ I, q ∉ G.closedTorus c (19 / 20) ×ˢ G.closedTorus c (19 / 20)) →
        ν q = θ q ∧ D' q = D q) ∧
      (∀ q : N × N, D' q.swap = -D' q) ∧
      (∀ x : N, x ≠ G.map p → ∀ v : E₃,
        mfderiv (𝓡 3) 𝓘(ℝ, E₃) (fun y => D' (x, y)) x (σ x v) = v) ∧
      ∀ x : N, ∃ (W : Set (N × N)) (β : (q : N × N) → TangentSpace I₂ q [⋀^Fin 2]→L[ℝ] ℝ),
        IsOpen W ∧ (x, x) ∈ W ∧ IsSmoothFormOn I₂ W β ∧
        (∀ z ∈ W, z.1 ≠ G.map p → z.2 ≠ G.map p → ContMDiffAt I₂ 𝓘(ℝ, E₃) ∞ D' z) ∧
        (∀ z ∈ W, z.1 ≠ z.2 → z.1 ≠ G.map p → z.2 ≠ G.map p →
          ν z = directionAngle I₂ D' z + β z) ∧
        ∀ y, (y, y) ∈ W → pullback (𝓡 3) I₂ (fun y : N => (y, y)) β y = 0 := by
  obtain ⟨n, c, L, T, hc, hcsurj, hcinj, hT⟩ := G.exists_squeezedTube hI
  set B : Fin n → Set N := fun j => T j '' (univ ×ˢ ball (0 : ℂ) 3) with hBdef
  set K : Fin n → Set N := fun j => T j '' (univ ×ˢ closedBall (0 : ℂ) (5 * (29 / 50)))
    with hKdef
  set K₀ : Fin n → Set N := fun j => T j '' (univ ×ˢ closedBall (0 : ℂ) (29 / 50)) with hK₀def
  have hsq : ∀ w : ℂ, ‖OpenPartialHomeomorph.univUnitBall w‖ ^ 2 = ‖w‖ ^ 2 / (1 + ‖w‖ ^ 2) :=
    fun w => by
      rw [OpenPartialHomeomorph.univUnitBall_apply, norm_smul, mul_pow, Real.norm_eq_abs, sq_abs,
        inv_pow, Real.sq_sqrt (by positivity), inv_mul_eq_div]
  have hlt1 : ∀ w : ℂ, ‖OpenPartialHomeomorph.univUnitBall w‖ < 1 := fun w =>
    mem_ball_zero_iff.1 (OpenPartialHomeomorph.univUnitBall.map_source (mem_univ w))
  -- small new tori lie in the inner ones, the outer ones in those of radius `19/20`
  have hin : ∀ j t (v : ℂ), ‖v‖ ≤ 1 / 2 → G.tube (c j) (t, v) ∈ K₀ j := by
    intro j t v hv
    have hv1 : v ∈ ball (0 : ℂ) 1 := mem_ball_zero_iff.2 (hv.trans_lt (by norm_num))
    set w := OpenPartialHomeomorph.univUnitBall.symm v
    have hw : OpenPartialHomeomorph.univUnitBall w = v :=
      OpenPartialHomeomorph.univUnitBall.right_inv hv1
    refine ⟨(t, w), ⟨mem_univ _, mem_closedBall_zero_iff.2 ?_⟩, by rw [hT, hw]⟩
    have h1 := hsq w
    rw [hw, eq_div_iff (by positivity)] at h1
    have h2 : ‖v‖ ^ 2 ≤ 1 / 4 := by nlinarith [norm_nonneg v]
    nlinarith [norm_nonneg w, mul_le_mul_of_nonneg_right h2 (sq_nonneg ‖w‖)]
  have hout : ∀ j, K j ⊆ G.closedTorus (c j) (19 / 20) := by
    rintro j _ ⟨⟨t, w⟩, ⟨-, hw⟩, rfl⟩
    refine ⟨(t, OpenPartialHomeomorph.univUnitBall w), ?_, (hT j t w).symm⟩
    have h0 : ‖w‖ ≤ 5 * (29 / 50) := mem_closedBall_zero_iff.1 hw
    have h1 := hsq w
    rw [eq_div_iff (by positivity)] at h1
    set u := ‖OpenPartialHomeomorph.univUnitBall w‖ with hu
    show u ≤ 19 / 20
    by_contra! h
    have h2 : (19 / 20 : ℝ) ^ 2 < u ^ 2 := by nlinarith
    nlinarith [mul_lt_mul_of_pos_right h2 (show (0 : ℝ) < 1 + ‖w‖ ^ 2 by positivity),
      norm_nonneg w]
  have hU : ∀ j (t : ℝ) (w : ℂ), T j (t, w) ≠ G.map p := fun j t w => by
    rw [hT]
    exact hp _ (hc j) t _ (hlt1 w).le
  have hBne : ∀ j, ∀ x ∈ B j, x ≠ G.map p := by
    rintro j _ ⟨⟨t, w⟩, -, rfl⟩
    exact hU j t w
  have hBd : ∀ j, ∀ x ∈ B j, ∀ d ∈ I, d ≠ c j → ∀ (t : ℝ) (v : ℂ), G.tube d (t, v) ≠ x := by
    rintro j _ ⟨⟨t', w⟩, -, rfl⟩ d hd hne t v e
    rw [hT] at e
    exact hne (G.tube_injective _ hd _ (hc j) _ _ _ _ e).1
  have hK₀B : ∀ j, K₀ j ⊆ B j := fun j =>
    image_mono (prod_mono subset_rfl (closedBall_subset_ball (by norm_num)))
  have hKB : ∀ j, K j ⊆ B j := fun j =>
    image_mono (prod_mono subset_rfl (closedBall_subset_ball (by norm_num)))
  have hKc : ∀ j, IsClosed (K j) := fun j => T.isClosed_image_tube j _
  have hhalf : ∀ j, ∀ x ∈ B j, x ∉ K₀ j →
      ∀ d ∈ I, ∀ (t : ℝ) (w : ℂ), ‖w‖ < 1 / 2 → G.tube d (t, w) ≠ x := by
    intro j x hx hxK d hd t w hw e
    rcases eq_or_ne d (c j) with rfl | hne
    · exact hxK (e ▸ hin j t w hw.le)
    · exact hBd j x hx d hd hne t w e
  -- the good pairs near the diagonal
  set Z : Set (N × N) := ({G.map p}ᶜ ×ˢ {G.map p}ᶜ) ∩
    ⋂ d ∈ I, (G.closedTorus d (2 * ρ) ×ˢ G.closedTorus d (2 * ρ))ᶜ
  have hZ : IsOpen Z := (isOpen_compl_singleton.prod isOpen_compl_singleton).inter
    (hI.isOpen_biInter fun d hd =>
      ((G.isClosed_closedTorus hd _).prod (G.isClosed_closedTorus hd _)).isOpen_compl)
  have hZs : ∀ z ∈ Z, z.1 ≠ z.2 → z ∈ G.separatedPairs p ρ := fun z hz hne =>
    ⟨hne, hz.1.1, hz.1.2, fun d hd h => mem_iInter₂.1 hz.2 d hd h⟩
  have hZd : ∀ x : N, x ≠ G.map p →
      (∀ d ∈ I, ∀ (t : ℝ) (w : ℂ), ‖w‖ < 1 / 2 → G.tube d (t, w) ≠ x) → (x, x) ∈ Z := by
    refine fun x hxp hx => ⟨⟨hxp, hxp⟩, mem_iInter₂.2 fun d hd h => ?_⟩
    obtain ⟨⟨t, w⟩, hw, e⟩ := h.1
    exact hx d hd t w (lt_of_le_of_lt (show ‖w‖ ≤ 2 * ρ from hw) (by linarith)) e
  obtain ⟨Nη, β₀, hNo, hNd, hNs, hβ₀, hθeq, hβ₀d⟩ := exists_diagonalDecomposition (η := θ) (G := D)
    (D := {x | x ≠ G.map p ∧ ∀ d ∈ I, ∀ (t : ℝ) (w : ℂ), ‖w‖ < 1 / 2 → G.tube d (t, w) ≠ x})
    fun x hx => by
      obtain ⟨W, β, hW, hxW, hβ, hsm, hval, hdg⟩ := hloc x hx.2
      exact ⟨W ∩ Z, β, hW.inter hZ, ⟨hxW, hZd x hx.1 hx.2⟩,
        fun q hq => hsm q hq.1 hq.2.1.1 hq.2.1.2, hβ.mono inter_subset_left,
        fun q hq hne => hval q hq.1 (hZs q hq.2 hne), fun y hy => hdg y hy.1⟩
  obtain ⟨ν, β', D', N', hν, hdν, hsν, hag, hN', -, hN'd, hD's, hD'a, hD'd, hβ', hνeq, hβ'd⟩ :=
    T.exists_selfBlend_finset isOpen_compl_singleton hσ (ρ₀ := 29 / 50) (ρ₁ := 3) (by norm_num)
      (by norm_num) Finset.univ (fun j _ t w _ => hU j t w) (G.isOpen_separatedPairs hI p ρ)
      (fun q hq => hq.1)
      (fun q hq => ⟨hq.1.symm, hq.2.2.1, hq.2.1, fun d hd h => hq.2.2.2 d hd ⟨h.2, h.1⟩⟩)
      (fun j _ x hx y hy hne hK => ⟨hne, hBne j x hx, hBne j y hy, fun d hd h => by
        obtain ⟨⟨t, v⟩, hv, e⟩ := h.1
        obtain ⟨⟨t', v'⟩, hv', e'⟩ := h.2
        have hv2 : ‖v‖ ≤ 1 / 2 := (show ‖v‖ ≤ 2 * ρ from hv).trans (by linarith)
        have hv2' : ‖v'‖ ≤ 1 / 2 := (show ‖v'‖ ≤ 2 * ρ from hv').trans (by linarith)
        rcases eq_or_ne d (c j) with rfl | hne'
        · exact hK ⟨(show _ = x from e) ▸ hin j t v hv2, (show _ = y from e') ▸ hin j t' v' hv2'⟩
        · exact hBd j x hx d hd hne' t v e⟩)
      hθ hdθ hsθ hNo hD (fun j _ x hx hxK => hNd x ⟨hBne j x hx, hhalf j x hx hxK⟩) hNs
      (fun j _ x hx hxK => hDd x (hBne j x hx) (hhalf j x hx hxK)) hβ₀
      (fun q hq hqs => hθeq q hq hqs.1)
      fun j _ x hx hxK => hβ₀d x (hNd x ⟨hBne j x hx, hhalf j x hx hxK⟩)
  have hcover : ∀ q : N × N, q.1 ≠ q.2 → q.1 ≠ G.map p → q.2 ≠ G.map p →
      q ∈ G.separatedPairs p ρ ∪ {q | q.1 ≠ q.2 ∧ ∃ j ∈ Finset.univ, q.1 ∈ B j ∧ q.2 ∈ B j} := by
    intro q hne h1 h2
    by_cases hd : ∃ d ∈ I, q.1 ∈ G.closedTorus d (2 * ρ) ∧ q.2 ∈ G.closedTorus d (2 * ρ)
    · obtain ⟨d, hd, ⟨⟨t, v⟩, hv, e⟩, ⟨⟨t', v'⟩, hv', e'⟩⟩ := hd
      obtain ⟨j, rfl⟩ := hcsurj d hd
      exact Or.inr ⟨hne, j, Finset.mem_univ j,
        hK₀B j (e ▸ hin j t v ((show ‖v‖ ≤ 2 * ρ from hv).trans (by linarith))),
        hK₀B j (e' ▸ hin j t' v' ((show ‖v'‖ ≤ 2 * ρ from hv').trans (by linarith)))⟩
    · exact Or.inl ⟨hne, h1, h2, fun d hd' h => hd ⟨d, hd', h⟩⟩
  have hfar : ∀ q : N × N, (∀ d ∈ I, q ∉ G.closedTorus d (19 / 20) ×ˢ G.closedTorus d (19 / 20)) →
      ν q = θ q ∧ D' q = D q := fun q hq => by
    obtain ⟨h1, h2, -⟩ := hag q fun j _ h => hq (c j) (hc j) ⟨hout j h.1, hout j h.2⟩
    exact ⟨h1, h2⟩
  refine ⟨ν, D', hν.mono fun q hq => hcover q hq.1 hq.2.1 hq.2.2,
    fun q a b d => hdν q (hcover q a b d), fun q a b d => hsν q (hcover q a b d), hfar, hD'a,
    fun x hxp v => ?_, fun x => ?_⟩
  · by_cases hx : ∃ j, x ∈ B j
    · obtain ⟨j, hj⟩ := hx
      exact hD'd j (Finset.mem_univ j) x hj v
    · rw [show (fun y => D' (x, y)) = fun y => D (x, y) from funext fun y =>
        (hag (x, y) fun j _ h => hx ⟨j, hKB j h.1⟩).2.1]
      refine hDd x hxp (fun d hd t w hw e => ?_) v
      obtain ⟨j, rfl⟩ := hcsurj d hd
      exact hx ⟨j, hK₀B j (e ▸ hin j t w hw.le)⟩
  · by_cases hx : ∃ j, x ∈ B j
    · obtain ⟨j, hj⟩ := hx
      refine ⟨N' ∩ B j ×ˢ B j, β', hN'.inter ((T.isOpen_image_tube j _).prod
        (T.isOpen_image_tube j _)), ⟨hN'd j (Finset.mem_univ j) x hj, hj, hj⟩,
        hβ'.mono inter_subset_left, fun z hz _ _ => hD's z hz.1,
        fun z hz a b d => hνeq z hz.1 (hcover z a b d),
        fun y hy => hβ'd j (Finset.mem_univ j) y hy.2.1⟩
    · have hx' : ∀ d ∈ I, ∀ (t : ℝ) (w : ℂ), ‖w‖ < 1 / 2 → G.tube d (t, w) ≠ x := by
        intro d hd t w hw e
        obtain ⟨j, rfl⟩ := hcsurj d hd
        exact hx ⟨j, hK₀B j (e ▸ hin j t w hw.le)⟩
      obtain ⟨W, β, hW, hxW, hβ, hsm, hval, hdg⟩ := hloc x hx'
      set R : Set (N × N) := (⋂ j, (K j ×ˢ K j)ᶜ) ∩
        ⋂ d ∈ I, (G.closedTorus d (2 * ρ) ×ˢ G.closedTorus d (2 * ρ))ᶜ
      have hR : IsOpen R :=
        (isOpen_iInter_of_finite fun j => ((hKc j).prod (hKc j)).isOpen_compl).inter
          (hI.isOpen_biInter fun d hd =>
            ((G.isClosed_closedTorus hd _).prod (G.isClosed_closedTorus hd _)).isOpen_compl)
      have hxR : (x, x) ∈ R := by
        refine ⟨mem_iInter.2 fun j h => hx ⟨j, hKB j h.1⟩, mem_iInter₂.2 fun d hd h => ?_⟩
        obtain ⟨⟨t, w⟩, hw, e⟩ := h.1
        exact hx' d hd t w (lt_of_le_of_lt (show ‖w‖ ≤ 2 * ρ from hw) (by linarith)) e
      have heR : ∀ z ∈ R, ν z = θ z ∧ D' z = D z := fun z hz => by
        obtain ⟨h1, h2, -⟩ := hag z fun j _ h => mem_iInter.1 hz.1 j h
        exact ⟨h1, h2⟩
      have hev : ∀ z ∈ R, D' =ᶠ[𝓝 z] D := fun z hz =>
        eventually_of_mem (hR.mem_nhds hz) fun y hy => (heR y hy).2
      refine ⟨W ∩ R, β, hW.inter hR, ⟨hxW, hxR⟩, hβ.mono inter_subset_left,
        fun z hz a b => (hsm z hz.1 a b).congr_of_eventuallyEq (hev z hz.2),
        fun z hz a b d => ?_, fun y hy => hdg y hy.1⟩
      rw [(heR z hz.2).1, directionAngle_congr (hev z hz.2)]
      exact hval z hz.1 ⟨a, b, d, fun e he h => mem_iInter₂.1 hz.2.2 e he h⟩

end Manifold3.ParallelGluing

end
