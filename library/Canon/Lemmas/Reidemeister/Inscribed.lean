/-
The signed Gauss data of a family of closed space curves are read off the polygons inscribed in
the curves on a fine grid.
-/
import Canon.Lemmas.Reidemeister.Interp
import Canon.Lemmas.Reidemeister.Offset
import Canon.Lemmas.Reidemeister.ReadOffStability

/-!
# Gauss data of inscribed polygons

Let signed Gauss data be read off a family `γ` of closed curves of class `C¹` in `ℝ³`, of period
`T`, whose vertical projection is in general position.  The polygon inscribed in `γ i` on the grid
`a + (T / m) ℤ` is parametrised by the interpolation `Reidemeister.interp (T / m) a (γ i)`.

* `Reidemeister.isPerturbation_interp`: the interpolation is a perturbation of the curve, small
  in the Lipschitz sense when the grid is fine.
* `Reidemeister.GaussReadOff.exists_interp`: for every fine enough grid that keeps the passages
  of the data at a definite fraction of the step away from the grid parameters, the same data are
  read off the inscribed polygons, through passages close to those of `γ` and interior to the
  edges.
* `Reidemeister.GaussReadOff.exists_interp_offset`: for every large `m` such grids exist, and
  their offsets fill an interval.
-/

open Diagram (planeDet vertProj vertProjL)

namespace Reidemeister

variable {ι : Type*}

/-- The polygons inscribed in periodic differentiable curves on a grid of step `h`, where the
period is a multiple of `h`, are a perturbation of the curves of size `w * h` with Lipschitz
constant `w`, for every modulus `w` of the derivatives at the scale `h`. -/
theorem isPerturbation_interp {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    {p : ι → ℝ → F} {T h a w : ℝ} (hh : 0 < h) {m : ℕ} (hm : 0 < m) (hT : T = m * h)
    (hp : ∀ i, Differentiable ℝ (p i)) (hper : ∀ i, Function.Periodic (p i) T)
    (hw : ∀ i x y, |x - y| ≤ h → ‖deriv (p i) x - deriv (p i) y‖ ≤ w) :
    IsPerturbation T p (fun i => interp h a (p i)) w (w * h) where
  periodic i := by
    subst hT
    exact interp_periodic hh m hm (hper i)
  norm_sub_le i u := norm_interp_sub_le hh (hp i) (hw i) u
  lipschitz i u v := lipschitz_interp_sub hh (hp i) (hw i) u v

namespace GaussReadOff

variable {C : Type*} {T : ℝ} {γ : ι → ℝ → EuclideanSpace ℝ (Fin 3)} {pt : C → Bool → ι × ℝ}
  {sgn : C → Bool} {nxt : C × Bool → C × Bool} {loops : ℕ}

/-- **Gauss data of inscribed polygons.**  Let signed Gauss data be read off a family `γ` of
closed curves of class `C¹` and period `T` whose vertical projection is in general position, and
let `θ > 0`.  For every large `m` and every offset `a` such that all passages of the data are at
distance at least `θ * (T / m)` from the grid `a + (T / m) ℤ`, the same data are read off the
polygons inscribed in `γ` on that grid, through passages that lie on the same circles, within
`θ / 2 * (T / m)` of the passages of `γ`, and at no grid parameter. -/
theorem exists_interp [Finite ι] (hγ : ∀ i, ContDiff ℝ 1 (γ i))
    (hper : ∀ i, Function.Periodic (γ i) T) (hgen : IsGeneric T fun i t => vertProj (γ i t))
    (h : GaussReadOff (fun _ => T) γ pt sgn nxt loops) {θ : ℝ} (hθ : 0 < θ) :
    ∃ N : ℕ, ∀ m : ℕ, N ≤ m → ∀ a : ℝ,
      (∀ c b (k : ℤ), θ * (T / m) ≤ |(pt c b).2 - a - k * (T / m)|) →
      ∃ pt' : C → Bool → ι × ℝ,
        GaussReadOff (fun _ => T) (fun i => interp (T / m) a (γ i)) pt' sgn nxt loops ∧
        (∀ c b, (pt' c b).1 = (pt c b).1) ∧
        (∀ c b, |(pt' c b).2 - (pt c b).2| ≤ θ / 2 * (T / m)) ∧
        (∀ c b (k : ℤ), (pt' c b).2 ≠ a + k * (T / m)) := by
  have hT := hgen.period_pos
  have hdiff : ∀ i, Differentiable ℝ (γ i) := fun i => (hγ i).differentiable one_ne_zero
  obtain ⟨ε₀, hε₀, r, hr, K, hK, hstab⟩ := h.exists_perturbation hdiff hper hgen
  obtain ⟨θ', hθ', hθ'θ, hθ'1⟩ : ∃ θ' > 0, θ' ≤ θ ∧ θ' ≤ 1 :=
    ⟨min θ 1, lt_min hθ one_pos, min_le_left _ _, min_le_right _ _⟩
  obtain ⟨ε₁, hε₁, hε₁ε₀, hε₁θ⟩ : ∃ ε₁ > 0, ε₁ ≤ ε₀ ∧ ε₁ ≤ θ' / (2 * K) :=
    ⟨min ε₀ (θ' / (2 * K)), lt_min hε₀ (by positivity), min_le_left _ _, min_le_right _ _⟩
  obtain ⟨δ₁, hδ₁, hmod⟩ := exists_modulus_of_periodic_family hT
    (fun i => (hγ i).continuous_deriv_one) (fun i => periodic_deriv (hper i)) hε₁
  obtain ⟨h₀, hh₀, hh₀δ, hh₀1, hh₀r⟩ : ∃ h₀ > 0, h₀ ≤ δ₁ ∧ h₀ ≤ 1 ∧ h₀ ≤ r / 2 :=
    ⟨min δ₁ (min 1 (r / 2)), lt_min hδ₁ (lt_min one_pos (by positivity)), min_le_left _ _,
      (min_le_right _ _).trans (min_le_left _ _), (min_le_right _ _).trans (min_le_right _ _)⟩
  obtain ⟨N, hN⟩ := exists_nat_gt (T / h₀)
  refine ⟨N, fun m hNm a hoff => ?_⟩
  have hmpos : (0 : ℝ) < m :=
    lt_of_lt_of_le (lt_trans (div_pos hT hh₀) hN) (by exact_mod_cast hNm)
  have hm : 0 < m := by exact_mod_cast hmpos
  obtain ⟨hh, hhdef⟩ : ∃ hh : ℝ, hh = T / m := ⟨_, rfl⟩
  rw [← hhdef] at hoff ⊢
  have hhpos : 0 < hh := hhdef ▸ div_pos hT hmpos
  have hhle : hh ≤ h₀ := by
    have h1 : T / h₀ < m := lt_of_lt_of_le hN (by exact_mod_cast hNm)
    rw [div_lt_iff₀ hh₀] at h1
    rw [hhdef, div_le_iff₀ hmpos]
    linarith
  have hTm : T = m * hh := by
    rw [hhdef]
    field_simp
  have hw : ∀ i x y, |x - y| ≤ hh → ‖deriv (γ i) x - deriv (γ i) y‖ ≤ ε₁ := fun i x y hxy =>
    hmod i x y (hxy.trans (hhle.trans hh₀δ))
  have hΓ : IsPerturbation T γ (fun i => interp hh a (γ i)) ε₀ (ε₁ * hh) :=
    (isPerturbation_interp hhpos hm hTm hdiff hper hw).mono hε₁ε₀
  have hη : ε₁ * hh ≤ ε₀ := by
    calc ε₁ * hh ≤ ε₁ * 1 := mul_le_mul_of_nonneg_left (hhle.trans hh₀1) hε₁.le
      _ = ε₁ := mul_one _
      _ ≤ ε₀ := hε₁ε₀
  obtain ⟨pt', hcomp, hclose, hchord, hfinal⟩ := hstab _ _ hη hΓ
  have hclose' : ∀ c b, |(pt' c b).2 - (pt c b).2| ≤ θ' / 2 * hh := by
    intro c b
    refine (hclose c b).trans ?_
    calc K * (ε₁ * hh) ≤ K * (θ' / (2 * K) * hh) :=
          mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hε₁θ hhpos.le) hK.le
      _ = θ' / 2 * hh := by field_simp
  have hθh : θ' / 2 * hh ≤ θ / 2 * hh := by
    apply mul_le_mul_of_nonneg_right _ hhpos.le
    linarith
  have hoffgrid : ∀ c b (k : ℤ), (pt' c b).2 ≠ a + k * hh := by
    intro c b k heq
    have h1 := hoff c b k
    have h2 := hclose' c b
    rw [heq] at h2
    have e : a + k * hh - (pt c b).2 = -((pt c b).2 - a - k * hh) := by ring
    rw [e, abs_neg] at h2
    have h3 : 0 < θ * hh := mul_pos hθ hhpos
    linarith
  refine ⟨pt', hfinal fun c => ?_, hcomp, fun c b => (hclose' c b).trans hθh, hoffgrid⟩
  -- the velocities of the inscribed polygon at the two passages are edge vectors
  obtain ⟨k, hk1, hk2⟩ := exists_edge_of_forall_ne_grid hhpos (hoffgrid c true)
  obtain ⟨l, hl1, hl2⟩ := exists_edge_of_forall_ne_grid hhpos (hoffgrid c false)
  have hd1 := (hasDerivAt_interp_of_mem (f := γ (pt' c true).1) hhpos k hk1 hk2).deriv
  have hd2 := (hasDerivAt_interp_of_mem (f := γ (pt' c false).1) hhpos l hl1 hl2).deriv
  have hbound : ∀ b (x : ℝ), |x - (pt' c b).2| ≤ hh → |x - (pt c b).2| ≤ r := by
    intro b x hx
    have e : x - (pt c b).2 = (x - (pt' c b).2) + ((pt' c b).2 - (pt c b).2) := by ring
    rw [e]
    refine (abs_add_le _ _).trans ?_
    have h1 := hclose' c b
    have h2 : θ' / 2 * hh ≤ hh := by
      have : θ' / 2 * hh ≤ 1 * hh := mul_le_mul_of_nonneg_right (by linarith) hhpos.le
      linarith
    linarith
  have hch := hchord c (a + k * hh) (a + (k + 1) * hh) (a + l * hh) (a + (l + 1) * hh)
    (by linarith) (by linarith)
    (hbound true _ (abs_le.2 ⟨by linarith, by linarith⟩))
    (hbound true _ (abs_le.2 ⟨by linarith, by linarith⟩))
    (hbound false _ (abs_le.2 ⟨by linarith, by linarith⟩))
    (hbound false _ (abs_le.2 ⟨by linarith, by linarith⟩))
  have hg1 := interp_grid (a := a) (f := γ (pt c true).1) hhpos k
  have hg1' := interp_grid (a := a) (f := γ (pt c true).1) hhpos (k + 1)
  have hg2 := interp_grid (a := a) (f := γ (pt c false).1) hhpos l
  have hg2' := interp_grid (a := a) (f := γ (pt c false).1) hhpos (l + 1)
  push_cast at hg1' hg2'
  simp only [hg1, hg1', hg2, hg2'] at hch
  rw [hcomp] at hd1 hd2
  rw [turn_eq_planeDet (fun i => interp hh a (γ i))]
  simp only [hcomp]
  rw [hd1, hd2]
  rw [← Diagram.vertProjL_apply, ← Diagram.vertProjL_apply, map_smul, map_smul,
    Diagram.vertProjL_apply, Diagram.vertProjL_apply, planeDet_smul_left, planeDet_smul_right]
  have hpos : 0 < hh⁻¹ := inv_pos.2 hhpos
  have e : turn γ (pt c true) (pt c false) * (hh⁻¹ * (hh⁻¹ *
      planeDet (vertProj (γ (pt c true).1 (a + (k + 1) * hh) - γ (pt c true).1 (a + k * hh)))
        (vertProj (γ (pt c false).1 (a + (l + 1) * hh) - γ (pt c false).1 (a + l * hh))))) =
      hh⁻¹ * hh⁻¹ * (turn γ (pt c true) (pt c false) *
        planeDet (vertProj (γ (pt c true).1 (a + (k + 1) * hh) - γ (pt c true).1 (a + k * hh)))
          (vertProj (γ (pt c false).1 (a + (l + 1) * hh) - γ (pt c false).1 (a + l * hh)))) := by
    ring
  rw [e]
  exact mul_pos (mul_pos hpos hpos) hch

/-- **Good grids exist.**  Let signed Gauss data with finitely many crossings be read off a
family `γ` of closed curves of class `C¹` and period `T` whose vertical projection is in general
position.  For every large `m` there are an offset `a₀` and `δ > 0` such that for every offset
`a` within `δ` of `a₀` the same data are read off the polygons inscribed in `γ` on the grid
`a + (T / m) ℤ`, through passages that lie on the same circles as those of `γ` and at no grid
parameter. -/
theorem exists_interp_offset [Finite ι] [Finite C] (hγ : ∀ i, ContDiff ℝ 1 (γ i))
    (hper : ∀ i, Function.Periodic (γ i) T) (hgen : IsGeneric T fun i t => vertProj (γ i t))
    (h : GaussReadOff (fun _ => T) γ pt sgn nxt loops) :
    ∃ N : ℕ, ∀ m : ℕ, N ≤ m → ∃ a₀ δ : ℝ, 0 < δ ∧ ∀ a, |a - a₀| ≤ δ →
      ∃ pt' : C → Bool → ι × ℝ,
        GaussReadOff (fun _ => T) (fun i => interp (T / m) a (γ i)) pt' sgn nxt loops ∧
        (∀ c b, (pt' c b).1 = (pt c b).1) ∧
        (∀ c b (k : ℤ), (pt' c b).2 ≠ a + k * (T / m)) := by
  classical
  have := Fintype.ofFinite C
  have hT := hgen.period_pos
  obtain ⟨S, hS⟩ : ∃ S : Finset ℝ, ∀ c b, (pt c b).2 ∈ S :=
    ⟨Finset.image (fun q : C × Bool => (pt q.1 q.2).2) Finset.univ, fun c b =>
      Finset.mem_image.2 ⟨(c, b), Finset.mem_univ _, rfl⟩⟩
  have hθ : (0 : ℝ) < 1 / (2 * (2 * S.card + 1)) := by positivity
  obtain ⟨N, hN⟩ := h.exists_interp hγ hper hgen hθ
  refine ⟨max N 1, fun m hm => ?_⟩
  have hm1 : 1 ≤ m := (le_max_right _ _).trans hm
  have hmpos : (0 : ℝ) < m := by exact_mod_cast hm1
  obtain ⟨a₀, δ, hδ, hoff⟩ := exists_offset S (h := T / m) (div_pos hT hmpos)
  refine ⟨a₀, δ, hδ, fun a ha => ?_⟩
  obtain ⟨pt', h1, h2, -, h4⟩ := hN m ((le_max_left _ _).trans hm) a (fun c b k => by
    have := hoff a ha _ (hS c b) k
    have e : 1 / (2 * (2 * (S.card : ℝ) + 1)) * (T / m) = T / m / (2 * (2 * S.card + 1)) := by
      ring
    rw [e]
    exact this)
  exact ⟨pt', h1, h2, h4⟩

end GaussReadOff

end Reidemeister
