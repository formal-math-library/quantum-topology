/-
Sewing in the second step of two, uniformly in the parameter of the first.
-/
import Canon.Lemmas.TopologicalTheories.ConformalBlocks.Germ.Forms
import Canon.Lemmas.TopologicalTheories.ConformalBlocks.Germ.SewnHorizontal
import Canon.Lemmas.TopologicalTheories.ConformalBlocks.Glueing.CommAdapted
import Canon.Lemmas.TopologicalTheories.ConformalBlocks.Glueing.CommBands
import Canon.Lemmas.TopologicalTheories.ConformalBlocks.Glueing.CommLifted
import Canon.Lemmas.TopologicalTheories.ConformalBlocks.Glueing.CommNodal
import Canon.Lemmas.TopologicalTheories.ConformalBlocks.Glueing.CommRange
import Canon.Lemmas.TopologicalTheories.ConformalBlocks.Glueing.CommAsymptotic

/-!
# Sewing twice with uniform range

Let two orders of glueing be given and sewing isomorphisms of one order.  Over all small parameters
`s` of the first step the second step is sewing on one range of parameters `t`, with factors
uniformly near one and coefficients of uniform geometric growth.

## Main definitions

* `FarTopology.ConformalBlocks.IsUniformSewing`: sewing twice with uniform range.

## Main results

* `FarTopology.ConformalBlocks.exists_isUniformSewing`: it holds.
-/

noncomputable section

open scoped TensorProduct Manifold ContDiff Topology
open BordismB BordismB.MarkedSurface CFT ModularFunctor Metric Set Filter

namespace FarTopology.ConformalBlocks

variable {N : ℕ} {hN : 2 ≤ N} {K : ℕ} {S S₁ S₂ S₁₂ : MarkedSurface} {m : ℕ}
  {p q a b : S.points} {a₁ b₁ : S₁.points} {p₂ q₂ : S₂.points}
  {c : Module.RaySpace (TangentSpace (𝓡 2) (p : S.surface.carrier)) →
    Module.RaySpace (TangentSpace (𝓡 2) (q : S.surface.carrier))}
  {d : Module.RaySpace (TangentSpace (𝓡 2) (a : S.surface.carrier)) →
    Module.RaySpace (TangentSpace (𝓡 2) (b : S.surface.carrier))}
  {d₁ : Module.RaySpace (TangentSpace (𝓡 2) (a₁ : S₁.surface.carrier)) →
    Module.RaySpace (TangentSpace (𝓡 2) (b₁ : S₁.surface.carrier))}
  {c₂ : Module.RaySpace (TangentSpace (𝓡 2) (p₂ : S₂.surface.carrier)) →
    Module.RaySpace (TangentSpace (𝓡 2) (q₂ : S₂.surface.carrier))}

/-- At the parameters `s < s₁` the curves `k₁ s` are plumbed from `k` with lifted coordinates and
`E₁` is sewing with the factor `h₁`; over all of them `E₁₂` is sewing at each `t < t₁` with
factors `h₁₂ s` uniformly near one, and the coefficients grow at most like `t₁ ^ (-D)`. -/
structure IsUniformSewing (G₁ : S.Glueing p q c S₁) (G₁₂ : S₁.Glueing a₁ b₁ d₁ S₁₂)
    (γ : SewingFamily hN K) (k : PointedCurve S m)
    (E₁ : ∀ l : S₁.points → LevelLabel hN K,
      sectionSpace (Labeled.mk S₁ l) ≃ₗ[ℂ] ∀ μ, sectionSpace (Labeled.mk S (G₁.label l μ)))
    (E₁₂ : ∀ l : S₁₂.points → LevelLabel hN K,
      sectionSpace (Labeled.mk S₁₂ l) ≃ₗ[ℂ] ∀ ν, sectionSpace (Labeled.mk S₁ (G₁₂.label l ν)))
    (k₁ : ℝ → PointedCurve S₁ m) (h₁ : ℂ → ℂ) (h₁₂ : ℝ → ℂ → ℂ) (s₁ t₁ B : ℝ) : Prop where
  /-- The range in the first parameter. -/
  pos : 0 < s₁
  /-- The range in the second parameter. -/
  pos' : 0 < t₁
  /-- The factor of the first step. -/
  factor : IsSewingFactor h₁
  /-- It is near one on the range. -/
  factor_near : ∀ s ∈ Ioo 0 s₁, ‖h₁ s - 1‖ ≤ 1 / 2
  /-- The plumbed curves. -/
  plumbed : ∀ s ∈ Ioo 0 s₁, PointedCurve.IsPlumbed G₁ k s (k₁ s)
  /-- Their coordinates are lifted. -/
  lift : ∀ s ∈ Ioo 0 s₁, ∀ (y : S₁.points) (x : S.points), G₁.collapse y = x →
    PointedCurve.IsLiftAt G₁ k (k₁ s) y x
  /-- The first step. -/
  sewn : ∀ s ∈ Ioo 0 s₁, ∀ l Φ, IsSewnAt G₁ γ h₁ s l k Φ.1 fun μ => (E₁ l Φ μ).1
  /-- The curves of the second step. -/
  plumbed' : ∀ s ∈ Ioo 0 s₁, ∀ t ∈ Ioo 0 t₁, ∃ c', PointedCurve.IsPlumbed G₁₂ (k₁ s) t c'
  /-- The factors of the second step are uniformly near one. -/
  factor_near' : ∀ s ∈ Ioo 0 s₁, ∀ t ∈ Ioo 0 t₁, ‖h₁₂ s t - 1‖ ≤ B * t
  /-- The second step. -/
  sewn' : ∀ s ∈ Ioo 0 s₁, ∀ t ∈ Ioo 0 t₁, ∀ l Φ,
    IsSewnAt G₁₂ γ (h₁₂ s) t l (k₁ s) Φ.1 fun ν => (E₁₂ l Φ ν).1
  /-- The coefficients of the second step grow uniformly. -/
  growth : ∀ (l : S₁₂.points → LevelLabel hN K) (ν : LevelLabel hN K)
    (Ψ : sectionSpace (Labeled.mk S₁ (G₁₂.label l ν)))
    (w : StateSpace hN (labelWeight (Labeled.mk S₁₂ l)) m),
      ∃ A, ∀ s ∈ Ioo 0 s₁, ∀ D : ℕ, ‖sewnCoeff G₁₂ γ l ν D (Ψ.1 m (k₁ s)) w‖ ≤ A * t₁⁻¹ ^ D

/-- **Values sewn over an interval are bounded**: where the factor is bounded, a form sewn from
`k` has at each tensor bounded values at curves plumbed below a parameter where it is sewn. -/
theorem exists_bound_of_isSewnAt {S' : MarkedSurface}
    {g : Module.RaySpace (TangentSpace (𝓡 2) (p : S.surface.carrier)) →
      Module.RaySpace (TangentSpace (𝓡 2) (q : S.surface.carrier))}
    {G : S.Glueing p q g S'} {γ : SewingFamily hN K} {k : PointedCurve S m}
    {k₁ : ℝ → PointedCurve S' m} {h : ℂ → ℂ} {ρ : ℝ} (hρ : 0 < ρ)
    (hh : ∀ s ∈ Ioc 0 ρ, ‖h s - 1‖ ≤ 1 / 2)
    (hpl : ∀ s ∈ Ioc 0 ρ, PointedCurve.IsPlumbed G k s (k₁ s))
    {l : S'.points → LevelLabel hN K} {Φ : FormFamily hN (labelWeight (Labeled.mk S' l))}
    {Ψ : ∀ μ, FormFamily hN (labelWeight (Labeled.mk S (G.label l μ)))}
    (H : ∀ s ∈ Ioc 0 ρ, IsSewnAt G γ h s l k Φ Ψ)
    (v : StateSpace hN (labelWeight (Labeled.mk S' l)) m) :
    ∃ A, ∀ s ∈ Ioc 0 ρ, ‖Φ m (k₁ s) v‖ ≤ A := by
  induction v using PiTensorProduct.induction_on with
  | smul_tprod r u' =>
    obtain ⟨u, hu, hk⟩ := exists_compatible_tensor G l u'
    have hρs : ρ ∈ Ioc 0 ρ := ⟨hρ, le_rfl⟩
    have hsum := (H ρ hρs _ (hpl ρ hρs) u' u hu hk).summable.norm
    refine ⟨‖r‖ * ∑' i, 3 * ‖sewnTerm G γ h l k Ψ u ρ i‖, fun s hs => ?_⟩
    rw [map_smul, norm_smul]
    refine mul_le_mul_of_nonneg_left ?_ (norm_nonneg r)
    rw [← (H s hs _ (hpl s hs) u' u hu hk).tsum_eq]
    refine tsum_of_norm_bounded (hsum.mul_left 3).hasSum fun i => ?_
    have h1 : ‖h s‖ ≤ 3 / 2 := by
      have := norm_le_norm_add_norm_sub' (h s) 1
      rw [norm_one] at this
      linarith [hh s hs]
    have h2 : 1 / 2 ≤ ‖h ρ‖ := by
      have := norm_le_norm_add_norm_sub (h ρ) 1
      rw [norm_one] at this
      linarith [hh ρ hρs]
    have he : 0 ≤ conformalWeight i.1.weight + i.2 :=
      add_nonneg (conformalWeight_nonneg hN _) (Nat.cast_nonneg _)
    have hpow := Real.rpow_le_rpow hs.1.le hs.2 he
    simp only [sewnTerm, sewingCoefficient, norm_mul, Complex.norm_real,
      Real.norm_of_nonneg (Real.rpow_nonneg hs.1.le _),
      Real.norm_of_nonneg (Real.rpow_nonneg hρ.le _)]
    set F := ‖Ψ i.1 m k (sewingTensor G γ l i.1 i.2 (u i.1))‖
    have h0 : 0 ≤ ρ ^ (conformalWeight i.1.weight + i.2) := Real.rpow_nonneg hρ.le _
    have h3 : ‖h s‖ ≤ 3 * ‖h ρ‖ := by linarith
    calc ‖h s‖ * s ^ (conformalWeight i.1.weight + i.2) * F
        ≤ 3 * ‖h ρ‖ * ρ ^ (conformalWeight i.1.weight + i.2) * F := by
          refine mul_le_mul_of_nonneg_right (mul_le_mul h3 hpow (Real.rpow_nonneg hs.1.le _) ?_)
            (norm_nonneg _)
          positivity
      _ = 3 * (‖h ρ‖ * ρ ^ (conformalWeight i.1.weight + i.2) * F) := by ring
  | add x y hx hy =>
    obtain ⟨A, hA⟩ := hx
    obtain ⟨A', hA'⟩ := hy
    exact ⟨A + A', fun s hs => by
      rw [map_add]; exact norm_add_le_of_le (hA s hs) (hA' s hs)⟩

/-- A sewing factor is within `1 / 2` of one at all small parameters. -/
theorem IsSewingFactor.eventually_near {h : ℂ → ℂ} (hh : IsSewingFactor h) :
    ∀ᶠ t : ℝ in 𝓝[>] (0 : ℝ), ‖h t - 1‖ ≤ 1 / 2 := by
  have hc : Tendsto (fun t : ℝ => h t) (𝓝[>] 0) (𝓝 1) := by
    have := (hh.1.continuousAt.comp_of_eq Complex.continuous_ofReal.continuousAt
      Complex.ofReal_zero).tendsto.mono_left (nhdsWithin_le_nhds (s := Ioi (0 : ℝ)))
    rwa [Function.comp_apply, Complex.ofReal_zero, hh.2] at this
  filter_upwards [hc.eventually (ball_mem_nhds (1 : ℂ) one_half_pos)] with t ht
  exact (dist_eq_norm (h t) 1 ▸ ht).le

/-- **Sewing twice has a uniform range.** -/
theorem exists_isUniformSewing {G₁ : S.Glueing p q c S₁} {G₁₂ : S₁.Glueing a₁ b₁ d₁ S₁₂}
    {G₂ : S.Glueing a b d S₂} {G₂₁ : S₂.Glueing p₂ q₂ c₂ S₁₂}
    (hcomm : MarkedSurface.Glueing.IsCommuting G₁ G₁₂ G₂ G₂₁) (γ : SewingFamily hN K)
    (hγ : ∀ a, IsSewingElements hN a.weight (LabelSet.dual a).weight (γ a))
    (k : PointedCurve S m) (hk : k.IsAdapted c) (hk' : k.IsAdapted d)
    (hx : ∀ x, ∃ i j, i ≠ j ∧
      k.point (Sum.inr i) ∈ connectedComponent (α := S.surface.carrier) x ∧
      k.point (Sum.inr j) ∈ connectedComponent (α := S.surface.carrier) x)
    (hdisj : Pairwise (fun i j => Disjoint (k.coordDomain i) (k.coordDomain j))) {r : ℝ}
    (hr : IsDiscRadius k.insertion r)
    (E₁ : ∀ l : S₁.points → LevelLabel hN K,
      sectionSpace (Labeled.mk S₁ l) ≃ₗ[ℂ] ∀ μ, sectionSpace (Labeled.mk S (G₁.label l μ)))
    (E₁₂ : ∀ l : S₁₂.points → LevelLabel hN K,
      sectionSpace (Labeled.mk S₁₂ l) ≃ₗ[ℂ] ∀ ν, sectionSpace (Labeled.mk S₁ (G₁₂.label l ν)))
    (hE₁ : IsSewingNear G₁ γ k E₁)
    (hE₁₂ : ∀ k' : PointedCurve S₁ m, k'.IsAdapted d₁ → IsSewingNear G₁₂ γ k' E₁₂) :
    ∃ (k₁ : ℝ → PointedCurve S₁ m) (h₁ : ℂ → ℂ) (h₁₂ : ℝ → ℂ → ℂ) (s₁ t₁ B : ℝ),
      IsUniformSewing G₁ G₁₂ γ k E₁ E₁₂ k₁ h₁ h₁₂ s₁ t₁ B := by
  classical
  have hp : HasFurtherPoints k := fun x => by
    obtain ⟨i, -, -, hi, -⟩ := hx x
    exact ⟨i, hi⟩
  have hab : a₁ ≠ b₁ := G₁₂.isGlueingMap.1
  -- the data of the curves
  obtain ⟨δ₁, s₀, k₁, hδ₁, hs₀, hk₁⟩ := exists_liftedBandCurves G₁ k hk hp hdisj hr
  obtain ⟨n, M, R, hM, hR, hrR, hRr, hN3⟩ :=
    exists_plumbedNodalData G₁ k hcomm.collapse_a hcomm.collapse_b hab G₁.isGlueingMap.1 hx hr
  obtain ⟨s₂, hs₂, hnod⟩ := hN3 δ₁ hδ₁
  obtain ⟨Mσ, Rσ, δ₀, hMσ, hRσ, hδ₀, hser⟩ := exists_connectionSeries hr.pos
  obtain ⟨h₁, hh₁, hev⟩ := hE₁
  obtain ⟨s₃, hs₃, hsub⟩ := mem_nhdsGT_iff_exists_Ioo_subset.1 (hev.and hh₁.eventually_near)
  obtain ⟨s₁, hs₁, hsmem⟩ : ∃ s₁ > 0, ∀ s ∈ Ioc 0 s₁, s ∈ Ioo 0 s₀ ∧ s < s₂ ∧ s ∈ Ioo 0 s₃ := by
    have hmin : 0 < min (min s₀ s₂) s₃ := lt_min (lt_min hs₀ hs₂) hs₃
    refine ⟨_, half_pos hmin, fun s hs => ?_⟩
    obtain ⟨h', h''⟩ := lt_min_iff.1 (hs.2.trans_lt (half_lt_self hmin))
    obtain ⟨h₀, h₂⟩ := lt_min_iff.1 h'
    exact ⟨⟨hs.1, h₀⟩, h₂, hs.1, h''⟩
  let X := Ioo (0 : ℝ) s₁
  have hX : ∀ x : X, (x : ℝ) ∈ Ioo 0 s₀ := fun x => (hsmem _ ⟨x.2.1, x.2.2.le⟩).1
  choose hpl hrad hfur hband hcoord hlift using hk₁
  have hnd := fun x : X => hnod x _ (k₁ x) (hband x (hX x)).choose_spec (hpl x (hX x))
    (hrad x (hX x)) (hsmem _ ⟨x.2.1, x.2.2.le⟩).2.1
  choose hnb L Vv v f hL hv hLmot hLf using hnd
  have hadapt : ∀ x : X, (k₁ x).IsAdapted d₁ := fun x =>
    PointedCurve.IsAdapted.of_collapse hcomm hk'
      (eventually_of_mem (((k₁ x).insertion.coord _).open_source.mem_nhds
        ((k₁ x).mem_coordDomain_self a₁)) (hlift x (hX x) a₁ a hcomm.collapse_a).2.1)
      (eventually_of_mem (((k₁ x).insertion.coord _).open_source.mem_nhds
        ((k₁ x).mem_coordDomain_self b₁)) (hlift x (hX x) b₁ b hcomm.collapse_b).2.1)
  have hpt : ∀ x y : X, (k₁ x).point = (k₁ y).point := fun x y => funext fun i => by
    rcases i with z | j
    · exact ((k₁ x).point_inl z).trans ((k₁ y).point_inl z).symm
    · obtain ⟨-, -, -, -, -, -, -, -, -, -, -, -, -, hx'⟩ := hpl x (hX x)
      obtain ⟨-, -, -, -, -, -, -, -, -, -, -, -, -, hy'⟩ := hpl y (hX y)
      exact G₁.bijOn_collapse.injOn (hx' j).1 (hy' j).1 ((hx' j).2.1.trans (hy' j).2.1.symm)
  have hcd : ∀ (x y : X) (i : PointIndex S₁ m), (k₁ x).coordDomain i = (k₁ y).coordDomain i ∧
      EqOn ((k₁ x).coord i) ((k₁ y).coord i) ((k₁ x).coordDomain i) ∧
      ((k₁ x).insertion.coord i).target = ((k₁ y).insertion.coord i).target := fun x y i => by
    obtain ⟨dx, ex, tx⟩ := hcoord x (hX x) i
    obtain ⟨dy, ey, ty⟩ := hcoord y (hX y) i
    exact ⟨dx.trans dy.symm, fun z hz => (ex hz).trans (ey (dy ▸ dx ▸ hz)).symm,
      tx.trans ty.symm⟩
  obtain ⟨δ, t₀, C, hδ, ht₀, htδ, hC⟩ := exists_uniformPlumbedMotions G₁₂ (fun x : X => k₁ x)
    hadapt (fun x => hfur x (hX x)) hpt (fun x y β => hcd x y _) hM hR hrR hRr
    (fun x => hrad x (hX x)) L hL
    (fun x => ⟨Vv x, v x, f x, hv x, hLmot x 0, hLf x⟩) δ₀ hδ₀
  choose σ σs hσn hσb hσ0 hσsr hσsb hσeq using fun x : X => hser G₁₂ (k₁ x) (hrad x (hX x))
  obtain ⟨M', R', hMM, hMσ', hRR, hRσ'⟩ : ∃ M' R' : ℝ, M ≤ M' ∧ Mσ ≤ M' ∧ R ≤ R' ∧ Rσ ≤ R' :=
    ⟨_, _, le_max_left _ _, le_max_right _ _, le_max_left _ _, le_max_right _ _⟩
  have hRσ0 : 0 ≤ Rσ := zero_le_one.trans hRσ
  have hmono : ∀ {x : ℝ} {e : ℕ}, x ≤ Mσ * Rσ ^ e → x ≤ M' * R' ^ e := fun h =>
    h.trans (mul_le_mul hMσ' (pow_le_pow_left₀ hRσ0 hRσ' _)
      (pow_nonneg hRσ0 _) (hM.trans hMM))
  have htH : 0 < min t₀ Rσ⁻¹ := lt_min ht₀ (inv_pos.2 (zero_lt_one.trans_le hRσ))
  obtain ⟨t₁, B, ht₁, ht₁le, hhor, hgrow⟩ := exists_horizontalSums G₁₂ γ hγ (fun x : X => k₁ x)
    hM hR hr.pos hnb L σ σs (fun x => (hL x).mono hMM hRR)
    (fun x j => ⟨0, hLmot x j 0⟩) hσn (fun x i j hj => (hσn x).coeff_eq_zero i hj)
    (fun x i j => hmono (hσb x i j)) hσ0 hσsr (fun x j i e => hmono (hσsb x j i e))
    C htH
    (fun x t ht => by
      obtain ⟨ht', htR⟩ := lt_min_iff.1 ht.2
      obtain ⟨hp', w, hw⟩ := (hC x).1 t ⟨ht.1, ht'⟩
      exact ⟨hp', hσeq x t δ w _ hw hδ.2 (ht'.trans htδ)
        ((lt_div_iff₀ (zero_lt_one.trans_le hRσ)).1 (by rwa [one_div]))⟩)
    fun x τ hτ hτI => (hC x).2 τ hτ fun u => ⟨(hτI u).1, (hτI u).2.trans_le (min_le_left _ _)⟩
  choose h hfac hhb hhor' using hhor
  have htmem : ∀ t ∈ Ioo 0 t₁, t ∈ Ioo 0 t₀ := fun t ht =>
    ⟨ht.1, ht.2.trans_le (ht₁le.trans (min_le_left _ _))⟩
  refine ⟨k₁, h₁, fun s => if hs : s ∈ X then h ⟨s, hs⟩ else fun _ => 1, s₁, t₁, B,
    hs₁, ht₁, hh₁, fun s hs => (hsub (hsmem s (Ioo_subset_Ioc_self hs)).2.2).2,
    fun s hs => hpl s (hX ⟨s, hs⟩), fun s hs => hlift s (hX ⟨s, hs⟩),
    fun s hs l Φ => (hsub (hsmem s (Ioo_subset_Ioc_self hs)).2.2).1 ⟨l, Φ⟩,
    fun s hs t ht => ⟨_, ((hC ⟨s, hs⟩).1 t (htmem t ht)).1⟩, fun s hs t ht => ?_,
    fun s hs t ht l Φ => ?_, fun l ν Ψ w => ?_⟩
  · rw [dif_pos hs]
    exact (hhb ⟨s, hs⟩ t ht).2
  · rw [dif_pos hs]
    exact isSewnAt_of_horizontalSums G₁₂ γ hγ (k₁ s) (hadapt ⟨s, hs⟩)
      (hfur s (hX ⟨s, hs⟩)) E₁₂ (hE₁₂ _ (hadapt ⟨s, hs⟩)) (hfac ⟨s, hs⟩) (C ⟨s, hs⟩) ht₁
      (fun t ht => ((hC ⟨s, hs⟩).1 t (htmem t ht)).1)
      (fun τ hτ hτI => ((hC ⟨s, hs⟩).2 τ hτ fun u => htmem _ (hτI u)).1)
      (hhor' ⟨s, hs⟩) t ht l Φ
  · have hbd : ∀ (w : StateSpace hN (labelWeight (Labeled.mk S₁₂ l)) m) (D : ℕ), ∃ A, ∀ x : X,
        ‖sewnCoeff G₁₂ γ l ν D (Ψ.1 m (k₁ x)) w‖ ≤ A := fun w D => by
      obtain ⟨z, hz⟩ := exists_sewnCoeff_eq_apply G₁₂ γ l ν D w
      obtain ⟨A, hA⟩ := exists_bound_of_isSewnAt (k₁ := k₁) hs₁
        (fun s hs => (hsub (hsmem s hs).2.2).2) (fun s hs => hpl s (hsmem s hs).1)
        (fun s hs => (hsub (hsmem s hs).2.2).1 ⟨_, Ψ⟩) z
      exact ⟨A, fun x => by rw [hz]; exact hA x ⟨x.2.1, x.2.2.le⟩⟩
    obtain ⟨A, hA⟩ := hgrow l ν (fun x : X => Ψ.1 m (k₁ x)) (fun x => Ψ.2.1 m (k₁ x)) hbd w
    exact ⟨A, fun s hs => hA ⟨s, hs⟩⟩

end FarTopology.ConformalBlocks

end
