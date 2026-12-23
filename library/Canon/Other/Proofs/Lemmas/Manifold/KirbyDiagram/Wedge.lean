import Canon.Other.Proofs.Lemmas.Manifold.ConeHomeomorph
import Canon.Other.Proofs.Lemmas.Manifold.KirbyDiagram.MorseOrder
import Canon.Other.Proofs.Lemmas.Manifold.LoopClosure
import Canon.Other.Proofs.Lemmas.Manifold.MorseDynamics.BranchPush
import Canon.Other.Proofs.Lemmas.Manifold.MorseFlow.BranchLine
import Canon.Other.Proofs.Manifold.KirbyDiagram

/-!
# The high orbits of a handle order are a wedge of circles

For an ordered Morse function on a closed four-manifold the maximum and the branches out of the
saddles of index three form a graph with one vertex. Seen in the linear chart at the maximum its
edges are straight; a homeomorphism which fixes the maximum and is smooth elsewhere turns them to
pairwise opposite rays in independent directions, and then the graph is a wedge of circles.

## Main definitions

* `highOrbits X φ`: the points coming from zeros of index at least three.

## Main results

* `IsHandleOrder.exists_circleWedge`: the homeomorphism;
* `IsHandleOrder.exists_circleWedge_compl`: a handlebody embedded onto the complement of the high
  orbits gives one embedded onto the complement of a wedge of circles.
-/

noncomputable section

open Set Filter Function Real
open scoped Manifold ContDiff Topology

namespace Canon

variable {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 4)) M]

/-- The points whose orbits come from zeros of index at least three. -/
def highOrbits (X : M → EuclideanSpace ℝ (Fin 4)) (φ : ℝ → M → M) : Set M :=
  {x | ∃ q i, 3 ≤ i ∧ IsLinearZero X q i ∧ Tendsto (fun t => φ t x) atBot (𝓝 q)}

/-- The sign of a branch. -/
private def branchSign (b : Bool) : ℝ := bif b then 1 else -1

/-- Pairwise independent unit vectors, indexed by the natural numbers. -/
private def spreadVector (j : ℕ) : EuclideanSpace ℝ (Fin 4) :=
  ‖(EuclideanSpace.single 0 1 + (j : ℝ) • EuclideanSpace.single 1 1 :
    EuclideanSpace ℝ (Fin 4))‖⁻¹ • (EuclideanSpace.single 0 1 + (j : ℝ) • EuclideanSpace.single 1 1)

private theorem exists_spreadVector_apply (j : ℕ) : ∃ c : ℝ, 0 < c ∧ spreadVector j 0 = c ∧
    spreadVector j 1 = c * j ∧ ‖spreadVector j‖ = 1 := by
  set z : EuclideanSpace ℝ (Fin 4) :=
    EuclideanSpace.single 0 1 + (j : ℝ) • EuclideanSpace.single 1 1
  have hz : z ≠ 0 := fun h => by simpa [z] using congrArg (fun w => w 0) h
  exact ⟨‖z‖⁻¹, inv_pos.2 (norm_pos_iff.2 hz), by simp [spreadVector, z],
    by simp [spreadVector, z], norm_smul_inv_norm hz⟩

private theorem spreadVector_pair {i j : ℕ} (h : i ≠ j) {s t : ℝ}
    (he : s • spreadVector i + t • spreadVector j = 0) : s = 0 ∧ t = 0 := by
  obtain ⟨c, hc, hc0, hc1, -⟩ := exists_spreadVector_apply i
  obtain ⟨d, hd, hd0, hd1, -⟩ := exists_spreadVector_apply j
  have h0 : s * c + t * d = 0 := by simpa [hc0, hd0] using congrArg (fun w => w 0) he
  have h1 : s * (c * i) + t * (d * j) = 0 := by simpa [hc1, hd1] using congrArg (fun w => w 1) he
  have ht : t * d * ((j : ℝ) - i) = 0 := by linear_combination h1 - (i : ℝ) * h0
  have hji : (j : ℝ) - i ≠ 0 := sub_ne_zero.2 (Nat.cast_injective.ne h.symm)
  have ht0 : t = 0 := by
    rcases mul_eq_zero.1 ht with h' | h'
    · exact (mul_eq_zero.1 h').resolve_right hd.ne'
    · exact absurd h' hji
  exact ⟨(mul_eq_zero.1 (by rw [ht0] at h0; linarith)).resolve_right hc.ne', ht0⟩

private theorem branchSign_smul_spreadVector_inj {i j : ℕ} {b b' : Bool}
    (h : branchSign b • spreadVector i = branchSign b' • spreadVector j) : i = j ∧ b = b' := by
  have hne : ∀ b, branchSign b ≠ 0 := fun b => by cases b <;> simp [branchSign]
  by_cases hij : i = j
  · subst hij
    refine ⟨rfl, ?_⟩
    obtain ⟨c, -, -, -, hn⟩ := exists_spreadVector_apply i
    have hv : spreadVector i ≠ 0 := norm_ne_zero_iff.1 (by rw [hn]; norm_num)
    have hb := smul_left_injective ℝ hv h
    cases b <;> cases b' <;> first | rfl | norm_num [branchSign] at hb
  · have := (spreadVector_pair hij (s := branchSign b) (t := -branchSign b')
      (by rw [neg_smul, ← h, add_neg_cancel])).1
    exact absurd this (hne b)

variable [IsManifold (𝓡 4) ∞ M] {f : M → ℝ} {X : M → EuclideanSpace ℝ (Fin 4)} {φ : ℝ → M → M}
  {a b : ℝ}

/-- A homeomorphism which fixes the maximum, is elsewhere a local diffeomorphism preserving
orientations and is the identity near the part up to the upper level carries the maximum and the
branches out of the saddles of index three to a wedge of circles. -/
theorem IsHandleOrder.exists_circleWedge [T2Space M] [CompactSpace M]
    (h : IsHandleOrder f X φ a b) (o : ManifoldOrientation (𝓡 4) M) :
    ∃ (P : M) (e : M ≃ₜ M), IsLinearZero X P 4 ∧ P ∈ highOrbits X φ ∧ e P = P ∧
      (∀ x, f x ≤ b → ∀ᶠ y in 𝓝 x, e y = y) ∧
      (∀ x ≠ P, IsLocalDiffeomorphAt (𝓡 4) (𝓡 4) ∞ e x ∧ PreservesOrientationAt o o e x) ∧
      IsCircleWedge (e '' highOrbits X φ) := by
  classical
  obtain ⟨P, hP, hPuniq⟩ := h.existsUnique_sink
  obtain ⟨κ, hκ⟩ := hP.exists_chart
  have hX := h.isGradientLike.1
  have hF := h.isFlow
  have hPfix : ∀ t, φ t P = P := hκ.flow_center hF hX
  have hPlim : Tendsto (fun t => φ t P) atBot (𝓝 P) := by
    simpa only [hPfix] using tendsto_const_nhds
  let Q := {q : M // IsLinearZero X q 3}
  have : Finite Q := (h.isMorse.finite_setOf_isCriticalPoint.subset
    fun q hq => h.isGradientLike.isCriticalPoint_of_field_eq_zero
      (IsLinearZero.field_eq_zero hq)).to_subtype
  let idx : Q ≃ Fin (Nat.card Q) := Finite.equivFin Q
  have hQP : ∀ q : Q, q.1 ≠ P := fun q e => absurd (q.2.unique (e ▸ hP)) (by norm_num)
  -- the saddles' branches as lines
  have hline : ∀ q : Q, ∃ c : ℝ → M, ContMDiff 𝓘(ℝ) (𝓡 4) ∞ c ∧ Injective c ∧
      (∀ s, differential 𝓘(ℝ) (𝓡 4) c s 1 ≠ 0) ∧ c 0 = q.1 ∧
      (∀ t s, φ t (c s) = c (exp t * s)) ∧
      range c = {x | Tendsto (fun t => φ t x) atBot (𝓝 q.1)} := fun q => by
    obtain ⟨χ, hχ⟩ := q.2.exists_chart
    refine hχ.exists_branchLine hF hX (l₀ := 3) (by simp [morseSign]) fun l hl => ?_
    fin_cases l <;> first | exact absurd rfl hl | simp [morseSign]
  choose c hc hcinj hcd hc0 hcflow hcrange using hline
  have hclim : ∀ q s, Tendsto (fun t => φ t (c q s)) atBot (𝓝 q.1) := fun q s =>
    (hcrange q).le (mem_range_self s)
  have hcP : ∀ q s, c q s ≠ P := fun q s e =>
    hQP q (tendsto_nhds_unique (e ▸ hclim q s) hPlim)
  -- their ends are rays at the sink
  have hray : ∀ (q : Q) (σ : Bool), ∃ (v : EuclideanSpace ℝ (Fin 4)) (r T : ℝ), ‖v‖ = 1 ∧ 0 < r ∧
      ∀ t, T ≤ t → φ t (c q (branchSign σ)) = κ.symm ((r * exp (-t)) • v) := fun q σ => by
    obtain ⟨p, hp, hlim⟩ := h.branch_high _ q.1 q.2 (fun e => by
      have := hcinj q (e.trans (hc0 q).symm)
      cases σ <;> norm_num [branchSign] at this) (hclim q (branchSign σ))
    rw [hPuniq p hp] at hlim
    exact hκ.exists_sinkRay hF hX (hcP _ _) hlim
  choose v r T hv hr hvT using hray
  -- different branches have different directions
  have hvinj : Injective fun p : Q × Bool =>
      (⟨v p.1 p.2, mem_sphere_zero_iff_norm.2 (hv _ _)⟩ : UnitSphere 3) := by
    rintro ⟨q, σ⟩ ⟨q', σ'⟩ e
    replace e : v q σ = v q' σ' := congrArg Subtype.val e
    set t := T q σ ⊔ (T q' σ' + log (r q σ / r q' σ'))
    set t' := t - log (r q σ / r q' σ')
    have hrr : r q' σ' * exp (-t') = r q σ * exp (-t) := by
      rw [show -t' = -t + log (r q σ / r q' σ') by ring, exp_add,
        exp_log (div_pos (hr q σ) (hr q' σ'))]
      field_simp [(hr q' σ').ne']
    have heq : φ t (c q (branchSign σ)) = φ t' (c q' (branchSign σ')) := by
      rw [hvT q σ t le_sup_left, hvT q' σ' t'
        (le_sub_iff_add_le.2 le_sup_right), hrr, e]
    rw [hcflow, hcflow] at heq
    have hqq : q = q' := Subtype.ext (tendsto_nhds_unique
      (hclim q (exp t * branchSign σ)) (heq ▸ hclim q' (exp t' * branchSign σ')))
    subst hqq
    have hs := hcinj q heq
    have := exp_pos t
    have := exp_pos t'
    cases σ <;> cases σ' <;> simp [branchSign] at hs ⊢ <;> linarith
  let w : Q × Bool → UnitSphere 3 := fun p =>
    ⟨branchSign p.2 • spreadVector (idx p.1), mem_sphere_zero_iff_norm.2 (by
      obtain ⟨d, -, -, -, hd⟩ := exists_spreadVector_apply (idx p.1)
      cases p.2 <;> simp [branchSign, hd])⟩
  have hwinj : Injective w := fun p p' e => by
    obtain ⟨h1, h2⟩ := branchSign_smul_spreadVector_inj (congrArg Subtype.val e)
    exact Prod.ext (idx.injective (Fin.ext h1)) h2
  have := Fact.mk (@finrank_euclideanSpace_fin ℝ _ 4)
  have : ConnectedSpace (UnitSphere 3) := isConnected_iff_connectedSpace.1
    (isConnected_sphere (by simp [← Module.finrank_eq_rank]) 0 zero_le_one)
  obtain ⟨g, hg, hgv⟩ := exists_isIsotopicToIdIn_apply_eq_finite (n := 3) (by norm_num) hvinj hwinj
  have hbP : b < f P := h.index_high P 4 hP (by norm_num)
  obtain ⟨e, ρ, hρ, heP, heU, he, heray⟩ :=
    exists_homeomorph_cone o hκ.mem_atlas hκ.mem_source hκ.map_center hg
      ((isOpen_lt continuous_const h.isMorse.1.continuous).mem_nhds
        (show (b + f P) / 2 < f P by linarith))
  -- the moved ends are opposite rays
  have hend : ∀ (q : Q) (σ : Bool) (u : ℝ), exp (T q σ) ⊔ r q σ / ρ ≤ u →
      e (c q (branchSign σ * u)) =
        κ.symm ((r q σ / (branchSign σ * u)) • spreadVector (idx q)) := fun q σ u hu => by
    have hu0 : 0 < u := (exp_pos _).trans_le (le_sup_left.trans hu)
    have h1 : c q (branchSign σ * u) = κ.symm ((r q σ / u) • v q σ) := by
      rw [show branchSign σ * u = exp (log u) * branchSign σ by rw [exp_log hu0, mul_comm],
        ← hcflow, hvT q σ (log u) ((le_log_iff_exp_le hu0).2 (le_sup_left.trans hu)), exp_neg,
        exp_log hu0, div_eq_mul_inv]
    rw [h1, show v q σ = ((⟨v q σ, mem_sphere_zero_iff_norm.2 (hv q σ)⟩ : UnitSphere 3) :
      EuclideanSpace ℝ (Fin 4)) from rfl,
      heray _ _ (div_pos (hr q σ) hu0) ((div_le_iff₀' hu0).2 (by
        have := (div_le_iff₀ hρ).1 (le_sup_right.trans hu)
        linarith)), hgv (q, σ)]
    show κ.symm ((r q σ / u) • branchSign σ • spreadVector (idx q)) = _
    rw [smul_smul]
    congr 2
    cases σ <;> simp [branchSign, div_neg]
  -- close each line up
  have hloop : ∀ q : Q, ∃ γ : ℝ → M, ContMDiff 𝓘(ℝ) (𝓡 4) ∞ γ ∧ Periodic γ 1 ∧ γ 0 = P ∧
      (∀ t, differential 𝓘(ℝ) (𝓡 4) γ t 1 ≠ 0) ∧
      (∀ s t, γ s = γ t → ∃ k : ℤ, t = s + k) ∧ range γ = insert P (range (e ∘ c q)) ∧
      differential 𝓘(ℝ) (𝓡 4) γ 0 1 =
        differential (𝓡 4) (𝓡 4) κ.symm 0 (-spreadVector (idx q)) := fun q => by
    obtain ⟨d, -, -, -, hd⟩ := exists_spreadVector_apply (idx q)
    refine exists_loop_of_line hκ.mem_atlas hκ.mem_source hκ.map_center
      (fun s => ((he _ (hcP q s)).1.contMDiffAt).comp s (hc q).contMDiffAt)
      (e.injective.comp (hcinj q)) (fun s => ?_) ?_ (norm_ne_zero_iff.1 (by rw [hd]; norm_num))
      (hr q true) (hr q false)
      (U := (exp (T q true) ⊔ r q true / ρ) ⊔ (exp (T q false) ⊔ r q false / ρ))
      ((exp_pos _).trans_le (le_sup_left.trans le_sup_left)) (fun u hu => ?_) fun u hu => ?_
    · have h1 := ((he _ (hcP q s)).1.mdifferentiableAt (by simp)).hasMFDerivAt.comp s
        ((hc q).mdifferentiableAt (by simp)).hasMFDerivAt
      unfold differential
      rw [h1.mfderiv]
      exact fun h0 => hcd q s
        ((bijective_differential (he _ (hcP q s)).1 (by simp)).1 (h0.trans (map_zero _).symm))
    · rintro ⟨s, hs⟩
      exact hcP q s (e.injective (hs.trans heP.symm))
    · simpa [branchSign] using hend q true u (le_sup_left.trans hu)
    · simpa [branchSign] using hend q false (-u) (le_sup_right.trans (le_neg.1 hu))
  choose γ hγ hγper hγ0 hγd hγinj hγrange hγv using hloop
  refine ⟨P, e, hP, ⟨P, 4, by norm_num, hP, hPlim⟩, heP, fun x hx => ?_, he, Nat.card Q, P,
    fun i => γ (idx.symm i), fun i => hγ _, fun i => hγper _, fun i => hγ0 _,
    fun i t => hγd _ t, fun i j s t hst => ?_, fun i j hij => ?_, ?_⟩
  · filter_upwards [(isOpen_lt h.isMorse.1.continuous continuous_const).mem_nhds
      (show f x < (b + f P) / 2 by linarith)] with y hy
    exact heU y (not_lt.2 (le_of_lt hy))
  · change γ (idx.symm i) s = γ (idx.symm j) t at hst
    have hint : ∀ (q : Q) (s : ℝ), γ q s = P → ∃ k : ℤ, s = k := fun q s hs => by
      obtain ⟨k, hk⟩ := hγinj q 0 s (by rw [hγ0, hs])
      exact ⟨k, by simpa using hk⟩
    by_cases hs : γ (idx.symm i) s = P
    · exact Or.inr ⟨hint _ _ hs, hint _ _ (hst ▸ hs)⟩
    · have hmem : ∀ (q : Q) (s : ℝ), γ q s ≠ P → γ q s ∈ range (e ∘ c q) := fun q s hne =>
        ((hγrange q).le (mem_range_self s)).resolve_left hne
      obtain ⟨u, hu⟩ := hmem _ s hs
      obtain ⟨u', hu'⟩ := hmem _ t (hst ▸ hs)
      have hcc : c (idx.symm i) u = c (idx.symm j) u' := e.injective (hu.trans (hst.trans hu'.symm))
      have hij : i = j := idx.symm.injective (Subtype.ext
        (tendsto_nhds_unique (hclim _ u) (hcc ▸ hclim _ u')))
      subst hij
      exact Or.inl ⟨rfl, hγinj _ s t hst⟩
  · rw [hγv, hγv, LinearIndependent.pair_iff]
    intro s t hst
    have hinj := (bijective_differential (isLocalDiffeomorphAt_symm_of_mem_maximalAtlas
      hκ.mem_atlas (hκ.map_center ▸ κ.map_source hκ.mem_source)) (by simp)).1
    rw [← map_smul, ← map_smul, ← map_add] at hst
    have h1 := hinj (hst.trans (map_zero _).symm)
    rw [smul_neg, smul_neg, ← neg_add, neg_eq_zero] at h1
    exact spreadVector_pair (fun e => hij (by simpa using Fin.ext e)) h1
  · refine Subset.antisymm ?_ (insert_subset ⟨P, ⟨P, 4, by norm_num, hP, hPlim⟩, heP⟩
      (iUnion_subset fun i => ?_))
    · rintro _ ⟨x, ⟨q, i, hi, hq, hlim⟩, rfl⟩
      rcases (show i = 3 ∨ i = 4 by have := hq.1; omega) with rfl | rfl
      · refine Or.inr (mem_iUnion.2 ⟨idx ⟨q, hq⟩, ?_⟩)
        show e x ∈ range (γ (idx.symm (idx ⟨q, hq⟩)))
        rw [Equiv.symm_apply_apply, hγrange]
        obtain ⟨s, rfl⟩ := (hcrange ⟨q, hq⟩).ge hlim
        exact Or.inr ⟨s, rfl⟩
      · obtain rfl := hPuniq q hq
        obtain ⟨ρ', hρ', hbox⟩ := exists_coordBox_subset (κ.open_target.mem_nhds
          (hκ.map_center ▸ κ.map_source hκ.mem_source))
        obtain ⟨t, hs, -, hz⟩ := (hκ.tendsto_atBot_iff hF hX hρ' hbox).1 hlim
        have h0 : κ (φ t x) = κ q := by
          rw [hκ.map_center]
          ext l
          exact hz l (by simp [morseSign, l.isLt])
        have h1 := congrArg (φ (-t)) (κ.injOn hs hκ.mem_source h0)
        rw [hF.neg_apply, hPfix] at h1
        exact Or.inl (by rw [h1, heP])
    · show range (γ (idx.symm i)) ⊆ _
      rw [hγrange]
      refine insert_subset ⟨P, ⟨P, 4, by norm_num, hP, hPlim⟩, heP⟩ ?_
      rintro _ ⟨s, rfl⟩
      exact ⟨c _ s, ⟨_, 3, le_rfl, (idx.symm i).2, hclim _ s⟩, rfl⟩

/-- A handlebody embedded onto the complement of the high orbits becomes, under a homeomorphism
smoothing these which is the identity near the part up to the upper level, one embedded onto the
complement of a wedge of circles. -/
theorem IsHandleOrder.exists_circleWedge_compl [T2Space M] [CompactSpace M]
    (h : IsHandleOrder f X φ a b) {o : ManifoldOrientation (𝓡 4) M} {F : SpatialFramedLink}
    {S : Finset (Fin F.numComponents)} {τ : Fin F.numComponents → ℝ × ℂ → EuclideanSpace ℝ (Fin 3)}
    {Δ : Fin F.numComponents → ℂ → EuclideanSpace ℝ (Fin 3)} {ψ : EuclideanSpace ℝ (Fin 4) → M}
    {σ : {i // i ∉ S} → ℂ × ℂ → M} (hE : F.IsHandlebodyEmbedding S o τ Δ ψ σ)
    (hfill : ψ '' F.toLink.dottedBall S Δ ∪ (⋃ i, range (σ i)) = (highOrbits X φ)ᶜ) :
    ∃ e : M ≃ₜ M, (∀ x, f x ≤ b → ∀ᶠ y in 𝓝 x, e y = y) ∧
      F.IsHandlebodyEmbedding S o τ Δ (e ∘ ψ) (fun i => e ∘ σ i) ∧
      IsCircleWedge (e '' highOrbits X φ) ∧
      (e ∘ ψ) '' F.toLink.dottedBall S Δ ∪ (⋃ i, range (e ∘ σ i)) = (e '' highOrbits X φ)ᶜ := by
  obtain ⟨P, e, -, hP, -, hfix, he, hΓ⟩ := h.exists_circleWedge o
  have hψ : ∀ x ∈ F.toLink.dottedBall S Δ, ψ x ≠ P := fun x hx hxP =>
    hfill.le (Or.inl ⟨x, hx, hxP⟩) hP
  have hσ : ∀ i p, σ i p ≠ P := fun i p hpP =>
    hfill.le (Or.inr (mem_iUnion.2 ⟨i, p, hpP⟩)) hP
  refine ⟨e, hfix,
    { tubes := hE.tubes
      discs := hE.discs
      ball_localDiffeomorph := fun x hx =>
        (hE.ball_localDiffeomorph x hx).comp (g := e) (hg := (he _ (hψ x hx)).1)
      ball_injective := fun x hx y hy hxy => hE.ball_injective hx hy (e.injective hxy)
      ball_oriented := fun x hx => by
        have hd : differential (𝓡 4) (𝓡 4) (e ∘ ψ) x =
            (differential (𝓡 4) (𝓡 4) e (ψ x)).comp (differential (𝓡 4) (𝓡 4) ψ x) :=
          mfderiv_comp x ((he _ (hψ x hx)).1.mdifferentiableAt (by simp))
            ((hE.ball_localDiffeomorph x hx).mdifferentiableAt (by simp))
        simp only [hd, ContinuousLinearMap.comp_apply]
        exact ((he _ (hψ x hx)).2.2 _).1 (hE.ball_oriented x hx)
      handle_localDiffeomorph := fun i q =>
        (hE.handle_localDiffeomorph i q).comp (g := e) (hg := (he _ (hσ i q)).1)
      attach := fun i t z r hr => congrArg e (hE.attach i t z r hr)
      handle_injective := fun i j p q hpq => hE.handle_injective i j p q (e.injective hpq)
      core_notMem := fun i q hq => by
        rintro ⟨x, hx, hxe⟩
        exact hE.core_notMem i q hq ⟨x, hx, e.injective hxe⟩ }, hΓ, ?_⟩
  rw [← image_compl_eq e.bijective, ← hfill, image_union, image_iUnion, image_image]
  simp [range_comp]

end Canon
