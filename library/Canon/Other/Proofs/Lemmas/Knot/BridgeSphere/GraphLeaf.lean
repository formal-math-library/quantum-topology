import Canon.Other.Proofs.Lemmas.Knot.BridgeSphere.Bowl
import Canon.Other.Proofs.Lemmas.Knot.BridgeSphere.CrossedLeaf
import Canon.Other.Proofs.Lemmas.Knot.BridgeSphere.Push

/-!
# A crossed leaf is a graph

In directed polar coordinates in which its rays avoid the omitted half axis, a leaf crossed by the
rays is, with a neighbourhood in the sphere, the graph of a smooth function, the knot near it is
one vertical, and its lobe is the part of the graph over the height of the saddle next to the
summit.

## Main definitions

* `Canon.BridgeSphere.IsGraphLeaf`: that situation.

## Main results

* `Canon.exists_graphFun`: a compact part of a zero set with one point on each vertical;
* `Canon.BridgeSphere.IsRadiallyCrossed.exists_isGraphLeaf`.
-/

noncomputable section

open scoped ContDiff Topology Manifold RealInnerProductSpace
open Set Filter Function Real

namespace Canon

private abbrev E := EuclideanSpace ℝ (Fin 3)

private abbrev up : E := EuclideanSpace.single 2 1

open BridgeSphere (foot foot_vec)

/-- A point is given by its foot and height. -/
private lemma vec_foot (p : E) : (!₂[(foot p).1, (foot p).2, p 2] : E) = p := by
  ext i; fin_cases i <;> simp [foot]

/-- A compact part of the zero set of `G` with one point on each vertical, along which `G` rises,
is part of the graph of a smooth function whose thin window holds no other zero and stays in any
given neighbourhood. -/
theorem exists_graphFun {G : E → ℝ} (hG : ContDiff ℝ ∞ G) {K W : Set E} (hK : IsCompact K)
    (hK0 : ∀ p ∈ K, G p = 0) (hinj : InjOn foot K) (hd : ∀ p ∈ K, 0 < fderiv ℝ G p up)
    (hW : IsOpen W) (hKW : K ⊆ W) :
    ∃ (Ω : Set (ℝ × ℝ)) (P : ℝ × ℝ → ℝ) (ε : ℝ), IsOpen Ω ∧ foot '' K ⊆ Ω ∧ ContDiff ℝ ∞ P ∧
      0 < ε ∧ (∀ p ∈ K, p 2 = P (foot p)) ∧ ∀ p : E, foot p ∈ Ω → |p 2 - P (foot p)| ≤ ε →
        p ∈ W ∧ (G p = 0 ↔ p 2 = P (foot p)) := by
  classical
  have hdc : Continuous fun p => fderiv ℝ G p up :=
    (hG.continuous_fderiv (by simp)).clm_apply continuous_const
  set H : E → E := fun p => !₂[p 0, p 1, G p] with hH
  have hHs : ContDiff ℝ ∞ H := contDiff_euclidean.2 fun j => by
    fin_cases j
    exacts [contDiff_euclidean.1 contDiff_id 0, contDiff_euclidean.1 contDiff_id 1, hG]
  have hHeq : ∀ {p q : E}, H p = H q → foot p = foot q ∧ G p = G q := fun {p q} h => by
    refine ⟨Prod.ext ?_ ?_, ?_⟩
    · simpa [H, foot] using congrArg (fun v : E => v 0) h
    · simpa [H, foot] using congrArg (fun v : E => v 1) h
    · simpa [H] using congrArg (fun v : E => v 2) h
  have hvert : ∀ {p q : E}, foot p = foot q → q = p + (q 2 - p 2) • up := fun {p q} h => by
    have h0 := congrArg Prod.fst h
    have h1 := congrArg Prod.snd h
    ext i; fin_cases i <;> simp_all [foot]
  obtain ⟨T, hTo, hKT, hTinj⟩ := InjOn.exists_isOpen_superset (f := H)
    (fun p hp q hq h => hinj hp hq (hHeq h).1) hK (fun p _ => hHs.continuous.continuousAt)
    fun p hp => by
      obtain ⟨r, hr, hball⟩ := Metric.eventually_nhds_iff_ball.1
        (hdc.continuousAt.eventually (lt_mem_nhds (hd p hp)))
      refine ⟨_, Metric.ball_mem_nhds p hr, fun a ha b hb h => ?_⟩
      obtain ⟨hf, hg⟩ := hHeq h
      have hb' := hvert hf
      by_contra hne
      have hmem : ∀ τ ∈ Icc (0 : ℝ) 1, a + (τ * (b 2 - a 2)) • up ∈ Metric.ball p r := fun τ hτ => by
        convert (convex_ball p r) ha hb (sub_nonneg.2 hτ.2) hτ.1 (by ring) using 1
        conv_rhs => rw [hb']
        module
      have hk : ∀ τ : ℝ, HasDerivAt (fun τ => G (a + (τ * (b 2 - a 2)) • up))
          ((b 2 - a 2) * fderiv ℝ G (a + (τ * (b 2 - a 2)) • up) up) τ := fun τ => by
        simpa [Function.comp_def] using (hG.differentiable (by simp) _).hasFDerivAt.comp_hasDerivAt τ
          ((((hasDerivAt_id τ).mul_const (b 2 - a 2)).smul_const up).const_add a)
      have hba : b 2 - a 2 ≠ 0 := fun e => hne (by rw [hb', e, zero_smul, add_zero])
      obtain ⟨τ, hτ, hτ0⟩ := exists_hasDerivAt_eq_zero zero_lt_one
        (fun τ _ => (hk τ).continuousAt.continuousWithinAt) (by simp [← hb', hg]) fun τ _ => hk τ
      exact mul_ne_zero hba (hball _ (hmem τ (Ioo_subset_Icc_self hτ))).ne' hτ0
  set U : Set E := T ∩ W ∩ {p | 0 < fderiv ℝ G p up}
  have hUo : IsOpen U := (hTo.inter hW).inter (isOpen_lt continuous_const hdc)
  have hKU : K ⊆ U := fun p hp => ⟨⟨hKT hp, hKW hp⟩, hd p hp⟩
  have huniq : ∀ {p q : E}, p ∈ U → q ∈ U → G p = 0 → G q = 0 → foot p = foot q → p = q :=
    fun {p q} hp hq hp0 hq0 h => hTinj hp.1.1 hq.1.1 (by
      have h0 := congrArg Prod.fst h
      have h1 := congrArg Prod.snd h
      simp_all [H, foot])
  -- the height of the zero on each vertical
  set P₀ : ℝ × ℝ → ℝ := fun x =>
    if h : ∃ q ∈ U, G q = 0 ∧ foot q = x then h.choose 2 else 0
  have hP₀ : ∀ {q : E}, q ∈ U → G q = 0 → P₀ (foot q) = q 2 := fun {q} hq hq0 => by
    have h : ∃ q' ∈ U, G q' = 0 ∧ foot q' = foot q := ⟨q, hq, hq0, rfl⟩
    simp only [P₀, dif_pos h]
    rw [huniq h.choose_spec.1 hq h.choose_spec.2.1 hq0 h.choose_spec.2.2]
  set Ω₀ : Set (ℝ × ℝ) := foot '' (U ∩ {p | G p = 0})
  have hloc : ∀ x ∈ Ω₀, ∃ N : Set (ℝ × ℝ), IsOpen N ∧ x ∈ N ∧ N ⊆ Ω₀ ∧ ContDiffOn ℝ ∞ P₀ N := by
    rintro _ ⟨p, ⟨hp, hp0⟩, rfl⟩
    have hbij : Bijective (fderiv ℝ H p) := by
      have hinj' : Injective (fderiv ℝ H p).toLinearMap := by
        rw [injective_iff_map_eq_zero]
        intro v hv
        have hc : ∀ j : Fin 3, (fderiv ℝ H p v) j = fderiv ℝ (fun z => H z j) p v := fun j => by
          rw [show (fun z => H z j) = (EuclideanSpace.proj (𝕜 := ℝ) j) ∘ H from rfl,
            fderiv_comp p (EuclideanSpace.proj (𝕜 := ℝ) j).differentiableAt
              (hHs.differentiable (by simp) p), ContinuousLinearMap.fderiv]
          rfl
        have hv' : ∀ j : Fin 3, fderiv ℝ (fun z => H z j) p v = 0 := fun j => by
          rw [← hc, show fderiv ℝ H p v = 0 from hv]
          rfl
        have h0 : v 0 = 0 := by
          have := hv' 0
          rw [show (fun z : E => H z 0) = EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 3) from
            funext fun z => by simp [H], ContinuousLinearMap.fderiv] at this
          simpa using this
        have h1 : v 1 = 0 := by
          have := hv' 1
          rw [show (fun z : E => H z 1) = EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 3) from
            funext fun z => by simp [H], ContinuousLinearMap.fderiv] at this
          simpa using this
        have hve : v = v 2 • up := by ext i; fin_cases i <;> simp [h0, h1]
        have h2 := hv' 2
        rw [show (fun z : E => H z 2) = G from funext fun z => by simp [H], hve, map_smul,
          smul_eq_mul, mul_eq_zero] at h2
        rw [hve, h2.resolve_right hp.2.ne', zero_smul]
      exact ⟨hinj', LinearMap.injective_iff_surjective.1 hinj'⟩
    obtain ⟨e, hpe, heU, hee, -, hes⟩ := exists_smoothChart hUo hHs.contDiffOn hp hbij
    set j : ℝ × ℝ → E := fun x => !₂[x.1, x.2, (0 : ℝ)]
    have hjs : ContDiff ℝ ∞ j := contDiff_euclidean.2 fun i => by
      fin_cases i <;> simp [j] <;> fun_prop
    have hjp : j (foot p) = e p := by
      rw [hee hpe]
      ext i; fin_cases i <;> simp [j, H, foot, show G p = 0 from hp0]
    have hzero : ∀ x, j x ∈ e.target →
        e.symm (j x) ∈ U ∧ G (e.symm (j x)) = 0 ∧ foot (e.symm (j x)) = x := fun x hx => by
      have hq := e.map_target hx
      have hHq : H (e.symm (j x)) = j x := by rw [← hee hq]; exact e.right_inv hx
      refine ⟨heU hq, ?_, Prod.ext ?_ ?_⟩
      · simpa [H, j] using congrArg (fun v : E => v 2) hHq
      · simpa [H, j, foot] using congrArg (fun v : E => v 0) hHq
      · simpa [H, j, foot] using congrArg (fun v : E => v 1) hHq
    refine ⟨j ⁻¹' e.target, e.open_target.preimage hjs.continuous,
      show j (foot p) ∈ e.target from hjp ▸ e.map_source hpe,
      fun x hx => ⟨_, ⟨(hzero x hx).1, (hzero x hx).2.1⟩, (hzero x hx).2.2⟩, ?_⟩
    refine ((EuclideanSpace.proj (𝕜 := ℝ) (2 : Fin 3)).contDiff.comp_contDiffOn
      (hes.comp hjs.contDiffOn fun x hx => hx)).congr fun x hx => ?_
    obtain ⟨hq, hq0, hqx⟩ := hzero x hx
    rw [← hqx, hP₀ hq hq0, hqx]
    rfl
  have hΩ₀ : IsOpen Ω₀ := isOpen_iff_forall_mem_open.2 fun x hx =>
    let ⟨N, hN, hxN, hsub, _⟩ := hloc x hx
    ⟨N, hsub, hN, hxN⟩
  have hKΩ₀ : foot '' K ⊆ Ω₀ := image_mono fun p hp => ⟨hKU hp, hK0 p hp⟩
  obtain ⟨N, hNc, hKN, hNΩ⟩ := exists_compact_between (hK.image foot.continuous) hΩ₀ hKΩ₀
  obtain ⟨g, hg⟩ := exists_contMDiffMap_forall_mem_convex_of_local (I := 𝓘(ℝ, ℝ × ℝ))
    (n := (⊤ : ℕ∞)) (t := fun x => {y : ℝ | x ∈ N → y = P₀ x})
    (fun x => by
      by_cases hx : x ∈ N
      · simp [hx]
      · simp [hx, convex_univ])
    fun x => by
      by_cases hx : x ∈ N
      · obtain ⟨V, hV, hxV, -, hVs⟩ := hloc x (hNΩ hx)
        exact ⟨V, hV.mem_nhds hxV, P₀, hVs.contMDiffOn, fun z _ _ => rfl⟩
      · exact ⟨Nᶜ, hNc.isClosed.isOpen_compl.mem_nhds hx, fun _ => 0, contMDiffOn_const,
          fun z hz h => absurd h hz⟩
  have hgP : ContDiff ℝ ∞ g := contMDiff_iff_contDiff.1 g.contMDiff
  have hgK : ∀ p ∈ K, p 2 = g (foot p) := fun p hp => by
    rw [hg _ (interior_subset (hKN ⟨p, hp, rfl⟩)), hP₀ (hKU hp) (hK0 p hp)]
  obtain ⟨δ, hδ, hδU⟩ := hK.exists_cthickening_subset_open hUo hKU
  set γ : ℝ × ℝ → E := fun x => !₂[x.1, x.2, g x]
  have hγ : Continuous γ := (contDiff_euclidean.2 fun i => by
    fin_cases i <;> simp [γ] <;> fun_prop : ContDiff ℝ ∞ γ).continuous
  refine ⟨interior N ∩ γ ⁻¹' Metric.thickening (δ / 2) K, g, δ / 2,
    isOpen_interior.inter (Metric.isOpen_thickening.preimage hγ), ?_, hgP, half_pos hδ, hgK,
    fun p hp habs => ?_⟩
  · rintro _ ⟨p, hp, rfl⟩
    refine ⟨hKN ⟨p, hp, rfl⟩, ?_⟩
    show γ (foot p) ∈ Metric.thickening (δ / 2) K
    rw [show γ (foot p) = p by simp only [γ, ← hgK p hp]; exact vec_foot p]
    exact Metric.self_subset_thickening (half_pos hδ) _ hp
  obtain ⟨hpN, hpγ⟩ := hp
  have hpU : p ∈ U := hδU (by
    obtain ⟨k, hk, hdk⟩ := Metric.mem_thickening_iff.1 hpγ
    refine Metric.mem_cthickening_of_dist_le p k δ _ hk ((dist_triangle p (γ (foot p)) k).trans ?_)
    have : dist p (γ (foot p)) = |p 2 - g (foot p)| := by
      conv_lhs => rw [show p = γ (foot p) + (p 2 - g (foot p)) • up by
        ext i; fin_cases i <;> simp [γ, foot]]
      simp [dist_eq_norm, norm_smul, γ, foot]
    linarith)
  refine ⟨hpU.1.2, fun h0 => ?_, fun he => ?_⟩
  · rw [hg _ (interior_subset hpN)]
    exact (hP₀ hpU h0).symm
  · obtain ⟨q, ⟨hq, hq0⟩, hqx⟩ := hNΩ (interior_subset hpN)
    have hq2 : q 2 = p 2 := by
      rw [he, hg _ (interior_subset hpN), ← hqx, hP₀ hq hq0]
    rw [← vec_foot p, ← hqx, ← hq2, vec_foot]
    exact hq0

namespace BridgeSphere

variable {M : Knot} {down : Bool} {φ : AmbientIsotopy} {σ m : E} {D : Set E} {o : ℝ}
  {Z : E → ℝ}

/-- Along a vertical the directed polar coordinates move along a ray. -/
lemma directedPolar_add_up (down : Bool) (p : E) (h : ℝ) :
    directedPolar down (p + h • up) = exp (sign down * h) • directedPolar down p := by
  ext i
  fin_cases i <;> simp [directedPolar, flip, polar, mul_add, exp_add] <;> ring

/-- The vertical derivative of the directed polar coordinates is radial. -/
lemma fderiv_directedPolar_up (down : Bool) (p : E) :
    fderiv ℝ (directedPolar down) p up = sign down • directedPolar down p := by
  have h1 : HasDerivAt (fun h : ℝ => directedPolar down (p + h • up))
      (fderiv ℝ (directedPolar down) p up) 0 :=
    ((contDiff_directedPolar down).differentiable (by simp) p).hasFDerivAt.comp_hasDerivAt_of_eq 0
      (by simpa using ((hasDerivAt_id (0 : ℝ)).smul_const up).const_add p) (by simp)
  have h2 : HasDerivAt (fun h : ℝ => exp (sign down * h) • directedPolar down p)
      (sign down • directedPolar down p) 0 := by
    simpa using (((hasDerivAt_id (0 : ℝ)).const_mul (sign down)).exp).smul_const
      (directedPolar down p)
  exact h1.unique (h2.congr_of_eventuallyEq (Eventually.of_forall (directedPolar_add_up down p)))

/-- Two points with one foot have one direction. -/
lemma direction_eq_of_foot_eq (down : Bool) {p q : E} (h : foot p = foot q) :
    ‖directedPolar down p‖⁻¹ • directedPolar down p =
      ‖directedPolar down q‖⁻¹ • directedPolar down q := by
  have hq : q = p + (q 2 - p 2) • up := by
    have h0 := congrArg Prod.fst h
    have h1 := congrArg Prod.snd h
    ext i; fin_cases i <;> simp_all [foot]
  rw [hq, directedPolar_add_up, norm_smul, Real.norm_eq_abs, abs_of_pos (exp_pos _), smul_smul]
  congr 1
  rw [norm_directedPolar]
  field_simp

/-- The directed height rises with the coordinate height. -/
lemma directedHeight_of_eq_directedPolar {x p : E} (h : φ.toFun 1 x = directedPolar down p) :
    directedHeight down φ x = sign down * exp (2 * sign down * p 2) := by
  rw [directedHeight, radialHeight_eq_exp h]

/-- The directed height is strictly increasing in the coordinate height. -/
lemma strictMono_sign_mul_exp (down : Bool) :
    StrictMono fun z => sign down * exp (2 * sign down * z) := fun a b h => by
  cases down <;> simp [sign] <;> linarith

/-- A crossed leaf as a graph: over `Ω`, within `ε` of the graph of `P`, the placed sphere is the
graph and the placed knot one vertical over a point of the lobe `L`, which holds the foot of the
summit and, in its closure, that of the saddle, has the twin next to it, and lies where `P`
exceeds its value at the saddle; the only critical points of the height there are these two. -/
structure IsGraphLeaf (M : Knot) (down : Bool) (φ : AmbientIsotopy) (Ω : Set (ℝ × ℝ))
    (P : ℝ × ℝ → ℝ) (L : Set (ℝ × ℝ)) (s m : ℝ × ℝ) (ε : ℝ) : Prop where
  isOpen : IsOpen Ω
  smooth : ContDiff ℝ ∞ P
  pos : 0 < ε
  isOpen_lobe : IsOpen L
  isPreconnected_lobe : IsPreconnected L
  isCompact_closure : IsCompact (closure L)
  subset : closure L ⊆ Ω
  mem_lobe : m ∈ L
  mem_closure : s ∈ closure L
  lt : ∀ x ∈ L, P s < P x
  boundary : ∀ x ∈ closure L, x ∉ L → P x = P s
  twin : s ∈ closure ({x ∈ Ω | P s < P x} \ L)
  critical : ∀ x ∈ Ω,
    φ.invFun 1 (directedPolar down !₂[x.1, x.2, P x]) ∈ sphereCritical (radialHeight φ) ↔
      x = s ∨ x = m
  graph : ∀ p : E, (p 0, p 1) ∈ Ω → |p 2 - P (p 0, p 1)| ≤ ε →
    (p ∈ placed down φ (Metric.sphere 0 1) ↔ p 2 = P (p 0, p 1))
  knot : ∃ Z : Set (ℝ × ℝ), Z.Subsingleton ∧ Z ⊆ L ∧
    ∀ p : E, (p 0, p 1) ∈ Ω → |p 2 - P (p 0, p 1)| ≤ ε →
      (p ∈ placed down φ (range M.curve) ↔ (p 0, p 1) ∈ Z)

namespace IsRadiallyCrossed

/-- Near the closed leaf, in coordinates, the placed knot is one vertical over the puncture. -/
lemma eventually_knot (hr : IsRadiallyCrossed M down φ σ D o Z) (h : IsPosition M φ)
    (hl : IsLeaf (directedHeight down φ) σ m D) (hp : (range M.curve ∩ closure D).Subsingleton)
    (hchart : ∀ x ∈ closure D, φ.toFun 1 x ∈ range (directedPolar down)) :
    ∃ Z₀ : Set (ℝ × ℝ), Z₀.Subsingleton ∧
      (∀ x₀ ∈ Z₀, ∃ x ∈ D, foot (directedPolarInv down (φ.toFun 1 x)) = x₀) ∧
      ∀ p : E, directedPolar down p ∈ φ.toFun 1 '' closure D →
        ∀ᶠ q in 𝓝 p, q ∈ placed down φ (range M.curve) ↔ foot q ∈ Z₀ := by
  set f : E → ℝ × ℝ := fun x => foot (directedPolarInv down (φ.toFun 1 x)) with hf
  have hgc : Continuous (directedHeight down φ) :=
    (contDiff_const.mul (contDiff_radialHeight φ)).continuous
  have hsg : sign down ≠ 0 := by cases down <;> simp [sign]
  refine ⟨f '' (range M.curve ∩ closure D), hp.image f, ?_, ?_⟩
  · rintro _ ⟨x, ⟨⟨t, rfl⟩, hx⟩, rfl⟩
    obtain ⟨hn, hD | he⟩ := hl.mem_closure_imp hgc hx
    · exact ⟨_, hD, rfl⟩
    · exact absurd (mul_left_cancel₀ hsg he.symm) (h.regular t hn σ (by
        rw [← sphereCritical_directedHeight down]; exact hl.saddle))
  rintro p ⟨x, hx, hpx⟩
  have hfp : f x = foot p := by rw [hf]; simp only [hpx, directedPolarInv_directedPolar]
  have hdp := (contDiff_directedPolar down).continuous
  by_cases hxk : x ∈ range M.curve
  · -- at the puncture
    obtain ⟨t, rfl⟩ := hxk
    obtain ⟨h1, h2⟩ := hr.knot t hx
    obtain ⟨U, hU, τ, hτ, hτc⟩ := M.exists_local_parameter t
    obtain ⟨k, hk⟩ := AddSubgroup.mem_zmultiples_iff.1
      ((QuotientAddGroup.eq).1 (hτc t (mem_of_mem_nhds hU)))
    simp only [zsmul_eq_mul, mul_one] at hk
    have hZ : f '' (range M.curve ∩ closure D) = {foot p} := by
      rw [← hfp]
      exact (hp.image f).eq_singleton_of_mem ⟨_, ⟨mem_range_self t, hx⟩, rfl⟩
    rw [hZ]
    set u := ‖directedPolar down p‖⁻¹ • directedPolar down p
    rw [hpx] at h1 h2
    have hback : ContinuousAt (fun q => φ.invFun 1 (directedPolar down q)) p :=
      ((φ.smooth_inv_at 1).continuous.comp hdp).continuousAt
    have hbp : φ.invFun 1 (directedPolar down p) = M.curve t := by rw [← hpx, φ.left_inv]
    have hτat : ContinuousAt (fun q => τ (φ.invFun 1 (directedPolar down q)) + k) p := by
      refine (ContinuousAt.comp (g := τ) ?_ hback).add continuousAt_const
      rw [hbp]
      exact hτ.continuousOn.continuousAt hU
    have hev1 : ∀ᶠ q in 𝓝 p, φ.invFun 1 (directedPolar down q) ∈ U ∧
        ‖φ.toFun 1 (M.curve (τ (φ.invFun 1 (directedPolar down q)) + k))‖⁻¹ •
          φ.toFun 1 (M.curve (τ (φ.invFun 1 (directedPolar down q)) + k)) = u := by
      refine (hback.eventually_mem (by rwa [hbp])).and (hτat.eventually
        (p := fun s => ‖φ.toFun 1 (M.curve s)‖⁻¹ • φ.toFun 1 (M.curve s) = u) ?_)
      simp only [hbp]
      rw [show τ (M.curve t) + k = t by linarith]
      exact h1
    have hev2 : ∀ᶠ q in 𝓝 p, ‖directedPolar down q‖ • u ∈ φ.toFun 1 '' range M.curve :=
      hdp.continuousAt.norm.eventually h2
    filter_upwards [hev1, hev2] with q ⟨hqU, hqd⟩ hqr
    constructor
    · rintro ⟨_, ⟨s, rfl⟩, hs⟩
      rw [show φ.invFun 1 (directedPolar down q) = M.curve s by rw [← hs, φ.left_inv]] at hqU hqd
      have hc : M.curve (τ (M.curve s) + k) = M.curve s := by
        obtain ⟨j, hj⟩ := AddSubgroup.mem_zmultiples_iff.1
          ((QuotientAddGroup.eq).1 (hτc s hqU))
        simp only [zsmul_eq_mul, mul_one] at hj
        rw [show τ (M.curve s) + k = s + ((k - j : ℤ) : ℝ) by push_cast; linarith]
        simpa using (M.periodic_curve.int_mul (k - j)) s
      rw [hc, hs] at hqd
      -- one direction means one foot
      have hq : directedPolar down q =
          directedPolar down (p + (sign down * log (‖directedPolar down q‖ / ‖directedPolar down p‖)) •
            up) := by
        rw [directedPolar_add_up, ← mul_assoc, sign_mul_self, one_mul, exp_log (by
          rw [norm_directedPolar, norm_directedPolar]; positivity)]
        have hn : ‖directedPolar down q‖ ≠ 0 := by rw [norm_directedPolar]; positivity
        calc directedPolar down q = ‖directedPolar down q‖ • u := by
              rw [← hqd, smul_smul, mul_inv_cancel₀ hn, one_smul]
          _ = _ := by rw [smul_smul, div_eq_mul_inv]
      have := congrArg (directedPolarInv down) hq
      rw [directedPolarInv_directedPolar, directedPolarInv_directedPolar] at this
      show foot q = foot p
      rw [this]
      simp [foot]
    · intro hq
      show directedPolar down q ∈ φ.toFun 1 '' range M.curve
      rw [show directedPolar down q = ‖directedPolar down q‖ • u by
        rw [show u = ‖directedPolar down q‖⁻¹ • directedPolar down q from
            direction_eq_of_foot_eq down (Eq.symm hq), smul_smul, mul_inv_cancel₀ (by
          rw [norm_directedPolar]; positivity), one_smul]]
      exact hqr
  · -- away from it
    have hK : IsClosed (φ.toFun 1 '' range M.curve) :=
      ((M.periodic_curve.compact_of_continuous one_ne_zero M.contDiff_curve.continuous).image
        (φ.smooth_at 1).continuous).isClosed
    have hpK : p ∉ placed down φ (range M.curve) := fun ⟨z, hz, he⟩ =>
      hxk (φ.injective_at 1 (he.trans hpx.symm) ▸ hz)
    have hpZ : foot p ∉ f '' (range M.curve ∩ closure D) := by
      rintro ⟨z, hz, he⟩
      refine hxk (?_ : x ∈ range M.curve)
      have hdir : ‖φ.toFun 1 z‖⁻¹ • φ.toFun 1 z = ‖φ.toFun 1 x‖⁻¹ • φ.toFun 1 x := by
        obtain ⟨a, ha⟩ := hchart z hz.2
        have hfz : f z = foot a := by rw [hf]; simp only [← ha, directedPolarInv_directedPolar]
        rw [← ha, hpx]
        exact direction_eq_of_foot_eq down (hfz.symm.trans he)
      rw [← hr.injOn_direction h.ne_zero hl hz.2 hx hdir]
      exact hz.1
    filter_upwards [(hK.preimage hdp).isOpen_compl.mem_nhds hpK,
      foot.continuous.continuousAt.eventually_mem
        ((hp.image f).isClosed.isOpen_compl.mem_nhds hpZ)] with q hq hqf
    exact iff_of_false hq hqf

/-- A crossed leaf whose rays avoid the omitted half axis is a graph. -/
theorem exists_isGraphLeaf (hr : IsRadiallyCrossed M down φ σ D o Z) (h : IsPosition M φ)
    (hl : IsLeaf (directedHeight down φ) σ m D) (hp : (range M.curve ∩ closure D).Subsingleton)
    (hchart : ∀ x ∈ closure D, φ.toFun 1 x ∈ range (directedPolar down)) :
    ∃ Ω P L s₀ m₀ ε, IsGraphLeaf M down φ Ω P L s₀ m₀ ε ∧
      directedHeight down φ σ = sign down * exp (2 * sign down * P s₀) ∧
      ∀ x ∈ L, φ.invFun 1 (directedPolar down !₂[x.1, x.2, P x]) ∈ D := by
  have hgc : Continuous (directedHeight down φ) :=
    (contDiff_const.mul (contDiff_radialHeight φ)).continuous
  have hn1 : ∀ {x}, x ∈ closure D → ‖x‖ = 1 := fun hx => (hl.mem_closure_imp hgc hx).1
  have ho : o ≠ 0 := fun e => by simpa [e] using hr.sign_sq
  set c : E → E := fun x => directedPolarInv down (φ.toFun 1 x) with hc
  have hcc : ∀ {x}, x ∈ closure D → directedPolar down (c x) = φ.toFun 1 x := fun {x} hx => by
    obtain ⟨a, ha⟩ := hchart x hx
    rw [hc]
    simp only [← ha, directedPolarInv_directedPolar]
  have hca : ∀ {x}, x ∈ closure D → ContinuousAt c x := fun {x} hx => by
    refine ContinuousAt.comp (g := directedPolarInv down) ?_
      (φ.smooth_at 1).continuous.continuousAt
    have := hchart x hx
    rw [range_directedPolar, polar_mem_range_iff] at this
    exact (contDiffAt_directedPolarInv down this).continuousAt
  set K := c '' closure D with hK'
  have hK : IsCompact K := hl.isCompact_closure.image_of_continuousOn fun x hx =>
    (hca hx).continuousWithinAt
  set G : E → ℝ := fun p => o * insideFun φ (directedPolar down p)
  have hG : ContDiff ℝ ∞ G :=
    contDiff_const.mul ((contDiff_insideFun φ).comp (contDiff_directedPolar down))
  have hG0 : ∀ p, G p = 0 ↔ p ∈ placed down φ (Metric.sphere 0 1) := fun p => by
    simp [G, ho, insideFun_eq_zero_iff, placed]
  have hK0 : ∀ p ∈ K, G p = 0 := by
    rintro _ ⟨x, hx, rfl⟩
    exact (hG0 _).2 ⟨x, by simpa using hn1 hx, (hcc hx).symm⟩
  have hinjK : InjOn (fun x => foot (c x)) (closure D) := fun x hx x' hx' he => by
    refine hr.injOn_direction h.ne_zero hl hx hx' ?_
    show ‖φ.toFun 1 x‖⁻¹ • _ = ‖φ.toFun 1 x'‖⁻¹ • _
    rw [← hcc hx, ← hcc hx']
    exact direction_eq_of_foot_eq down he
  have hd : ∀ p ∈ K, 0 < fderiv ℝ G p up := by
    rintro _ ⟨x, hx, rfl⟩
    have e : fderiv ℝ G (c x) up = sign down * (o * fderiv ℝ (insideFun φ) (φ.toFun 1 x)
        (φ.toFun 1 x)) := by
      show fderiv ℝ (fun p => o * (insideFun φ ∘ directedPolar down) p) (c x) up = _
      rw [fderiv_const_mul (((contDiff_insideFun φ).comp (contDiff_directedPolar down)).differentiable
        (by simp) _), fderiv_comp _ ((contDiff_insideFun φ).differentiable (by simp) _)
        ((contDiff_directedPolar down).differentiable (by simp) _)]
      simp only [_root_.smul_apply, ContinuousLinearMap.comp_apply, fderiv_directedPolar_up,
        map_smul, smul_eq_mul, hcc hx]
      ring
    rw [e]
    exact hr.crossing x hx
  obtain ⟨Z₀, hZ₀, hZ₀D, hknot⟩ := hr.eventually_knot h hl hp hchart
  set bad : Set E := φ.toFun 1 '' (sphereCritical (radialHeight φ) \ {σ, m}) with hbad
  have hbadc : IsClosed bad := ((h.morse.finite_sphereCritical
    (contDiff_radialHeight φ)).sdiff.image _).isClosed
  have hinj' : InjOn (directedHeight down φ) (sphereCritical (directedHeight down φ)) := by
    rw [sphereCritical_directedHeight]
    exact fun a ha b hb e =>
      h.injOn ha hb (mul_left_cancel₀ (by cases down <;> simp [sign]) e)
  set W : Set E := interior {q | q ∈ placed down φ (range M.curve) ↔ foot q ∈ Z₀} ∩
    (directedPolar down ⁻¹' bad)ᶜ
  have hWo : IsOpen W := isOpen_interior.inter
    (hbadc.preimage (contDiff_directedPolar down).continuous).isOpen_compl
  have hKW : K ⊆ W := by
    rintro _ ⟨x, hx, rfl⟩
    refine ⟨mem_interior_iff_mem_nhds.2 (hknot _ ⟨x, hx, (hcc hx).symm⟩), ?_⟩
    rintro ⟨z, ⟨hz, hzne⟩, hzx⟩
    rw [hcc hx] at hzx
    obtain rfl := φ.injective_at 1 hzx
    rw [← sphereCritical_directedHeight down] at hz
    exact hzne (by simpa using hl.critical_closure hgc hinj' hx hz)
  have hinjf : InjOn foot K := by
    rintro _ ⟨x, hx, rfl⟩ _ ⟨x', hx', rfl⟩ he
    rw [hinjK hx hx' he]
  obtain ⟨Ω, P, ε, hΩ, hKΩ, hP, hε, hPK, htube⟩ :=
    exists_graphFun hG hK hK0 hinjf hd hWo hKW
  set f : E → ℝ × ℝ := fun x => foot (c x) with hf
  have hfK : ∀ {x}, x ∈ closure D → f x ∈ Ω ∧ P (f x) = c x 2 := fun hx =>
    ⟨hKΩ ⟨_, ⟨_, hx, rfl⟩, rfl⟩, (hPK _ ⟨_, hx, rfl⟩).symm⟩
  have hheight : ∀ {x}, x ∈ closure D →
      directedHeight down φ x = sign down * exp (2 * sign down * P (f x)) := fun {x} hx => by
    rw [(hfK hx).2, directedHeight_of_eq_directedPolar (hcc hx).symm]
  have hfc : ContinuousOn f (closure D) := fun x hx =>
    (foot.continuous.continuousAt.comp (hca hx)).continuousWithinAt
  have hclos : closure (f '' D) = f '' closure D :=
    (image_closure_of_isCompact hl.isCompact_closure hfc).symm
  -- the point of the graph over a foot
  set γ : ℝ × ℝ → E := fun x => !₂[x.1, x.2, P x]
  have hγf : ∀ x, foot (γ x) = x := fun x => foot_vec x _
  have hγ2 : ∀ x, γ x 2 = P x := fun x => by simp [γ]
  have hγc : Continuous γ := (contDiff_euclidean.2 fun i => by
    fin_cases i <;> simp [γ] <;> fun_prop : ContDiff ℝ ∞ γ).continuous
  have hγS : ∀ x ∈ Ω, γ x ∈ placed down φ (Metric.sphere 0 1) := fun x hx =>
    (hG0 _).1 ((htube (γ x) (by rwa [hγf]) (by rw [hγf, hγ2, sub_self, abs_zero]; exact hε.le)).2.2
      (by rw [hγf, hγ2]))
  have hγD : ∀ {x}, x ∈ closure D → γ (f x) = c x := fun {x} hx => by
    simp only [γ]
    rw [(hfK hx).2]
    ext i; fin_cases i <;> simp [hf, foot]
  have hinv : ∀ {x}, x ∈ closure D → φ.invFun 1 (directedPolar down (γ (f x))) = x :=
    fun {x} hx => by rw [hγD hx, hcc hx, φ.left_inv]
  have hLo : IsOpen (f '' D) := by
    refine isOpen_iff_eventually.2 ?_
    rintro _ ⟨x, hx, rfl⟩
    have hcont : ContinuousAt (fun z => φ.invFun 1 (directedPolar down (γ z))) (f x) :=
      ((φ.smooth_inv_at 1).continuous.comp
        ((contDiff_directedPolar down).continuous.comp hγc)).continuousAt
    have hev := hcont.eventually
      (show ∀ᶠ z in 𝓝 (φ.invFun 1 (directedPolar down (γ (f x)))), ‖z‖ = 1 → z ∈ D by
        rw [hinv (subset_closure hx)]; exact hl.eventually_mem hgc hx)
    filter_upwards [hev, hΩ.mem_nhds (hfK (subset_closure hx)).1] with z hz hzΩ
    obtain ⟨w, hw, hwe⟩ := hγS z hzΩ
    have hwz : φ.invFun 1 (directedPolar down (γ z)) = w := by rw [← hwe, φ.left_inv]
    rw [hwz] at hz
    refine ⟨w, hz (by simpa using hw), ?_⟩
    rw [hf]
    simp only [hc, hwe, directedPolarInv_directedPolar, hγf]
  have hsL : f σ ∈ closure (f '' D) := hclos ▸ ⟨σ, hl.mem_closure, rfl⟩
  refine ⟨Ω, P, f '' D, f σ, f m, ε, ⟨hΩ, hP, hε, hLo, hl.isPreconnected.image _
    (hfc.mono subset_closure), ?_, ?_, ⟨m, hl.summit_mem, rfl⟩, hsL, ?_, ?_, ?_, ?_, ?_, ?_⟩,
    hheight hl.mem_closure, ?_⟩
  · rw [hclos]; exact hl.isCompact_closure.image_of_continuousOn hfc
  · rw [hclos]; rintro _ ⟨x, hx, rfl⟩; exact (hfK hx).1
  · rintro _ ⟨x, hx, rfl⟩
    refine (strictMono_sign_mul_exp down).lt_iff_lt.1 ?_
    show sign down * exp (2 * sign down * P (f σ)) < sign down * exp (2 * sign down * P (f x))
    rw [← hheight hl.mem_closure, ← hheight (subset_closure hx)]
    exact (hl.of_mem hx).2
  · rw [hclos]
    rintro _ ⟨x, hx, rfl⟩ hnot
    refine (strictMono_sign_mul_exp down).injective ?_
    show sign down * exp (2 * sign down * P (f x)) = sign down * exp (2 * sign down * P (f σ))
    rw [← hheight hl.mem_closure, ← hheight hx]
    exact ((hl.mem_closure_imp hgc hx).2).resolve_left fun hD => hnot ⟨x, hD, rfl⟩
  · -- the twin
    obtain ⟨y, hyD, -, -, hyσ⟩ := hl.twin
    refine mem_closure_iff_nhds.2 fun N hN => ?_
    obtain ⟨hσΩ, hσ2⟩ := hfK hl.mem_closure
    have hev : ∀ᶠ x in 𝓝 σ, φ.toFun 1 x ∈ range (directedPolar down) ∧ foot (c x) ∈ N ∩ Ω ∧
        |c x 2 - P (foot (c x))| ≤ ε := by
      have hro : IsOpen (range (directedPolar down)) := by
        rw [range_directedPolar, show range polar = {y : E | 0 < ‖y‖ + y 2} from
          Set.ext fun y => polar_mem_range_iff]
        exact isOpen_lt continuous_const
          (continuous_norm.add (EuclideanSpace.proj (𝕜 := ℝ) (2 : Fin 3)).continuous)
      refine ((φ.smooth_at 1).continuous.continuousAt.eventually_mem
        (hro.mem_nhds (hchart σ hl.mem_closure))).and
        (((foot.continuous.continuousAt.comp (hca hl.mem_closure)).eventually_mem
          (inter_mem hN (hΩ.mem_nhds hσΩ))).and ?_)
      have hk : ContinuousAt (fun x => |c x 2 - P (foot (c x))|) σ :=
        (((EuclideanSpace.proj (𝕜 := ℝ) (2 : Fin 3)).continuous.continuousAt.comp
          (hca hl.mem_closure)).sub (hP.continuous.continuousAt.comp
            (foot.continuous.continuousAt.comp (hca hl.mem_closure)))).abs
      exact (hk.eventually (gt_mem_nhds (show |c σ 2 - P (foot (c σ))| < ε by
        rw [show P (foot (c σ)) = c σ 2 from hσ2, sub_self, abs_zero]; exact hε))).mono
          fun x hx => le_of_lt hx
    obtain ⟨x, ⟨hxr, ⟨hxN, hxΩ⟩, hxε⟩, hxT⟩ := mem_closure_iff_nhds.1 hyσ _ hev
    obtain ⟨hx1, hxc⟩ := connectedComponentIn_subset _ _ hxT
    obtain ⟨a, ha⟩ := hxr
    have hca' : directedPolar down (c x) = φ.toFun 1 x := by
      simp only [hc, ← ha, directedPolarInv_directedPolar]
    have h2 : c x 2 = P (foot (c x)) := (htube (c x) hxΩ hxε).2.1
      ((hG0 _).2 ⟨x, by simpa using hx1, hca'.symm⟩)
    refine ⟨foot (c x), hxN, ⟨hxΩ, ?_⟩, ?_⟩
    · refine (strictMono_sign_mul_exp down).lt_iff_lt.1 ?_
      show sign down * exp (2 * sign down * P (f σ)) < sign down * exp (2 * sign down * _)
      rwa [← hheight hl.mem_closure, ← h2, ← directedHeight_of_eq_directedPolar hca'.symm]
    · rintro ⟨d, hd, hde⟩
      have : φ.toFun 1 d = φ.toFun 1 x := by
        rw [← hcc (subset_closure hd), ← hca', ← hγD (subset_closure hd), hde]
        congr 1
        simp only [γ]
        rw [← h2]
        ext i; fin_cases i <;> simp [foot]
      exact (hl.disjoint_of_notMem hyD).ne_of_mem hxT hd (φ.injective_at 1 this).symm
  · intro x hx
    constructor
    · intro hcr
      have hW' := (htube (γ x) (by rwa [hγf]) (by rw [hγf, hγ2, sub_self, abs_zero]; exact hε.le)).1
      have he := φ.right_inv 1 (directedPolar down (γ x))
      by_cases hm : φ.invFun 1 (directedPolar down (γ x)) ∈ ({σ, m} : Set E)
      · rcases hm with hm | hm
        · left
          rw [hf, hc]
          simp only [← hm, he, directedPolarInv_directedPolar, hγf]
        · right
          rw [hf, hc]
          simp only [← mem_singleton_iff.1 hm, he, directedPolarInv_directedPolar, hγf]
      · exact absurd ⟨_, ⟨hcr, hm⟩, he⟩ hW'.2
    · rintro (rfl | rfl)
      · show φ.invFun 1 (directedPolar down (γ (f σ))) ∈ _
        rw [hinv hl.mem_closure, ← sphereCritical_directedHeight down]
        exact hl.saddle
      · show φ.invFun 1 (directedPolar down (γ (f m))) ∈ _
        rw [hinv (subset_closure hl.summit_mem), ← sphereCritical_directedHeight down]
        exact ((Set.ext_iff.1 hl.critical m).2 rfl).1
  · intro p hpΩ hpε
    rw [← hG0]
    exact (htube p hpΩ hpε).2
  · refine ⟨Z₀, hZ₀, fun x₀ hx₀ => ?_, fun p hpΩ hpε => ?_⟩
    · obtain ⟨x, hx, rfl⟩ := hZ₀D x₀ hx₀
      exact ⟨x, hx, rfl⟩
    · exact (interior_subset (s := {q | q ∈ placed down φ (range M.curve) ↔ foot q ∈ Z₀})
        (htube p hpΩ hpε).1.1 :)
  · rintro _ ⟨x, hx, rfl⟩
    show φ.invFun 1 (directedPolar down (γ (f x))) ∈ D
    rw [hinv (subset_closure hx)]
    exact hx

end IsRadiallyCrossed

end BridgeSphere

end Canon
