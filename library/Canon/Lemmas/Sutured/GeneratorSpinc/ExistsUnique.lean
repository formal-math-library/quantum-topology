/-
Every generator of a balanced diagram has exactly one `Spin^c` structure.
-/
import Canon.Lemmas.Sutured.DiagramCircles
import Canon.Lemmas.Sutured.GeneratorSpinc.BallChart
import Canon.Lemmas.Sutured.GeneratorSpinc.TrajectoryBall
import Canon.Lemmas.SymmetricProduct.Basic
import Canon.Lemmas.Topology.TwoZeros

/-!
# The `Spin^c` structure of a generator is well defined

The crossings of a generator use every circle of each kind once, so their trajectories have
disjoint closures, which together contain all zeros of the field.  About each of them, inside any
given neighbourhood, there is a ball in which the two zeros of the field cancel; this gives a
structure.  Any two choices of balls contain a common third one, and compatible fields that agree
outside disjoint balls are homologous; so it gives only one.

## Main results

* `Sutured.SuturedManifold.areHomologousFields_of_agreeOutside`: fields that agree outside
  disjoint balls.
* `Sutured.BalancedDiagram.exists_balls_of_generator`: balls in given neighbourhoods, with a
  compatible field that agrees with the field of the diagram outside them.
* `Sutured.BalancedDiagram.existsUnique_isGeneratorSpinc`: existence and uniqueness.
-/

open scoped Manifold ContDiff Topology
open Set Filter Manifold Metric

noncomputable section

namespace Sutured

private abbrev E3 := EuclideanSpace ℝ (Fin 3)

variable {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanHalfSpace 3) M]
  [IsManifold (𝓡∂ 3) ∞ M]

/-- Two continuous fields agree at a point of the closure of the set where they agree. -/
private theorem eq_of_mem_closure (Φ : PartialDiffeomorph (𝓡∂ 3) (𝓡 3) M E3 ∞)
    {u v : ∀ q : M, TangentSpace (𝓡∂ 3) q}
    (hu : Continuous fun q => (⟨q, u q⟩ : TangentBundle (𝓡∂ 3) M))
    (hv : Continuous fun q => (⟨q, v q⟩ : TangentBundle (𝓡∂ 3) M)) {q : M} (hq : q ∈ Φ.source)
    (h : q ∈ closure {x | u x = v x}) : u q = v q := by
  have hread : ∀ w : ∀ q : M, TangentSpace (𝓡∂ 3) q,
      Continuous (fun q => (⟨q, w q⟩ : TangentBundle (𝓡∂ 3) M)) →
      ContinuousOn (fun x => flatRead Φ w (Φ x)) Φ.source := fun w hw =>
    (continuousOn_flatRead subset_rfl hw.continuousOn).comp Φ.contMDiffOn.continuousOn
      fun x hx => ⟨Φ.map_source' hx, show Φ.symm (Φ x) ∈ Φ.source by
        rw [show Φ.symm (Φ x) = x from Φ.left_inv' hx]; exact hx⟩
  have heq : EqOn (fun x => flatRead Φ u (Φ x)) (fun x => flatRead Φ v (Φ x))
      (Φ.source ∩ {x | u x = v x}) := fun x hx => by
    show flatRead Φ u (Φ x) = flatRead Φ v (Φ x)
    rw [flatRead_apply u hx.1, flatRead_apply v hx.1, show u x = v x from hx.2]
  have h1 := (heq.of_subset_closure ((hread u hu).mono inter_subset_left)
    ((hread v hv).mono inter_subset_left) (inter_subset_inter_right _ subset_closure)
    Φ.open_source.inter_closure) ⟨hq, h⟩
  rw [← flatLift_flatRead u hq, ← flatLift_flatRead v hq]
  exact congrArg _ h1

variable [CompactSpace M] [T2Space M] {o : Manifold.Orientation (𝓡∂ 3) M} {γ : SuturedManifold o}

omit [IsManifold (𝓡∂ 3) ∞ M] [CompactSpace M] in
/-- Interior balls are closed. -/
theorem BalancedDiagram.IsInteriorBall.isClosed {B : Set M}
    (h : BalancedDiagram.IsInteriorBall B) : IsClosed B := by
  obtain ⟨Φ, c, r, -, hsub, rfl⟩ := h.exists_flat
  exact ((isCompact_closedBall c r).image_of_continuousOn
    (Φ.symm.contMDiffOn.continuousOn.mono hsub)).isClosed

/-- Compatible fields that agree outside disjoint interior balls are homologous. -/
theorem SuturedManifold.areHomologousFields_of_agreeOutside {ι : Type*} [Finite ι]
    {u v : ∀ q : M, TangentSpace (𝓡∂ 3) q} (hu : γ.IsBoundaryCompatible u)
    (hv : γ.IsBoundaryCompatible v) {B : ι → Set M}
    (hB : ∀ k, BalancedDiagram.IsInteriorBall (B k))
    (hd : Pairwise fun k l => Disjoint (B k) (B l))
    (h : BalancedDiagram.AgreeOutside u v B) : γ.AreHomologousFields u v := by
  classical
  have := Fintype.ofFinite ι
  suffices ∀ (S : Finset ι) (v : ∀ q : M, TangentSpace (𝓡∂ 3) q), γ.IsBoundaryCompatible v →
      (∀ q, q ∉ ⋃ k ∈ S, B k → u q = v q) → γ.AreHomologousFields u v from
    this Finset.univ v hv fun q hq => h q fun hq' => hq (by simpa using hq')
  intro S
  induction S using Finset.induction_on with
  | empty =>
    intro v _ hq
    obtain rfl : u = v := funext fun q => hq q (by simp)
    exact hu.areHomologousFields_self
  | insert k S hkS ih =>
    intro v hv hq
    obtain ⟨Φ, c, r, hr, hsub, hBk⟩ := (hB k).exists_flat
    have hsrc : B k ⊆ Φ.source := by rw [hBk]; rintro _ ⟨z, hz, rfl⟩; exact Φ.map_target' (hsub hz)
    let w : ∀ q : M, TangentSpace (𝓡∂ 3) q := fun q => if q ∈ B k then u q else v q
    have hw : γ.IsBoundaryCompatible w := by
      refine ⟨?_, fun q => ?_, fun q => ?_, hu.2.2.2⟩
      · have heq : (fun q => (⟨q, w q⟩ : TangentBundle (𝓡∂ 3) M)) =
            fun q => if q ∈ B k then ⟨q, u q⟩ else ⟨q, v q⟩ :=
          funext fun q => by simp only [w]; split_ifs <;> rfl
        rw [heq]
        refine continuous_if (fun q hqf => congrArg _ ?_) hu.1.continuousOn hv.1.continuousOn
        have hq1 : q ∈ B k := (hB k).isClosed.frontier_subset hqf
        -- nearby points outside the ball are outside all the balls of `S`
        have hW : (⋃ l ∈ S, B l)ᶜ ∈ 𝓝 q :=
          ((S.finite_toSet.isClosed_biUnion fun l _ => (hB l).isClosed).isOpen_compl).mem_nhds
            fun hmem => by
              obtain ⟨l, hl, hql⟩ := mem_iUnion₂.1 hmem
              exact disjoint_left.1 (hd (fun h => hkS (h ▸ hl) : k ≠ l)) hq1 hql
        refine eq_of_mem_closure Φ hu.1 hv.1 (hsrc hq1) (mem_closure_iff_nhds.2 fun U hU => ?_)
        rw [frontier_eq_closure_inter_closure] at hqf
        obtain ⟨y, ⟨hyU, hyS⟩, hyk⟩ := mem_closure_iff_nhds.1 hqf.2 _ (inter_mem hU hW)
        exact ⟨y, hyU, hq y fun hy => by
          rw [Finset.set_biUnion_insert] at hy
          exact hy.elim hyk hyS⟩
      · simp only [w]; split_ifs; exacts [hu.2.1 q, hv.2.1 q]
      · simp only [w]; split_ifs; exacts [hu.2.2.1 q, hv.2.2.1 q]
    refine (ih w hw fun q hqS => ?_).trans
      (SuturedManifold.areHomologousFields_of_eqOn_compl_ball hw hv Φ hr hsub fun q hqk => ?_)
    · simp only [w]
      split_ifs with hqk
      · rfl
      · exact hq q fun hy => by
          rw [Finset.set_biUnion_insert] at hy
          exact hy.elim hqk hqS
    · simp only [w]
      rw [if_neg (by rwa [hBk])]

namespace BalancedDiagram

variable (D : BalancedDiagram γ)

/-- The crossings of a generator use every circle of each kind once. -/
theorem exists_perm_mem_circles {x : D.Generator} {p : Fin D.size → D.Surface}
    (hp : SymmetricProductSpace.mk p = (x : D.SymProduct)) :
    ∃ σ τ : Equiv.Perm (Fin D.size), (∀ k, p k ∈ range (D.lower (σ k))) ∧
      (∀ k, p k ∈ range (D.upper (τ k))) ∧ Function.Injective p := by
  obtain ⟨⟨pa, hpa, hxa⟩, ⟨pb, hpb, hxb⟩⟩ := x.2
  obtain ⟨σ, rfl⟩ := (SymmetricProductSpace.mk_eq_mk_iff pa p).1 (hxa.trans hp.symm)
  obtain ⟨τ, hτ⟩ := (SymmetricProductSpace.mk_eq_mk_iff pb _).1 (hxb.trans hp.symm)
  refine ⟨σ, τ, fun k => hpa (σ k), fun k => ?_, fun k l hkl => σ.injective ?_⟩
  · rw [hτ]; exact hpb (τ k)
  · by_contra hne
    exact disjoint_left.1 (D.lower_pairwise_disjoint hne) (hpa (σ k))
      ((show pa (σ k) = pa (σ l) from hkl) ▸ hpa (σ l))

/-- The closures of the trajectories through the crossings of a generator are disjoint and hold
all zeros of the field. -/
private theorem exists_trajectories {x : D.Generator} {p : Fin D.size → D.Surface}
    (hp : SymmetricProductSpace.mk p = (x : D.SymProduct)) {c : Fin D.size → ℝ → M}
    (hc : ∀ k, IsMIntegralCurve (c k) D.field) (hc0 : ∀ k, c k 0 = D.inclusion (p k)) :
    Pairwise (fun k l => Disjoint (closure (range (c k))) (closure (range (c l)))) ∧
      ∃ i j : Fin D.size → Fin D.size, (∀ k, Tendsto (c k) atBot (𝓝 (D.lowerZero (i k))) ∧
        Tendsto (c k) atTop (𝓝 (D.upperZero (j k))) ∧ (∀ t, c k t ∈ (𝓡∂ 3).interior M) ∧
        ∀ t, D.field (c k t) ≠ 0) ∧
      ∀ q, D.field q = 0 → ∃ k, q = D.lowerZero (i k) ∨ q = D.upperZero (j k) := by
  obtain ⟨σ, τ, hσ, hτ, hinj⟩ := D.exists_perm_mem_circles hp
  have hall : ∀ k, Tendsto (c k) atBot (𝓝 (D.lowerZero (σ k))) ∧
      Tendsto (c k) atTop (𝓝 (D.upperZero (τ k))) ∧ (∀ t, c k t ∈ (𝓡∂ 3).interior M) ∧
      (∀ t, D.field (c k t) ≠ 0) ∧ StrictMono (D.height ∘ c k) := fun k => by
    obtain ⟨c', hc', hc'0, h1, h2, h3, h4, h5⟩ := D.exists_trajectory (hσ k) (hτ k)
    obtain rfl := D.trajectory_unique (hc k) hc' ((hc0 k).trans hc'0.symm)
    exact ⟨h1, h2, h3, h4, h5⟩
  obtain ⟨-, -, ⟨hia, hib, hab⟩, hzero, -⟩ := D.isGradientLike
  refine ⟨fun k l hkl => ?_, σ, τ, fun k => ⟨(hall k).1, (hall k).2.1, (hall k).2.2.1,
    (hall k).2.2.2.1⟩, fun q hq => ?_⟩
  · refine Disjoint.mono (closure_range_subset_insert (hc k).continuous (hall k).1 (hall k).2.1)
      (closure_range_subset_insert (hc l).continuous (hall l).1 (hall l).2.1) ?_
    have hz : ∀ m n t, c m t ≠ D.lowerZero n ∧ c m t ≠ D.upperZero n := fun m n t =>
      ⟨fun h => (hall m).2.2.2.1 t (h ▸ (hzero _).2 (Or.inl ⟨n, rfl⟩)),
        fun h => (hall m).2.2.2.1 t (h ▸ (hzero _).2 (Or.inr ⟨n, rfl⟩))⟩
    have hzz : ∀ m n, D.lowerZero m ≠ D.upperZero n :=
      fun m n h => disjoint_left.1 hab ⟨m, rfl⟩ ⟨n, h.symm⟩
    rw [disjoint_left]
    rintro q (rfl | rfl | ⟨t, rfl⟩) (h | h | ⟨s, h⟩)
    · exact hkl (σ.injective (hia h))
    · exact hzz _ _ h
    · exact (hz _ _ _).1 h
    · exact hzz _ _ h.symm
    · exact hkl (τ.injective (hib h))
    · exact (hz _ _ _).2 h
    · exact (hz _ _ _).1 h
    · exact (hz _ _ _).2 h
    · have hcurve : IsMIntegralCurve (fun r => c l (r + (s - t))) D.field :=
        (hc l).comp_add (s - t)
      have heq := D.trajectory_unique (hc k) hcurve (t₀ := t) (by simpa using h.symm)
      have h0 : D.height (c l (s - t)) = 0 := by
        rw [← zero_add (s - t), ← congrFun heq 0, hc0 k]
        exact (D.range_inclusion.subset ⟨p k, rfl⟩).2
      have h0' : D.height (c l 0) = 0 := by
        rw [hc0 l]; exact (D.range_inclusion.subset ⟨p l, rfl⟩).2
      have hst : s - t = 0 := (hall l).2.2.2.2.injective (h0.trans h0'.symm)
      refine hkl (hinj (D.isEmbedding.injective ?_))
      rw [← hc0 k, ← hc0 l, congrFun heq 0, hst, add_zero]
  · rcases (hzero q).1 hq with ⟨n, rfl⟩ | ⟨n, rfl⟩
    · exact ⟨σ.symm n, Or.inl (by simp)⟩
    · exact ⟨τ.symm n, Or.inr (by simp)⟩

/-- A ball about a trajectory, inside an open set without other zeros, and a field without zeros
on it with the values of the field of the diagram on its sphere. -/
private theorem exists_clearing {c : ℝ → M} {i j : Fin D.size} (hc : IsMIntegralCurve c D.field)
    (ha : Tendsto c atBot (𝓝 (D.lowerZero i))) (hb : Tendsto c atTop (𝓝 (D.upperZero j)))
    (hint : ∀ t, c t ∈ (𝓡∂ 3).interior M) (hne : ∀ t, D.field (c t) ≠ 0) {N : Set M}
    (hNo : IsOpen N) (hN : closure (range c) ⊆ N)
    (hN0 : ∀ q ∈ N, D.field q = 0 → q = D.lowerZero i ∨ q = D.upperZero j) :
    ∃ (Φ : PartialDiffeomorph (𝓡∂ 3) (𝓡 3) M E3 ∞) (m : E3) (r : ℝ) (h : E3 → E3), 0 < r ∧
      closedBall m r ⊆ Φ.target ∧ Φ.source ⊆ N ∧ closure (range c) ⊆ Φ.symm '' ball m r ∧
      ContinuousOn h (closedBall m r) ∧ (∀ z ∈ closedBall m r, h z ≠ 0) ∧
      EqOn h (flatRead Φ D.field) (sphere m r) := by
  obtain ⟨Φ, m, n, hn, hsub, hsrc, haΦ, hbΦ, hΦa, hΦb, hcl⟩ :=
    D.exists_straight_chart hc ha hb hint hne hNo hN
  obtain ⟨-, -, -, hzero, hlow, hup, -⟩ := D.isGradientLike
  obtain ⟨G₁, hG₁, hdet₁⟩ := (hlow i).1.exists_hasFDerivAt_flatRead (by norm_num) Φ haΦ
  obtain ⟨G₂, hG₂, hdet₂⟩ := (hup j).1.exists_hasFDerivAt_flatRead (by norm_num) Φ hbΦ
  rw [hΦa] at hG₁
  rw [hΦb] at hG₂
  have hz : ∀ q ∈ Φ.source, D.field q = 0 → flatRead Φ D.field (Φ q) = 0 := fun q hq h => by
    rw [flatRead_apply _ hq, h]
    exact map_zero _
  obtain ⟨h, hhc, hh0, hhs⟩ := TwoZeros.exists_extension_ne_zero (g := flatRead Φ D.field) hn
    ((continuousOn_flatRead subset_rfl D.isGradientLike.1.continuous.continuousOn).mono
      fun z hz => ⟨hsub hz, Φ.map_target' (hsub hz)⟩)
    (fun y hy hy0 => by
      have hy' : Φ.symm y ∈ Φ.source := Φ.map_target' (hsub hy)
      have hfy : D.field (Φ.symm y) = 0 := by
        by_contra hne'
        exact flatRead_ne_zero (hsub hy) hne' hy0
      have hyy : Φ (Φ.symm y) = y := Φ.right_inv' (hsub hy)
      rcases hN0 _ (hsrc hy') hfy with h | h
      · exact Or.inr (by rw [← hyy, h, hΦa])
      · exact Or.inl (by rw [← hyy, h, hΦb]))
    (hΦb ▸ hz _ hbΦ ((hzero _).2 (Or.inr ⟨j, rfl⟩)))
    (hΦa ▸ hz _ haΦ ((hzero _).2 (Or.inl ⟨i, rfl⟩))) hG₂ hG₁
    (by rw [hdet₁, hdet₂]; norm_num)
  exact ⟨Φ, m, 3 * ‖n‖, h, mul_pos three_pos (norm_pos_iff.2 hn), hsub, hsrc, hcl, hhc, hh0, hhs⟩

/-- About the trajectories through the crossings of a generator there are disjoint interior balls
inside any given neighbourhoods, and a compatible field that agrees with the field of the diagram
outside them. -/
theorem exists_balls_of_generator {x : D.Generator} {p : Fin D.size → D.Surface}
    (hp : SymmetricProductSpace.mk p = (x : D.SymProduct)) {c : Fin D.size → ℝ → M}
    (hc : ∀ k, IsMIntegralCurve (c k) D.field) (hc0 : ∀ k, c k 0 = D.inclusion (p k))
    {N : Fin D.size → Set M} (hNo : ∀ k, IsOpen (N k))
    (hN : ∀ k, closure (range (c k)) ⊆ N k) :
    ∃ B : Fin D.size → Set M, (∀ k, IsInteriorBall (B k)) ∧
      (∀ k, B k ⊆ N k ∧ closure (range (c k)) ⊆ interior (B k)) ∧
      Pairwise (fun k l => Disjoint (B k) (B l)) ∧
      ∃ v : ∀ q : M, TangentSpace (𝓡∂ 3) q,
        γ.IsBoundaryCompatible v ∧ AgreeOutside v D.field B := by
  classical
  obtain ⟨hdis, i, j, hij, hzeros⟩ := D.exists_trajectories hp hc hc0
  -- separate the trajectories
  have hK : ∀ k, IsCompact (closure (range (c k))) := fun k => isClosed_closure.isCompact
  have hsep := fun k l (h : k ≠ l) =>
    SeparatedNhds.of_isCompact_isCompact (hK k) (hK l) (hdis h)
  choose U V hUo hVo hU hV hUV using hsep
  let W : Fin D.size → Set M := fun k => N k ∩ ⋂ (l) (h : k ≠ l), U k l h ∩ V l k h.symm
  have hWo : ∀ k, IsOpen (W k) := fun k => (hNo k).inter
    (isOpen_iInter_of_finite fun l => isOpen_iInter_of_finite fun h =>
      (hUo k l h).inter (hVo l k h.symm))
  have hcW : ∀ k, closure (range (c k)) ⊆ W k := fun k =>
    subset_inter (hN k) (subset_iInter₂ fun l h => subset_inter (hU k l h) (hV l k h.symm))
  have hWd : ∀ k l, k ≠ l → Disjoint (W k) (W l) := fun k l h => by
    refine (hUV k l h).mono ?_ ?_
    · exact fun q hq => ((mem_iInter₂.1 hq.2) l h).1
    · exact fun q hq => ((mem_iInter₂.1 hq.2) k h.symm).2
  have hend : ∀ k, D.lowerZero (i k) ∈ closure (range (c k)) ∧
      D.upperZero (j k) ∈ closure (range (c k)) := fun k =>
    ⟨mem_closure_of_tendsto (hij k).1 (Eventually.of_forall mem_range_self),
      mem_closure_of_tendsto (hij k).2.1 (Eventually.of_forall mem_range_self)⟩
  have hW0 : ∀ k, ∀ q ∈ W k, D.field q = 0 → q = D.lowerZero (i k) ∨ q = D.upperZero (j k) :=
    fun k q hq h0 => by
      obtain ⟨l, hl⟩ := hzeros q h0
      obtain rfl : k = l := by
        by_contra hne
        rcases hl with rfl | rfl
        · exact disjoint_left.1 (hWd k l hne) hq (hcW l (hend l).1)
        · exact disjoint_left.1 (hWd k l hne) hq (hcW l (hend l).2)
      exact hl
  choose Φ m r h hr hsub hsrc hcl hhc hh0 hhs using fun k => D.exists_clearing (hc k) (hij k).1
    (hij k).2.1 (hij k).2.2.1 (hij k).2.2.2 (hWo k) (hcW k) (hW0 k)
  let B : Fin D.size → Set M := fun k => (Φ k).symm '' closedBall (m k) (r k)
  have hBi : ∀ k, IsInteriorBall (B k) := fun k => isInteriorBall_of_flat (Φ k) (hr k) (hsub k)
  have hopen : ∀ k, IsOpen ((Φ k).symm '' ball (m k) (r k)) := fun k =>
    (Φ k).symm.toOpenPartialHomeomorph.isOpen_image_of_subset_source isOpen_ball
      (ball_subset_closedBall.trans (hsub k))
  have hBint : ∀ k, (Φ k).symm '' ball (m k) (r k) ⊆ interior (B k) := fun k =>
    interior_maximal (image_mono ball_subset_closedBall) (hopen k)
  have hBsrc : ∀ k, B k ⊆ (Φ k).source := fun k => by
    rintro _ ⟨z, hz, rfl⟩; exact (Φ k).map_target' (hsub k hz)
  have hBW : ∀ k, B k ⊆ W k := fun k => (hBsrc k).trans (hsrc k)
  have hBd : Pairwise fun k l => Disjoint (B k) (B l) :=
    fun k l hkl => (hWd k l hkl).mono (hBW k) (hBW l)
  have hΦB : ∀ k, MapsTo (Φ k) (B k) (closedBall (m k) (r k)) := fun k => by
    rintro _ ⟨z, hz, rfl⟩
    rwa [show Φ k ((Φ k).symm z) = z from (Φ k).right_inv' (hsub k hz)]
  -- in each ball the two zeros are removed
  let v : ∀ q : M, TangentSpace (𝓡∂ 3) q := fun q =>
    if hq : ∃ k, q ∈ B k then flatLift (Φ hq.choose) q (h hq.choose (Φ hq.choose q))
    else D.field q
  have hvB : ∀ k, ∀ q ∈ B k, v q = flatLift (Φ k) q (h k (Φ k q)) := fun k q hq => by
    have hex : ∃ k, q ∈ B k := ⟨k, hq⟩
    have hk : hex.choose = k := by
      by_contra hne
      exact disjoint_left.1 (hBd hne) hex.choose_spec hq
    simp only [v, dif_pos hex]
    rw [hk]
  have hvout : ∀ q, q ∉ ⋃ k, B k → v q = D.field q := fun q hq =>
    dif_neg fun hex => hq (mem_iUnion.2 hex)
  refine ⟨B, hBi, fun k => ⟨(hBW k).trans inter_subset_left, (hcl k).trans (hBint k)⟩, hBd, v,
    ⟨?_, fun q => ?_, fun q => ?_, D.tori_eq_empty⟩, hvout⟩
  · refine continuous_iff_continuousAt.2 fun q => ?_
    by_cases hq : ∃ k, q ∈ B k
    swap
    · refine D.isGradientLike.1.continuous.continuousAt.congr ?_
      filter_upwards [(isClosed_iUnion_of_finite fun k => (hBi k).isClosed).isOpen_compl.mem_nhds
        (fun h => hq (mem_iUnion.1 h))] with y hy
      rw [hvout y hy]
    obtain ⟨k, hk⟩ := hq
    have hone : Continuous fun y => if y ∈ B k then
        (⟨y, flatLift (Φ k) y (h k (Φ k y))⟩ : TangentBundle (𝓡∂ 3) M) else ⟨y, D.field y⟩ := by
      refine continuous_if (fun y hy => congrArg _ ?_) ?_
        D.isGradientLike.1.continuous.continuousOn
      · obtain ⟨z, hz, rfl⟩ := (hBi k).isClosed.frontier_subset hy
        have hzs : z ∈ sphere (m k) (r k) := mem_sphere.2 (le_antisymm hz (not_lt.1 fun hlt =>
          hy.2 (hBint k ⟨z, hlt, rfl⟩)))
        rw [show Φ k ((Φ k).symm z) = z from (Φ k).right_inv' (hsub k hz), hhs k hzs]
        exact (congrArg (fun u => flatLift (Φ k) ((Φ k).symm z) (flatRead (Φ k) D.field u))
          ((Φ k).right_inv' (hsub k hz)).symm).trans
          (flatLift_flatRead D.field ((Φ k).map_target' (hsub k hz)))
      · refine continuousOn_flatLift continuousOn_id (fun y hy => hBsrc k
          ((hBi k).isClosed.closure_subset hy)) ((hhc k).comp
            ((Φ k).contMDiffOn.continuousOn.mono ?_) ?_)
        · exact ((hBi k).isClosed.closure_subset).trans (hBsrc k)
        · exact fun y hy => hΦB k ((hBi k).isClosed.closure_subset hy)
    refine hone.continuousAt.congr ?_
    filter_upwards [((finite_univ.subset (subset_univ {l | l ≠ k})).isClosed_biUnion fun l _ =>
      (hBi l).isClosed).isOpen_compl.mem_nhds fun hmem => by
        obtain ⟨l, hl, hql⟩ := mem_iUnion₂.1 hmem
        exact disjoint_left.1 (hBd hl) hql hk] with y hy
    split_ifs with hyk
    · rw [hvB k y hyk]
    · rw [hvout y fun hy' => ?_]
      obtain ⟨l, hl⟩ := mem_iUnion.1 hy'
      exact hy (mem_iUnion₂.2 ⟨l, fun e => hyk (e ▸ hl), hl⟩)
  · by_cases hq : q ∈ ⋃ k, B k
    · obtain ⟨k, hk⟩ := mem_iUnion.1 hq
      rw [hvB k q hk]
      exact flatLift_ne_zero (hBsrc k hk) (hh0 k _ (hΦB k hk))
    · rw [hvout q hq]
      intro h0
      obtain ⟨k, hk⟩ := hzeros q h0
      refine hq (mem_iUnion.2 ⟨k, interior_subset (hBint k (hcl k ?_))⟩)
      rcases hk with rfl | rfl
      exacts [(hend k).1, (hend k).2]
  · by_cases hq : q ∈ ⋃ k, B k
    · obtain ⟨k, hk⟩ := mem_iUnion.1 hq
      exact SuturedManifold.isBoundaryVector_of_isInteriorPoint
        (isInteriorPoint_of_mem_flat_source (hBsrc k hk)) _
    · rw [hvout q hq]
      exact D.isGradientLike.2.2.2.2.2.2.2.2 q

/-- Every generator has exactly one `Spin^c` structure. -/
theorem existsUnique_isGeneratorSpinc (x : D.Generator) : ∃! s, D.IsGeneratorSpinc x s := by
  obtain ⟨p, hp⟩ := SymmetricProductSpace.mk_surjective (x : D.SymProduct)
  obtain ⟨σ, τ, hσ, hτ, -⟩ := D.exists_perm_mem_circles hp
  choose c hc hc0 _ _ _ _ _ using fun k => D.exists_trajectory (hσ k) (hτ k)
  obtain ⟨B, hBi, hBc, hBd, v, hv, hvB⟩ := D.exists_balls_of_generator hp hc hc0
    (N := fun _ => univ) (fun _ => isOpen_univ) (fun _ => subset_univ _)
  refine ⟨SuturedManifold.Spinc.mk γ v hv,
    ⟨p, B, c, hp, hBi, hBd, fun k => ⟨hc k, hc0 k, (hBc k).2⟩, v, hv, hvB, rfl⟩, ?_⟩
  rintro _ ⟨p', B', c', hp', hBi', hBd', hc', v', hv', hvB', rfl⟩
  obtain ⟨π, hπ⟩ := (SymmetricProductSpace.mk_eq_mk_iff p p').1 (hp.trans hp'.symm)
  have hcc : ∀ k, c' k = c (π k) := fun k =>
    D.trajectory_unique (hc' k).1 (hc _) (t₀ := 0) (by
      rw [(hc' k).2.1, hc0, hπ, Function.comp_apply])
  -- a third system of balls, inside both
  obtain ⟨B'', hBi'', hBc'', hBd'', v'', hv'', hvB''⟩ := D.exists_balls_of_generator hp hc hc0
    (N := fun k => interior (B k) ∩ interior (B' (π.symm k)))
    (fun k => isOpen_interior.inter isOpen_interior) fun k => subset_inter (hBc k).2 <| by
      have h := (hc' (π.symm k)).2.2
      rwa [hcc, π.apply_symm_apply] at h
  refine (SuturedManifold.Spinc.mk_eq_mk_iff hv' hv).2 (.trans
    (SuturedManifold.areHomologousFields_of_agreeOutside hv' hv'' hBi' hBd' fun q hq => ?_)
    (SuturedManifold.areHomologousFields_of_agreeOutside hv'' hv hBi hBd fun q hq => ?_))
  · rw [hvB' q hq, hvB'' q fun h => ?_]
    obtain ⟨k, hk⟩ := mem_iUnion.1 h
    exact hq (mem_iUnion.2 ⟨_, interior_subset ((hBc'' k).1 hk).2⟩)
  · rw [hvB q hq, hvB'' q fun h => ?_]
    obtain ⟨k, hk⟩ := mem_iUnion.1 h
    exact hq (mem_iUnion.2 ⟨k, interior_subset ((hBc'' k).1 hk).1⟩)

end BalancedDiagram

end Sutured
