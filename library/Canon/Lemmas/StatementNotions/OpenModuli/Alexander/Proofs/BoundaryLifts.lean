/-
Motions of the boundary from lifts that keep the parts of the boundary.
-/
import Canon.Lemmas.StatementNotions.OpenModuli.Alexander.Motion
import Canon.Lemmas.StatementNotions.OpenModuli.Automorphisms.Proofs.BoundaryLoops
import Canon.Lemmas.StatementNotions.OpenModuli.CollarStraighten
import Canon.Lemmas.StatementNotions.OpenModuli.BoundaryCollars
import Canon.Lemmas.StatementNotions.OpenModuli.Capped.OrderedEnds
import Canon.Lemmas.StatementNotions.OpenModuli.Filling.ArcCapped

/-!
# Motions of the boundary from lifts that keep the parts of the boundary

Let the boundary of a compact surface other than a disc consist of a closed part `P` and of points
that a map `φ` fixes. If `φ` lifts to the universal cover so that the lift commutes with the deck
transformations and moves every point over `P` inside its component, then `φ` ends a motion of the
boundary: the lifts of the boundary circles are lines, and the lift of `φ` moves them along
themselves.

## Main results

* `StatementNotions.OpenModuli.hasMotion_of_joinedIn`: the motion.
* `StatementNotions.OpenModuli.CappedSurface.hasMotion_of_joinedIn`: the same for a capped surface and
  maps that fix its half discs.
-/

open Set Filter Topology Function Manifold Real Metric OpenClosedTFT
open scoped Manifold ContDiff unitInterval

noncomputable section

namespace StatementNotions.OpenModuli

/-- A path of angles that misses an angle and ends at the point of the circle where it starts does
not turn. -/
theorem eq_of_circleExp_eq_of_ne {β : C(I, ℝ)} {ζ : ℝ}
    (h : Circle.exp (β 1) = Circle.exp (β 0)) (hne : ∀ t, Circle.exp (β t) ≠ Circle.exp ζ) :
    β 1 = β 0 := by
  have hmiss : ∀ x ∈ range β, ∀ y ∈ range β, ¬ x + 2 * π ≤ y := by
    rintro _ ⟨s, rfl⟩ _ ⟨t, rfl⟩ hst
    have h1 := toIcoMod_mem_Ico two_pi_pos (β s) ζ
    obtain ⟨r, hr⟩ := intermediate_value_univ s t β.continuous ⟨h1.1, h1.2.le.trans hst⟩
    refine hne r ?_
    rw [hr, ← self_sub_toIcoDiv_zsmul, Circle.periodic_exp.sub_zsmul_eq]
  obtain ⟨n, hn⟩ := Circle.exp_eq_exp.1 h
  rcases lt_trichotomy n 0 with h0 | rfl | h0
  · refine absurd ?_ (hmiss _ (mem_range_self 1) _ (mem_range_self 0))
    have : (n : ℝ) ≤ -1 := by exact_mod_cast Int.le_sub_one_of_lt h0
    nlinarith [pi_pos]
  · simpa using hn
  · refine absurd ?_ (hmiss _ (mem_range_self 0) _ (mem_range_self 1))
    have : (1 : ℝ) ≤ n := by exact_mod_cast h0
    nlinarith [pi_pos]

variable {S : Type} [TopologicalSpace S] [ChartedSpace (EuclideanHalfSpace 2) S]

/-- The boundary of a compact oriented surface is a finite union of circles. -/
theorem exists_homeomorph_boundary [T2Space S] [CompactSpace S] [IsManifold (𝓡∂ 2) ∞ S]
    (o : Manifold.Orientation (𝓡∂ 2) S) :
    ∃ (κ : Type) (_ : TopologicalSpace κ) (_ : DiscreteTopology κ) (_ : Finite κ),
      Nonempty (κ × Circle ≃ₜ (𝓡∂ 2).boundary S) := by
  obtain ⟨c, hc, hinj, hdisj, hsurj⟩ := exists_circle_collars o
  have hfin := finite_connectedComponents_boundary (S := S)
  let _ : TopologicalSpace (ConnectedComponents ((𝓡∂ 2).boundary S)) := ⊥
  have : DiscreteTopology (ConnectedComponents ((𝓡∂ 2).boundary S)) := ⟨rfl⟩
  let f : ConnectedComponents ((𝓡∂ 2).boundary S) × Circle → (𝓡∂ 2).boundary S :=
    fun w => ⟨c w.1 (halfLineMk 0, w.2), isBoundaryPoint_end (hc w.1) w.2⟩
  have hf : Continuous f := continuous_prod_of_discrete_left.2 fun k =>
    ((hc k).contMDiff.continuous.comp (continuous_const.prodMk continuous_id)).subtype_mk _
  refine ⟨_, inferInstance, this, hfin, ⟨hf.homeoOfEquivCompactToT2
    (f := Equiv.ofBijective f ⟨fun w w' h => ?_, fun x => ?_⟩)⟩⟩
  · have h1 : c w.1 (halfLineMk 0, w.2) = c w'.1 (halfLineMk 0, w'.2) := congrArg Subtype.val h
    have h2 : w.1 = w'.1 := by
      by_contra hne
      exact Set.disjoint_left.1 (hdisj hne) ⟨_, rfl⟩ ⟨_, h1.symm⟩
    rw [h2] at h1
    exact Prod.ext h2 (Prod.mk.inj (hinj _ h1)).2
  · obtain ⟨i, y, h⟩ := hsurj x x.2
    exact ⟨(i, y), Subtype.ext h⟩

section

variable {κ : Type*} [TopologicalSpace κ] (e : κ × Circle ≃ₜ (𝓡∂ 2).boundary S)

/-- The angle of a path in the boundary. -/
theorem exists_boundary_angle [DiscreteTopology κ] {γ : I → S} (hγ : Continuous γ)
    (hγb : ∀ t, γ t ∈ (𝓡∂ 2).boundary S) {k : κ} {θ : ℝ} (h : (e (k, Circle.exp θ) : S) = γ 0) :
    ∃ α : C(I, ℝ), α 0 = θ ∧ ∀ t, (e (k, Circle.exp (α t)) : S) = γ t := by
  let δ : C(I, (𝓡∂ 2).boundary S) := ⟨fun t => ⟨γ t, hγb t⟩, hγ.subtype_mk _⟩
  have h0 : e.symm (δ 0) = (k, Circle.exp θ) := e.symm_apply_eq.2 (Subtype.ext h.symm)
  have hk : ∀ t, (e.symm (δ t)).1 = k := fun t =>
    (PreconnectedSpace.constant (α := I) inferInstance (f := fun t => (e.symm (δ t)).1)
      (by fun_prop) (x := t) (y := 0)).trans (congrArg Prod.fst h0)
  obtain ⟨α, hα, hα0⟩ := Circle.isCoveringMap_exp.exists_path_lifts
    ⟨fun t => (e.symm (δ t)).2, by fun_prop⟩ θ (congrArg Prod.snd h0)
  refine ⟨α, hα0, fun t => congrArg Subtype.val (a₂ := δ t) ?_⟩
  rw [← e.eq_symm_apply]
  exact Prod.ext (hk t).symm (congrFun hα t)

/-- The lift of a boundary circle of a surface other than a disc is a line. -/
theorem injective_boundary_lift [T2Space S] [CompactSpace S] [ConnectedSpace S]
    [IsManifold (𝓡∂ 2) ∞ S] (o : Manifold.Orientation (𝓡∂ 2) S)
    (hdisc : IsEmpty (S ≃ₜ closedBall (0 : ℂ) 1)) {X : Type*} [TopologicalSpace X]
    [SimplyConnectedSpace X] {q : X → S} (hq : Continuous q) {k : κ} {l : ℝ → X}
    (hl : Continuous l) (hlc : ∀ θ, q (l θ) = e (k, Circle.exp θ)) : Injective l := by
  intro a b hab
  let p : C(I, ℝ) := ⟨fun t => a + t * (b - a), by fun_prop⟩
  have hx : e (k, Circle.exp b) = e (k, Circle.exp a) :=
    Subtype.ext (by rw [← hlc, ← hlc, hab])
  let w : Path (e (k, Circle.exp a)) (e (k, Circle.exp a)) :=
    ⟨⟨fun t => e (k, Circle.exp (p t)), by fun_prop⟩, by simp [p], by simp [p, hx]⟩
  let v : Path (l a) (l a) := ⟨⟨fun t => l (p t), by fun_prop⟩, by simp [p], by simp [p, hab]⟩
  have h1 : w.Homotopic (Path.refl _) := by
    refine homotopic_refl_of_map o hdisc w ?_
    obtain ⟨H⟩ := SimplyConnectedSpace.paths_homotopic v (Path.refl (l a))
    exact ⟨{ toFun := fun z => q (H z)
             continuous_toFun := hq.comp H.continuous
             map_zero_left := fun t => (congrArg q (H.apply_zero t)).trans (hlc _)
             map_one_left := fun t => (congrArg q (H.apply_one t)).trans (hlc a)
             prop' := fun s t ht => by
              refine (congrArg q (H.eq_fst s ht)).trans (hlc _) }⟩
  have h3 := h1.map (f := ⟨fun x => (e.symm x).2, by fun_prop⟩)
  have hcov := Circle.isCoveringMap_exp
  have h4 := hcov.liftPath_apply_one_eq_of_homotopicRel h3 a (by simp) (by simp)
  rw [← (hcov.eq_liftPath_iff' (Γ := p) (by simp)).2 ⟨funext fun t => ?_, by simp [p]⟩,
    ← (hcov.eq_liftPath_iff' (Γ := .const I a) (e := a) (by simp)).2
      ⟨funext fun t => ?_, rfl⟩] at h4
  · simpa [p] using h4.symm
  · show Circle.exp a = (e.symm (e (k, Circle.exp a))).2
    rw [e.symm_apply_apply]
  · show Circle.exp (p t) = (e.symm (e (k, Circle.exp (p t)))).2
    rw [e.symm_apply_apply]

variable {X : Type*} [TopologicalSpace X] {G : Type*} [Group G] [MulAction G X]

/-- The lift of a path in the boundary runs along the lift of the boundary circle. -/
theorem exists_boundary_track [DiscreteTopology κ] {q : X → S} (hq : IsCoveringMap q) {k : κ}
    {l : ℝ → X} (hl : Continuous l) (hlc : ∀ θ, q (l θ) = e (k, Circle.exp θ)) {θ : ℝ} {x : X}
    {Q : Set S} (hQ : Q ⊆ (𝓡∂ 2).boundary S) (h : JoinedIn (q ⁻¹' Q) (l θ) x) :
    ∃ α : C(I, ℝ), α 0 = θ ∧ (∀ t, (e (k, Circle.exp (α t)) : S) ∈ Q) ∧ l (α 1) = x := by
  obtain ⟨p, hp⟩ := h
  obtain ⟨α, hα0, hα⟩ := exists_boundary_angle e (k := k) (θ := θ)
    (hq.continuous.comp p.continuous) (fun t => hQ (hp t)) (by
      show _ = q (p 0)
      rw [p.source, hlc])
  refine ⟨α, hα0, fun t => ?_, ?_⟩
  · rw [hα]
    exact hp t
  · have h1 := hq.eq_of_comp_eq (g₁ := fun t => l (α t)) (g₂ := p) (by fun_prop) p.continuous
      (funext fun t => (hlc _).trans (hα t)) 0 (by rw [hα0, p.source])
    exact (congrFun h1 1).trans p.target

/-- The lift of the map moves the lift of a boundary circle along itself, by a function which
commutes with a full turn and keeps the points over `K`. -/
theorem exists_turn_of_lift [DiscreteTopology κ] [T2Space S] [CompactSpace S] [ConnectedSpace S]
    [IsManifold (𝓡∂ 2) ∞ S] (o : Manifold.Orientation (𝓡∂ 2) S)
    (hdisc : IsEmpty (S ≃ₜ closedBall (0 : ℂ) 1)) [SimplyConnectedSpace X] {q : X → S}
    (hq : IsQuotientCoveringMap q G) {φ : S → S} {Ψ : X → X} (hΨc : Continuous Ψ)
    (hΨ : ∀ x, q (Ψ x) = φ (q x)) (hG : ∀ (g : G) x, Ψ (g • x) = g • Ψ x) {P K : Set S}
    (hPb : P ⊆ (𝓡∂ 2).boundary S) (hPK : (𝓡∂ 2).boundary S ⊆ P ∪ K)
    (hK : ∀ x ∈ K ∩ (𝓡∂ 2).boundary S, ∃ y ∈ P, JoinedIn (K ∩ (𝓡∂ 2).boundary S) x y)
    (hK' : ∀ x ∈ K ∩ (𝓡∂ 2).boundary S, ∃ y ∉ P, JoinedIn ((𝓡∂ 2).boundary S) x y)
    (hJ : ∀ x, q x ∈ P → JoinedIn (q ⁻¹' P) x (Ψ x)) (hφ : ∀ x ∈ K, φ x = x) (k : κ) :
    ∃ (l : ℝ → X) (u : ℝ → ℝ), Continuous l ∧ Continuous u ∧
      (∀ θ, q (l θ) = e (k, Circle.exp θ)) ∧ (∀ θ, u (θ + 2 * π) = u θ + 2 * π) ∧
      (∀ θ, l (u θ) = Ψ (l θ)) ∧ ∀ θ, (e (k, Circle.exp θ) : S) ∈ K → u θ = θ := by
  have hqc := hq.isCoveringMap
  have hφc : Continuous φ := hq.continuous_iff.2 ((hqc.continuous.comp hΨc).congr hΨ)
  have hφb : ∀ x ∈ (𝓡∂ 2).boundary S, φ x ∈ (𝓡∂ 2).boundary S := fun x hx => by
    rcases hPK hx with hP | hK
    · obtain ⟨z, rfl⟩ := hq.surjective x
      rw [← hΨ]
      exact hPb (hJ z hP).target_mem
    · rwa [hφ x hK]
  -- the lift of the circle
  obtain ⟨x₀, hx₀⟩ := hq.surjective (e (k, Circle.exp 0))
  obtain ⟨l, ⟨hl0, hl⟩, -⟩ := hqc.existsUnique_continuousMap_lifts
    (⟨fun θ => (e (k, Circle.exp θ) : S), by fun_prop⟩ : C(ℝ, S)) 0 x₀ hx₀
  have hlc : ∀ θ, q (l θ) = e (k, Circle.exp θ) := congrFun hl
  have hli := injective_boundary_lift e o hdisc hqc.continuous l.continuous hlc
  -- a point of the circle in `P`, and the angle by which it moves
  obtain ⟨θ₀, hθ₀⟩ : ∃ θ₀, (e (k, Circle.exp θ₀) : S) ∈ P := by
    rcases hPK (e (k, Circle.exp 0)).2 with hP | hKx
    · exact ⟨0, hP⟩
    · obtain ⟨y, hy, hxy⟩ := hK _ ⟨hKx, (e (k, Circle.exp 0)).2⟩
      obtain ⟨p, hp⟩ := hxy
      obtain ⟨α, -, hα⟩ := exists_boundary_angle e (k := k) (θ := 0) p.continuous
        (fun t => (hp t).2) p.source.symm
      exact ⟨α 1, by rwa [hα, p.target]⟩
  obtain ⟨α, hα0, -, hα1⟩ := exists_boundary_track e hqc l.continuous hlc hPb
    (hJ (l θ₀) (by rwa [hlc]))
  let F : C(ℝ, (𝓡∂ 2).boundary S) :=
    ⟨fun θ => ⟨φ (e (k, Circle.exp θ)), hφb _ (e (k, Circle.exp θ)).2⟩, by fun_prop⟩
  have hF₀ : e (k, Circle.exp (α 1)) = F θ₀ := Subtype.ext (by
    show _ = φ (e (k, Circle.exp θ₀))
    rw [← hlc, hα1, hΨ, hlc])
  obtain ⟨u, ⟨hu0, hu⟩, -⟩ := Circle.isCoveringMap_exp.existsUnique_continuousMap_lifts
    (⟨fun θ => (e.symm (F θ)).2, by fun_prop⟩ : C(ℝ, Circle)) θ₀ (α 1) (by
      show _ = (e.symm (F θ₀)).2
      rw [← hF₀, e.symm_apply_apply])
  have huF : ∀ θ, e (k, Circle.exp (u θ)) = F θ := fun θ => by
    have h1 : (e.symm (F θ)).1 = k := by
      rw [PreconnectedSpace.constant (α := ℝ) inferInstance (f := fun θ => (e.symm (F θ)).1)
        (by fun_prop) (x := θ) (y := θ₀), ← hF₀, e.symm_apply_apply]
    rw [← e.eq_symm_apply]
    exact Prod.ext h1.symm (congrFun hu θ)
  have hlu : ∀ θ, l (u θ) = Ψ (l θ) := by
    refine congrFun (hqc.eq_of_comp_eq (by fun_prop) (by fun_prop) (funext fun θ => ?_) θ₀
      (by rw [hu0, hα1]))
    show q (l (u θ)) = q (Ψ (l θ))
    rw [hlc, huF, hΨ, hlc]
    rfl
  have hX := hq.toContinuousConstSMul
  have hexp : ∀ θ, Circle.exp (θ + 2 * π) = Circle.exp θ := Circle.periodic_exp
  refine ⟨l, u, l.continuous, u.continuous, hlc, fun θ => hli ?_, hlu, fun θ hθ => ?_⟩
  · -- one deck transformation moves all points of the line by a full turn
    obtain ⟨g, hg⟩ := hq.apply_eq_iff_mem_orbit.1
      (show q (l (0 + 2 * π)) = q (l 0) by rw [hlc, hlc, hexp])
    have hgl : ∀ θ, l (θ + 2 * π) = g • l θ := by
      refine congrFun (hqc.eq_of_comp_eq (by fun_prop) (by fun_prop) (funext fun θ => ?_) 0 hg.symm)
      show q (l (θ + 2 * π)) = q (g • l θ)
      rw [hq.map_smul, hlc, hlc, hexp]
    rw [hlu, hgl, hG, ← hlu, hgl]
  · -- the angle of a fixed point of the boundary does not change
    obtain ⟨y, hy, p, hp⟩ := hK _ ⟨hθ, (e (k, Circle.exp θ)).2⟩
    obtain ⟨α', hα'0, hα'⟩ := exists_boundary_angle e p.continuous (fun t => (hp t).2) p.source.symm
    have hfix : ∀ t, Circle.exp (u (α' t)) = Circle.exp (α' t) := fun t =>
      congrArg Prod.snd (e.injective (Subtype.ext ((congrArg Subtype.val (huF _)).trans (by
        show φ (e (k, Circle.exp (α' t))) = _
        rw [hα', hφ _ (hp t).1]))) : (k, Circle.exp (u (α' t))) = (k, Circle.exp (α' t)))
    have hend : u (α' 1) = α' 1 := by
      have h1 : q (l (α' 1)) = y := by rw [hlc, hα', p.target]
      obtain ⟨β, hβ0, hβP, hβ1⟩ := exists_boundary_track e hqc l.continuous hlc hPb
        (hJ (l (α' 1)) (h1 ▸ hy))
      rw [← hlu] at hβ1
      have h2 := hli hβ1
      obtain ⟨z, hz, p', hp'⟩ := hK' y ⟨p.target ▸ (hp 1).1, hPb hy⟩
      obtain ⟨ζ, -, hζ⟩ := exists_boundary_angle e (k := k) (θ := α' 1) p'.continuous hp'
        (by rw [hα', p.target, p'.source])
      rw [← h2, ← hβ0]
      refine eq_of_circleExp_eq_of_ne (ζ := ζ 1) (by rw [h2, hβ0, hfix]) fun t ht => hz ?_
      rw [← p'.target, ← hζ, ← ht]
      exact hβP t
    have h3 := Circle.isCoveringMap_exp.eq_of_comp_eq (g₁ := fun t => u (α' t)) (g₂ := α')
      (by fun_prop) α'.continuous (funext hfix) 1 hend
    rw [← hα'0]
    exact congrFun h3 0

end

section

variable [T2Space S] [CompactSpace S] [ConnectedSpace S] [IsManifold (𝓡∂ 2) ∞ S] {X : Type*}
  [TopologicalSpace X] [SimplyConnectedSpace X] {G : Type*} [Group G] [MulAction G X]

/-- **Motions from lifts that keep the parts of the boundary.** Every component of the part of the
boundary in `K` meets `P`, and no boundary circle with points in `K` lies in `P`. -/
theorem hasMotion_of_joinedIn (o : Manifold.Orientation (𝓡∂ 2) S)
    (hdisc : IsEmpty (S ≃ₜ closedBall (0 : ℂ) 1)) {q : X → S} (hq : IsQuotientCoveringMap q G)
    {φ : S → S} {Ψ : X → X} (hΨc : Continuous Ψ) (hΨ : ∀ x, q (Ψ x) = φ (q x))
    (hG : ∀ (g : G) x, Ψ (g • x) = g • Ψ x) {P K : Set S} (hPb : P ⊆ (𝓡∂ 2).boundary S)
    (hPK : (𝓡∂ 2).boundary S ⊆ P ∪ K)
    (hK : ∀ x ∈ K ∩ (𝓡∂ 2).boundary S, ∃ y ∈ P, JoinedIn (K ∩ (𝓡∂ 2).boundary S) x y)
    (hK' : ∀ x ∈ K ∩ (𝓡∂ 2).boundary S, ∃ y ∉ P, JoinedIn ((𝓡∂ 2).boundary S) x y)
    (hJ : ∀ x, q x ∈ P → JoinedIn (q ⁻¹' P) x (Ψ x)) (hφ : ∀ x ∈ K, φ x = x) : HasMotion K φ := by
  obtain ⟨κ, _, _, _, ⟨e⟩⟩ := exists_homeomorph_boundary o
  choose l u hl hu hlc hper hlu huK using
    exists_turn_of_lift e o hdisc hq hΨc hΨ hG hPb hPK hK hK' hJ hφ
  refine hasMotion_of_lift hq hΨc hΨ hG (c := fun k y => e (k, y)) (fun k => by fun_prop)
    (fun k k' y y' h => Prod.mk.inj (e.injective h)) (fun x => ?_) hl hlc hu hper hlu huK
  exact ⟨_, _, e.apply_symm_apply x⟩

end

namespace CappedSurface

variable {ι : Type} (M : CappedSurface ι) {r : ℝ}

/-- The points of a half disc on the boundary are joined there. -/
theorem joinedIn_cap (i : ι) {a b : ℝ} (ha : |a| ≤ r) (hb : |b| ≤ r) :
    JoinedIn ((⋃ i, M.cap i '' {y | ‖y.1‖ ≤ r}) ∩ (𝓡∂ 2).boundary M.carrier)
      (M.cap i (edgePoint a)) (M.cap i (edgePoint b)) := by
  have hc := (M.isLocalDiffeomorph_cap i).contMDiff.continuous
  have he := continuous_edgePoint
  refine JoinedIn.ofLine (f := fun t => M.cap i (edgePoint (a + t * (b - a)))) (by fun_prop)
    (by simp) (by simp) ?_
  rintro _ ⟨t, ht, rfl⟩
  refine ⟨mem_iUnion.2 ⟨i, _, ?_, rfl⟩, ?_⟩
  · show ‖(edgePoint _).1‖ ≤ r
    rw [norm_edgePoint, abs_le]
    rw [abs_le] at ha hb
    constructor <;> nlinarith [ht.1, ht.2]
  · rw [← mem_preimage, (M.isLocalDiffeomorph_cap i).preimage_boundary (by simp),
      HalfSpace.mem_boundary_iff]
    rfl

/-- **Motions of a capped surface.** A map that fixes the half discs of a radius `r ≥ 1` ends a
motion of the boundary if a lift which commutes with the deck transformations keeps the components
over the free boundary. -/
theorem hasMotion_of_joinedIn [Finite ι] [ConnectedSpace M.carrier]
    (hdisc : IsEmpty (M.carrier ≃ₜ closedBall (0 : ℂ) 1)) {X : Type*} [TopologicalSpace X]
    [SimplyConnectedSpace X] {G : Type*} [Group G] [MulAction G X] {q : X → M.carrier}
    (hq : IsQuotientCoveringMap q G) {φ : M.carrier → M.carrier} {Ψ : X → X}
    (hΨc : Continuous Ψ) (hΨ : ∀ x, q (Ψ x) = φ (q x)) (hG : ∀ (g : G) x, Ψ (g • x) = g • Ψ x)
    (hJ : ∀ x, q x ∈ M.free → JoinedIn (q ⁻¹' M.free) x (Ψ x)) (hr : 1 ≤ r)
    (hφ : ∀ i y, ‖y.1‖ ≤ r → φ (M.cap i y) = M.cap i y) :
    HasMotion (⋃ i, M.cap i '' {y | ‖y.1‖ ≤ r}) φ := by
  have hedge : ∀ x ∈ (⋃ i, M.cap i '' {y | ‖y.1‖ ≤ r}) ∩ (𝓡∂ 2).boundary M.carrier,
      ∃ i a, |a| ≤ r ∧ x = M.cap i (edgePoint a) := by
    rintro x ⟨hx, hxb⟩
    obtain ⟨i, y, hy, rfl⟩ := mem_iUnion.1 hx
    rw [← mem_preimage, (M.isLocalDiffeomorph_cap i).preimage_boundary (by simp),
      HalfSpace.mem_boundary_iff] at hxb
    refine ⟨i, y.1 1, (PiLp.norm_apply_le y.1 1).trans hy, congrArg _ (Subtype.ext ?_)⟩
    ext k
    fin_cases k
    · exact hxb
    · rfl
  refine OpenModuli.hasMotion_of_joinedIn M.orientation hdisc hq hΨc hΨ hG (P := M.free)
    (fun x hx => hx.1) (fun x hx => ?_) (fun x hx => ?_) (fun x hx => ?_) hJ fun x hx => ?_
  · by_contra h
    rw [mem_union, not_or] at h
    refine h.1 ⟨hx, fun i u hu hux => h.2 (mem_iUnion.2 ⟨i, _, ?_, hux⟩)⟩
    show ‖(edgePoint _).1‖ ≤ r
    rw [norm_edgePoint]
    exact (abs_lt.2 hu).le.trans hr
  · obtain ⟨i, a, ha, rfl⟩ := hedge x hx
    exact ⟨_, M.cap_mem_free.2 ⟨rfl, by rw [norm_edgePoint, abs_one]⟩,
      M.joinedIn_cap i ha (b := 1) (by rwa [abs_one])⟩
  · obtain ⟨i, a, ha, rfl⟩ := hedge x hx
    refine ⟨_, fun h => ?_, (M.joinedIn_cap i ha (b := 0)
      (by rw [abs_zero]; exact zero_le_one.trans hr)).mono inter_subset_right⟩
    have := (M.cap_mem_free.1 h).2
    rw [norm_edgePoint, abs_zero] at this
    exact this.not_gt zero_lt_one
  · obtain ⟨i, y, hy, rfl⟩ := mem_iUnion.1 hx
    exact hφ i y hy

end CappedSurface

end StatementNotions.OpenModuli
