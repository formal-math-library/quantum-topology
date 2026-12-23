/-
The torus over the loop of a pair doubles the maps of `gl₂` homology.
-/
import Canon.Lemmas.Lasagna.Twist.Turn
import Canon.Models.StatementNotions.Shapes.Graphs
import Canon.Models.StatementNotions.Torus.Factors
import Canon.Models.StatementNotions.Torus.Round

/-!
# The torus over the loop of a pair

In `gl₂` homology the parallels of a cable with the torus over the loop of a further pair act by
two.

## Main results

* `StatementNotions.exists_opposite`: the framing of some components of a surface may be reversed.
* `StatementNotions.totalMap_round`: the torus over the round loop doubles the map.
* `StatementNotions.totalMap_pairLoop`: so does that over the loop of the pair.
-/

open scoped Manifold ContDiff Topology DirectSum
open Lasagna Lasagna.Shape Lasagna.TubeNeck Metric Set Function Filter

noncomputable section

namespace StatementNotions

/-- **The opposite framing** on closed components of the surface of a diagram. -/
theorem exists_opposite {ι : Type} [Finite ι] {L : ι → SphereLink} {K : SphereLink}
    (D : Diagram L K) {P Q : Set Space} (hP : IsClosed P) (hQ : IsClosed Q) (hPQ : Disjoint P Q)
    (hc : D.surface.carrier = P ∪ Q) (hb : D.surface.boundary ⊆ P) :
    ∃ D' : Diagram L K, D'.ball = D.ball ∧ D'.surface.carrier = D.surface.carrier ∧
      D'.surface.frames = D.surface.frames ∧
      (∀ v : TangentBundle (𝓡 4) Space, v ∈ D'.surface.normal ↔
        (v ∈ D.surface.normal ∧ v.proj ∈ P) ∨
          (⟨v.proj, -v.2⟩ : TangentBundle (𝓡 4) Space) ∈ D.surface.normal ∧ v.proj ∈ Q) ∧
      D.IsIsotopicRel D' := by
  obtain ⟨n, hn, hnn, hnt⟩ := D.surface.exists_framingField
  obtain ⟨m, hms, hm⟩ := D.surface.exists_partner hn hnt
  obtain ⟨f, hf0, hf1, -⟩ :=
    exists_contMDiffMap_zero_one_of_isClosed (n := (⊤ : ℕ∞)) 𝓘(ℝ, Space) hP hQ hPQ
  have hθ : ContDiff ℝ ∞ fun x => Real.pi * f x := contDiff_const.mul f.contMDiff.contDiff
  have h0 : ∀ x ∈ P, Surface.turnField n m (fun x => Real.pi * f x) x = n x := fun x hx => by
    have : f x = 0 := hf0 hx
    simp [Surface.turnField, this]
  have h1 : ∀ x ∈ Q, Surface.turnField n m (fun x => Real.pi * f x) x = -n x := fun x hx => by
    have : f x = 1 := hf1 hx
    simp [Surface.turnField, this]
  obtain ⟨D', hDb, hDc, -, hDf, hDn⟩ := D.exists_turned hm hms hnn hθ fun x hx => h0 x (hb hx)
  have hmem : ∀ x w : Space, (⟨x, w⟩ : TangentBundle (𝓡 4) Space) ∈ D.surface.normal ↔
      x ∈ D.surface.carrier ∧ w = n x := fun x w => by
    rw [hnn]
    constructor
    · rintro ⟨y, hy, e⟩
      cases e
      exact ⟨hy, rfl⟩
    · rintro ⟨hx, rfl⟩
      exact ⟨x, hx, rfl⟩
  have key : ∀ x w : Space, (⟨x, w⟩ : TangentBundle (𝓡 4) Space) ∈ D'.surface.normal ↔
      ((⟨x, w⟩ : TangentBundle (𝓡 4) Space) ∈ D.surface.normal ∧ x ∈ P) ∨
        (⟨x, -w⟩ : TangentBundle (𝓡 4) Space) ∈ D.surface.normal ∧ x ∈ Q := fun x w => by
    rw [hmem, hmem, hDn]
    constructor
    · rintro ⟨y, hy, e⟩
      cases e
      rcases hc.subset hy with h | h
      · exact .inl ⟨⟨hy, h0 x h⟩, h⟩
      · exact .inr ⟨⟨hy, by rw [h1 x h, neg_neg]⟩, h⟩
    · rintro (⟨⟨hx, rfl⟩, h⟩ | ⟨⟨hx, e⟩, h⟩)
      · exact ⟨x, hx, congrArg (fun u : Space => (⟨x, u⟩ : TangentBundle (𝓡 4) Space)) (h0 x h)⟩
      · exact ⟨x, hx, congrArg (fun u : Space => (⟨x, u⟩ : TangentBundle (𝓡 4) Space))
          ((h1 x h).trans (by rw [← e, neg_neg]))⟩
  refine ⟨D', hDb, hDc, hDf, fun v => key v.proj v.2, D.isIsotopicRel_of_turned D'
    (fun i p _ => by rw [hDb]) hDc.symm hDf.symm (θ := 0) (θ' := fun x => Real.pi * f x)
    (hnn.trans (image_congr fun x _ => by simp [Surface.turnField])) hDn hm hn
    hms.continuous.continuousOn continuousOn_const hθ.continuous.continuousOn fun x hx => ?_⟩
  have : f x = 0 := hf0 (hb hx)
  simp [this]

variable {F : Type} [Field F] {A : Theory.{0} F 2} {m : ℕ}
  {L : Knot.Link (𝓡 3) (sphere (0 : Space) 1) m} {T : Knot.Tube L} {i : Fin m}
  {k : (Fin m → ℕ) × (Fin m → ℕ)}

/-- **The torus over the round loop** doubles the map of the parallels. -/
theorem totalMap_round (hA : A.HasUnlinkValues)
    {E D : Diagram (fun _ : Unit => cable T k) (cable T k)}
    (hEb : ∀ x, (E.ball ()).toFun x = (1 / 2 : ℝ) • x)
    (hE : E.surface.HasShape T (strands k (constPath k) (Icc (1 / 2) 1)))
    (hDb : ∀ x, (D.ball ()).toFun x = (1 / 2 : ℝ) • x)
    (hD : D.surface.HasShape T
      (strands k (constPath k) (Icc (1 / 2) 1) ∪ arc i (pairLoop k i 1) univ)) :
    A.totalMap D = (2 : F) • A.totalMap E := by
  obtain ⟨ε, hε, hq⟩ := exists_isThickTorus (T := T) (i := i)
  have hnorm : ∀ x ∈ thick, ‖tubeMap T i ε x‖ ∈ Ioo (1 / 2 : ℝ) 1 := fun x hx => by
    have h := tubeCoords_fst (ε := ε) hx
    rwa [tubeMap, shellMap, norm_smul, BraidShell.norm_chart, mul_one,
      Real.norm_of_nonneg (lt_trans (by norm_num) h.1).le]
  have hqb : tubeMap T i ε '' thick ⊆ ball 0 1 := by
    rintro _ ⟨x, hx, rfl⟩
    exact mem_ball_zero_iff.2 (hnorm x hx).2
  have hqi : ∀ j, Disjoint (E.ball j).image (tubeMap T i ε '' thick) := fun _ => by
    refine disjoint_left.2 ?_
    rintro _ ⟨p, hp, rfl⟩ ⟨x, hx, e⟩
    have h := (hnorm x hx).1
    rw [e, hEb, norm_smul, Real.norm_of_nonneg (by norm_num)] at h
    linarith [mem_closedBall_zero_iff.1 hp]
  have hqE : Disjoint E.surface.carrier (tubeMap T i ε '' thick) := by
    refine disjoint_left.2 ?_
    rintro _ hy ⟨x, hx, rfl⟩
    rw [hE.carrier_eq] at hy
    obtain ⟨_, _, _, ⟨a, ρ, hρ, c, hc, e'⟩, t, e⟩ := hy
    cases e'
    obtain ⟨-, -, h, -⟩ := eq_of_shellMap_eq T (lt_trans (by norm_num) (tubeCoords_fst hx).1)
      (lt_of_lt_of_le (by norm_num) hρ.1) e
    have him := congrArg Complex.im h
    rw [tubeCoords, tubeLinear_apply] at him
    have ha : a.point.im = 0 := by obtain ⟨j, y | y⟩ := a <;> simp [Strand.point]
    simp [constPath, ha] at him
    have h3 : |x 3| < 3 := abs_lt_of_sq_lt_sq (by
      have : x 1 ^ 2 + x 2 ^ 2 + x 3 ^ 2 < 9 := hx
      nlinarith [sq_nonneg (x 1), sq_nonneg (x 2)]) (by norm_num)
    have h5 : (2 : ℝ) < √5 := (Real.lt_sqrt (by norm_num)).2 (by norm_num)
    have h4 : ε * x 3 = -(2 * √5) := by
      have := FoldModel.fieldLength_pos.ne'
      field_simp at him
      rw [FoldModel.fieldLength] at him
      linarith
    have h6 := abs_lt.1 h3
    rcases hε with rfl | rfl <;> linarith
  -- the torus
  have h1 : (1 : ℝ) ∈ Icc (0 : ℝ) 1 := by simp
  obtain ⟨Z, hZ, -⟩ := ((isLoopFamily_pairLoop k i).isLoop 1 h1).exists_surface T i
  have hdb : ∀ j, EqOn (D.ball j).toFun (E.ball j).toFun (closedBall 0 1) := fun _ x _ =>
    (hDb x).trans (hEb x).symm
  have hDc : D.surface.carrier = E.surface.carrier ∪ Z.carrier := by
    rw [hD.carrier_eq, carrier_union, hE.carrier_eq, hZ.carrier_eq]
  have hDf : D.surface.frames = E.surface.frames ∪ Z.frames := by
    rw [hD.frames_eq, frames_union, hE.frames_eq, hZ.frames_eq]
  have hDn : D.surface.normal = E.surface.normal ∪ Z.normal := by
    rw [hD.normal_eq, normal_union, hE.normal_eq, hZ.normal_eq]
  have hZn := hZ.normal_eq.trans normal_round
  refine DirectSum.linearMap_ext F fun d => LinearMap.ext fun v => ?_
  simp only [LinearMap.comp_apply, DirectSum.lof_eq_of, Theory.totalMap_of, LinearMap.smul_apply]
  rcases hε with rfl | rfl
  · exact of_evaluate_torus hA hq hqb hqE hqi hdb
      ⟨by rw [hDc, hZ.carrier_eq, carrier_round], by rw [hDf, hZ.frames_eq, frames_round],
        by rw [hDn, hZn]⟩ _ _
  · have hZc := hZ.carrier_eq.trans (carrier_round (ε := -1))
    have hEZ : Disjoint E.surface.carrier Z.carrier := hqE.mono_right (by
      rw [hZc]
      rintro _ ⟨x, -, hx, rfl⟩
      refine mem_image_of_mem _ ?_
      show x 1 ^ 2 + x 2 ^ 2 + x 3 ^ 2 < 9
      rw [hx.1, hx.2]
      norm_num)
    obtain ⟨D', hb, hc, hf, hn, hiso⟩ := exists_opposite D
      E.surface.isClosed_carrier_and_boundary_subset.1 Z.isClosed_carrier_and_boundary_subset.1
      hEZ hDc (by
        refine Subset.trans (Eq.subset ?_) E.surface.isClosed_carrier_and_boundary_subset.2
        rw [D.boundary_eq', E.boundary_eq']
        exact congrArg _ (iUnion_congr fun j => image_congr fun p _ =>
          hdb j (sphere_subset_closedBall p.2)))
    rw [← A.evaluate_isotopic' D D' hiso]
    refine of_evaluate_torus hA hq hqb hqE hqi (fun j => hb ▸ hdb j)
      ⟨by rw [hc, hDc, hZc], by rw [hf, hDf, hZ.frames_eq, frames_round (ε := -1)], ?_⟩ _ _
    have hE' := fun v (hv : v ∈ E.surface.normal) => E.surface.proj_mem_carrier_of_mem_normal hv
    have hZ' := fun v (hv : v ∈ Z.normal) => Z.proj_mem_carrier_of_mem_normal hv
    let neg : TangentBundle (𝓡 4) Space → TangentBundle (𝓡 4) Space := fun v => ⟨v.proj, -v.2⟩
    have hneg : ∀ v, neg (neg v) = v := fun v =>
      Bundle.TotalSpace.ext rfl (heq_of_eq (neg_neg (v.2 : Space)))
    refine subset_antisymm (fun v hv => ?_) ?_
    · rcases (hn v).1 hv with ⟨h, hp⟩ | ⟨h, hp⟩
      · rcases hDn.subset h with h | h
        exacts [.inl h, absurd (hZ' v h) (disjoint_left.1 hEZ hp)]
      · rcases hDn.subset h with h | h
        · exact absurd hp (disjoint_left.1 hEZ (hE' (neg v) h))
        · obtain ⟨x, -, hx, e⟩ := hZn.subset h
          exact .inr ⟨x, (), hx, (pushNormal_opposite hx).trans ((congrArg neg e).trans (hneg v))⟩
    · rintro v (h | ⟨x, -, hx, rfl⟩)
      · exact (hn v).2 (.inl ⟨hDn.superset (.inl h), hE' v h⟩)
      · have h : neg (pushNormal (tubeMap T i (-1)) x) ∈ Z.normal :=
          hZn.superset ⟨x, (), hx, ((congrArg neg (pushNormal_opposite hx)).trans
            (hneg (pushNormal (tubeMap T i 1) x))).symm⟩
        exact (hn _).2 (.inr ⟨hDn.superset (.inr h), hZ' (neg _) h⟩)

/-- **The two halves of `⌣ ∘ ⌢`.**  The cobordism acts by the composite `b ∘ c` of two maps, and the
composite `c ∘ b` is multiplication by two. -/
theorem exists_factors_two (hA : A.HasUnlinkValues) (T : Knot.Tube L)
    (k : (Fin m → ℕ) × (Fin m → ℕ)) (i : Fin m) :
    ∃ (b : (⨁ d, A.space (cable T k) d) →ₗ[F] ⨁ d, A.space (cable T (addPair k i)) d)
      (c : (⨁ d, A.space (cable T (addPair k i)) d) →ₗ[F] ⨁ d, A.space (cable T k) d),
      (∃ E, IsCapCup T i E ∧ A.totalMap E = b ∘ₗ c) ∧ c ∘ₗ b = (2 : F) • LinearMap.id := by
  obtain ⟨b, c, hE, hbc⟩ := exists_factors k i T A
  refine ⟨b, c, hE, ?_⟩
  have hr : (1 / 2 : ℝ) ∈ Ioo (0 : ℝ) 1 := by norm_num
  obtain ⟨E, hEb, -, hES⟩ := exists_radial_hasShape T k hr
  have hfree : IsFree T i (1 / 2) (freePairs k i) (strands k (constPath k) (Icc (1 / 2) 1)) E := by
    refine ⟨hr, hEb, hES, ?_, ?_, isOpen_freePairs k i, fun p hp => hp.1, ?_⟩
    · rintro _ _ _ ⟨a, ρ, hρ, s, hs, e⟩
      cases e
      exact lt_of_lt_of_le (by norm_num) hρ.1
    · rintro _ _ _ ⟨a, ρ, hρ, s, hs, e⟩ h
      cases e
      simp [hs.ne', a.direction_ne_zero] at h
    · rintro _ _ ⟨a, ρ, hρ, s, hs, e⟩ hp
      obtain ⟨rfl, rfl, -⟩ : i = a.1 ∧ _ = (ρ, constPath k a ρ) ∧ _ := by
        simpa only [Prod.mk.injEq] using e
      exact hp.2 a rfl rfl
  have hloop := isLoopFamily_pairLoop k i
  obtain ⟨D₀, h₀b, h₀⟩ :=
    hfree.exists_loopDiagram (hloop.isLoop 0 (by simp)) (hloop.mem 0 (by simp))
  obtain ⟨D₁, h₁b, h₁⟩ :=
    hfree.exists_loopDiagram (hloop.isLoop 1 (by simp)) (hloop.mem 1 (by simp))
  rw [← hbc D₀ h₀b h₀, ← hfree.totalMap_eq_of_loopFamily A hloop D₀ D₁ h₀b h₁b h₀ h₁,
    totalMap_round hA hEb hES h₁b h₁, A.totalMap_eq_id hr E hEb hES]

end StatementNotions

end
