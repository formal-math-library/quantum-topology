/-
Small splicing widths are fine, locally uniformly in the system of tails.
-/
import Canon.Lemmas.RibbonGraph.Tail.Small
import Canon.Lemmas.RibbonGraph.Tail.CutDiagram

/-!
# Small splicing widths are fine

For a separated system of tails of a ribbon diagram all small splicing widths are fine, so that the
diagram can be cut along the tails (`RibbonGraphB.Diagram.TailSystem.exists_isFine`,
`RibbonGraphB.Diagram.TailSystem.eventually_exists_diagram`). For a family of systems of tails
whose continuations depend continuously on the parameter, the widths that are fine can be chosen
uniformly near every parameter at which the system is separated
(`RibbonGraphB.Diagram.TailSystem.eventually_isFine`), or more generally at which no
continuation passes through a point where a ribbon is attached to a coupon
(`RibbonGraphB.Diagram.TailSystem.eventually_isFine_of_cont_ne`), and uniformly on compact sets
of such parameters (`RibbonGraphB.Diagram.TailSystem.exists_forall_isFine_of_isCompact`).
-/

open CategoryTheory MonoidalCategory Set
open scoped ContDiff Topology

universe v u

noncomputable section

namespace RibbonGraphB

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [RightRigidCategory C]

namespace Diagram

variable {A B : Boundary C} {D : Diagram A B}

namespace TailSystem

variable {X : Type*} [TopologicalSpace X]

/-- A point above the bottom face that the continuation of a leg misses, from a given time on,
for one system of tails of a continuous family, stays at a definite distance from the
continuations of the leg for the nearby systems of the family. -/
theorem exists_le_dist_cont (τ : X → D.TailSystem) (x₀ : X) (ℓ : D.graph.Leg)
    (hc : ∀ t, ContinuousAt (fun z : X × ℝ => (τ z.1).cont ℓ z.2) (x₀, t))
    (hl : ContinuousAt (fun x => (τ x).lead ℓ) x₀) {p : ℝ × ℝ × ℝ} (hp : 0 < p.2.2) {a : ℝ}
    (h : ∀ t ∈ Icc a ((τ x₀).lead ℓ), (τ x₀).cont ℓ t ≠ p) :
    ∃ ε > 0, ∀ᶠ x in 𝓝 x₀, ∀ t ∈ Icc a ((τ x).lead ℓ), ε ≤ dist ((τ x).cont ℓ t) p := by
  have hK : IsCompact (Icc a ((τ x₀).lead ℓ + 1)) := isCompact_Icc
  have hne : ∀ t ∈ Icc a ((τ x₀).lead ℓ + 1), (τ x₀).cont ℓ t ≠ p := by
    intro t ht
    rcases le_or_gt t ((τ x₀).lead ℓ) with h1 | h1
    · exact h t ⟨ht.1, h1⟩
    · intro he
      have h2 : (τ x₀).legSpeed ℓ * (τ x₀).lead ℓ < (τ x₀).legSpeed ℓ * t :=
        mul_lt_mul_of_pos_left h1 ((τ x₀).legSpeed_pos ℓ)
      rw [(τ x₀).legSpeed_mul_lead] at h2
      have hm := ((τ x₀) ℓ.coupon).margin_pos
      rw [(τ x₀).cont_of_gt ℓ (by linarith)] at he
      have h3 : (τ x₀).legTime ℓ - (τ x₀).legSpeed ℓ * t = p.2.2 := congrArg (fun q => q.2.2) he
      linarith
  have hS : IsCompact ((τ x₀).cont ℓ '' Icc a ((τ x₀).lead ℓ + 1)) :=
    hK.image ((τ x₀).contDiff_cont ℓ).continuous
  have hpS : p ∉ (τ x₀).cont ℓ '' Icc a ((τ x₀).lead ℓ + 1) := fun ⟨t, ht, he⟩ => hne t ht he
  obtain ⟨ε, hε, hsub⟩ := Metric.isOpen_iff.1 hS.isClosed.isOpen_compl p hpS
  have hge : ∀ t ∈ Icc a ((τ x₀).lead ℓ + 1), ε ≤ dist ((τ x₀).cont ℓ t) p := by
    intro t ht
    by_contra hlt
    exact hsub (Metric.mem_ball.2 (not_le.1 hlt)) ⟨t, ht, rfl⟩
  refine ⟨ε / 2, by positivity, ?_⟩
  have h1 : ∀ᶠ x in 𝓝 x₀, ∀ t ∈ Icc a ((τ x₀).lead ℓ + 1),
      ε / 2 < dist ((τ x).cont ℓ t) p := by
    refine hK.eventually_forall_of_forall_eventually fun t ht => ?_
    have hcont : ContinuousAt (fun z : X × ℝ => dist ((τ z.1).cont ℓ z.2) p) (x₀, t) :=
      (hc t).dist continuousAt_const
    exact hcont.tendsto.eventually_const_lt (lt_of_lt_of_le (half_lt_self hε) (hge t ht))
  have h2 : ∀ᶠ x in 𝓝 x₀, (τ x).lead ℓ < (τ x₀).lead ℓ + 1 :=
    hl.tendsto.eventually_lt_const (lt_add_one _)
  filter_upwards [h1, h2] with x hx hx2 t ht
  exact (hx t ⟨ht.1, ht.2.trans hx2.le⟩).le

/-- For a family of systems of tails of a diagram whose continuations and their lengths depend
continuously on the parameter, the small splicing widths are fine, with one window, for all
parameters near a parameter at which no continuation passes, after its start, through a point
where a ribbon is attached to a coupon. The system at that parameter need not be separated. -/
theorem eventually_isFine_of_cont_ne (τ : X → D.TailSystem) (x₀ : X)
    (hjun : ∀ ℓ ℓ' : D.graph.Leg, ∀ t ∈ Ioc 0 ((τ x₀).lead ℓ'),
      (τ x₀).cont ℓ' t ≠ D.legPath ℓ 0)
    (hc : ∀ ℓ t, ContinuousAt (fun z : X × ℝ => (τ z.1).cont ℓ z.2) (x₀, t))
    (hl : ∀ ℓ, ContinuousAt (fun x => (τ x).lead ℓ) x₀) :
    ∃ η > 0, ∀ᶠ z in 𝓝 x₀ ×ˢ 𝓝[>] (0 : ℝ), (τ z.1).IsFine z.2 η := by
  choose η₀ hη₀ hη₀1 hη₀lead hloc using fun ℓ => (τ x₀).exists_window_local ℓ
  obtain ⟨η, hη, hη1, hηle⟩ : ∃ η > 0, η ≤ 1 ∧ ∀ ℓ, η ≤ η₀ ℓ := by
    rcases isEmpty_or_nonempty D.graph.Leg with hE | hN
    · exact ⟨1, one_pos, le_rfl, fun ℓ => isEmptyElim ℓ⟩
    · obtain ⟨ℓ₀, hℓ₀⟩ := Finite.exists_min η₀
      exact ⟨η₀ ℓ₀, hη₀ ℓ₀, hη₀1 ℓ₀, hℓ₀⟩
  refine ⟨η, hη, ?_⟩
  have hp : ∀ ℓ, 0 < (D.legPath ℓ 0).2.2 := fun ℓ => (D.legPath_zero_mem_openCube ℓ).2.1
  -- the arc of the splice of a leg misses the spliced curves of the other legs
  have hother : ∀ ℓ ℓ', ℓ ≠ ℓ' → ∀ᶠ z in 𝓝 x₀ ×ˢ 𝓝[>] (0 : ℝ), ∀ t ∈ Icc 0 (2 * z.2),
      ∀ t' ∈ Icc 0 ((τ z.1).lead ℓ'), (τ z.1).splice z.2 ℓ' t' ≠ (τ z.1).splice z.2 ℓ t := by
    intro ℓ ℓ' hne
    have hpp : D.legPath ℓ 0 ≠ D.legPath ℓ' 0 := by
      rw [D.legPath_zero, D.legPath_zero]
      intro h
      obtain ⟨h1, h2⟩ := D.strand_injective _ _ _ _ (level_mem_Icc _) (level_mem_Icc _) h
      rcases h2 with h2 | ⟨ha, -⟩
      · exact hne (D.graph.legEnd_injective (Prod.ext h1 (level_injective h2)))
      · rw [D.graph.annular_legEnd ℓ] at ha
        exact Bool.false_ne_true ha
    have hd : 0 < dist (D.legPath ℓ 0) (D.legPath ℓ' 0) := dist_pos.2 hpp
    have hmiss : ∀ t' ∈ Icc 0 ((τ x₀).lead ℓ'), (τ x₀).cont ℓ' t' ≠ D.legPath ℓ 0 := by
      intro t' ht' he
      rcases eq_or_lt_of_le ht'.1 with h0 | h0
      · rw [← h0, (τ x₀).cont_zero, ← D.legPath_zero] at he
        exact hpp he.symm
      · exact hjun ℓ ℓ' t' ⟨h0, ht'.2⟩ he
    obtain ⟨ε, hε, hev⟩ := exists_le_dist_cont τ x₀ ℓ' (hc ℓ') (hl ℓ') (hp ℓ) hmiss
    have hδ1 := (τ x₀).eventually_dist_splice_lt ℓ
      (lt_min hε (half_pos hd) : 0 < min ε (dist (D.legPath ℓ 0) (D.legPath ℓ' 0) / 2))
    have hδ2 := (τ x₀).eventually_dist_splice_lt ℓ' (half_pos hd)
    have hδ3 : ∀ᶠ δ in 𝓝[>] (0 : ℝ), 0 < δ := self_mem_nhdsWithin
    filter_upwards [hev.prod_inl _, (hδ1.and (hδ2.and hδ3)).prod_inr _]
      with z hz1 hz2 t ht t' ht' he
    obtain ⟨h1, h2, hδ0⟩ := hz2
    have hA := h1 (τ z.1) t ht
    rcases le_or_gt t' (2 * z.2) with hle | hgt
    · have hB := h2 (τ z.1) t' ⟨ht'.1, hle⟩
      rw [he] at hB
      have htri := dist_triangle_left (D.legPath ℓ 0) (D.legPath ℓ' 0)
        ((τ z.1).splice z.2 ℓ t)
      linarith [min_le_right ε (dist (D.legPath ℓ 0) (D.legPath ℓ' 0) / 2)]
    · rw [(τ z.1).splice_of_ge hδ0 ℓ' hgt.le] at he
      have h3 := hz1 t' ht'
      rw [he] at h3
      linarith [min_le_left ε (dist (D.legPath ℓ 0) (D.legPath ℓ' 0) / 2)]
  -- the arc of the splice of a leg misses the continuation of the leg after the window
  have hself : ∀ ℓ, ∀ᶠ z in 𝓝 x₀ ×ˢ 𝓝[>] (0 : ℝ), ∀ t ∈ Icc 0 (2 * z.2),
      ∀ t' ∈ Icc η ((τ z.1).lead ℓ), (τ z.1).splice z.2 ℓ t' ≠ (τ z.1).splice z.2 ℓ t := by
    intro ℓ
    have hmiss : ∀ t' ∈ Icc η ((τ x₀).lead ℓ), (τ x₀).cont ℓ t' ≠ D.legPath ℓ 0 :=
      fun t' ht' => hjun ℓ ℓ t' ⟨lt_of_lt_of_le hη ht'.1, ht'.2⟩
    obtain ⟨ε, hε, hev⟩ := exists_le_dist_cont τ x₀ ℓ (hc ℓ) (hl ℓ) (hp ℓ) hmiss
    have hδ1 := (τ x₀).eventually_dist_splice_lt ℓ hε
    have hδ3 : ∀ᶠ δ in 𝓝[>] (0 : ℝ), δ ∈ Ioc 0 (η / 3) := Ioc_mem_nhdsGT (by positivity)
    filter_upwards [hev.prod_inl _, (hδ1.and hδ3).prod_inr _] with z hz1 hz2 t ht t' ht' he
    obtain ⟨h1, hδ⟩ := hz2
    rw [(τ z.1).splice_of_ge hδ.1 ℓ (by linarith [hδ.2, ht'.1])] at he
    have hA := h1 (τ z.1) t ht
    have h3 := hz1 t' ht'
    rw [he] at h3
    linarith
  have hpos : ∀ᶠ z in 𝓝 x₀ ×ˢ 𝓝[>] (0 : ℝ), z.2 ∈ Ioc 0 (η / 3) :=
    (show ∀ᶠ δ in 𝓝[>] (0 : ℝ), δ ∈ Ioc 0 (η / 3) from
      Ioc_mem_nhdsGT (by positivity)).prod_inr _
  have hall_local := Filter.eventually_all.2 fun ℓ =>
    (hloc ℓ η hη (hηle ℓ)).prod_inr (𝓝 x₀)
  have hall_other : ∀ᶠ z in 𝓝 x₀ ×ˢ 𝓝[>] (0 : ℝ), ∀ ℓ ℓ', ℓ ≠ ℓ' → ∀ t ∈ Icc 0 (2 * z.2),
      ∀ t' ∈ Icc 0 ((τ z.1).lead ℓ'),
        (τ z.1).splice z.2 ℓ' t' ≠ (τ z.1).splice z.2 ℓ t := by
    rw [Filter.eventually_all]
    intro ℓ
    rw [Filter.eventually_all]
    intro ℓ'
    by_cases h : ℓ = ℓ'
    · exact Filter.Eventually.of_forall fun z hne => absurd h hne
    · exact (hother ℓ ℓ' h).mono fun z hz _ => hz
  have hall_self := Filter.eventually_all.2 hself
  filter_upwards [hpos, hall_local, hall_other, hall_self] with z hz hzl hzo hzs
  exact
    { pos := hz.1
      lt := by linarith [hz.2]
      le_one := hη1
      le_lead := fun ℓ => (hηle ℓ).trans (hη₀lead ℓ (τ z.1))
      mono := fun ℓ => (hzl ℓ (τ z.1)).1
      strand := fun ℓ => (hzl ℓ (τ z.1)).2.1
      other := hzo
      self := hzs
      frame := fun ℓ => (hzl ℓ (τ z.1)).2.2.1
      mem := fun ℓ => (hzl ℓ (τ z.1)).2.2.2 }

/-- For a family of systems of tails of a diagram whose continuations and their lengths depend
continuously on the parameter, the small splicing widths are fine, with one window, for all
parameters near a parameter at which the system is separated. -/
theorem eventually_isFine (τ : X → D.TailSystem) (x₀ : X) (hsep : (τ x₀).IsSeparated)
    (hc : ∀ ℓ t, ContinuousAt (fun z : X × ℝ => (τ z.1).cont ℓ z.2) (x₀, t))
    (hl : ∀ ℓ, ContinuousAt (fun x => (τ x).lead ℓ) x₀) :
    ∃ η > 0, ∀ᶠ z in 𝓝 x₀ ×ˢ 𝓝[>] (0 : ℝ), (τ z.1).IsFine z.2 η :=
  eventually_isFine_of_cont_ne τ x₀ (fun ℓ ℓ' _ ht he =>
    (τ x₀).cont_ne_strand hsep ℓ' ht _ (level_mem_Icc _) (he.trans (D.legPath_zero ℓ))) hc hl

/-- On a compact set of parameters of a family of systems of tails whose continuations and
their lengths depend continuously on the parameter, and none of whose continuations passes,
after its start, through a point where a ribbon is attached to a coupon, all splicing widths
below one bound are fine. -/
theorem exists_forall_isFine_of_isCompact (τ : X → D.TailSystem) {Z : Set X} (hZ : IsCompact Z)
    (hjun : ∀ x ∈ Z, ∀ ℓ ℓ' : D.graph.Leg, ∀ t ∈ Ioc 0 ((τ x).lead ℓ'),
      (τ x).cont ℓ' t ≠ D.legPath ℓ 0)
    (hc : ∀ x ∈ Z, ∀ ℓ t, ContinuousAt (fun z : X × ℝ => (τ z.1).cont ℓ z.2) (x, t))
    (hl : ∀ x ∈ Z, ∀ ℓ, ContinuousAt (fun x => (τ x).lead ℓ) x) :
    ∃ δ₁ > 0, ∀ x ∈ Z, ∀ δ ∈ Ioc 0 δ₁, ∃ η, (τ x).IsFine δ η := by
  refine hZ.induction_on (p := fun S => ∃ δ₁ > 0, ∀ x ∈ S, ∀ δ ∈ Ioc 0 δ₁, ∃ η, (τ x).IsFine δ η)
    ⟨1, one_pos, fun x hx => absurd hx (notMem_empty x)⟩ ?_ ?_ ?_
  · rintro S T hST ⟨δ₁, hδ₁, h⟩
    exact ⟨δ₁, hδ₁, fun x hx => h x (hST hx)⟩
  · rintro S T ⟨δ₁, hδ₁, h⟩ ⟨δ₂, hδ₂, h'⟩
    refine ⟨min δ₁ δ₂, lt_min hδ₁ hδ₂, fun x hx δ hδ => ?_⟩
    rcases hx with hx | hx
    · exact h x hx δ ⟨hδ.1, hδ.2.trans (min_le_left _ _)⟩
    · exact h' x hx δ ⟨hδ.1, hδ.2.trans (min_le_right _ _)⟩
  · intro x hx
    obtain ⟨η, -, hfine⟩ := eventually_isFine_of_cont_ne τ x (hjun x hx) (hc x hx) (hl x hx)
    obtain ⟨pa, hpa, pb, hpb, hab⟩ := Filter.eventually_prod_iff.1 hfine
    obtain ⟨δ₁, hδ₁, hsub⟩ := mem_nhdsGT_iff_exists_Ioc_subset.1 hpb
    exact ⟨{y | pa y}, mem_nhdsWithin_of_mem_nhds hpa, δ₁, hδ₁,
      fun y hy δ hδ => ⟨η, hab hy (hsub hδ)⟩⟩

variable {τ : D.TailSystem}

/-- For a separated system of tails all small splicing widths are fine. -/
theorem exists_isFine (hτ : τ.IsSeparated) : ∃ η > 0, ∀ᶠ δ in 𝓝[>] (0 : ℝ), τ.IsFine δ η := by
  obtain ⟨η, hη, h⟩ := eventually_isFine (fun _ : Unit => τ) () hτ
    (fun ℓ t => ((τ.contDiff_cont ℓ).continuous.comp continuous_snd).continuousAt)
    (fun ℓ => continuousAt_const)
  refine ⟨η, hη, ?_⟩
  obtain ⟨pa, hpa, pb, hpb, hab⟩ := Filter.eventually_prod_iff.1 h
  exact hpb.mono fun δ hδ => hab hpa.self_of_nhds hδ

/-- A diagram can be cut along a separated system of tails with every small splicing width: the cut
ribbons are the ribbons of a diagram without coupons whose bottom consists of the bottom of the
diagram and of the feet of the tails. -/
theorem eventually_exists_diagram (hτ : τ.IsSeparated) :
    ∀ᶠ δ in 𝓝[>] (0 : ℝ), ∃ E : Diagram (τ.bottom hτ) B,
      E.HasStrands D.graph.cut (τ.cutStrand δ) (τ.cutFraming δ) := by
  obtain ⟨η, -, h⟩ := exists_isFine hτ
  exact h.mono fun δ hf =>
    ⟨τ.cutDiagram hτ hf (τ.bottom hτ) rfl, hasStrands_cutDiagram hτ hf _ rfl⟩

end TailSystem

end Diagram

end RibbonGraphB

end
