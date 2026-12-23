import Canon.Other.Proofs.Lemmas.Knot.Reidemeister.Events
import Canon.Other.Proofs.Lemmas.Knot.Reidemeister.Steps
import Canon.Other.Proofs.Lemmas.Knot.Reidemeister.Triangle
import Mathlib.Analysis.Calculus.Deriv.Slope

/-!
# A triple point of a moving link

At the time of a triple point the two crossings on each of its three strands change places, and
nothing else changes. The codes on the two sides in time differ by one third Reidemeister move.
-/

noncomputable section

open Set Filter Topology

namespace Canon

/-- Numbers of one sign and size less than one have the same whole part. -/
lemma floor_eq_floor_of_mul_pos {x y : ℝ} (hx : |x| < 1) (hy : |y| < 1) (h : 0 < x * y) :
    ⌊x⌋ = ⌊y⌋ := by
  rw [abs_lt] at hx hy
  rcases pos_and_pos_or_neg_and_neg_of_mul_pos h with ⟨h₁, h₂⟩ | ⟨h₁, h₂⟩
  · rw [Int.floor_eq_zero_iff.2 ⟨h₁.le, hx.2⟩, Int.floor_eq_zero_iff.2 ⟨h₂.le, hy.2⟩]
  · rw [show ⌊x⌋ = -1 from Int.floor_eq_iff.2 ⟨by push_cast; linarith, by push_cast; linarith⟩,
      show ⌊y⌋ = -1 from Int.floor_eq_iff.2 ⟨by push_cast; linarith, by push_cast; linarith⟩]

/-- If `u * a = w * b`, the sign of `w` is fixed by those of `u`, `a` and `b`. -/
lemma decide_pos_of_mul_eq {u w a b : ℝ} (h : u * a = w * b) (hu : u ≠ 0) (ha : a ≠ 0)
    (hb : b ≠ 0) : decide (0 < w) = ((decide (0 < u) == decide (0 < a)) == decide (0 < b)) := by
  rcases lt_or_gt_of_ne hu with hu | hu <;> rcases lt_or_gt_of_ne ha with ha | ha <;>
    rcases lt_or_gt_of_ne hb with hb | hb <;>
    simp only [hu, ha, hb, hu.not_gt, ha.not_gt, hb.not_gt, decide_true, decide_false] <;>
    simp <;> nlinarith

/-- A function with a simple zero has the sign of its tangent near the zero. -/
lemma eventually_mul_pos_of_hasDerivAt {f : ℝ → ℝ} {k t : ℝ} (hf : HasDerivAt f k t)
    (h₀ : f t = 0) (hk : k ≠ 0) : ∀ᶠ x in 𝓝 t, x ≠ t → 0 < k * (x - t) * f x := by
  have h : ∀ᶠ x in 𝓝[≠] t, 0 < k * slope f t x :=
    ((hasDerivAt_iff_tendsto_slope.1 hf).const_mul k).eventually (lt_mem_nhds (mul_self_pos.2 hk))
  filter_upwards [eventually_nhdsWithin_iff.1 h] with x hx hne
  have hne' : x - t ≠ 0 := sub_ne_zero.2 hne
  have : k * (x - t) * f x = k * slope f t x * ((x - t) * (x - t)) := by
    rw [slope_def_field, h₀]
    field_simp
    ring
  rw [this]
  exact mul_pos (hx hne) (mul_self_pos.2 hne')

namespace LinkDiagram

lemma triangleVisits_map {α β : Type*} [DecidableEq α] [DecidableEq β] (e : α ≃ β) (a₁ a₂ a₃ : α)
    (x : α × Bool) : Prod.map e id (triangleVisits a₁ a₂ a₃ x) =
      triangleVisits (e a₁) (e a₂) (e a₃) (Prod.map e id x) := by
  have h := fun y z w => (e.injective.prodMap (Function.injective_id (α := Bool))).swap_apply y z w
  simp [triangleVisits, ← h]

lemma triangleVisits_triangleVisits {α : Type*} [DecidableEq α] {a₁ a₂ a₃ : α} (h₁₂ : a₁ ≠ a₂)
    (h₂₃ : a₂ ≠ a₃) (h₁₃ : a₁ ≠ a₃) (x : α × Bool) :
    triangleVisits a₁ a₂ a₃ (triangleVisits a₁ a₂ a₃ x) = x := by
  obtain ⟨r₁, r₂, r₃, r₄, r₅, r₆, r₇⟩ := triangleVisits_apply h₁₂ h₂₃ h₁₃
  obtain ⟨d, b⟩ := x
  by_cases hd : d = a₁ ∨ d = a₂ ∨ d = a₃
  · rcases hd with rfl | rfl | rfl <;> cases b <;> simp only [r₁, r₂, r₃, r₄, r₅, r₆]
  · simp only [not_or] at hd
    simp only [r₇ (d, b) hd.1 hd.2.1 hd.2.2]

end LinkDiagram

namespace LinkDiagram

/-- If on the three strands of a triangle the visits change places in pairs and otherwise keep
their order, then one code slid across that triangle is the other. -/
theorem exists_triangleSlide_of_adjacent {C ι I I' : Type*} [DecidableEq C] {D D' : LinkDiagram}
    {P : C × Bool → I × ℝ} {P' : C × Bool → I' × ℝ} {e : Fin D.numCrossings ≃ C}
    {e' : Fin D'.numCrossings ≃ C} {p : C → Bool} (he : D.FollowsOrder (P ∘ Prod.map e id))
    (he' : D'.FollowsOrder (P' ∘ Prod.map e' id)) (hpe : ∀ c, D.isPositive c = p (e c))
    (hsign' : ∀ c, D'.isPositive (e.trans e'.symm c) = D.isPositive c) (κ : I ≃ ι) (κ' : I' ≃ ι)
    (hcomp : ∀ x, κ' (P' x).1 = κ (P x).1)
    {c₁ c₂ c₃ : C} (h₁₂ : c₁ ≠ c₂) (h₂₃ : c₂ ≠ c₃) (h₁₃ : c₁ ≠ c₃)
    (htwin : ∀ x, triangleVisits c₁ c₂ c₃ x ≠ x →
      (P (triangleVisits c₁ c₂ c₃ x)).1 = (P x).1)
    (hnext : ∀ x, triangleVisits c₁ c₂ c₃ x ≠ x → (P x).2 < (P (triangleVisits c₁ c₂ c₃ x)).2 →
      ∀ z, (P z).1 = (P x).1 → z ≠ triangleVisits c₁ c₂ c₃ x →
        circleGap (P x).2 (P (triangleVisits c₁ c₂ c₃ x)).2 < circleGap (P x).2 (P z).2)
    (hfloor : ∀ x y, (P x).1 = (P y).1 → x ≠ y → ⌊(P y).2 - (P x).2⌋ =
      ⌊(P' (triangleVisits c₁ c₂ c₃ y)).2 - (P' (triangleVisits c₁ c₂ c₃ x)).2⌋)
    (hM : decide ((P (c₁, false)).2 < (P (c₃, true)).2) =
      ((decide ((P (c₁, true)).2 < (P (c₂, true)).2) == p c₂) == p c₃))
    (hB : decide ((P (c₂, false)).2 < (P (c₃, false)).2) =
      (decide ((P (c₁, true)).2 < (P (c₂, true)).2) == (p c₁ == p c₃))) :
    ∃ (a b c : Fin D.numCrossings) (s t u : Fin 4), D.IsTriangle a b c s t u ∧
      (a = e.symm c₁ ∨ a = e.symm c₂) ∧ (b = e.symm c₁ ∨ b = e.symm c₂) ∧ c = e.symm c₃ ∧
      ∀ w, Prod.map (e.trans e'.symm) id (D.triangleSlide a b c s t u (D.edge w)) =
        D'.edge (Prod.map (e.trans e'.symm) id (D.triangleSlide a b c s t u w)) := by
  set π := triangleVisits c₁ c₂ c₃
  obtain ⟨r₁, r₂, r₃, r₄, r₅, r₆, r₇⟩ := triangleVisits_apply h₁₂ h₂₃ h₁₃
  have hππ : ∀ x, π (π x) = x := triangleVisits_triangleVisits h₁₂ h₂₃ h₁₃
  have hcomp' : ∀ x, κ' (P' (π x)).1 = κ (P x).1 := fun x => by
    rw [hcomp]
    by_cases hx : π x = x
    · rw [hx]
    · rw [htwin x hx]
  let E := Prod.map e.symm (id : Bool → Bool)
  have hEe : ∀ x, P (Prod.map e id (E x)) = P x := fun x => by simp [E, Prod.map]
  have hside : ∀ x, π x ≠ x → D.IsSide (E x) (E (π x)) (decide ((P x).2 < (P (π x)).2)) := by
    intro x hx
    have hEz : ∀ z y, z ≠ E y → Prod.map e id z ≠ y := fun z y hz h => hz (by
      rw [← h]
      simp [E, Prod.map])
    have h := he.isSide_of_next (x := E x) (y := E (π x))
      (by simpa only [Function.comp_apply, hEe] using htwin x hx)
      (fun h => hx ((e.symm.injective.prodMap Function.injective_id) h).symm)
      (fun hlt z hz hzy => by
        simp only [Function.comp_apply, hEe] at hlt hz ⊢
        exact hnext x hx hlt _ hz (hEz z _ hzy))
      fun hlt z hz hzy => by
        simp only [Function.comp_apply, hEe] at hlt hz ⊢
        have := hnext (π x) (by rw [hππ]; exact Ne.symm hx) (by rwa [hππ]) _ hz
        rw [hππ] at this
        exact this (hEz z _ hzy)
    simpa only [Function.comp_apply, hEe] using h
  have h1 : π (c₁, true) ≠ (c₁, true) := by simp [π, r₁, h₁₂.symm]
  have h2 : π (c₁, false) ≠ (c₁, false) := by simp [π, r₃]
  have h3 : π (c₂, false) ≠ (c₂, false) := by simp [π, r₅, h₂₃.symm]
  have hbeq : ∀ o s : Bool, ((o == s) == s) = o := by decide
  refine exists_triangleSlide_of_keepsOrder (e := e.trans e'.symm) he he' hsign' (a₁ := e.symm c₁)
    (a₂ := e.symm c₂) (a₃ := e.symm c₃) (by simpa using h₁₂) (by simpa using h₂₃)
    (by simpa using h₁₃) (decide ((P (c₁, true)).2 < (P (c₂, true)).2) == p c₂) ?_ ?_ ?_ ?_
  · have h := hside _ h1
    simp only [π, r₁, E, Prod.map, id_eq] at h
    simpa only [hpe, Equiv.apply_symm_apply, hbeq] using h
  · have h := hside _ h2
    simp only [π, r₃, E, Prod.map, id_eq, hM] at h
    simpa [hpe] using h
  · have h := hside _ h3
    simp only [π, r₅, E, Prod.map, id_eq, hB] at h
    simpa only [hpe, Equiv.apply_symm_apply, hbeq] using h
  · have hconj : ∀ x, Prod.map e' id ((Prod.map (e.trans e'.symm) id ∘
        triangleVisits (e.symm c₁) (e.symm c₂) (e.symm c₃)) x) = π (Prod.map e id x) := fun x => by
      have h := triangleVisits_map e (e.symm c₁) (e.symm c₂) (e.symm c₃) x
      simp only [Equiv.apply_symm_apply] at h
      rw [← h]
      simp [Prod.map]
    refine keepsOrder_of_floor he he' (((e.trans e'.symm).injective.prodMap
      Function.injective_id).comp (Equiv.injective _)) (fun x y => ?_) fun x y hxy hne' => ?_
    · simp only [Function.comp_apply] at hconj ⊢
      rw [hconj, hconj, ← κ.apply_eq_iff_eq, ← hcomp', ← hcomp', κ'.apply_eq_iff_eq]
    · simp only [Function.comp_apply] at hconj hxy ⊢
      rw [hconj, hconj]
      exact hfloor _ _ hxy fun h => hne' ((e.injective.prodMap Function.injective_id) h)

end LinkDiagram

namespace MarkedCode

open LinkDiagram

/-- If on the three strands of a triangle the visits change places in pairs and otherwise keep
their order, the marked codes differ by a third move. -/
theorem isMoveThree_of_triangle {C ι K : Type*} [DecidableEq C] {free : K} {L L' : Link}
    {X Y : MarkedCode K} {μ : Fin L.numComponents × ℝ → K} {μ' : Fin L'.numComponents × ℝ → K}
    (hX : X.IsProjectionOf L μ) (hY : Y.IsProjectionOf L' μ')
    (hμ : ∀ p q, SameParam p q → μ p = μ q) (hμ' : ∀ p q, SameParam p q → μ' p = μ' q)
    {P : C × Bool → Fin L.numComponents × ℝ} {P' : C × Bool → Fin L'.numComponents × ℝ}
    (hP : L.IsCrossingList P) (hP' : L'.IsCrossingList P') (κ : Fin L.numComponents ≃ ι)
    (κ' : Fin L'.numComponents ≃ ι) (hcomp : ∀ x, κ' (P' x).1 = κ (P x).1)
    {c₁ c₂ c₃ : C} (h₁₂ : c₁ ≠ c₂) (h₂₃ : c₂ ≠ c₃) (h₁₃ : c₁ ≠ c₃) {p : C → Bool}
    (hp : ∀ c, p c = true ↔ 0 < Link.planeCross (deriv (L.shadow (P (c, true)).1) (P (c, true)).2)
      (deriv (L.shadow (P (c, false)).1) (P (c, false)).2))
    (hp' : ∀ c, p c = true ↔
      0 < Link.planeCross (deriv (L'.shadow (P' (c, true)).1) (P' (c, true)).2)
        (deriv (L'.shadow (P' (c, false)).1) (P' (c, false)).2))
    (htwin : ∀ x, triangleVisits c₁ c₂ c₃ x ≠ x →
      (P (triangleVisits c₁ c₂ c₃ x)).1 = (P x).1)
    (hnext : ∀ x, triangleVisits c₁ c₂ c₃ x ≠ x → (P x).2 < (P (triangleVisits c₁ c₂ c₃ x)).2 →
      ∀ z, (P z).1 = (P x).1 → z ≠ triangleVisits c₁ c₂ c₃ x →
        circleGap (P x).2 (P (triangleVisits c₁ c₂ c₃ x)).2 < circleGap (P x).2 (P z).2)
    (hfloor : ∀ x y, (P x).1 = (P y).1 → x ≠ y → ⌊(P y).2 - (P x).2⌋ =
      ⌊(P' (triangleVisits c₁ c₂ c₃ y)).2 - (P' (triangleVisits c₁ c₂ c₃ x)).2⌋)
    (hM : decide ((P (c₁, false)).2 < (P (c₃, true)).2) =
      ((decide ((P (c₁, true)).2 < (P (c₂, true)).2) == p c₂) == p c₃))
    (hB : decide ((P (c₂, false)).2 < (P (c₃, false)).2) =
      (decide ((P (c₁, true)).2 < (P (c₂, true)).2) == (p c₁ == p c₃)))
    (hmark : ∀ c, μ' (P' (c, false)) = μ (P (c, false)))
    (hfree : μ (P (c₁, false)) = free ∧ μ (P (c₂, false)) = free ∧ μ (P (c₃, false)) = free) :
    X.IsMoveThree Y free := by
  obtain ⟨D, m⟩ := X
  obtain ⟨D', m'⟩ := Y
  obtain ⟨e, he, hcount, hes, hem⟩ := hX.exists_equiv hμ hP
  obtain ⟨e', he', hcount', hes', hem'⟩ := hY.exists_equiv hμ' hP'
  dsimp only at e e' he he' hcount hcount' hes hes' hem hem' ⊢
  have hsign' : ∀ c, D'.isPositive (e.trans e'.symm c) = D.isPositive c := fun c => by
    rw [Bool.eq_iff_iff, hes', hes, ← hp, ← hp']
    simp
  obtain ⟨a, b, c, s, t, u, htri, ha, hb, hc, hslide⟩ := exists_triangleSlide_of_adjacent he he'
    (fun c => Bool.eq_iff_iff.2 ((hes c).trans (hp _).symm)) hsign' κ κ' hcomp h₁₂ h₂₃ h₁₃ htwin
    hnext hfloor hM hB
  have h12 : ∀ d, d = e.symm c₁ ∨ d = e.symm c₂ → m d = free := by
    rintro d (rfl | rfl) <;> rw [hem, Equiv.apply_symm_apply]
    exacts [hfree.1, hfree.2.1]
  refine ⟨?_, a, b, c, s, t, u, e.trans e'.symm, htri, hsign', fun d => ?_,
    ⟨h12 a ha, h12 b hb, ?_⟩, hslide⟩
  · show D'.numFreeCircles = D.numFreeCircles
    rw [hcount, hcount']
    refine Nat.card_congr (Equiv.subtypeEquiv (κ'.trans κ.symm) fun i => ?_)
    refine forall_congr' fun x => not_congr ?_
    rw [← κ'.apply_eq_iff_eq, hcomp, Equiv.trans_apply, Equiv.eq_symm_apply]
  · show m' _ = m d
    rw [hem', hem, ← hmark]
    simp
  · show m c = free
    rw [hc, hem, Equiv.apply_symm_apply]
    exact hfree.2.2

end MarkedCode

namespace CurveFamily

variable {F : CurveFamily} {τ₀ : ℝ}

lemma partialTime_eq_of_sameParam {p q : Fin F.numComponents × ℝ} (h : SameParam p q) (τ : ℝ) :
    partialTime (F.plane q.1) (τ, q.2) = partialTime (F.plane p.1) (τ, p.2) := by
  obtain ⟨i, s⟩ := p
  obtain ⟨j, t⟩ := q
  obtain ⟨h₁, k, hk⟩ := h
  simp only at h₁ hk
  subst h₁ hk
  have h := fderiv_eq_of_translate (f := F.plane i) (v := (0, (k : ℝ)))
    (fun q => by
      rw [show q + (0, (k : ℝ)) = (q.1, q.2 + k) by ext <;> simp]
      exact F.plane_add_int i q.1 q.2 k) (τ, s)
  simp only [Prod.mk_add_mk, add_zero] at h
  rw [partialTime, partialTime, h]

/-- The parameters of a followed crossing move so that their points move with one velocity. -/
theorem IsTracking.velocity_eq {C : Type*} {P : ℝ → C × Bool → Fin F.numComponents × ℝ}
    (h : F.IsTracking τ₀ P) (c : C) :
    let v := fun x => partialTime (F.plane (P τ₀ x).1) (τ₀, (P τ₀ x).2) +
      deriv (fun τ => (P τ x).2) τ₀ • partialParam (F.plane (P τ₀ x).1) (τ₀, (P τ₀ x).2)
    v (c, true) = v (c, false) := by
  have hd : ∀ x, HasDerivAt (fun τ => F.plane (P τ₀ x).1 (τ, (P τ x).2))
      (partialTime (F.plane (P τ₀ x).1) (τ₀, (P τ₀ x).2) +
        deriv (fun τ => (P τ x).2) τ₀ • partialParam (F.plane (P τ₀ x).1) (τ₀, (P τ₀ x).2)) τ₀ :=
    fun x => hasDerivAt_along (h.differentiableAt x).hasDerivAt
      ((F.contDiff_plane _).differentiable (by simp) _)
  refine (hd (c, true)).unique ((hd (c, false)).congr_of_eventuallyEq ?_)
  filter_upwards [h.meet c] with τ hτ
  simpa only [h.comp τ] using hτ

variable {a b c : Fin F.numComponents × ℝ}

/-- The meetings at the time of a triple point and the three among them at that point. -/
theorem IsTripleAt.exists_list (h : F.IsTripleAt τ₀ a b c) (hτ₀ : τ₀ ∈ Icc (0 : ℝ) 1) :
    ∃ (C : Type) (_ : Fintype C) (_ : DecidableEq C)
      (P₀ : C × Bool → Fin F.numComponents × ℝ) (c₁ c₂ c₃ : C),
      (c₁ ≠ c₂ ∧ c₂ ≠ c₃ ∧ c₁ ≠ c₃) ∧
      (∀ d, F.plane (P₀ (d, true)).1 (τ₀, (P₀ (d, true)).2) =
        F.plane (P₀ (d, false)).1 (τ₀, (P₀ (d, false)).2)) ∧
      (∀ d, F.height (P₀ (d, false)).1 (τ₀, (P₀ (d, false)).2) <
        F.height (P₀ (d, true)).1 (τ₀, (P₀ (d, true)).2)) ∧
      (∀ d, F.cross τ₀ (P₀ (d, true)) (P₀ (d, false)) ≠ 0) ∧
      (∀ p q, F.IsMeeting τ₀ p q →
        ∃ d β, SameParam (P₀ (d, β)) p ∧ SameParam (P₀ (d, !β)) q) ∧
      (∀ x, P₀ (LinkDiagram.triangleVisits c₁ c₂ c₃ x) = P₀ x) ∧
      (∀ x y, SameParam (P₀ x) (P₀ y) → y = x ∨ y = LinkDiagram.triangleVisits c₁ c₂ c₃ x) ∧
      SameParam (P₀ (c₁, true)) a ∧ SameParam (P₀ (c₁, false)) b ∧
      SameParam (P₀ (c₂, false)) c := by
  classical
  obtain ⟨C, _, P₀, hmem, hmeet, hlt, hcross, hlist, hpair⟩ :=
    exists_transversal_list hτ₀ fun i j s _ t _ heq => by
      by_cases hst : SameParam (i, s) (j, t)
      · exact Or.inl ⟨hst, h.immersed i s⟩
      · exact Or.inr (Or.inl (h.cross_ne _ _ ⟨heq, hst⟩))
  have heq : ∀ x y, SameParam (P₀ x) (P₀ y) → P₀ x = P₀ y := fun x y hxy =>
    (F.link hτ₀).eq_of_sameParam_of_mem (hmem x) (hmem y) hxy
  have hab := h.isMeeting_top_middle
  have hac := h.isMeeting_top_bottom
  have hbc := h.isMeeting_middle_bottom
  -- the crossing of two branches, the first one higher
  have hget : ∀ p q, F.IsMeeting τ₀ p q → F.height q.1 (τ₀, q.2) < F.height p.1 (τ₀, p.2) →
      ∃ d, SameParam (P₀ (d, true)) p ∧ SameParam (P₀ (d, false)) q := fun p q hm hz => by
    obtain ⟨d, β, h₁, h₂⟩ := hlist p q hm (h.cross_ne p q hm)
    cases β
    · simp only [Bool.not_false] at h₂
      have := hlt d
      rw [← height_eq_of_sameParam h₁, ← height_eq_of_sameParam h₂] at this
      exact absurd this hz.not_gt
    · exact ⟨d, h₁, h₂⟩
  obtain ⟨c₁, hT₁, hM₁⟩ := hget a b hab h.middle_lt_top
  obtain ⟨c₂, hT₂, hB₂⟩ := hget a c hac (h.bottom_lt_middle.trans h.middle_lt_top)
  obtain ⟨c₃, hM₃, hB₃⟩ := hget b c hbc h.bottom_lt_middle
  have hA := heq _ _ (hT₂.trans hT₁.symm)
  have hB := heq _ _ (hM₃.trans hM₁.symm)
  have hC := heq _ _ (hB₃.trans hB₂.symm)
  have hAB : P₀ (c₁, true) ≠ P₀ (c₁, false) := fun e => hab.2 (hT₁.symm.trans (e ▸ hM₁))
  have hAC : P₀ (c₁, true) ≠ P₀ (c₂, false) := fun e => hac.2 (hT₁.symm.trans (e ▸ hB₂))
  have hBC : P₀ (c₁, false) ≠ P₀ (c₂, false) := fun e => hbc.2 (hM₁.symm.trans (e ▸ hB₂))
  have h₁₂ : c₁ ≠ c₂ := fun e => hBC (by rw [e])
  have h₂₃ : c₂ ≠ c₃ := fun e => hAB (by rw [← hA, e, hB])
  have h₁₃ : c₁ ≠ c₃ := fun e => hBC (by rw [← hC, ← e])
  obtain ⟨r₁, r₂, r₃, r₄, r₅, r₆, r₇⟩ := LinkDiagram.triangleVisits_apply h₁₂ h₂₃ h₁₃
  -- every branch through the point is one of the three
  have hbranch : ∀ x, F.plane (P₀ x).1 (τ₀, (P₀ x).2) = F.plane a.1 (τ₀, a.2) →
      P₀ x = P₀ (c₁, true) ∨ P₀ x = P₀ (c₁, false) ∨ P₀ x = P₀ (c₂, false) := fun x hx => by
    by_cases hax : SameParam a (P₀ x)
    · exact Or.inl (heq _ _ (hax.symm.trans hT₁.symm))
    · rcases h.sameParam_of_isMeeting _ ⟨hx.symm, hax⟩ with hs | hs
      · exact Or.inr (Or.inl (heq _ _ (hs.symm.trans hM₁.symm)))
      · exact Or.inr (Or.inr (heq _ _ (hs.symm.trans hB₂.symm)))
  have hzA := h.middle_lt_top
  have hzB := h.bottom_lt_middle
  rw [height_eq_of_sameParam hM₁, height_eq_of_sameParam hT₁] at hzA
  rw [height_eq_of_sameParam hB₂, height_eq_of_sameParam hM₁] at hzB
  have hthree : ∀ d, F.plane (P₀ (d, true)).1 (τ₀, (P₀ (d, true)).2) = F.plane a.1 (τ₀, a.2) →
      d = c₁ ∨ d = c₂ ∨ d = c₃ := fun d hd => by
    have hz := hlt d
    rcases hbranch _ hd with e | e | e <;>
      rcases hbranch _ ((hmeet d).symm.trans hd) with e' | e' | e' <;>
      rw [e, e'] at hz
    all_goals first
      | exact Or.inl (hpair d c₁ e e')
      | exact Or.inr (Or.inl (hpair d c₂ (e.trans hA.symm) e'))
      | exact Or.inr (Or.inr (hpair d c₃ (e.trans hB.symm) (e'.trans hC.symm)))
      | exact absurd hz (by linarith)
  refine ⟨C, ‹_›, inferInstance, P₀, c₁, c₂, c₃, ⟨h₁₂, h₂₃, h₁₃⟩, hmeet, hlt, hcross,
    fun p q hm => hlist p q hm (h.cross_ne p q hm), ?_, ?_, hT₁, hM₁, hB₂⟩
  · rintro ⟨d, β⟩
    by_cases hd : d = c₁ ∨ d = c₂ ∨ d = c₃
    · rcases hd with rfl | rfl | rfl <;> cases β <;> simp only [r₁, r₂, r₃, r₄, r₅, r₆, hA, hB, hC]
    · simp only [not_or] at hd
      rw [r₇ _ hd.1 hd.2.1 hd.2.2]
  · rintro ⟨d, β⟩ ⟨d', β'⟩ hs
    have e := heq _ _ hs
    have hm : ∀ d β, F.IsMeeting τ₀ (P₀ (d, β)) (P₀ (d, !β)) := fun d β => by
      have h₀ : F.IsMeeting τ₀ (P₀ (d, true)) (P₀ (d, false)) :=
        ⟨hmeet d, fun h => (hlt d).ne (height_eq_of_sameParam h τ₀)⟩
      cases β
      exacts [h₀.symm, h₀]
    by_cases hoth : SameParam (P₀ (d, !β)) (P₀ (d', !β'))
    · have e' := heq _ _ hoth
      have := hlt d
      cases β <;> cases β' <;> simp only [Bool.not_false, Bool.not_true] at e' <;>
        first
          | exact Or.inl (by rw [hpair d d' e' e])
          | exact Or.inl (by rw [hpair d d' e e'])
          | (rw [e, e'] at this; exact absurd this (hlt d').not_gt)
    · have hP : F.plane (P₀ (d, β)).1 (τ₀, (P₀ (d, β)).2) = F.plane a.1 (τ₀, a.2) := by
        rcases h.sameParam _ _ _ (hm d β) (e ▸ hm d' β') hoth with hs' | hs' | hs'
        · exact plane_eq_of_sameParam hs' τ₀
        · exact (plane_eq_of_sameParam hs' τ₀).trans hab.1.symm
        · exact (plane_eq_of_sameParam hs' τ₀).trans hac.1.symm
      have hd : d = c₁ ∨ d = c₂ ∨ d = c₃ := hthree d (by
        cases β
        exacts [(hmeet d).trans hP, hP])
      have hd' : d' = c₁ ∨ d' = c₂ ∨ d' = c₃ := hthree d' (by
        rw [e] at hP
        cases β'
        exacts [(hmeet d').trans hP, hP])
      rcases hd with rfl | rfl | rfl <;> rcases hd' with rfl | rfl | rfl <;>
        cases β <;> cases β' <;> first
          | exact Or.inl rfl
          | (right; simp only [r₁, r₂, r₃, r₄, r₅, r₆]; done)
          | (try simp only [hA, hB, hC] at e
             first
               | exact absurd e hAB
               | exact absurd e.symm hAB
               | exact absurd e hAC
               | exact absurd e.symm hAC
               | exact absurd e hBC
               | exact absurd e.symm hBC)

/-- On each strand the two crossings move apart with nonzero speed, and the three speeds are tied
by the cross products of the velocities. -/
theorem IsTripleAt.speed_relations (h : F.IsTripleAt τ₀ a b c) {C : Type*}
    {P : ℝ → C × Bool → Fin F.numComponents × ℝ} (htrack : F.IsTracking τ₀ P) {c₁ c₂ c₃ : C}
    (hA : P τ₀ (c₂, true) = P τ₀ (c₁, true)) (hB : P τ₀ (c₃, true) = P τ₀ (c₁, false))
    (hC : P τ₀ (c₃, false) = P τ₀ (c₂, false)) (hsa : SameParam (P τ₀ (c₁, true)) a)
    (hsb : SameParam (P τ₀ (c₁, false)) b) (hsc : SameParam (P τ₀ (c₂, false)) c) :
    let s := fun x => deriv (fun τ => (P τ x).2) τ₀
    let κ := fun d => F.cross τ₀ (P τ₀ (d, true)) (P τ₀ (d, false))
    s (c₂, true) - s (c₁, true) ≠ 0 ∧
      (s (c₂, true) - s (c₁, true)) * κ c₂ = (s (c₃, true) - s (c₁, false)) * κ c₃ ∧
      (s (c₂, true) - s (c₁, true)) * κ c₁ = (s (c₃, false) - s (c₂, false)) * κ c₃ := by
  intro s κ
  have e₁ := htrack.velocity_eq c₁
  have e₂ := htrack.velocity_eq c₂
  have e₃ := htrack.velocity_eq c₃
  simp only [hA, hB, hC] at e₁ e₂ e₃
  have hspeed : deriv (fun τ => (P τ (c₂, true)).2) τ₀ ≠
      deriv (fun τ => (P τ (c₁, true)).2) τ₀ := fun heq => by
    rw [heq] at e₂
    refine h.speed_ne ⟨deriv (fun τ => (P τ (c₁, true)).2) τ₀,
      deriv (fun τ => (P τ (c₁, false)).2) τ₀, deriv (fun τ => (P τ (c₂, false)).2) τ₀, ?_⟩
    rw [partialTime_eq_of_sameParam hsa, partialTime_eq_of_sameParam hsb,
      partialTime_eq_of_sameParam hsc, partialParam_eq_of_sameParam hsa,
      partialParam_eq_of_sameParam hsb, partialParam_eq_of_sameParam hsc]
    exact ⟨e₁, e₂⟩
  simp only [Prod.ext_iff, Prod.fst_add, Prod.snd_add, Prod.smul_fst, Prod.smul_snd,
    smul_eq_mul] at e₁ e₂ e₃
  refine ⟨sub_ne_zero.2 hspeed, ?_, ?_⟩
  · simp only [s, κ, cross, Link.planeCross, hA, hB, hC]
    linear_combination
      (e₂.1 - e₁.1 - e₃.1) *
        (partialParam (F.plane (P τ₀ (c₂, false)).1) (τ₀, (P τ₀ (c₂, false)).2)).2 -
      (e₂.2 - e₁.2 - e₃.2) *
        (partialParam (F.plane (P τ₀ (c₂, false)).1) (τ₀, (P τ₀ (c₂, false)).2)).1
  · simp only [s, κ, cross, Link.planeCross, hB, hC]
    linear_combination
      (e₂.1 - e₁.1 - e₃.1) *
        (partialParam (F.plane (P τ₀ (c₁, false)).1) (τ₀, (P τ₀ (c₁, false)).2)).2 -
      (e₂.2 - e₁.2 - e₃.2) *
        (partialParam (F.plane (P τ₀ (c₁, false)).1) (τ₀, (P τ₀ (c₁, false)).2)).1

/-- Near a triple point the crossings can be followed. At the other nearby times they are all the
crossings; on each of the three strands two of them follow each other directly, in an order that
the signs tie, and their order changes with the side in time. -/
theorem IsTripleAt.exists_slide (h : F.IsTripleAt τ₀ a b c) (hτ₀ : τ₀ ∈ Icc (0 : ℝ) 1) :
    ∃ (C : Type) (_ : Fintype C) (_ : DecidableEq C)
      (P : ℝ → C × Bool → Fin F.numComponents × ℝ) (c₁ c₂ c₃ : C),
      let π := LinkDiagram.triangleVisits c₁ c₂ c₃
      (c₁ ≠ c₂ ∧ c₂ ≠ c₃ ∧ c₁ ≠ c₃) ∧ F.IsTracking τ₀ P ∧ (∀ x, P τ₀ (π x) = P τ₀ x) ∧
      (∀ x y, SameParam (P τ₀ x) (P τ₀ y) → y = x ∨ y = π x) ∧
      (∀ p q, F.IsMeeting τ₀ p q →
        ∃ d β, SameParam (P τ₀ (d, β)) p ∧ SameParam (P τ₀ (d, !β)) q) ∧
      (SameParam (P τ₀ (c₁, true)) a ∧ SameParam (P τ₀ (c₁, false)) b ∧
        SameParam (P τ₀ (c₂, false)) c) ∧
      ∃ G ∈ 𝓝 τ₀,
        (∀ τ ∈ G, τ ≠ τ₀ → ∀ hτ : τ ∈ Icc (0 : ℝ) 1,
          (F.link hτ).IsCrossingList (P τ) ∧ (F.link hτ).IsGeneric) ∧
        (∀ τ ∈ G, τ ≠ τ₀ → let p := fun d => decide (0 < F.cross τ (P τ (d, true)) (P τ (d, false)))
          (∀ x, π x ≠ x → (P τ x).2 < (P τ (π x)).2 → IsNextVisit (P τ) x (π x)) ∧
          decide ((P τ (c₁, false)).2 < (P τ (c₃, true)).2) =
            ((decide ((P τ (c₁, true)).2 < (P τ (c₂, true)).2) == p c₂) == p c₃) ∧
          decide ((P τ (c₂, false)).2 < (P τ (c₃, false)).2) =
            (decide ((P τ (c₁, true)).2 < (P τ (c₂, true)).2) == (p c₁ == p c₃))) ∧
        (∀ τ ∈ G, ∀ d, 0 < F.cross τ (P τ (d, true)) (P τ (d, false)) ↔
          0 < F.cross τ₀ (P τ₀ (d, true)) (P τ₀ (d, false))) ∧
        ∀ τ ∈ G, ∀ τ' ∈ G, τ ≠ τ₀ → τ' ≠ τ₀ → ∀ x y, (P τ x).1 = (P τ y).1 → x ≠ y →
          (0 < (τ - τ₀) * (τ' - τ₀) →
            ⌊(P τ y).2 - (P τ x).2⌋ = ⌊(P τ' y).2 - (P τ' x).2⌋) ∧
          ((τ - τ₀) * (τ' - τ₀) < 0 →
            ⌊(P τ y).2 - (P τ x).2⌋ = ⌊(P τ' (π y)).2 - (P τ' (π x)).2⌋) := by
  obtain ⟨C, _, _, P₀, c₁, c₂, c₃, ⟨h₁₂, h₂₃, h₁₃⟩, hmeet, hlt, hcross, hlist, hπ₀, hsplit, hsa,
    hsb, hsc⟩ := h.exists_list hτ₀
  obtain ⟨r₁, r₂, r₃, r₄, r₅, r₆, r₇⟩ := LinkDiagram.triangleVisits_apply h₁₂ h₂₃ h₁₃
  set π := LinkDiagram.triangleVisits c₁ c₂ c₃
  obtain ⟨P, hP, htrack⟩ := F.exists_isTracking τ₀ P₀ hmeet hlt hcross
  subst hP
  let k : C × Bool → ℝ := fun x =>
    deriv (fun τ => (P τ (π x)).2) τ₀ - deriv (fun τ => (P τ x).2) τ₀
  set kT := k (c₁, true)
  set kM := k (c₁, false)
  set kB := k (c₂, false)
  set c₁₂ := F.cross τ₀ (P τ₀ (c₁, true)) (P τ₀ (c₁, false))
  set c₁₃ := F.cross τ₀ (P τ₀ (c₂, true)) (P τ₀ (c₂, false))
  set c₂₃ := F.cross τ₀ (P τ₀ (c₃, true)) (P τ₀ (c₃, false))
  have hA : P τ₀ (c₂, true) = P τ₀ (c₁, true) := by rw [← hπ₀ (c₁, true), r₁]
  have hB : P τ₀ (c₃, true) = P τ₀ (c₁, false) := by rw [← hπ₀ (c₁, false), r₃]
  have hC : P τ₀ (c₃, false) = P τ₀ (c₂, false) := by rw [← hπ₀ (c₂, false), r₅]
  obtain ⟨hkne, hrelM, hrelB⟩ : kT ≠ 0 ∧ kT * c₁₃ = kM * c₂₃ ∧ kT * c₁₂ = kB * c₂₃ := by
    simpa only [kT, kM, kB, k, r₁, r₃, r₅] using h.speed_relations htrack hA hB hC hsa hsb hsc
  have hkMne : kM ≠ 0 := left_ne_zero_of_mul (hrelM ▸ mul_ne_zero hkne (hcross c₂))
  have hkBne : kB ≠ 0 := left_ne_zero_of_mul (hrelB ▸ mul_ne_zero hkne (hcross c₁))
  have hππ : ∀ x, π (π x) = x := LinkDiagram.triangleVisits_triangleVisits h₁₂ h₂₃ h₁₃
  have hk : ∀ x, π x ≠ x → k x ≠ 0 := by
    have hneg : ∀ x, k (π x) = -k x := fun x => by simp only [k, hππ, neg_sub]
    rintro ⟨d, β⟩ hx
    by_cases hd : d = c₁ ∨ d = c₂ ∨ d = c₃
    · rcases hd with rfl | rfl | rfl <;> cases β
      · exact hkMne
      · exact hkne
      · exact hkBne
      · rw [← r₁, hneg]; exact neg_ne_zero.2 hkne
      · rw [← r₅, hneg]; exact neg_ne_zero.2 hkBne
      · rw [← r₃, hneg]; exact neg_ne_zero.2 hkMne
    · simp only [not_or] at hd
      exact absurd (r₇ _ hd.1 hd.2.1 hd.2.2) hx
  -- the differences of the parameters on each strand
  have hnear : ∀ᶠ τ in 𝓝 τ₀, ∀ x, π x ≠ x → |(P τ (π x)).2 - (P τ x).2| < 1 ∧
      (τ ≠ τ₀ → 0 < k x * (τ - τ₀) * ((P τ (π x)).2 - (P τ x).2)) := by
    refine eventually_all.2 fun x => ?_
    by_cases hx : π x = x
    · exact Eventually.of_forall fun τ h' => absurd hx h'
    have hd : HasDerivAt (fun τ => (P τ (π x)).2 - (P τ x).2) (k x) τ₀ :=
      (htrack.differentiableAt (π x)).hasDerivAt.sub (htrack.differentiableAt x).hasDerivAt
    have h₀ : (P τ₀ (π x)).2 - (P τ₀ x).2 = 0 := by rw [hπ₀, sub_self]
    filter_upwards [hd.continuousAt.abs.eventually
        (gt_mem_nhds (show |(P τ₀ (π x)).2 - (P τ₀ x).2| < 1 by rw [h₀]; simp)),
      eventually_mul_pos_of_hasDerivAt hd h₀ (hk x hx)] with τ h₁ h₂ _
    exact ⟨h₁, h₂⟩
  have hcov := htrack.eventually_covered (fun _ _ _ => False) (fun _ _ _ _ _ _ _ h => h)
    fun i j s _ t _ heq => by
      by_cases hs : SameParam (i, s) (j, t)
      · exact Or.inl ⟨hs, h.immersed i s⟩
      · exact Or.inr (Or.inl (hlist _ _ ⟨heq, hs⟩))
  have himm := eventually_immersed (F := F) (τ₀ := τ₀) (Q := fun _ => True) fun i t _ =>
    ((contDiff_partialParam (F.contDiff_plane i)).continuous.continuousAt.eventually_ne
      (h.immersed i t)).mono fun z hz _ => hz
  obtain ⟨G, hGnhds, hG⟩ := eventually_iff_exists_mem.1
    (htrack.eventually_crossing.and (htrack.eventually_floor_eq.and (hcov.and (himm.and hnear))))
  -- two visits of one component are twins or apart
  have hpairs : ∀ x y, (P τ₀ x).1 = (P τ₀ y).1 → x ≠ y →
      (¬ ∃ m : ℤ, (P τ₀ y).2 - (P τ₀ x).2 = m) ∨ π x ≠ x ∧ y = π x := by
    intro x y hxy hne
    by_cases hm : ∃ m : ℤ, (P τ₀ y).2 - (P τ₀ x).2 = m
    · obtain ⟨m, hm⟩ := hm
      obtain rfl | rfl := hsplit x y ⟨hxy, m, by linarith⟩
      exacts [absurd rfl hne, Or.inr ⟨fun e => hne e.symm, rfl⟩]
    · exact Or.inl hm
  have hsmall : ∀ {d : ℝ}, |d| < 1 → d ≠ 0 → ¬ ∃ m : ℤ, d = m := by
    rintro d hd hne ⟨m, rfl⟩
    rw [← Int.cast_abs, ← Int.cast_one, Int.cast_lt] at hd
    exact hne (by simp [Int.abs_lt_one_iff.1 hd])
  have hcl : ∀ τ ∈ G, ∀ hτ : τ ∈ Icc (0 : ℝ) 1, τ ≠ τ₀ → (F.link hτ).IsCrossingList (P τ) := by
    intro τ hτG hτ hne
    obtain ⟨hcr, hfl, hco, -, hnr⟩ := hG τ hτG
    refine isCrossingList hτ (fun d => (hcr d).1) (fun d => (hcr d).2.1) ?_
      fun p q hm hz => (hco p q hm hz).resolve_right id
    rintro x y ⟨h₁, m, hm⟩
    by_contra hxy
    rw [htrack.comp, htrack.comp τ y] at h₁
    rcases hpairs x y h₁ hxy with hn | ⟨hx, rfl⟩
    · exact (hfl x y hn).1 ⟨m, by linarith⟩
    · exact hsmall (hnr x hx).1 (right_ne_zero_of_mul ((hnr x hx).2 hne).ne') ⟨m, by linarith⟩
  have hsign : ∀ σ ∈ G, ∀ d, 0 < F.cross σ (P σ (d, true)) (P σ (d, false)) ↔
      0 < F.cross τ₀ (P τ₀ (d, true)) (P τ₀ (d, false)) := fun σ hσ d =>
    pos_iff_pos_of_mul_pos ((hG σ hσ).1 d).2.2 (mul_self_pos.2 (hcross d))
  refine ⟨C, ‹_›, inferInstance, P, c₁, c₂, c₃, ⟨h₁₂, h₂₃, h₁₃⟩, htrack, hπ₀, hsplit,
    hlist, ⟨hsa, hsb, hsc⟩, G, hGnhds, fun τ hτG hne hτ => ⟨hcl τ hτG hτ hne,
      isGeneric_link hτ (hcl τ hτG hτ hne) ((hG τ hτG).2.2.2.1 trivial)
        fun d => left_ne_zero_of_mul ((hG τ hτG).1 d).2.2.ne'⟩,
    fun τ hτG hne => ?_, hsign, fun τ hτG τ' hτG' hne hne' => ?_⟩
  swap
  · obtain ⟨-, hfl, -, -, hnr⟩ := hG τ hτG
    obtain ⟨-, hfl', -, -, hnr'⟩ := hG τ' hτG'
    intro x y hxy hxy'
    rw [htrack.comp, htrack.comp τ y] at hxy
    rcases hpairs x y hxy hxy' with hn | ⟨hx, rfl⟩
    · have hn' : ¬ ∃ m : ℤ, (P τ₀ (π y)).2 - (P τ₀ (π x)).2 = m := by rwa [hπ₀, hπ₀]
      refine ⟨fun _ => by rw [(hfl x y hn).2, (hfl' x y hn).2], fun _ => ?_⟩
      rw [(hfl x y hn).2, (hfl' _ _ hn').2, hπ₀, hπ₀]
    · obtain ⟨hd, hs⟩ := hnr x hx
      obtain ⟨hd', hs'⟩ := hnr' x hx
      have hp := mul_pos (hs hne) (hs' hne')
      have hkk := mul_self_pos.2 (hk x hx)
      refine ⟨fun hside => floor_eq_floor_of_mul_pos hd hd' (pos_of_mul_pos_right ?_
        (mul_pos hkk hside).le), fun hside => ?_⟩
      · linarith
      · rw [hππ]
        refine floor_eq_floor_of_mul_pos hd (by rwa [abs_sub_comm]) (pos_of_mul_pos_right
          (a := k x * k x * -((τ - τ₀) * (τ' - τ₀))) ?_ (mul_pos hkk (neg_pos.2 hside)).le)
        linarith
  obtain ⟨-, hfl, -, -, hnr⟩ := hG τ hτG
  have hcompτ : ∀ σ x, (P σ x).1 = (P τ₀ x).1 := htrack.comp
  refine ⟨fun x hx hpos => ⟨by rw [hcompτ, hcompτ τ x, hπ₀], fun z hz hzx => ?_⟩, ?_, ?_⟩
  · obtain ⟨hd, -⟩ := hnr x hx
    have hb : ¬ ∃ m : ℤ, (P τ x).2 = (P τ (π x)).2 + m := fun ⟨m, hm⟩ =>
      hsmall hd (sub_pos.2 hpos).ne' ⟨-m, by push_cast; linarith⟩
    by_cases hzx' : z = x
    · rw [hzx', circleGap_self]
      exact circleGap_lt_one hb
    rw [hcompτ, hcompτ τ x] at hz
    obtain hn | ⟨-, rfl⟩ := hpairs x z hz.symm (Ne.symm hzx')
    swap
    · exact absurd rfl hzx
    have hn' : ¬ ∃ m : ℤ, (P τ₀ (π x)).2 - (P τ₀ z).2 = m := fun ⟨m, hm⟩ => hn ⟨-m, by
      rw [hπ₀] at hm
      push_cast
      linarith⟩
    rw [circleGap_lt_iff hb fun ⟨m, hm⟩ => (hfl x z hn).1 ⟨-m, by push_cast; linarith⟩,
      (hfl x z hn).2, (hfl z (π x) hn').2, hπ₀]
    rw [abs_lt] at hd
    rw [show ⌊(P τ (π x)).2 - (P τ x).2⌋ = 0 from Int.floor_eq_zero_iff.2 ⟨by linarith, hd.2⟩,
      ← neg_sub (P τ₀ z).2, Int.floor_neg, (Int.ceil_eq_floor_add_one_iff_notMem _).2 ?_]
    · omega
    · rintro ⟨m, hm⟩
      exact hn ⟨m, hm.symm⟩
  all_goals
    have hlt' : ∀ x, π x ≠ x →
        decide ((P τ x).2 < (P τ (π x)).2) = decide (0 < (τ - τ₀) * k x) := fun x hx => by
      have := (hnr x hx).2 hne
      rw [decide_eq_decide]
      exact ⟨fun h => by
          rw [mul_comm]; exact pos_of_mul_pos_left this (sub_pos.2 h).le,
        fun h => sub_pos.1 (pos_of_mul_pos_right this (by rw [mul_comm]; exact h.le))⟩
    have hu := mul_ne_zero (sub_ne_zero.2 hne) hkne
    have ht := hlt' (c₁, true) (by simp [r₁, h₁₂.symm])
    rw [r₁] at ht
    rw [ht]
    beta_reduce
  · have hm := hlt' (c₁, false) (by simp [r₃])
    rw [r₃] at hm
    rw [hm, decide_eq_decide.2 (hsign τ hτG c₂), decide_eq_decide.2 (hsign τ hτG c₃)]
    exact decide_pos_of_mul_eq (by linear_combination (τ - τ₀) * hrelM) hu (hcross c₂) (hcross c₃)
  · have hb := hlt' (c₂, false) (by simp [r₅, h₂₃.symm])
    rw [r₅] at hb
    rw [hb, decide_eq_decide.2 (hsign τ hτG c₁), decide_eq_decide.2 (hsign τ hτG c₃),
      decide_pos_of_mul_eq (u := (τ - τ₀) * kT) (by linear_combination (τ - τ₀) * hrelB) hu
      (hcross c₁) (hcross c₃)]
    exact (by decide : ∀ o s s' : Bool, ((o == s) == s') = (o == (s == s'))) _ _ _

/-- The times near a triple point are joined by steps, if its two lower branches
have the free mark. -/
theorem IsTripleAt.isJoinedAt {K : Type*} {μ : Fin F.numComponents × ℝ → K} {free : K}
    (hτ₀ : τ₀ ∈ Ioo (0 : ℝ) 1) (h : F.IsTripleAt τ₀ a b c) (hμ : F.IsMarking μ)
    (hfb : μ b = free) (hfc : μ c = free) : F.IsJoinedAt μ free τ₀ := by
  have hI₀ : τ₀ ∈ Icc (0 : ℝ) 1 := Ioo_subset_Icc_self hτ₀
  obtain ⟨C, _, _, P, c₁, c₂, c₃, hc, htrack, hπ₀, -, -, ⟨-, hsb, hsc⟩, G, hGnhds, hlist, hshape,
    hsign, hfloor⟩ := h.exists_slide hI₀
  obtain ⟨G', hGnhds', hmk⟩ :=
    eventually_iff_exists_mem.1 (htrack.eventually_mark_eq hμ hI₀)
  refine ⟨G ∩ G', inter_mem hGnhds hGnhds', fun τ hτG hτ hne => (hlist τ hτG.1 hne hτ).2, ?_⟩
  rintro τ ⟨hτG, hτG₁⟩ τ' ⟨hτG', hτG₁'⟩ hτ hτ' hg hg'
  have hgen₀ : ∀ {σ : ℝ} {hσ : σ ∈ Icc (0 : ℝ) 1}, (F.link hσ).IsGeneric → σ ≠ τ₀ := by
    rintro σ hσ hgen rfl
    rcases hgen.sameParam_or ((link_shadow_eq_iff hσ a b).2 h.isMeeting_top_middle.1)
      ((link_shadow_eq_iff hσ a c).2 h.isMeeting_top_bottom.1) with hs | hs | hs
    exacts [h.isMeeting_top_middle.2 hs, h.isMeeting_top_bottom.2 hs,
      h.isMeeting_middle_bottom.2 hs]
  have hne := hgen₀ hg
  have hne' := hgen₀ hg'
  obtain ⟨hnext, hM, hB⟩ := hshape τ hτG hne
  have hcomp : ∀ x, (P τ' x).1 = (P τ x).1 := fun x => by rw [htrack.comp, htrack.comp τ]
  have hsig : ∀ d, 0 < F.cross τ (P τ (d, true)) (P τ (d, false)) ↔
      0 < F.cross τ' (P τ' (d, true)) (P τ' (d, false)) := fun d =>
    (hsign τ hτG d).trans (hsign τ' hτG' d).symm
  have hmark : ∀ d, μ (P τ' (d, false)) = μ (P τ (d, false)) := fun d =>
    (hmk τ' hτG₁' d).trans (hmk τ hτG₁ d).symm
  have hfree : ∀ d (p : Fin F.numComponents × ℝ), SameParam (P τ₀ (d, false)) p →
      μ (P τ (d, false)) = μ p := fun d p hp => (hmk τ hτG₁ d).trans (hμ.invariant _ _ hp)
  have hC : SameParam (P τ₀ (c₃, false)) c := by
    rw [← hπ₀ (c₃, false), (LinkDiagram.triangleVisits_apply hc.1 hc.2.1 hc.2.2).2.2.2.2.2.1]
    exact hsc
  rcases (mul_ne_zero (sub_ne_zero.2 hne) (sub_ne_zero.2 hne')).lt_or_gt with hside | hside
  · exact .rel _ _ ⟨hτ, hτ', hg, hg', Or.inr (Or.inr (Or.inr ⟨C, inferInstance, P τ, P τ',
      c₁, c₂, c₃, (hlist τ hτG hne hτ).1, (hlist τ' hτG' hne' hτ').1,
      ⟨fun x => by rw [htrack.comp, htrack.comp τ, hπ₀], hsig, hmark,
        fun x y hxy hxy' => (hfloor τ hτG τ' hτG' hne hne' x y hxy hxy').2 hside⟩,
      hc, hcomp, hnext, hM, hB, (hfree c₁ b hsb).trans hfb, (hfree c₂ c hsc).trans hfc,
      (hfree c₃ c hC).trans hfc⟩))⟩
  · exact .rel _ _ ⟨hτ, hτ', hg, hg', Or.inl ⟨C, P τ, P τ', (hlist τ hτG hne hτ).1,
      (hlist τ' hτG' hne' hτ').1, ⟨hcomp, hsig, hmark,
        fun x y hxy hxy' => (hfloor τ hτG τ' hτG' hne hne' x y hxy hxy').1 hside⟩⟩⟩

end CurveFamily

end Canon
