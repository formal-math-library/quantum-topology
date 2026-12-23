import Canon.Other.Proofs.Knot.Cobordism.Collared
import Canon.Other.Proofs.Lemmas.Knot.Cobordism.Orientation
import Canon.Other.Proofs.Lemmas.Knot.Cobordism.Product
import Mathlib.Analysis.Normed.Operator.NormedSpace
import Mathlib.Analysis.SpecialFunctions.SmoothTransition

/-!
# Collars of a cobordism

Where a cobordism covers a cylinder on a link its tangent planes are those of the cylinder, and
its orientation is that of the cylinder as soon as it is so at one time. A collared cobordism
therefore has an orienting form that is the form of the product near both ends.
-/

noncomputable section

open Set Filter
open scoped Topology ContDiff

namespace Canon.LinkCobordism

open Product (form form_apply)

/-- The tangent span does not see the set away from the point. -/
theorem tangentSpan_congr {A B : Set SpaceTime} {p : SpaceTime} (h : 𝓝[A] p = 𝓝[B] p) :
    tangentSpan A p = tangentSpan B p := by
  rw [tangentSpan, tangentSpan, tangentConeAt_congr h]

/-- Sets that agree on an open set have the same tangent spans there. -/
theorem tangentSpan_congr_open {A B U : Set SpaceTime} {p : SpaceTime} (hU : IsOpen U)
    (hp : p ∈ U) (h : A ∩ U = B ∩ U) : tangentSpan A p = tangentSpan B p :=
  tangentSpan_congr (by
    rw [nhdsWithin_restrict A hp hU, h, ← nhdsWithin_restrict B hp hU])

/-- The tangent vectors of the product are those whose horizontal part is along the link. -/
theorem mem_tangentSpan_product_iff {L : Link} {p u : SpaceTime}
    (hp : p ∈ L.image ×ˢ Icc (0 : ℝ) 1) :
    u ∈ tangentSpan (L.image ×ˢ Icc (0 : ℝ) 1) p ↔ ∃ a : ℝ, u.1 = a • L.velocityAt p.1 := by
  refine ⟨Product.exists_eq_smul L hp, ?_⟩
  rintro ⟨a, ha⟩
  obtain ⟨i, s, hs⟩ := L.exists_eq_curve hp.1
  have h1 : ((0 : EuclideanSpace ℝ (Fin 3)), (1 : ℝ)) ∈
      tangentSpan (L.image ×ˢ Icc (0 : ℝ) 1) p :=
    mem_tangentSpan_of_hasDerivWithinAt (γ := fun r => (p.1, r)) (A := Icc 0 1)
      ((hasDerivAt_const p.2 p.1).prodMk (hasDerivAt_id p.2)).hasDerivWithinAt
      (uniqueDiffOn_Icc one_pos p.2 hp.2).accPt fun r hr => ⟨hp.1, hr⟩
  have h2 : (L.velocityAt p.1, (0 : ℝ)) ∈ tangentSpan (L.image ×ˢ Icc (0 : ℝ) 1) p := by
    rw [← hs, L.velocityAt_curve, show p = (L.curve i s, p.2) from Prod.ext hs.symm rfl]
    exact mem_tangentSpan_of_eventually (γ := fun r => (L.curve i r, p.2))
      ((((L.smooth i).differentiable (by simp)) s).hasDerivAt.prodMk (hasDerivAt_const s p.2))
      (Eventually.of_forall fun r => ⟨L.mem_image_curve i r, hp.2⟩)
  rw [show u = a • (L.velocityAt p.1, (0 : ℝ)) +
      u.2 • ((0 : EuclideanSpace ℝ (Fin 3)), (1 : ℝ)) from Prod.ext (by simp [ha]) (by simp)]
  exact add_mem (Submodule.smul_mem _ _ h2) (Submodule.smul_mem _ _ h1)

variable {L₀ L₁ : Link} (S : LinkCobordism L₀ L₁)

/-- At time `t` the cobordism is the product of the link `L` with time, orientation included. -/
structure IsProductAt (L : Link) (t : ℝ) : Prop where
  mem_iff : ∀ x, (x, t) ∈ S.carrier ↔ x ∈ L.image
  mem_span_iff : ∀ x ∈ L.image, ∀ u : SpaceTime,
    u ∈ tangentSpan S.carrier (x, t) ↔ ∃ a : ℝ, u.1 = a • L.velocityAt x
  pos_iff : ∀ x u v, S.IsPositiveFrame (x, t) u v ↔ x ∈ L.image ∧
    u ∈ tangentSpan S.carrier (x, t) ∧ v ∈ tangentSpan S.carrier (x, t) ∧ 0 < form L (x, t) u v

/-- Where a cobordism covers the cylinder on `L` near a stretch of time over a point, it is
oriented there as the cylinder as soon as its positive frames at one of these times are so. -/
theorem isPositiveFrame_iff_of_cylinder {L : Link} {W : Set SpaceTime} (hW : IsOpen W)
    (hmem : S.carrier ∩ W = L.image ×ˢ Icc (0 : ℝ) 1 ∩ W) {I : Set ℝ} (hI : IsPreconnected I)
    {x : EuclideanSpace ℝ (Fin 3)} (hIW : ∀ τ ∈ I, (x, τ) ∈ W ∧ τ ∈ Icc (0 : ℝ) 1)
    {t₀ : ℝ} (ht₀ : t₀ ∈ I) (hstart : ∀ i s, L.curve i s = x →
      ∃ w : SpaceTime, 0 < w.2 ∧ S.IsPositiveFrame (x, t₀) w (deriv (L.curve i) s, 0))
    {t : ℝ} (ht : t ∈ I) (u v : SpaceTime) :
    S.IsPositiveFrame (x, t) u v ↔ Product.IsPositive L (x, t) u v := by
  obtain ⟨f, hc, halt, hnd, hiff⟩ := S.exists_form
  have hspanEq : ∀ r ∈ I, tangentSpan S.carrier (x, r) =
      tangentSpan (L.image ×ˢ Icc (0 : ℝ) 1) (x, r) := fun r hr =>
    tangentSpan_congr_open hW (hIW r hr).1 hmem
  have hcar : ∀ r ∈ I, ((x, r) ∈ S.carrier ↔ x ∈ L.image) := fun r hr => by
    have := Set.ext_iff.1 hmem (x, r)
    simpa only [mem_inter_iff, mem_prod, (hIW r hr).1, (hIW r hr).2, and_true] using this
  rw [hiff, Product.IsPositive, hspanEq t ht, hcar t ht, mem_prod]
  simp only [(hIW t ht).2, and_true]
  refine and_congr_right fun hx => and_congr_right fun hu => and_congr_right fun hv => ?_
  have hspan : ∀ r ∈ I, ∀ u : SpaceTime,
      u ∈ tangentSpan S.carrier (x, r) ↔ ∃ a : ℝ, u.1 = a • L.velocityAt x := fun r hr u =>
    hspanEq r hr ▸ mem_tangentSpan_product_iff (show (x, r) ∈ _ ×ˢ _ from ⟨hx, (hIW r hr).2⟩)
  let e : SpaceTime := (0, 1)
  let w : SpaceTime := (L.velocityAt x, 0)
  have hsplit : ∀ r ∈ I, ∀ u v : SpaceTime, ∀ a b : ℝ,
      u.1 = a • L.velocityAt x → v.1 = b • L.velocityAt x →
      f (x, r) u v = (u.2 * b - v.2 * a) * f (x, r) e w ∧
      form L (x, r) u v = (u.2 * b - v.2 * a) * inner ℝ (L.velocityAt x) (L.velocityAt x) := by
    intro r hr u v a b ha hb
    have hp : (x, r) ∈ S.carrier := (hcar r hr).2 hx
    constructor
    · rw [show u = a • w + u.2 • e from Prod.ext (by simp [w, e, ha]) (by simp [w, e]),
        show v = b • w + v.2 • e from Prod.ext (by simp [w, e, hb]) (by simp [w, e])]
      have h3 := halt _ hp (w + e)
      simp only [map_add, add_apply, halt _ hp w, halt _ hp e] at h3
      simp only [map_add, map_smul, add_apply, smul_apply,
        smul_eq_mul, halt _ hp w, halt _ hp e]
      rw [show (b • w + v.2 • e : SpaceTime).2 = v.2 by simp [w, e],
        show (a • w + u.2 • e : SpaceTime).2 = u.2 by simp [w, e]]
      linear_combination (a * v.2) * h3
    · rw [form_apply, ha, hb, inner_smul_right, inner_smul_right]
      ring
  obtain ⟨i, s, hs⟩ := L.exists_eq_curve hx
  have hne : ∀ r ∈ I, f (x, r) e w ≠ 0 := fun r hr => by
    refine hnd _ ((hcar r hr).2 hx) e ((hspan r hr e).2 ⟨0, by simp [e]⟩) w
      ((hspan r hr _).2 ⟨1, by simp [w]⟩) ?_
    rw [LinearIndependent.pair_iff]
    intro a b hab
    have h2 := congrArg Prod.snd hab
    simp [e, w] at h2
    have h1 := congrArg Prod.fst hab
    simp [e, w] at h1
    exact ⟨h2, h1.resolve_right (by
      rw [← hs, L.velocityAt_curve]; exact L.deriv_ne_zero i s)⟩
  have hpos : 0 < f (x, t₀) e w := by
    obtain ⟨w₀, hw₀, hw₀pos⟩ := hstart i s hs
    obtain ⟨-, hu0, -, h0⟩ := (hiff _ _ _).1 hw₀pos
    obtain ⟨a, ha⟩ := (hspan t₀ ht₀ w₀).1 hu0
    rw [(hsplit t₀ ht₀ w₀ (deriv (L.curve i) s, 0) a 1 ha
      (by rw [← hs, L.velocityAt_curve, one_smul])).1] at h0
    simp only [zero_mul, sub_zero, mul_one] at h0
    exact (pos_iff_pos_of_mul_pos h0).1 hw₀
  have hpos' : 0 < f (x, t) e w := by
    by_contra hle
    have hcont : ContinuousOn (fun τ => f (x, τ) e w) I :=
      ((hc.comp (continuous_const.prodMk continuous_id).continuousOn
        fun τ hτ => (hcar τ hτ).2 hx).clm_apply continuousOn_const).clm_apply continuousOn_const
    obtain ⟨τ, hτ, hτ0⟩ := hI.intermediate_value ht ht₀ hcont
      (show (0 : ℝ) ∈ Icc _ _ from ⟨not_lt.1 hle, hpos.le⟩)
    exact hne τ hτ hτ0
  obtain ⟨a, ha⟩ := Product.exists_eq_smul L ⟨hx, (hIW t ht).2⟩ hu
  obtain ⟨b, hb⟩ := Product.exists_eq_smul L ⟨hx, (hIW t ht).2⟩ hv
  obtain ⟨h1, h2⟩ := hsplit t ht u v a b ha hb
  have hv0 : 0 < inner ℝ (L.velocityAt x) (L.velocityAt x) := by
    rw [← hs, L.velocityAt_curve]
    exact real_inner_self_pos.2 (L.deriv_ne_zero i s)
  rw [h1, h2, mul_pos_iff_of_pos_right hpos', mul_pos_iff_of_pos_right hv0]

/-- A cobordism that covers the cylinder on `L` over an open set of times is the product there at
every time of a connected set of them containing one at which it is cut in `L`. -/
theorem isProductAt_of_open {L : Link} {U I : Set ℝ} (hU : IsOpen U) (hI : IsPreconnected I)
    (hIU : I ⊆ U ∩ Icc 0 1)
    (hmem : ∀ x, ∀ t ∈ U ∩ Icc 0 1, ((x, t) ∈ S.carrier ↔ x ∈ L.image))
    {t₀ : ℝ} (ht₀ : t₀ ∈ I) (hslice : S.IsSliceAt t₀ L) {t : ℝ} (ht : t ∈ I) :
    S.IsProductAt L t := by
  have hW : S.carrier ∩ univ ×ˢ U = L.image ×ˢ Icc (0 : ℝ) 1 ∩ univ ×ˢ U := by
    ext ⟨y, τ⟩
    simp only [mem_inter_iff, mem_prod, mem_univ, true_and]
    exact ⟨fun h => ⟨⟨(hmem y τ ⟨h.2, S.mem_slab _ h.1⟩).1 h.1, S.mem_slab _ h.1⟩, h.2⟩,
      fun h => ⟨(hmem y τ ⟨h.2, h.1.2⟩).2 h.1.1, h.2⟩⟩
  have hspan : ∀ x, tangentSpan S.carrier (x, t) =
      tangentSpan (L.image ×ˢ Icc (0 : ℝ) 1) (x, t) := fun x =>
    tangentSpan_congr_open (isOpen_univ.prod hU) ⟨trivial, (hIU ht).1⟩ hW
  refine ⟨fun x => hmem x t (hIU ht),
    fun x hx u => hspan x ▸ mem_tangentSpan_product_iff (show (x, t) ∈ _ ×ˢ _ from ⟨hx, (hIU ht).2⟩),
    fun x u v => ?_⟩
  rw [S.isPositiveFrame_iff_of_cylinder (isOpen_univ.prod hU) hW hI
    (fun τ hτ => ⟨⟨trivial, (hIU hτ).1⟩, (hIU hτ).2⟩) ht₀
    (fun i s hs => hs ▸ hslice.2 i s) ht u v, Product.IsPositive, hspan x, mem_prod]
  simp only [(hIU ht).2, and_true]

/-- A collared cobordism is the product of its links on intervals at the two ends. -/
theorem IsCollared.exists_isProductAt {S : LinkCobordism L₀ L₁} (h : S.IsCollared) :
    ∃ η : ℝ, 0 < η ∧ η < 1 / 2 ∧ (∀ t ∈ Icc 0 η, S.IsProductAt L₀ t) ∧
      ∀ t ∈ Icc (1 - η) 1, S.IsProductAt L₁ t := by
  obtain ⟨ε, hε, hS⟩ := h
  refine ⟨min (ε / 2) (1 / 4), lt_min (half_pos hε) (by norm_num),
    (min_le_right _ _).trans_lt (by norm_num), fun t ht => ?_, fun t ht => ?_⟩
  · exact S.isProductAt_of_open (U := Iio ε) (I := Icc 0 (min (ε / 2) (1 / 4))) isOpen_Iio
      isPreconnected_Icc
      (fun r hr => ⟨show r < ε by linarith [hr.2, min_le_left (ε / 2) (1 / 4)],
        hr.1, by linarith [hr.2, min_le_right (ε / 2) (1 / 4)]⟩)
      (fun x r hr => (hS x r).1 ⟨hr.2.1, le_of_lt hr.1⟩)
      ⟨le_rfl, le_min (half_pos hε).le (by norm_num)⟩ S.slice_zero ht
  · exact S.isProductAt_of_open (U := Ioi (1 - ε)) (I := Icc (1 - min (ε / 2) (1 / 4)) 1)
      isOpen_Ioi isPreconnected_Icc
      (fun r hr => ⟨show 1 - ε < r by linarith [hr.1, min_le_left (ε / 2) (1 / 4)],
        by linarith [hr.1, min_le_right (ε / 2) (1 / 4)], hr.2⟩)
      (fun x r hr => (hS x r).2 ⟨le_of_lt hr.1, hr.2.2⟩)
      ⟨by linarith [le_min (half_pos hε).le (show (0 : ℝ) ≤ 1 / 4 by norm_num)], le_rfl⟩
      S.slice_one ht

/-- A collared cobordism is oriented by a form that is the form of the product near both ends. -/
theorem IsCollared.exists_collar_form {S : LinkCobordism L₀ L₁} (h : S.IsCollared) :
    ∃ (η : ℝ) (g : SpaceTime → SpaceTime →L[ℝ] SpaceTime →L[ℝ] ℝ), 0 < η ∧ η < 1 / 2 ∧
      ContinuousOn g S.carrier ∧ (∀ p ∈ S.carrier, ∀ u, g p u u = 0) ∧
      (∀ p ∈ S.carrier, ∀ u ∈ tangentSpan S.carrier p, ∀ v ∈ tangentSpan S.carrier p,
        LinearIndependent ℝ ![u, v] → g p u v ≠ 0) ∧
      (∀ p u v, S.IsPositiveFrame p u v ↔
        p ∈ S.carrier ∧ u ∈ tangentSpan S.carrier p ∧ v ∈ tangentSpan S.carrier p ∧ 0 < g p u v) ∧
      (∀ p ∈ S.carrier, p.2 ≤ η → g p = form L₀ p) ∧
      ∀ p ∈ S.carrier, 1 - η ≤ p.2 → g p = form L₁ p := by
  obtain ⟨η, hη, hη', h₀, h₁⟩ := h.exists_isProductAt
  obtain ⟨f, hc, halt, hnd, hiff⟩ := S.exists_form
  let a₀ : SpaceTime → ℝ := fun p => 1 - Real.smoothTransition (2 * p.2 / η - 1)
  let a₁ : SpaceTime → ℝ := fun p => 1 - Real.smoothTransition (2 * (1 - p.2) / η - 1)
  have ha₀ : ∀ p, η ≤ p.2 → a₀ p = 0 := fun p hp => by
    simp only [a₀]
    rw [Real.smoothTransition.one_of_one_le (by rw [le_sub_iff_add_le, le_div_iff₀ hη]; linarith),
      sub_self]
  have ha₁ : ∀ p, p.2 ≤ 1 - η → a₁ p = 0 := fun p hp => by
    simp only [a₁]
    rw [Real.smoothTransition.one_of_one_le (by rw [le_sub_iff_add_le, le_div_iff₀ hη]; linarith),
      sub_self]
  have hb₀ : ∀ p, p.2 ≤ η / 2 → a₀ p = 1 := fun p hp => by
    simp only [a₀]
    rw [Real.smoothTransition.zero_of_nonpos (by rw [sub_nonpos, div_le_iff₀ hη]; linarith),
      sub_zero]
  have hb₁ : ∀ p, 1 - η / 2 ≤ p.2 → a₁ p = 1 := fun p hp => by
    simp only [a₁]
    rw [Real.smoothTransition.zero_of_nonpos (by rw [sub_nonpos, div_le_iff₀ hη]; linarith),
      sub_zero]
  have hac₀ : Continuous a₀ := by
    have := Real.smoothTransition.continuous
    fun_prop
  have hac₁ : Continuous a₁ := by
    have := Real.smoothTransition.continuous
    fun_prop
  let g : SpaceTime → SpaceTime →L[ℝ] SpaceTime →L[ℝ] ℝ := fun p =>
    (1 - a₀ p - a₁ p) • f p + (a₀ p • form L₀ p + a₁ p • form L₁ p)
  have hext : ∀ {G G' : SpaceTime →L[ℝ] SpaceTime →L[ℝ] ℝ},
      (∀ u v, G u v = G' u v) → G = G' := fun h =>
    ContinuousLinearMap.ext fun u => ContinuousLinearMap.ext (h u)
  have hcase : ∀ p ∈ S.carrier,
      (p.2 ≤ η ∧ p.1 ∈ L₀.image ∧ g p = (1 - a₀ p) • f p + a₀ p • form L₀ p ∧
        0 ≤ a₀ p ∧ a₀ p ≤ 1) ∨
      (1 - η ≤ p.2 ∧ p.1 ∈ L₁.image ∧ g p = (1 - a₁ p) • f p + a₁ p • form L₁ p ∧
        0 ≤ a₁ p ∧ a₁ p ≤ 1) ∨
      ((η ≤ p.2 ∧ p.2 ≤ 1 - η) ∧ g p = f p) := fun p hp => by
    have hb : ∀ y, 0 ≤ 1 - Real.smoothTransition y ∧ 1 - Real.smoothTransition y ≤ 1 := fun y =>
      ⟨sub_nonneg.2 (Real.smoothTransition.le_one y),
        sub_le_self _ (Real.smoothTransition.nonneg y)⟩
    rcases le_or_gt p.2 η with h | h
    · exact Or.inl ⟨h, ((h₀ p.2 ⟨(S.mem_slab p hp).1, h⟩).mem_iff p.1).1 hp,
        hext fun u v => by simp [g, ha₁ p (by linarith)], hb _⟩
    rcases le_or_gt (1 - η) p.2 with h' | h'
    · exact Or.inr (Or.inl ⟨h', ((h₁ p.2 ⟨h', (S.mem_slab p hp).2⟩).mem_iff p.1).1 hp,
        hext fun u v => by simp [g, ha₀ p h.le], hb _⟩)
    · exact Or.inr (Or.inr ⟨⟨h.le, h'.le⟩, hext fun u v => by simp [g, ha₀ p h.le, ha₁ p h'.le]⟩)
  have hgalt : ∀ p ∈ S.carrier, ∀ u, g p u u = 0 := fun p hp u => by
    simp [g, halt p hp u, form_apply]
  have hsame : ∀ p ∈ S.carrier, ∀ u ∈ tangentSpan S.carrier p, ∀ v ∈ tangentSpan S.carrier p,
      0 < f p u v → 0 < g p u v := by
    intro p hp u hu v hv hf
    have hframe : S.IsPositiveFrame p u v := (hiff p u v).2 ⟨hp, hu, hv, hf⟩
    have hconv : ∀ (a F : ℝ), 0 ≤ a → a ≤ 1 → 0 < F → 0 < (1 - a) * f p u v + a * F :=
      fun a F h0 h1 hF => by
        rcases h1.lt_or_eq with h1 | h1
        · nlinarith [mul_pos (sub_pos.2 h1) hf, mul_nonneg h0 hF.le]
        · subst h1; linarith
    rcases hcase p hp with ⟨ht, hx, hg, h0, h1⟩ | ⟨ht, hx, hg, h0, h1⟩ | ⟨-, hg⟩
    · rw [hg]
      exact (hconv _ _ h0 h1
        (((h₀ p.2 ⟨(S.mem_slab p hp).1, ht⟩).pos_iff p.1 u v).1 hframe).2.2.2).trans_eq (by simp)
    · rw [hg]
      exact (hconv _ _ h0 h1
        (((h₁ p.2 ⟨ht, (S.mem_slab p hp).2⟩).pos_iff p.1 u v).1 hframe).2.2.2).trans_eq (by simp)
    · rwa [hg]
  have hswap : ∀ (G : SpaceTime →L[ℝ] SpaceTime →L[ℝ] ℝ), (∀ u, G u u = 0) →
      ∀ u v, G v u = -G u v := fun G hG u v => by
    have h3 := hG (u + v)
    simp [hG u, hG v] at h3
    linarith
  have hnd' : ∀ p ∈ S.carrier, ∀ u ∈ tangentSpan S.carrier p, ∀ v ∈ tangentSpan S.carrier p,
      LinearIndependent ℝ ![u, v] → g p u v ≠ 0 := by
    intro p hp u hu v hv hli
    rcases (hnd p hp u hu v hv hli).lt_or_gt with h | h
    · have := hsame p hp v hv u hu (by rw [hswap (f p) (halt p hp) u v]; linarith)
      rw [hswap (g p) (hgalt p hp) u v] at this
      linarith
    · exact (hsame p hp u hu v hv h).ne'
  refine ⟨η / 2, g, half_pos hη, by linarith, ?_, hgalt, hnd',
    fun p u v => ?_, fun p _ hp => ?_, fun p _ hp => ?_⟩
  · have hcl : IsClosed S.carrier := S.isCompact.isClosed
    have hT : Continuous fun p : SpaceTime => p.2 := continuous_snd
    refine continuousOn_clm_apply.2 fun u => continuousOn_clm_apply.2 fun v => ?_
    have hfuv : ContinuousOn (fun p => f p u v) S.carrier :=
      (hc.clm_apply continuousOn_const).clm_apply continuousOn_const
    have hA : ContinuousOn (fun p => g p u v) (S.carrier ∩ {p | p.2 ≤ η}) := by
      refine ContinuousOn.congr
        (f := fun p => (1 - a₀ p) * f p u v + a₀ p * form L₀ p u v)
        (((continuous_const.sub hac₀).continuousOn.mul (hfuv.mono inter_subset_left)).add
          (hac₀.continuousOn.mul ((((Product.continuousOn_form L₀).clm_apply
            continuousOn_const).clm_apply continuousOn_const).mono fun p hp => ?_))) ?_
      · exact ⟨((h₀ p.2 ⟨(S.mem_slab p hp.1).1, hp.2⟩).mem_iff p.1).1 hp.1, S.mem_slab p hp.1⟩
      · intro p hp
        simp [g, ha₁ p (by linarith [show p.2 ≤ η from hp.2])]
    have hB : ContinuousOn (fun p => g p u v) (S.carrier ∩ {p | 1 - η ≤ p.2}) := by
      refine ContinuousOn.congr
        (f := fun p => (1 - a₁ p) * f p u v + a₁ p * form L₁ p u v)
        (((continuous_const.sub hac₁).continuousOn.mul (hfuv.mono inter_subset_left)).add
          (hac₁.continuousOn.mul ((((Product.continuousOn_form L₁).clm_apply
            continuousOn_const).clm_apply continuousOn_const).mono fun p hp => ?_))) ?_
      · exact ⟨((h₁ p.2 ⟨hp.2, (S.mem_slab p hp.1).2⟩).mem_iff p.1).1 hp.1, S.mem_slab p hp.1⟩
      · intro p hp
        simp [g, ha₀ p (by linarith [show 1 - η ≤ p.2 from hp.2])]
    have hC : ContinuousOn (fun p => g p u v) (S.carrier ∩ {p | η ≤ p.2 ∧ p.2 ≤ 1 - η}) :=
      (hfuv.mono inter_subset_left).congr fun p hp => by simp [g, ha₀ p hp.2.1, ha₁ p hp.2.2]
    have hclA := hcl.inter (isClosed_le hT continuous_const : IsClosed {p : SpaceTime | p.2 ≤ η})
    have hclB := hcl.inter
      (isClosed_le continuous_const hT : IsClosed {p : SpaceTime | 1 - η ≤ p.2})
    have hclC := hcl.inter (((isClosed_le continuous_const hT).inter
      (isClosed_le hT continuous_const)) : IsClosed {p : SpaceTime | η ≤ p.2 ∧ p.2 ≤ 1 - η})
    refine (((hA.union_of_isClosed hB hclA hclB)).union_of_isClosed hC (hclA.union hclB) hclC).mono
      fun p hp => ?_
    rcases le_or_gt p.2 η with h | h
    · exact Or.inl (Or.inl ⟨hp, h⟩)
    rcases le_or_gt (1 - η) p.2 with h' | h'
    · exact Or.inl (Or.inr ⟨hp, h'⟩)
    · exact Or.inr ⟨hp, h.le, h'.le⟩
  · rw [hiff]
    refine and_congr_right fun hp => and_congr_right fun hu => and_congr_right fun hv =>
      ⟨hsame p hp u hu v hv, fun hg => ?_⟩
    by_contra hle
    rcases (not_lt.1 hle).lt_or_eq with h | h
    · have := hsame p hp v hv u hu (by rw [hswap (f p) (halt p hp) u v]; linarith)
      rw [hswap (g p) (hgalt p hp) u v] at this
      linarith
    · refine hnd p hp u hu v hv ?_ h
      rw [LinearIndependent.pair_iff]
      intro a b hab
      have e1 := congrArg (fun z => g p u z) hab
      have e2 := congrArg (fun z => g p z v) hab
      simp [hgalt p hp u, hgalt p hp v, hg.ne'] at e1 e2
      exact ⟨e2, e1⟩
  · exact hext fun u v => by simp [g, hb₀ p hp, ha₁ p (by linarith)]
  · exact hext fun u v => by simp [g, hb₁ p hp, ha₀ p (by linarith)]

end Canon.LinkCobordism
