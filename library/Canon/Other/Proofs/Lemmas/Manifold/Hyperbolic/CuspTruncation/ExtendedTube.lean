import Canon.Other.Proofs.Lemmas.Manifold.Hyperbolic.CuspTruncation.FilledSpace
import Canon.Other.Proofs.Lemmas.Manifold.SolidTorus.Extension

/-!
# Filling tori continued into the cusps

In a filling of a truncated hyperbolic manifold each solid torus continues across its boundary a
little way into the cusp that it fills, as an open tube whose radius grows linearly in the
logarithm of the height.

## Main results

* `Canon.extendedTube`
* `Canon.IsFilledModel.isOpenEmbedding_extendedTube`
-/

noncomputable section

open Set Topology Metric
open scoped MatrixGroups

namespace Canon

open SolidTorus
open Manifold.CollaredDisc (direction)

variable {ι M N : Type*} [Finite ι] [TopologicalSpace M] [TopologicalSpace N]
  {Γ : Subgroup (UpperHalfSpace3 ≃ᵢ UpperHalfSpace3)}

/-- A filling `N` of the cusps in `F` of a truncation with cusps `E`, by solid tori glued along
the maps `A i`, together with the map `k` of the quotient without the filled horoballs into it. -/
structure IsFilledModel (g : ι → SL(2, ℂ)) (h : ι → ℝ) (a b : ι → ℂ)
    (j : M → MulAction.orbitRel.Quotient Γ UpperHalfSpace3) (e : ι → Torus → M) (η : ι → ℝ)
    (E : ι → Torus × ℝ → MulAction.orbitRel.Quotient Γ UpperHalfSpace3) (F : Set ι)
    (s : F → Slope) (jN : M → N) (tori : F → SolidTorus → N) (A : F → Torus ≃ₜ Torus)
    (k : MulAction.orbitRel.Quotient Γ UpperHalfSpace3 → N) : Prop where
  ends : IsCuspEnds g h a b j e η E
  t2Space : T2Space N
  continuous_torus : ∀ i, Continuous (e i)
  filling : IsDehnFillingBy (fun i : F => e i) s jN tori
  gluing : ∀ (i : F) t, jN (e i (A i t)) = tori i (boundaryMap t)
  continuousOn : ContinuousOn k (filledDomain F h E)
  injOn : InjOn k (filledDomain F h E)
  image_eq : k '' filledDomain F h E = range jN \ jN '' (⋃ i ∈ Fᶜ, range (e i))
  image_inter : ∀ U, IsOpen U → ∃ V, IsOpen V ∧
    k '' (filledDomain F h E ∩ U) = k '' filledDomain F h E ∩ V
  apply_torus : ∀ i ∈ F, ∀ x, k (E i (x, h i)) = jN (e i x)

/-- The solid torus `i` continued into its cusp: outside the unit disc the point of modulus `ρ`
over a point of the boundary torus has height `h exp (R (1 - ρ))`. -/
def extendedTube (h : ι → ℝ)
    (E : ι → Torus × ℝ → MulAction.orbitRel.Quotient Γ UpperHalfSpace3) {F : Set ι}
    (tori : F → SolidTorus → N) (A : F → Torus ≃ₜ Torus)
    (k : MulAction.orbitRel.Quotient Γ UpperHalfSpace3 → N) (R : ℝ) (i : F)
    (x : Circle × ℂ) : N :=
  if hx : ‖x.2‖ ≤ 1 then tori i (x.1, ⟨x.2, mem_closedBall_zero_iff.2 hx⟩)
  else k (E i (A i (x.1, direction x.2), h i * Real.exp (R * (1 - ‖x.2‖))))

namespace IsFilledModel

variable {g : ι → SL(2, ℂ)} {h : ι → ℝ} {a b : ι → ℂ}
  {j : M → MulAction.orbitRel.Quotient Γ UpperHalfSpace3} {e : ι → Torus → M} {η : ι → ℝ}
  {E : ι → Torus × ℝ → MulAction.orbitRel.Quotient Γ UpperHalfSpace3} {F : Set ι}
  {s : F → Slope} {jN : M → N} {tori : F → SolidTorus → N} {A : F → Torus ≃ₜ Torus}
  {k : MulAction.orbitRel.Quotient Γ UpperHalfSpace3 → N}

omit [Finite ι] in
/-- Heights of the continued tube, up to a radius that stays in the cusp. -/
theorem height_mem {R r : ℝ} {i : ι} (hh : 0 < h i) (hR : 0 < R)
    (hr : η i < h i * Real.exp (R * (1 - r))) {ρ : ℝ} (h1 : 1 ≤ ρ) (h2 : ρ ≤ r) :
    η i < h i * Real.exp (R * (1 - ρ)) ∧ h i * Real.exp (R * (1 - ρ)) ≤ h i := by
  refine ⟨hr.trans_le (mul_le_mul_of_nonneg_left (Real.exp_le_exp.2 (by nlinarith)) hh.le), ?_⟩
  exact mul_le_of_le_one_right hh.le (Real.exp_le_one_iff.2 (by nlinarith))

/-- The cusp points of a continued tube lie in the filled domain. -/
theorem mem_filledDomain (hm : IsFilledModel g h a b j e η E F s jN tori A k) {R r : ℝ} {i : F}
    (hR : 0 < R) (hr : η i < h i * Real.exp (R * (1 - r))) {ρ : ℝ} (h1 : 1 ≤ ρ) (h2 : ρ ≤ r)
    (x : Torus) : E i (x, h i * Real.exp (R * (1 - ρ))) ∈ filledDomain F h E :=
  have hh : 0 < h (i : ι) := (hm.ends.eta_pos i).trans (hm.ends.eta_lt i)
  (hm.ends.mem_filledDomain_iff (p := (x, h i * Real.exp (R * (1 - ρ))))
    (height_mem hh hR hr h1 h2).1).2 fun _ => (height_mem hh hR hr h1 h2).2

/-- On the unit circle both descriptions of the continued tube agree. -/
theorem tori_eq (hm : IsFilledModel g h a b j e η E F s jN tori A k) (i : F) (σ θ : Circle) :
    tori i (boundaryMap (σ, θ)) = k (E i (A i (σ, θ), h i)) := by
  rw [hm.apply_torus i i.2, hm.gluing]

/-- The continued tube is continuous up to any radius that stays in the cusp. -/
theorem continuousOn_extendedTube (hm : IsFilledModel g h a b j e η E F s jN tori A k)
    {R r : ℝ} (i : F) (hR : 0 < R) (hr : η i < h i * Real.exp (R * (1 - r))) :
    ContinuousOn (extendedTube h E tori A k R i) (univ ×ˢ closedBall 0 r) := by
  have hh : 0 < h (i : ι) := (hm.ends.eta_pos i).trans (hm.ends.eta_lt i)
  have hsplit : univ ×ˢ closedBall (0 : ℂ) r ⊆
      {x : Circle × ℂ | ‖x.2‖ ≤ 1} ∪ {x : Circle × ℂ | 1 ≤ ‖x.2‖ ∧ ‖x.2‖ ≤ r} := by
    rintro x ⟨-, hx⟩
    rcases le_total ‖x.2‖ 1 with h' | h'
    exacts [.inl h', .inr ⟨h', mem_closedBall_zero_iff.1 hx⟩]
  refine ContinuousOn.mono (ContinuousOn.union_of_isClosed ?_ ?_
    (isClosed_le continuous_snd.norm continuous_const)
    ((isClosed_le continuous_const continuous_snd.norm).inter
      (isClosed_le continuous_snd.norm continuous_const))) hsplit
  · rw [continuousOn_iff_continuous_domRestrict]
    refine ((hm.filling.isClosedEmbedding_solidTorus i).continuous.comp
      ((continuous_fst.comp continuous_subtype_val).prodMk
        ((continuous_snd.comp continuous_subtype_val).subtype_mk
          fun x => mem_closedBall_zero_iff.2 x.2))).congr fun x => ?_
    show _ = extendedTube h E tori A k R i x.1
    rw [extendedTube, dif_pos (show ‖x.1.2‖ ≤ 1 from x.2)]
    rfl
  · have heq : EqOn (extendedTube h E tori A k R i)
        (k ∘ fun x : Circle × ℂ => E i (A i (x.1, direction x.2),
          h i * Real.exp (R * (1 - ‖x.2‖)))) {x | 1 ≤ ‖x.2‖ ∧ ‖x.2‖ ≤ r} := by
      rintro ⟨σ, u⟩ ⟨h1, -⟩
      change 1 ≤ ‖u‖ at h1
      by_cases hu : ‖u‖ ≤ 1
      · have hn : ‖u‖ = 1 := le_antisymm hu h1
        have hd : ((direction u : Circle) : ℂ) = u := by
          simpa [hn] using norm_smul_direction u
        rw [extendedTube, dif_pos hu, Function.comp_apply, hn, sub_self, mul_zero, Real.exp_zero,
          mul_one, ← hm.tori_eq]
        exact congrArg (tori i) (Prod.ext rfl (Subtype.ext hd.symm))
      · rw [extendedTube, dif_neg hu]
        rfl
    refine ContinuousOn.congr ?_ heq
    refine hm.continuousOn.comp ?_ fun x hx => hm.mem_filledDomain hR hr hx.1 hx.2 _
    refine ContinuousOn.comp (g := E (i : ι)) (t := {p : Torus × ℝ | η (i : ι) < p.2}) ?_ ?_
      fun x hx => (height_mem hh hR hr hx.1 hx.2).1
    · rw [continuousOn_iff_continuous_domRestrict]
      exact hm.ends.isOpenEmbedding.continuous.comp (continuous_sigmaMk (i := (i : ι)))
    · refine ContinuousOn.prodMk ((A i).continuous.comp_continuousOn
        (continuous_fst.continuousOn.prodMk (continuousOn_direction.comp
          continuous_snd.continuousOn fun x hx => ?_))) (by fun_prop)
      show x.2 ≠ 0
      intro h0
      have h1 : (1 : ℝ) ≤ ‖x.2‖ := hx.1
      rw [h0, norm_zero] at h1
      linarith

/-- A point of a solid torus that lies in the image of `k` is a boundary point, at the height of
truncation in its cusp. -/
theorem eq_boundaryMap_of_tori_eq (hm : IsFilledModel g h a b j e η E F s jN tori A k) {i : F}
    {p : SolidTorus} {q : MulAction.orbitRel.Quotient Γ UpperHalfSpace3}
    (hq : q ∈ filledDomain F h E) (hpq : tori i p = k q) :
    ∃ t, p = boundaryMap t ∧ q = E i (A i t, h i) := by
  have hqN : tori i p ∈ range jN := hpq ▸ (hm.image_eq ▸ mem_image_of_mem k hq).1
  obtain ⟨_, ⟨t, rfl⟩, ht⟩ :=
    (hm.filling.inter_eq i).subset ⟨hqN, mem_range_self p⟩
  obtain rfl := (hm.filling.isClosedEmbedding_solidTorus i).injective ht
  refine ⟨t, rfl, hm.injOn hq ?_ (hpq.symm.trans (hm.tori_eq i t.1 t.2))⟩
  exact (hm.ends.mem_filledDomain_iff (hm.ends.eta_lt i)).2 fun _ => le_rfl

/-- Continued tubes are injective, and disjoint from one another. -/
theorem eq_of_extendedTube_eq (hm : IsFilledModel g h a b j e η E F s jN tori A k) {R : F → ℝ}
    {r : F → ℝ} (hR : ∀ i, 0 < R i) (hr : ∀ i : F, η i < h i * Real.exp (R i * (1 - r i)))
    {i l : F} {x y : Circle × ℂ} (hx : ‖x.2‖ ≤ r i) (hy : ‖y.2‖ ≤ r l)
    (hxy : extendedTube h E tori A k (R i) i x = extendedTube h E tori A k (R l) l y) :
    i = l ∧ x = y := by
  have hh : ∀ i : F, 0 < h (i : ι) := fun i => (hm.ends.eta_pos i).trans (hm.ends.eta_lt i)
  have hlt : ∀ (i : F) {ρ : ℝ}, 1 < ρ → h i * Real.exp (R i * (1 - ρ)) < h i := fun i ρ h1 =>
    mul_lt_of_lt_one_right (hh i) (Real.exp_lt_one_iff.2 (by nlinarith [hR i]))
  -- a point in a solid torus is no point of the open cusp part of a tube
  have mixed : ∀ (i l : F) (p : SolidTorus) (y : Circle × ℂ), ‖y.2‖ ≤ r l → 1 < ‖y.2‖ →
      tori i p ≠ k (E l (A l (y.1, direction y.2), h l * Real.exp (R l * (1 - ‖y.2‖)))) := by
    intro i l p y hy hy1 heq
    obtain ⟨t, -, ht⟩ := hm.eq_boundaryMap_of_tori_eq
      (hm.mem_filledDomain (hR l) (hr l) hy1.le hy _) heq
    have := hm.ends.isOpenEmbedding.injective
      (a₁ := ⟨l, _, (height_mem (hh l) (hR l) (hr l) hy1.le hy).1⟩)
      (a₂ := ⟨i, (A i t, h i), hm.ends.eta_lt i⟩) ht
    obtain rfl : l = i := Subtype.ext (congrArg Sigma.fst this)
    have h2 := congrArg Prod.snd (congrArg Subtype.val (eq_of_heq (Sigma.mk.inj_iff.1 this).2))
    exact (hlt l hy1).ne h2
  by_cases h1 : ‖x.2‖ ≤ 1 <;> by_cases h2 : ‖y.2‖ ≤ 1
  · rw [extendedTube, dif_pos h1, extendedTube, dif_pos h2] at hxy
    obtain rfl : i = l := by
      by_contra hil
      exact disjoint_left.1 (hm.filling.disjoint hil) (mem_range_self _) ⟨_, hxy.symm⟩
    have := (hm.filling.isClosedEmbedding_solidTorus i).injective hxy
    obtain ⟨e1, e2⟩ := Prod.mk.inj this
    exact ⟨rfl, Prod.ext e1 (congrArg Subtype.val e2)⟩
  · rw [extendedTube, dif_pos h1, extendedTube, dif_neg h2] at hxy
    exact absurd hxy (mixed i l _ y hy (lt_of_not_ge h2))
  · rw [extendedTube, dif_neg h1, extendedTube, dif_pos h2] at hxy
    exact absurd hxy.symm (mixed l i _ x hx (lt_of_not_ge h1))
  · rw [extendedTube, dif_neg h1, extendedTube, dif_neg h2] at hxy
    have e1 := hm.injOn (hm.mem_filledDomain (hR i) (hr i) (le_of_not_ge h1) hx _)
      (hm.mem_filledDomain (hR l) (hr l) (le_of_not_ge h2) hy _) hxy
    have := hm.ends.isOpenEmbedding.injective
      (a₁ := ⟨i, _, (height_mem (hh i) (hR i) (hr i) (le_of_not_ge h1) hx).1⟩)
      (a₂ := ⟨l, _, (height_mem (hh l) (hR l) (hr l) (le_of_not_ge h2) hy).1⟩) e1
    obtain rfl : i = l := Subtype.ext (congrArg Sigma.fst this)
    have hp := congrArg Subtype.val (eq_of_heq (Sigma.mk.inj_iff.1 this).2)
    simp only [Prod.mk.injEq] at hp
    have hd := (A i).injective hp.1
    simp only [Prod.mk.injEq] at hd
    have hn : ‖x.2‖ = ‖y.2‖ := by
      have := Real.exp_injective (mul_left_cancel₀ (hh i).ne' hp.2)
      linarith [mul_left_cancel₀ (hR i).ne' this]
    refine ⟨rfl, Prod.ext hd.1 ?_⟩
    rw [← norm_smul_direction x.2, ← norm_smul_direction y.2, hn, hd.2]

/-- The open continued tube has open image. -/
theorem isOpen_image_extendedTube (hm : IsFilledModel g h a b j e η E F s jN tori A k)
    {R r : ℝ} (i : F) (hR : 0 < R) (hr1 : 1 < r) (hr : η i < h i * Real.exp (R * (1 - r))) :
    IsOpen (extendedTube h E tori A k R i '' (univ ×ˢ ball 0 r)) := by
  have := hm.t2Space
  have hh : 0 < h (i : ι) := (hm.ends.eta_pos i).trans (hm.ends.eta_lt i)
  set τ := h i * Real.exp (R * (1 - r)) with hτ
  have hτh : τ < h i := mul_lt_of_lt_one_right hh (Real.exp_lt_one_iff.2 (by nlinarith))
  set U := E i '' {p | τ < p.2} with hUdef
  have hU : IsOpen U := by
    have ho : IsOpen {p : Torus × ℝ | τ < p.2} := isOpen_lt continuous_const continuous_snd
    have := hm.ends.isOpenEmbedding.isOpenMap _
      (IsOpenEmbedding.sigmaMk (σ := fun i => {p : Torus × ℝ // η i < p.2}) (i := (i : ι))
        |>.isOpenMap _ (ho.preimage continuous_subtype_val))
    rw [image_image] at this
    convert this using 1
    ext q
    exact ⟨fun ⟨p, hp, hpq⟩ => ⟨⟨p, hr.trans hp⟩, hp, hpq⟩,
      fun ⟨p, hp, hpq⟩ => ⟨p.1, hp, hpq⟩⟩
  obtain ⟨V, hV, hkV⟩ := hm.image_inter U hU
  set T := jN '' ⋃ l ∈ Fᶜ, range (e l) with hT
  have hTc : IsClosed T := by
    rw [hT, image_iUnion₂]
    refine (Set.toFinite Fᶜ).isClosed_biUnion fun l _ => ?_
    rw [← range_comp]
    exact (isCompact_range (hm.filling.isClosedEmbedding.continuous.comp
      (hm.continuous_torus l))).isClosed
  have hclosed : IsClosed (T ∪ range jN \ V ∪ ⋃ l ∈ {l : F | l ≠ i}, range (tori l)) :=
    (hTc.union (hm.filling.isClosedEmbedding.isClosed_range.sdiff hV)).union
      ((Set.toFinite _).isClosed_biUnion fun l _ =>
        (hm.filling.isClosedEmbedding_solidTorus l).isClosed_range)
  have himage : extendedTube h E tori A k R i '' (univ ×ˢ ball 0 r) =
      range (tori i) ∪ k '' (filledDomain F h E ∩ U) := by
    refine Subset.antisymm ?_ (union_subset ?_ ?_)
    · rintro _ ⟨x, ⟨-, hx⟩, rfl⟩
      rw [mem_ball_zero_iff] at hx
      by_cases h1 : ‖x.2‖ ≤ 1
      · rw [extendedTube, dif_pos h1]
        exact .inl (mem_range_self _)
      · rw [extendedTube, dif_neg h1]
        exact .inr (mem_image_of_mem _ ⟨hm.mem_filledDomain hR hr (le_of_not_ge h1) hx.le _,
          mem_image_of_mem _ (show τ < h i * Real.exp (R * (1 - ‖x.2‖)) from
            mul_lt_mul_of_pos_left (Real.exp_lt_exp.2 (by nlinarith)) hh)⟩)
    · rintro _ ⟨⟨σ, u⟩, rfl⟩
      have hu : ‖(u : ℂ)‖ ≤ 1 := mem_closedBall_zero_iff.1 u.2
      refine ⟨(σ, u), ⟨mem_univ _, mem_ball_zero_iff.2 (hu.trans_lt hr1)⟩, ?_⟩
      rw [extendedTube, dif_pos hu]
    · rintro _ ⟨_, ⟨hD, ⟨z, t⟩, ht, rfl⟩, rfl⟩
      change τ < t at ht
      have ht' : η i < t := hr.trans ht
      have hle : t ≤ h i := (hm.ends.mem_filledDomain_iff (p := (z, t)) ht').1 hD i.2
      have ht0 : 0 < t := (hm.ends.eta_pos i).trans ht'
      set ρ := 1 - Real.log (t / h i) / R with hρ
      have hρ1 : 1 ≤ ρ := by
        rw [hρ, le_sub_self_iff]
        exact div_nonpos_of_nonpos_of_nonneg
          (Real.log_nonpos (div_pos ht0 hh).le ((div_le_one hh).2 hle)) hR.le
      have hte : h i * Real.exp (R * (1 - ρ)) = t := by
        rw [hρ, sub_sub_cancel, mul_div_cancel₀ _ hR.ne', Real.exp_log (div_pos ht0 hh),
          mul_div_cancel₀ _ hh.ne']
      have hρr : ρ < r := by
        rw [← hte] at ht
        nlinarith [Real.exp_lt_exp.1 (lt_of_mul_lt_mul_left ht hh.le)]
      set w := (A i).symm z with hw
      have hn : ‖(ρ : ℂ) * (w.2 : ℂ)‖ = ρ := by
        rw [norm_mul, Circle.norm_coe, mul_one, Complex.norm_real, Real.norm_eq_abs,
          abs_of_pos (by linarith)]
      refine ⟨(w.1, (ρ : ℂ) * w.2), ⟨mem_univ _, mem_ball_zero_iff.2 (hn.symm ▸ hρr)⟩, ?_⟩
      rcases hρ1.eq_or_lt with h1 | h1
      · have hth : t = h i := by rw [← hte, ← h1]; simp
        rw [extendedTube, dif_pos (by rw [hn, ← h1]), hth,
          show z = A i (w.1, w.2) by rw [Prod.mk.eta, hw, (A i).apply_symm_apply], ← hm.tori_eq]
        exact congrArg (tori i) (Prod.ext rfl (Subtype.ext (by simp [← h1, boundaryMap])))
      · rw [extendedTube, dif_neg (by rw [hn]; exact h1.not_ge), hn, hte]
        have hdir : direction ((ρ : ℂ) * w.2) = w.2 := by
          have h' := norm_smul_direction ((ρ : ℂ) * w.2)
          rw [hn, Complex.real_smul] at h'
          exact Circle.ext (mul_left_cancel₀
            (Complex.ofReal_ne_zero.2 (by linarith : ρ ≠ 0)) h')
        rw [hdir, Prod.mk.eta, (A i).apply_symm_apply]
  suffices heq : extendedTube h E tori A k R i '' (univ ×ˢ ball 0 r) =
      (T ∪ range jN \ V ∪ ⋃ l ∈ {l : F | l ≠ i}, range (tori l))ᶜ by
    rw [heq]; exact hclosed.isOpen_compl
  rw [himage]
  have hbdry : ∀ (l : F) p, tori l p ∈ range jN → ∃ t,
      tori l p = k (E l (A l t, h l)) ∧ E l (A l t, h l) ∈ filledDomain F h E := by
    intro l p hp
    obtain ⟨_, ⟨t, rfl⟩, ht⟩ := (hm.filling.inter_eq l).subset ⟨hp, mem_range_self p⟩
    exact ⟨t, ht.symm.trans (hm.tori_eq l t.1 t.2),
      (hm.ends.mem_filledDomain_iff (hm.ends.eta_lt l)).2 fun _ => le_rfl⟩
  have hnotT : ∀ q ∈ filledDomain F h E, k q ∉ T := fun q hq =>
    (hm.image_eq.subset (mem_image_of_mem k hq)).2
  ext n
  simp only [mem_compl_iff, mem_union, mem_sdiff, mem_iUnion, mem_ofPred_eq, exists_prop, not_or,
    not_exists, not_and, not_not]
  constructor
  · rintro (⟨p, rfl⟩ | ⟨q, ⟨hqD, hqU⟩, rfl⟩)
    · refine ⟨⟨fun hT' => ?_, fun hp => ?_⟩, fun l hl hmem =>
        disjoint_left.1 (hm.filling.disjoint hl) hmem (mem_range_self p)⟩
      · obtain ⟨m, hm', he⟩ := hT'
        obtain ⟨t, ht, htD⟩ := hbdry i p ⟨m, he⟩
        exact hnotT _ htD (ht ▸ ⟨m, hm', he⟩)
      · obtain ⟨t, ht, htD⟩ := hbdry i p hp
        rw [ht]
        exact (hkV.subset (mem_image_of_mem k ⟨htD, mem_image_of_mem _ hτh⟩)).2
    · refine ⟨⟨hnotT q hqD, fun _ => (hkV.subset (mem_image_of_mem k ⟨hqD, hqU⟩)).2⟩,
        fun l hl ⟨p, hp⟩ => hl ?_⟩
      obtain ⟨t, -, rfl⟩ := hm.eq_boundaryMap_of_tori_eq hqD hp
      have := (hm.ends.mem_image_iff (hm.ends.eta_lt l) fun q hq => hr.trans hq).1 hqU
      exact Subtype.ext this.1
  · rintro ⟨⟨hnT, hnV⟩, hother⟩
    by_cases hn : n ∈ range jN
    · have : n ∈ k '' filledDomain F h E ∩ V := ⟨hm.image_eq ▸ ⟨hn, hnT⟩, hnV hn⟩
      exact .inr (hkV ▸ this)
    · rcases (hm.filling.union_eq_univ ▸ mem_univ n :
        n ∈ range jN ∪ ⋃ l, range (tori l)) with h' | h'
      · exact absurd h' hn
      · obtain ⟨l, hl⟩ := mem_iUnion.1 h'
        obtain rfl : l = i := by_contra fun hli => hother l hli hl
        exact .inl hl

/-- The open continued tube is an open embedding. -/
theorem isOpenEmbedding_extendedTube (hm : IsFilledModel g h a b j e η E F s jN tori A k)
    {R r : ℝ} (i : F) (hR : 0 < R) (hr1 : 1 < r) (hr : η i < h i * Real.exp (R * (1 - r))) :
    IsOpenEmbedding ((univ ×ˢ ball (0 : ℂ) r).domRestrict (extendedTube h E tori A k R i)) := by
  classical
  have := hm.t2Space
  set f := extendedTube h E tori A k R i
  have hc := hm.continuousOn_extendedTube i hR hr
  have hi : InjOn f (univ ×ˢ closedBall 0 r) := fun x hx y hy hxy =>
    (hm.eq_of_extendedTube_eq (R := fun l => if l = i then R else 1)
      (r := fun l => if l = i then r else 1) (fun l => by split_ifs <;> simp [hR])
      (fun l => by
        split_ifs with hl
        · subst hl; exact hr
        · simpa using hm.ends.eta_lt l)
      (i := i) (l := i) (by simpa using mem_closedBall_zero_iff.1 hx.2)
      (by simpa using mem_closedBall_zero_iff.1 hy.2) (by simpa using hxy)).2
  refine IsOpenEmbedding.of_continuous_injective_isOpenMap
    (continuousOn_iff_continuous_domRestrict.1
      (hc.mono (prod_mono_right ball_subset_closedBall)))
    (fun x y hxy => Subtype.ext (hi ⟨trivial, ball_subset_closedBall x.2.2⟩
      ⟨trivial, ball_subset_closedBall y.2.2⟩ hxy)) fun O hO => ?_
  have hso : IsOpen (univ ×ˢ ball (0 : ℂ) r : Set (Circle × ℂ)) := isOpen_univ.prod isOpen_ball
  have hO' : IsOpen (Subtype.val '' O) := hso.isOpenMap_subtype_val O hO
  have hsub : Subtype.val '' O ⊆ univ ×ˢ ball (0 : ℂ) r := by rintro _ ⟨x, -, rfl⟩; exact x.2
  have hK : IsCompact (univ ×ˢ closedBall (0 : ℂ) r \ Subtype.val '' O) :=
    (isCompact_univ.prod (isCompact_closedBall _ _)).diff hO'
  have key : (univ ×ˢ ball (0 : ℂ) r).domRestrict f '' O = f '' (univ ×ˢ ball (0 : ℂ) r) \
      f '' (univ ×ˢ closedBall (0 : ℂ) r \ Subtype.val '' O) := by
    rw [domRestrict_eq, image_comp]
    refine Subset.antisymm ?_ ?_
    · rintro _ ⟨x, hx, rfl⟩
      refine ⟨mem_image_of_mem f (hsub hx), fun ⟨y, hy, hyx⟩ => hy.2 ?_⟩
      rwa [hi hy.1 ⟨trivial, ball_subset_closedBall (hsub hx).2⟩ hyx]
    · rintro _ ⟨⟨x, hx, rfl⟩, hnot⟩
      exact mem_image_of_mem f (by_contra fun hxO =>
        hnot (mem_image_of_mem f ⟨⟨trivial, ball_subset_closedBall hx.2⟩, hxO⟩))
  rw [key]
  exact (hm.isOpen_image_extendedTube i hR hr1 hr).sdiff
    (hK.image_of_continuousOn (hc.mono sdiff_subset)).isClosed

end IsFilledModel

end Canon

end
