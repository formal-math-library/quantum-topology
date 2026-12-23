/-
The jump of the number of irreducible meetings when the time of one twist varies.
-/
import Canon.Lemmas.Walker.Frames.Inverse
import Canon.Lemmas.Walker.WallCrossing.CommonCharacters
import Canon.Lemmas.Walker.WallCrossing.LocalWall

/-!
# The jump of the number of irreducible meetings

Let `f` and `h` map the representations of two free groups to those of a surface group `Γ`, and let
the image of `f` move by the twists along a curve that cuts off a handle.  The two images have
finitely many abelian representations in common.  If they meet cleanly there at the times `r₁` and
`r₂`, the numbers of irreducible meetings at these times differ by half of the number of the
characters at which the meeting is not clean at some time in between.

## Main results

* `ComparisonTheorems.Walker.compactIntersectionNumber_twist`
-/

open Matrix SU2Rep Topology Filter Set Function WittenVolume Casson.HeegaardSign
open Casson.IsCassonOrientation
open scoped Manifold ContDiff ComplexConjugate

namespace ComparisonTheorems.Walker

/-- Conjugation by a product. -/
theorem conj_mul_eq {G : Type*} [Group G] (k l : specialUnitaryGroup (Fin 2) ℂ)
    (ρ : G →* specialUnitaryGroup (Fin 2) ℂ) :
    SU2Rep.conj (k * l) ρ = SU2Rep.conj k (SU2Rep.conj l ρ) := by
  ext1
  simp [SU2Rep.conj]

/-- A finite set with an involution without fixed points has a half. -/
theorem exists_half {κ : Type*} [Fintype κ] [DecidableEq κ] {inv : κ → κ}
    (hinv : ∀ k, inv (inv k) = k) {B : Finset κ} (hB : ∀ k ∈ B, inv k ∈ B ∧ inv k ≠ k) :
    ∃ S ⊆ B, B.card = 2 * S.card ∧ (∀ k ∈ B, k ∈ S ∨ inv k ∈ S) ∧ ∀ k ∈ S, inv k ∉ S := by
  let e := Fintype.equivFin κ
  let S := B.filter fun k => e k < e (inv k)
  have h1 : ∀ k ∈ B, k ∈ S ∨ inv k ∈ S := fun k hk => by
    rcases lt_or_gt_of_ne (e.injective.ne (hB k hk).2) with h | h
    · exact Or.inr (Finset.mem_filter.2 ⟨(hB k hk).1, by rwa [hinv]⟩)
    · exact Or.inl (Finset.mem_filter.2 ⟨hk, h⟩)
  have h2 : ∀ k ∈ S, inv k ∉ S := fun k hk hk' => by
    have h3 := (Finset.mem_filter.1 hk').2
    rw [hinv] at h3
    exact lt_asymm (Finset.mem_filter.1 hk).2 h3
  have hi : Injective inv := fun k l h => by rw [← hinv k, h, hinv]
  refine ⟨S, Finset.filter_subset _ _, ?_, h1, h2⟩
  have h3 : B = S ∪ S.image inv := by
    ext k
    simp only [Finset.mem_union, Finset.mem_image]
    constructor
    · intro hk
      exact (h1 k hk).imp_right fun h => ⟨_, h, hinv k⟩
    · rintro (hk | ⟨l, hl, rfl⟩)
      · exact Finset.filter_subset _ _ hk
      · exact (hB l (Finset.filter_subset _ _ hl)).1
  have h4 : Disjoint S (S.image inv) := Finset.disjoint_left.2 fun k hk hk' => by
    obtain ⟨l, hl, rfl⟩ := Finset.mem_image.1 hk'
    exact h2 l hl hk
  rw [h3, Finset.card_union_of_disjoint h4, Finset.card_image_of_injective _ hi, two_mul]

variable {g : ℕ} {Γ G₁ G₂ κ : Type*} [Group Γ] [Group G₁] [Group G₂] [Fintype κ]
  {Q₁ Q₂ : Set (Γ →* specialUnitaryGroup (Fin 2) ℂ)} {χ : Γ →* Circle}

/-- Sets that meet cleanly after one twist do so for all times but one. -/
theorem MeetCleanly.exists_time (T : HandleCurve Γ g) {r₀ : ℝ}
    (h : MeetCleanly (T.twist r₀ '' Q₁) Q₂ χ) (h₁ : IsRegularAt Q₁ χ) (h₂ : IsRegularAt Q₂ χ) :
    ∃ s, ∀ r ≠ s, MeetCleanly (T.twist r '' Q₁) Q₂ χ := by
  obtain ⟨s, hs⟩ := exists_normalVectors_twist_inter T (h₁.twist T r₀) h₂
  refine ⟨s + r₀, fun r hr => ?_⟩
  by_cases h0 : r = r₀
  · rwa [h0]
  have h3 := hs (r - r₀) (sub_ne_zero.2 h0) fun h => hr (by rw [← h, sub_add_cancel])
  rw [HandleCurve.image_twist_twist, sub_add_cancel, h] at h3
  refine h3.trans (Subset.antisymm (fun z hz => hz.1) ?_)
  rintro _ ⟨c, rfl⟩
  exact ⟨⟨c, rfl⟩, T.coboundary_curve χ c⟩

/-- Sets closed under conjugation that meet cleanly at a character do so at its inverse. -/
theorem MeetCleanly.inv (h : MeetCleanly Q₁ Q₂ χ)
    (h₁ : ∀ k, ∀ ρ ∈ Q₁, SU2Rep.conj k ρ ∈ Q₁) (h₂ : ∀ k, ∀ ρ ∈ Q₂, SU2Rep.conj k ρ ∈ Q₂) :
    MeetCleanly Q₁ Q₂ χ⁻¹ := by
  have hi : Injective fun (z : Γ → ℂ) γ => conj (z γ) := fun z w h => funext fun γ =>
    (starRingEnd ℂ).injective (congrFun h γ)
  rw [MeetCleanly, normalVectors_inv h₁, normalVectors_inv h₂, ← image_inter hi, h]
  ext z
  constructor
  · rintro ⟨_, ⟨c, rfl⟩, rfl⟩
    exact ⟨conj c, funext fun γ => by simp [← Circle.coe_inv_eq_conj]⟩
  · rintro ⟨c, rfl⟩
    exact ⟨_, ⟨conj c, rfl⟩, funext fun γ => by simp [← Circle.coe_inv_eq_conj]⟩

variable [HasTraceCharts G₁ (3 * g - 3)] [HasTraceCharts G₂ (3 * g - 3)]
  [HasTraceCharts Γ (6 * g - 6)]
  {f : (G₁ →* specialUnitaryGroup (Fin 2) ℂ) → Γ →* specialUnitaryGroup (Fin 2) ℂ}
  {h : (G₂ →* specialUnitaryGroup (Fin 2) ℂ) → Γ →* specialUnitaryGroup (Fin 2) ℂ}

/-- **The jump of the number of irreducible meetings** when the time of one twist varies: it is half
of the number of the common characters at which the meeting is not clean at some time in between,
counted with these times. -/
theorem compactIntersectionNumber_twist (T : HandleCurve Γ g) (x₁ : FreeGroupBasis (Fin g) G₁)
    (x₂ : FreeGroupBasis (Fin g) G₂)
    (hf : ∀ γ : Γ, ∃ (k : ℕ) (δ : Fin k → G₁)
      (E : (Fin k → Fin 2 → Fin 2 → ℂ) → Fin 2 → Fin 2 → ℂ), ContDiff ℝ ∞ E ∧
        ∀ σ, E (fun i p q => (σ (δ i)).1 p q) = fun p q => (f σ γ).1 p q)
    (hh : ∀ γ : Γ, ∃ (k : ℕ) (δ : Fin k → G₂)
      (E : (Fin k → Fin 2 → Fin 2 → ℂ) → Fin 2 → Fin 2 → ℂ), ContDiff ℝ ∞ E ∧
        ∀ τ, E (fun i p q => (τ (δ i)).1 p q) = fun p q => (h τ γ).1 p q)
    (hfc : ∀ k σ, f (SU2Rep.conj k σ) = SU2Rep.conj k (f σ))
    (hhc : ∀ k τ, h (SU2Rep.conj k τ) = SU2Rep.conj k (h τ))
    (hfl : ∀ i, ∃ (k : ℕ) (δ : Fin k → Γ)
      (L : (Fin k → Fin 2 → Fin 2 → ℂ) → Fin 2 → Fin 2 → ℂ), ContDiff ℝ ∞ L ∧
        ∀ σ, L (fun l p q => (f σ (δ l)).1 p q) = fun p q => (σ (x₁ i)).1 p q)
    (hhl : ∀ i, ∃ (k : ℕ) (δ : Fin k → Γ)
      (L : (Fin k → Fin 2 → Fin 2 → ℂ) → Fin 2 → Fin 2 → ℂ), ContDiff ℝ ∞ L ∧
        ∀ τ, L (fun l p q => (h τ (δ l)).1 p q) = fun p q => (τ (x₂ i)).1 p q)
    {F : ℝ × irreducibleLocus G₁ → irreducibleLocus Γ}
    {H : irreducibleLocus G₂ → irreducibleLocus Γ}
    (hF : ∀ r σ (hσ : RepSpace.mk σ ∈ irreducibleLocus G₁),
      (F (r, ⟨RepSpace.mk σ, hσ⟩)).1 = RepSpace.mk (T.twist r (f σ)))
    (hH : ∀ τ (hτ : RepSpace.mk τ ∈ irreducibleLocus G₂),
      (H ⟨RepSpace.mk τ, hτ⟩).1 = RepSpace.mk (h τ))
    {o₁ : Manifold.Orientation (𝓡 (3 * g - 3)) (irreducibleLocus G₁)}
    {o₂ : Manifold.Orientation (𝓡 (3 * g - 3)) (irreducibleLocus G₂)}
    {oS : Manifold.Orientation (𝓡 (6 * g - 6)) (irreducibleLocus Γ)}
    (ho₁ : IsPresentationOrientation x₁ (fun i : Fin 0 => i.elim0) (MonoidHom.id _) o₁)
    (ho₂ : IsPresentationOrientation x₂ (fun i : Fin 0 => i.elim0) (MonoidHom.id _) o₂)
    (hoS : IsSymplecticOrientation T.a T.b oS) {χ : κ → Γ →* Circle} (hχ : Injective χ)
    {α : κ → G₁ →* Circle} {β : κ → G₂ →* Circle}
    (hα : ∀ k, f (abelianRep (α k)) = abelianRep (χ k))
    (hβ : ∀ k, h (abelianRep (β k)) = abelianRep (χ k))
    (hA : ∀ χ', abelianRep χ' ∈ range f → abelianRep χ' ∈ range h → χ' ∈ range χ)
    (hD : ∀ k, ∃ D : Matrix (Fin g × Fin 2) (Fin g × Fin 2) ℝ,
      HasAngleMatrix (standardTuple T.a T.b) f x₁ (abelianRep (α k))
        (of fun p j => D p (sides g (Sum.inl j))) ∧
      HasAngleMatrix (standardTuple T.a T.b) h x₂ (abelianRep (β k))
        (of fun p j => -D p (sides g (Sum.inr j))) ∧ 0 < (-1) ^ g * D.det)
    {r₁ r₂ : ℝ} (h12 : r₁ ≤ r₂) (hc₁ : ∀ k, MeetCleanly (T.twist r₁ '' range f) (range h) (χ k))
    (hc₂ : ∀ k, MeetCleanly (T.twist r₂ '' range f) (range h) (χ k)) :
    (compactIntersectionNumber o₁ o₂ oS (fun a => F (r₁, a)) H : ℝ) =
      compactIntersectionNumber o₁ o₂ oS (fun a => F (r₂, a)) H +
        (∑ k, {r ∈ Ioo r₁ r₂ | ¬MeetCleanly (T.twist r '' range f) (range h) (χ k)}.ncard : ℕ) /
          2 := by
  classical
  have hΦ := T.isStratifiedIsotopy_twist
  have hfi := injective_of_leftInverse hfl
  have hhi := injective_of_leftInverse hhl
  have hr₁ : ∀ k, IsRegularAt (range f) (χ k) := fun k =>
    isRegularAt_range_of_leftInverse hf hfc x₁ hfl (hα k)
  have hr₂ : ∀ k, IsRegularAt (range h) (χ k) := fun k =>
    isRegularAt_range_of_leftInverse hh hhc x₂ hhl (hβ k)
  have hD0 : ∀ k, ∃ D : Matrix (Fin g × Fin 2) (Fin g × Fin 2) ℝ,
      HasAngleMatrix (standardTuple T.a T.b) f x₁ (abelianRep (α k))
        (of fun p j => D p (sides g (Sum.inl j))) ∧
      HasAngleMatrix (standardTuple T.a T.b) h x₂ (abelianRep (β k))
        (of fun p j => -D p (sides g (Sum.inr j))) ∧ D.det ≠ 0 := fun k => by
    obtain ⟨D, h1, h2, h3⟩ := hD k
    exact ⟨D, h1, h2, right_ne_zero_of_mul h3.ne'⟩
  -- inverse characters
  choose inv hinv using fun k => hA (χ k)⁻¹
    ⟨SU2Rep.conj rotJ (abelianRep (α k)), by rw [hfc, hα, conj_rotJ_abelianRep]⟩
    ⟨SU2Rep.conj rotJ (abelianRep (β k)), by rw [hhc, hβ, conj_rotJ_abelianRep]⟩
  have hinv2 : ∀ k, inv (inv k) = k := fun k => hχ (by rw [hinv, hinv, inv_inv])
  have hαinv : ∀ k, SU2Rep.conj rotJ (abelianRep (α k)) = abelianRep (α (inv k)) := fun k =>
    hfi (by rw [hfc, hα, hα, hinv, conj_rotJ_abelianRep])
  have hβinv : ∀ k, SU2Rep.conj rotJ (abelianRep (β k)) = abelianRep (β (inv k)) := fun k =>
    hhi (by rw [hhc, hβ, hβ, hinv, conj_rotJ_abelianRep])
  -- the characters that are not clean at some time
  choose s hs using fun k => (hc₁ k).exists_time T (hr₁ k) (hr₂ k)
  let B : Finset κ := Finset.univ.filter fun k =>
    ∃ r ∈ Ioo r₁ r₂, ¬MeetCleanly (T.twist r '' range f) (range h) (χ k)
  have hB : ∀ k, k ∈ B ↔ ∃ r ∈ Ioo r₁ r₂, ¬MeetCleanly (T.twist r '' range f) (range h) (χ k) :=
    fun k => by simp [B]
  have hcount : (∑ k, {r ∈ Ioo r₁ r₂ |
      ¬MeetCleanly (T.twist r '' range f) (range h) (χ k)}.ncard) = B.card := by
    rw [Finset.card_filter]
    refine Finset.sum_congr rfl fun k _ => ?_
    split_ifs with hk
    · obtain ⟨r, hr, hrc⟩ := hk
      have h1 : ∀ r', ¬MeetCleanly (T.twist r' '' range f) (range h) (χ k) → r' = s k :=
        fun r' h' => by_contra fun h'' => h' (hs k r' h'')
      rw [show {r ∈ Ioo r₁ r₂ | ¬MeetCleanly (T.twist r '' range f) (range h) (χ k)} = {r} from ?_,
        ncard_singleton]
      ext r'
      constructor
      · rintro ⟨-, h'⟩
        exact (h1 r' h').trans (h1 r hrc).symm
      · rintro rfl
        exact ⟨hr, hrc⟩
    · rw [ncard_eq_zero ((finite_singleton (s k)).subset fun r hr => by_contra fun h' =>
        hr.2 (hs k r h'))]
      exact eq_empty_of_forall_notMem fun r hr => hk ⟨r, hr.1, hr.2⟩
  have hconj : ∀ r, ∀ k, ∀ ρ ∈ T.twist r '' range f, SU2Rep.conj k ρ ∈ T.twist r '' range f := by
    rintro r k _ ⟨_, ⟨σ, rfl⟩, rfl⟩
    exact ⟨_, ⟨SU2Rep.conj k σ, rfl⟩, by rw [hfc, hΦ.map_conj]⟩
  have hconj' : ∀ k, ∀ ρ ∈ range h, SU2Rep.conj k ρ ∈ range h := by
    rintro k _ ⟨σ, rfl⟩
    exact ⟨_, hhc k σ⟩
  have hBinv : ∀ k ∈ B, inv k ∈ B ∧ inv k ≠ k := fun k hk => by
    obtain ⟨r, hr, hrc⟩ := (hB k).1 hk
    refine ⟨(hB _).2 ⟨r, hr, fun h' => hrc ?_⟩, fun h' => hrc ?_⟩
    · have h1 := h'.inv (hconj r) hconj'
      rwa [hinv, inv_inv] at h1
    · have h1 : ∀ γ, (χ k γ : ℂ) ^ 2 = 1 := fun γ => by
        have h2 : χ k γ * χ k γ = 1 := mul_eq_one_iff_eq_inv.2
          (DFunLike.congr_fun ((congrArg χ h').symm.trans (hinv k)) γ)
        rw [sq, ← Circle.coe_mul, h2, Circle.coe_one]
      have h2 := hc₁ k
      rw [MeetCleanly, normalVectors_image_of_sq_eq_one hΦ _ h1] at h2 ⊢
      exact h2
  obtain ⟨S, hSB, hScard, hS, hS'⟩ := exists_half hinv2 hBinv
  rcases h12.eq_or_lt with rfl | h12
  · simp
  -- the sum over the walls
  obtain ⟨ζ, hζ, hζ₁, hζ₂, hζI, hζd⟩ := exists_cutoff r₂ r₁
  have key := compactIntersectionNumber_eq_add_sum_of_walls x₁ x₂ T.isStandardGenerators.1
    (f := fun t σ => T.twist t (f σ)) (hΦ.smooth.comp_smoothFamily (smoothFamily_const hf))
    (smoothFamily_const hh) (fun t k σ => by rw [hfc, hΦ.map_conj]) hhc
    (fun t => (T.twist t).injective.comp hfi) hhi hF hH (o₁ := o₁) (o₂ := o₂) (oS := oS)
    (t₀ := r₂) (t₁ := r₁) ?_ hζ hζ₁ hζ₂ hζI (ι := S) (σ := fun i => abelianRep (α i))
    (τ := fun i => abelianRep (β i)) ?_ ?_ (s := fun _ => 1) (fun _ => one_ne_zero) ?_
  · rw [key, hcount, hScard]
    simp
  · rintro t (rfl | rfl) ρ ψ hm hr
    · exact isCleanPair_isotopy_of_meetCleanly hΦ hf hh hfc hhc hfl hhl hα hβ hA hD0 hc₂ hm hr
    · exact isCleanPair_isotopy_of_meetCleanly hΦ hf hh hfc hhc hfl hhl hα hβ hA hD0 hc₁ hm hr
  · rintro ⟨i, hi⟩ ⟨j, hj⟩ hij
    obtain ⟨k, hk⟩ := Quotient.exact hij
    have h1 : SU2Rep.conj k (abelianRep (χ i)) = abelianRep (χ j) := by
      rw [← hα, ← hα, ← hfc]
      exact congrArg f hk
    rcases eq_or_eq_inv_of_conj_abelianRep h1 with h2 | h2
    · exact Subtype.ext (hχ h2.symm)
    · rw [← hinv] at h2
      exact absurd (hχ h2 ▸ hj) (hS' i hi)
  · intro t ht ρ ψ hm hr hc
    obtain ⟨k, u, hu₁, hu₂⟩ :=
      exists_conj_eq_abelianRep_of_meeting hΦ hfc hhc hfi hhi hα hβ hA hm hr
    have hk : k ∈ B := by
      have h1 : ¬MeetCleanly (T.twist t '' range f) (range h) (χ k) := fun h' => hc (by
        obtain ⟨D, hD₁, hD₂, hD⟩ := hD0 k
        have h2 := (meetCleanly_isotopy_iff hΦ t hf hh hfc hhc hfl hhl (hα k) (hβ k) hD₁ hD₂
          hD).1 h'
        rw [← hu₁, ← hu₂] at h2
        have h3 := h2.conj (fun k σ => by rw [hfc, hΦ.map_conj]) hhc u⁻¹
        rwa [conj_inv_conj, conj_inv_conj] at h3)
      rw [uIcc_of_ge h12.le] at ht
      exact (hB k).2 ⟨t, ⟨ht.1.lt_of_ne fun h2 => h1 (h2 ▸ hc₁ k), ht.2.lt_of_ne fun h2 =>
        h1 (h2 ▸ hc₂ k)⟩, h1⟩
    rcases hS k hk with h1 | h1
    · exact ⟨⟨k, h1⟩, u, hu₁, hu₂⟩
    · exact ⟨⟨inv k, h1⟩, rotJ * u, by rw [conj_mul_eq, hu₁, hαinv],
        by rw [conj_mul_eq, hu₂, hβinv]⟩
  · rintro ⟨k, hk⟩
    obtain ⟨r, hr, hrc⟩ := (hB k).1 (hSB hk)
    obtain ⟨D, hD₁, hD₂, hDp⟩ := hD k
    have hDn : D.det ≠ 0 := right_ne_zero_of_mul hDp.ne'
    have hiff := fun t => meetCleanly_isotopy_iff hΦ t hf hh hfc hhc hfl hhl (hα k) (hβ k) hD₁ hD₂
      hDn
    obtain ⟨q, hq⟩ := exists_im_ne_zero_of_not_meetCleanly T.isStandardGenerators T.i (hc₁ k) hrc
    have hsign : (-1) ^ g * (SignType.sign D.det : ℤ) * SignType.sign (r₂ - r₁) = 1 := by
      rw [sign_pos (sub_pos.2 h12)]
      rcases g.even_or_odd with hg | hg
      · rw [hg.neg_one_pow, one_mul] at hDp
        simp [hg.neg_one_pow, sign_pos hDp]
      · rw [hg.neg_one_pow, neg_one_mul, neg_pos] at hDp
        simp [hg.neg_one_pow, sign_neg hDp]
    have h1 := exists_curve_of_not_isCleanPair T.isStandardGenerators T.i q x₁ x₂ hf hh hfc hhc hfi
      ho₁ ho₂ hoS (σ₀ := abelianRep (α k)) (τ₀ := abelianRep (β k))
      (fun γ => by simp [abelianRep, Gauge.coe_torusSU2])
      (fun γ => by simp [abelianRep, Gauge.coe_torusSU2]) (hα k) (hβ k) hq hD₁ hD₂ hDn
      ((hiff r₂).1 (hc₂ k)) ((hiff r₁).1 (hc₁ k)) (t := r)
      (by rw [uIcc_of_ge h12.le]; exact Ioo_subset_Icc_self hr) (fun h => hrc ((hiff r).2 h)) hF hH
      hζ hζ₁ hζ₂ hζI hζd
    rw [hsign] at h1
    exact h1

end ComparisonTheorems.Walker
