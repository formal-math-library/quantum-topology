/-
Invariance and associativity of the gluing of stratified bordisms.
-/
import Canon.Geometry.Manifold.Stratified.Oriented.Gluing

/-!
# Laws of gluing

* `OrientedStratified.Gluing.seam_mem_stratum_iff`: the strata of the middle manifold run across
  the seam.
* `OrientedStratified.Gluing.isIsoAt_of_parts`: a map out of a glued bordism is an isomorphism if
  it is one on both parts away from the seam and near every point of the seam.
* `OrientedStratified.Bord.IsEquiv`: a homeomorphism is an equivalence of bordisms.
* `OrientedStratified.Bord.comp_congr`: gluing respects equivalence of bordisms.
* `OrientedStratified.Bord.comp_assoc`: gluing is associative up to equivalence.

The two last laws are also given with the homeomorphisms.
-/

open Set Filter Topology TopologicalSpace SignedModel
open scoped NNReal

noncomputable section

universe u

namespace OrientedStratified

namespace Gluing

variable {n : ℕ} {M N P : Closed.{u} n} (W₁ : Bord M N) (W₂ : Bord N P)

theorem seam_of_nonpos {q : N.carrier × ℝ} (h : q.2 ≤ 0) :
    seam W₁ W₂ q =
      GluedSpace.inl _ _ (W₁.outCollar.toFun (q.1, ⟨-q.2, mem_Ici.2 (neg_nonneg.2 h)⟩)) := by
  rw [seam, GluedSpace.bicollar_of_nonpos h]
  exact congrArg _ (congrArg W₁.outCollar.toFun
    (Prod.ext rfl (Subtype.ext (Real.coe_toNNReal _ (neg_nonneg.2 h)))))

theorem seam_of_nonneg {q : N.carrier × ℝ} (h : 0 ≤ q.2) :
    seam W₁ W₂ q = GluedSpace.inr _ _ (W₂.inCollar.toFun (q.1, ⟨q.2, mem_Ici.2 h⟩)) := by
  rw [seam, GluedSpace.bicollar_of_nonneg (outSwap_zero W₁) (inSwap_zero W₂) h]
  exact congrArg _ (congrArg W₂.inCollar.toFun
    (Prod.ext rfl (Subtype.ext (Real.coe_toNNReal _ h))))

/-- The strata of the glued bordism near the seam are those of the middle manifold times a line. -/
theorem seam_mem_stratum_iff (q : N.carrier × ℝ) (j : ℕ) :
    seam W₁ W₂ q ∈ (strat W₁ W₂).stratum (j + 1) ↔ q.1 ∈ N.strat.stratum j :=
  (Stratification.mem_stratum_iff (isOrientedIsoAt_incl W₁ W₂ 1 q).2.1.self_of_nhds (j + 1)).trans
    (Stratification.mem_stratumOf_prodSkeleton (p := expLine q))

variable {Y : Type u} [TopologicalSpace Y] {S : Stratification halfSpace (n + 1) Y}

/-- A map out of a glued bordism is an isomorphism when it is one on both parts away from the
seam and, near each point of the seam, on the joined collar. -/
theorem isIsoAt_of_parts {H : Space W₁ W₂ → Y} (x : Space W₁ W₂)
    (h₁ : ∀ p ∉ range (outEnd W₁), GluedSpace.inl _ _ p = x →
      W₁.strat.IsIsoAt S (H ∘ GluedSpace.inl _ _) p)
    (h₂ : ∀ p ∉ range (inEnd W₂), GluedSpace.inr _ _ p = x →
      W₂.strat.IsIsoAt S (H ∘ GluedSpace.inr _ _) p)
    (h₀ : ∀ y, (pieceStrat W₁ W₂ 1).IsIsoAt S (H ∘ seam W₁ W₂) (y, 0)) :
    (strat W₁ W₂).IsIsoAt S H x := by
  rcases GluedSpace.exists_inl_or_inr x with ⟨p, rfl⟩ | ⟨p, rfl⟩
  · by_cases hp : p ∈ range (outEnd W₁)
    · obtain ⟨y, rfl⟩ := hp
      rw [← seam_zero W₁ W₂ y]
      exact (isOrientedIsoAt_incl W₁ W₂ 1 (y, 0)).2.of_comp_right
        (isOrientedIsoAt_incl W₁ W₂ 1 (y, 0)).map_nhds (h₀ y)
    · exact (isOrientedIsoAt_inl W₁ W₂ p hp).2.of_comp_right
        (isOrientedIsoAt_inl W₁ W₂ p hp).map_nhds (h₁ p hp rfl)
  · by_cases hp : p ∈ range (inEnd W₂)
    · obtain ⟨y, rfl⟩ := hp
      rw [← GluedSpace.inl_seam, ← seam_zero W₁ W₂ y]
      exact (isOrientedIsoAt_incl W₁ W₂ 1 (y, 0)).2.of_comp_right
        (isOrientedIsoAt_incl W₁ W₂ 1 (y, 0)).map_nhds (h₀ y)
    · exact (isOrientedIsoAt_inr W₁ W₂ p hp).2.of_comp_right
        (isOrientedIsoAt_inr W₁ W₂ p hp).map_nhds (h₂ p hp rfl)

end Gluing

namespace Bord

variable {n : ℕ} {M N P Q : Closed.{u} n}

open Gluing

/-- The homeomorphism `h` is an equivalence of bordisms: on every stratum it is a diffeomorphism
preserving orientations, and it carries the germs of the collars to one another. -/
def IsEquiv (W W' : Bord M N) (h : W.carrier ≃ₜ W'.carrier) : Prop :=
  (∀ x, W.strat.IsIsoAt W'.strat h x) ∧ ∃ δ : ℝ, 0 < δ ∧
    (∀ p : M.carrier × (Ici 0 : Set ℝ),
      (p.2 : ℝ) < δ → h (W.inCollar.toFun p) = W'.inCollar.toFun p) ∧
    ∀ p : N.carrier × (Ici 0 : Set ℝ),
      (p.2 : ℝ) < δ → h (W.outCollar.toFun p) = W'.outCollar.toFun p

theorem isEquiv_refl (W : Bord M N) : IsEquiv W W (Homeomorph.refl _) :=
  ⟨fun x => Stratification.isIsoAt_id _ x, 1, one_pos, fun _ _ => rfl, fun _ _ => rfl⟩

theorem IsEquiv.symm {W W' : Bord M N} {h : W.carrier ≃ₜ W'.carrier} :
    IsEquiv W W' h → IsEquiv W' W h.symm := by
  rintro ⟨hh, δ, hδ, hin, hout⟩
  refine ⟨fun y => ?_, δ, hδ, fun p hp => ?_, fun p hp => ?_⟩
  · rw [← h.apply_symm_apply y]
    refine (hh (h.symm y)).of_comp_right (h.map_nhds_eq _) ?_
    exact (Stratification.isIsoAt_id _ _).congr (Eventually.of_forall h.symm_apply_apply)
  · rw [← hin p hp, h.symm_apply_apply]
  · rw [← hout p hp, h.symm_apply_apply]

theorem IsEquiv.trans {W W' W'' : Bord M N} {h : W.carrier ≃ₜ W'.carrier}
    {k : W'.carrier ≃ₜ W''.carrier} :
    IsEquiv W W' h → IsEquiv W' W'' k → IsEquiv W W'' (h.trans k) := by
  rintro ⟨hh, δ, hδ, hin, hout⟩ ⟨hk, δ', hδ', hin', hout'⟩
  refine ⟨fun x => Stratification.IsIsoAt.comp (f := ⇑h) (g := ⇑k) h.continuous.continuousAt
    (hh x) (hk (h x)), min δ δ', lt_min hδ hδ', fun p hp => ?_, fun p hp => ?_⟩
  · rw [Homeomorph.trans_apply, hin p (hp.trans_le (min_le_left _ _)),
      hin' p (hp.trans_le (min_le_right _ _))]
  · rw [Homeomorph.trans_apply, hout p (hp.trans_le (min_le_left _ _)),
      hout' p (hp.trans_le (min_le_right _ _))]

/-- Two equivalences glue. -/
theorem IsEquiv.exists_comp {W₁ W₁' : Bord M N} {W₂ W₂' : Bord N P}
    {f : W₁.carrier ≃ₜ W₁'.carrier} {g : W₂.carrier ≃ₜ W₂'.carrier} (h₁ : IsEquiv W₁ W₁' f)
    (h₂ : IsEquiv W₂ W₂' g) : ∃ h, IsEquiv (W₁.comp W₂) (W₁'.comp W₂') h ∧
      (∀ x, h (GluedSpace.inl _ _ x) = GluedSpace.inl _ _ (f x)) ∧
        ∀ x, h (GluedSpace.inr _ _ x) = GluedSpace.inr _ _ (g x) := by
  obtain ⟨hf, δ, hδ, hfi, hfo⟩ := h₁
  obtain ⟨hg, ε, hε, hgi, hgo⟩ := h₂
  have hfe : ∀ y, f (outEnd W₁ y) = outEnd W₁' y := fun y => hfo (y, halfLineZero) hδ
  have hge : ∀ y, g (inEnd W₂ y) = inEnd W₂' y := fun y => hgi (y, halfLineZero) hε
  have hfw : ∀ y, f.symm (outEnd W₁' y) = outEnd W₁ y := fun y => by
    rw [← hfe y, f.symm_apply_apply]
  have hgw : ∀ y, g.symm (inEnd W₂' y) = inEnd W₂ y := fun y => by
    rw [← hge y, g.symm_apply_apply]
  refine ⟨GluedSpace.congr f g (fun y => ⟨y, hfe y, hge y⟩) (fun y => ⟨y, hfw y, hgw y⟩),
    ⟨fun x => isIsoAt_of_parts W₁ W₂ x (fun p hp _ => ?_) (fun p hp _ => ?_) fun y => ?_,
    min δ ε, lt_min hδ hε, fun p hp => ?_, fun p hp => ?_⟩, fun _ => rfl, fun _ => rfl⟩
  · refine Stratification.IsIsoAt.comp (f := ⇑f) (g := GluedSpace.inl _ _) f.continuous.continuousAt
      (hf p) (isOrientedIsoAt_inl W₁' W₂' (f p) ?_).2
    rintro ⟨y, hy⟩
    exact hp ⟨y, f.injective ((hfe y).trans hy)⟩
  · refine Stratification.IsIsoAt.comp (f := ⇑g) (g := GluedSpace.inr _ _) g.continuous.continuousAt
      (hg p) (isOrientedIsoAt_inr W₁' W₂' (g p) ?_).2
    rintro ⟨y, hy⟩
    exact hp ⟨y, g.injective ((hge y).trans hy)⟩
  · refine (isOrientedIsoAt_incl W₁' W₂' 1 (y, 0)).2.congr ?_
    filter_upwards [continuous_snd.continuousAt.preimage_mem_nhds
      (Ioo_mem_nhds (neg_lt_zero.2 (lt_min hδ hε)) (lt_min hδ hε))] with q hq
    show GluedSpace.congr f g _ _ (seam W₁ W₂ q) = seam W₁' W₂' q
    rcases le_total q.2 0 with h | h
    · rw [seam_of_nonpos _ _ h, seam_of_nonpos _ _ h,
        ← hfo (q.1, ⟨-q.2, mem_Ici.2 (neg_nonneg.2 h)⟩)
          (show -q.2 < δ by linarith [hq.1, min_le_left δ ε])]
      rfl
    · rw [seam_of_nonneg _ _ h, seam_of_nonneg _ _ h,
        ← hgi (q.1, ⟨q.2, mem_Ici.2 h⟩) (show q.2 < ε by linarith [hq.2, min_le_right δ ε])]
      rfl
  · exact congrArg (GluedSpace.inl _ _) (hfi p (hp.trans_le (min_le_left _ _)))
  · exact congrArg (GluedSpace.inr _ _) (hgo p (hp.trans_le (min_le_right _ _)))

/-- Gluing respects equivalence of bordisms. -/
theorem comp_congr {W₁ W₁' : Bord M N} {W₂ W₂' : Bord N P} (h₁ : Equiv W₁ W₁')
    (h₂ : Equiv W₂ W₂') : Equiv (W₁.comp W₂) (W₁'.comp W₂') :=
  have ⟨_, hf⟩ := h₁
  have ⟨_, hg⟩ := h₂
  have ⟨h, hh, _⟩ := IsEquiv.exists_comp hf hg
  ⟨h, hh⟩

/-- The homeomorphism that changes the brackets is an equivalence. -/
theorem isEquiv_comp_assoc (W₁ : Bord M N) (W₂ : Bord N P) (W₃ : Bord P Q) :
    IsEquiv ((W₁.comp W₂).comp W₃) (W₁.comp (W₂.comp W₃))
      (GluedSpace.assoc (outEnd W₁) (inEnd W₂) (outEnd W₂) (inEnd W₃)) := by
  let Φ : Space (W₁.comp W₂) W₃ ≃ₜ Space W₁ (W₂.comp W₃) :=
    GluedSpace.assoc (outEnd W₁) (inEnd W₂) (outEnd W₂) (inEnd W₃)
  have hΦl : ∀ x, Φ (GluedSpace.inl _ _ (GluedSpace.inl _ _ x)) = GluedSpace.inl _ _ x :=
    fun _ => rfl
  have hΦm : ∀ x, Φ (GluedSpace.inl _ _ (GluedSpace.inr _ _ x)) =
      GluedSpace.inr _ _ (GluedSpace.inl _ _ x) := fun _ => rfl
  have hΦr : ∀ x, Φ (GluedSpace.inr _ _ x) = GluedSpace.inr _ _ (GluedSpace.inr _ _ x) :=
    fun _ => rfl
  refine ⟨fun x => ?_, 1, one_pos, fun p _ => rfl, fun p _ => rfl⟩
  refine isIsoAt_of_parts (W₁.comp W₂) W₃ (H := Φ) x (fun p hp _ => ?_) (fun p hp _ => ?_)
    fun y => ?_
  · refine isIsoAt_of_parts W₁ W₂ (H := Φ ∘ GluedSpace.inl _ _) p (fun q hq _ => ?_)
      (fun q hq hqp => ?_) fun y => ?_
    · exact (isOrientedIsoAt_inl W₁ (W₂.comp W₃) q hq).2
    · refine ((isOrientedIsoAt_inl W₂ W₃ q ?_).comp
          (isOrientedIsoAt_inr W₁ (W₂.comp W₃) _ ?_)).2
      · rintro ⟨y, rfl⟩
        exact hp ⟨y, hqp⟩
      · rintro ⟨y, hy⟩
        exact hq ⟨y, GluedSpace.inl_injective (isClosedEmbedding_outEnd W₂).injective
          (isClosedEmbedding_inEnd W₃).injective hy⟩
    · refine (isOrientedIsoAt_incl W₁ (W₂.comp W₃) 1 (y, 0)).2.congr
        (Eventually.of_forall fun r => ?_)
      show Φ (GluedSpace.inl _ _ (seam W₁ W₂ r)) = seam W₁ (W₂.comp W₃) r
      rcases le_total r.2 0 with h | h
      · rw [seam_of_nonpos _ _ h, seam_of_nonpos _ _ h, hΦl]
      · rw [seam_of_nonneg _ _ h, seam_of_nonneg _ _ h, hΦm]
        rfl
  · refine ((isOrientedIsoAt_inr W₂ W₃ p hp).comp
      (isOrientedIsoAt_inr W₁ (W₂.comp W₃) _ ?_)).2
    rintro ⟨y, hy⟩
    obtain ⟨z, -, hz⟩ := (GluedSpace.inl_eq_inr_iff (isClosedEmbedding_outEnd W₂).injective
      (isClosedEmbedding_inEnd W₃).injective).1 hy
    exact hp ⟨z, hz.symm⟩
  · refine ((isOrientedIsoAt_incl W₂ W₃ 1 (y, 0)).comp
      (isOrientedIsoAt_inr W₁ (W₂.comp W₃) _ ?_)).2.congr (Eventually.of_forall fun r => ?_)
    · rintro ⟨z, hz⟩
      change (W₂.comp W₃).inCollar.toFun (z, halfLineZero) = seam W₂ W₃ (y, 0) at hz
      refine (?_ : (W₂.comp W₃).inCollar.toFun (z, halfLineZero) ∉ (strat W₂ W₃).interior) ?_
      · exact fun h => lt_irrefl (0 : ℝ)
          (((W₂.comp W₃).inCollar.mem_interior_iff_in _).1 h)
      · rw [hz, seam_zero]
        exact seam_mem_interior W₂ W₃ y
    · show Φ (seam (W₁.comp W₂) W₃ r) = GluedSpace.inr _ _ (seam W₂ W₃ r)
      rcases le_total r.2 0 with h | h
      · rw [seam_of_nonpos _ _ h, seam_of_nonpos _ _ h]
        exact hΦm _
      · rw [seam_of_nonneg _ _ h, seam_of_nonneg _ _ h]
        exact hΦr _

/-- Gluing is associative up to equivalence. -/
theorem comp_assoc (W₁ : Bord M N) (W₂ : Bord N P) (W₃ : Bord P Q) :
    Equiv ((W₁.comp W₂).comp W₃) (W₁.comp (W₂.comp W₃)) :=
  ⟨_, isEquiv_comp_assoc W₁ W₂ W₃⟩

end Bord

end OrientedStratified

end
