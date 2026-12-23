/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.FurtherTheory.GraphHQFT.ThickCone
import Canon.Lemmas.Supplements.GraphHQFT.GluedSupport
import Canon.Lemmas.Supplements.GraphHQFT.Unique.Carries
import Canon.Lemmas.Supplements.GraphHQFT.Unique.Maps
import Canon.Lemmas.Supplements.GraphHQFT.Unique.Threading
import Canon.Lemmas.Supplements.GraphHQFT.Unique.Untilt
import Canon.Lemmas.FurtherTheorems.GraphHQFT.Thickening.Piece

/-!
# The parts of a composite with their framing

The graph of a composite contains the arcs of both parts, up to an isotopy that corrects the framing
next to the inserted coupons.

## Main results

* `Supplements.GraphHQFT.exists_straightParts`: the isotopy.
-/

open Set Topology Filter Function RibbonGraphB HQFT CategoryTheory MonoidalCategory TensorCat
open FurtherTheory.GraphHQFT
open scoped Manifold ContDiff

universe w w' v' v u

noncomputable section

namespace Supplements.GraphHQFT

section Ray

variable {E E' : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup E']
  [NormedSpace ℝ E']

/-- An injective map carries the positive multiples of a vector onto those of its image. -/
theorem image_ray {A : E →L[ℝ] E'} (hA : Injective A) {u : E} (hu : u ≠ 0) :
    A '' {v | v ≠ 0 ∧ SameRay ℝ u v} = {v | v ≠ 0 ∧ SameRay ℝ (A u) v} := by
  ext v
  constructor
  · rintro ⟨v, ⟨hv, h⟩, rfl⟩
    exact ⟨(map_ne_zero_iff _ hA).2 hv, h.map A.toLinearMap⟩
  · rintro ⟨hv, h⟩
    obtain ⟨r, hr, rfl⟩ := h.exists_pos_left ((map_ne_zero_iff _ hA).2 hu) hv
    exact ⟨r • u, ⟨smul_ne_zero hr.ne' hu, SameRay.sameRay_pos_smul_right u hr⟩, map_smul A r u⟩

/-- Vectors in the same direction have the same positive multiples. -/
theorem ray_eq {u u' : E} (hu : u ≠ 0) (hu' : u' ≠ 0) (h : SameRay ℝ u u') :
    {v | v ≠ 0 ∧ SameRay ℝ u v} = {v | v ≠ 0 ∧ SameRay ℝ u' v} := by
  ext v
  exact and_congr_right fun hv => ⟨fun h' => h.symm.trans h' fun h => (hu h).elim,
    fun h' => h.trans h' fun h => (hu' h).elim⟩

end Ray

variable {V W : HQFT.Cobordism.{0} 2} {Γ : RibbonGraph V} {Λ : RibbonGraph W}
  {B : Set (Fin Λ.coupons)} {j : V.W → W.W}

/-- The velocity of the image of a curve. -/
theorem velocity_map {c : ℝ → V.W} (hj : MDifferentiableAt (𝓡∂ (2 + 1)) (𝓡∂ (2 + 1)) j (c 0))
    (hc : MDifferentiableAt 𝓘(ℝ, ℝ) (𝓡∂ (2 + 1)) c 0) : velocity (fun z => j (c z)) =
      (mfderiv (𝓡∂ (2 + 1)) (𝓡∂ (2 + 1)) j (c 0) : EuclideanSpace ℝ (Fin (2 + 1)) →L[ℝ]
        EuclideanSpace ℝ (Fin (2 + 1))) (velocity c) :=
  congrArg (fun D : ℝ →L[ℝ] EuclideanSpace ℝ (Fin (2 + 1)) => D 1)
    (HasMFDerivAt.comp (0 : ℝ) (g := j) hj.hasMFDerivAt hc.hasMFDerivAt).mfderiv

theorem mem_support_of_threading {w : W.W} (h : (threading Λ B w).Nonempty) : w ∈ Λ.support := by
  obtain ⟨_, ⟨_, r, t, ht, rfl, _⟩ | ⟨_, c, _, t, ht, rfl, _⟩⟩ := h
  exacts [.inr (mem_iUnion.2 ⟨r, (1 / 2, t, 0), ⟨rfl, ht, rfl⟩, rfl⟩), coupon_mem_support c ht]

theorem velocity_mem_threading_arc {r : Fin Λ.arcs} {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) :
    (velocity fun z => Λ.arc r (1 / 2, t, z)) ∈ threading Λ B (Λ.arc r (1 / 2, t, 0)) :=
  (threading_arc ht).ge
    ⟨(Λ.isThick_arc r).velocity_ne_zero (a := (1 / 2, t)) (mem_box ht), .refl _⟩

theorem velocity_mem_threading_coupon {c : Fin Λ.coupons} (hc : c ∈ B) {t : ℝ}
    (ht : t ∈ Icc (0 : ℝ) 1) :
    (velocity fun z => Λ.coupon c (1 / 2, t, z)) ∈ threading Λ B (Λ.coupon c (1 / 2, t, 0)) :=
  (threading_coupon hc ht).ge
    ⟨(Λ.isThick_coupon c).velocity_ne_zero (a := (1 / 2, t)) (mem_box ht), .refl _⟩

/-- All vectors of the framing at a point have the same direction. -/
theorem threading_eq_ray {w : W.W} {u : EuclideanSpace ℝ (Fin (2 + 1))}
    (h : u ∈ threading Λ B w) : threading Λ B w = {v | v ≠ 0 ∧ SameRay ℝ u v} := by
  obtain ⟨hu, r, t, ht, rfl, hr⟩ | ⟨hu, c, hc, t, ht, rfl, hr⟩ := h
  · exact (threading_arc ht).trans
      (ray_eq ((Λ.isThick_arc r).velocity_ne_zero (a := (1 / 2, t)) (mem_box ht)) hu hr)
  · exact (threading_coupon hc ht).trans
      (ray_eq ((Λ.isThick_coupon c).velocity_ne_zero (a := (1 / 2, t)) (mem_box ht)) hu hr)

/-- **A part of a graph with its framing**, up to a diffeomorphism that corrects the framing. -/
theorem carriesAt_symm_comp (hj : FurtherTheorems.GraphHQFT.IsPiece j)
    {D : W.W ≃ₘ^∞⟮𝓡∂ (2 + 1), 𝓡∂ (2 + 1)⟯ W.W} (hD : ∀ w ∈ Λ.support, D w = w)
    (h₁ : ∀ r, ∀ t ∈ Icc (0 : ℝ) 1, ∃ c : ℝ → W.W, c 0 = j (Γ.arc r (1 / 2, t, 0)) ∧
      velocity c ∈ threading Λ B (c 0) ∧
        SameRay ℝ (velocity fun z => D (c z)) (velocity fun z => j (Γ.arc r (1 / 2, t, z))))
    (h₂ : ∀ p, (threading Λ B (j p)).Nonempty → (framing Γ p).Nonempty) (p : V.W) :
    CarriesAt (𝓡∂ (2 + 1)) (𝓡∂ (2 + 1)) (framing Γ) (threading Λ B) (D.symm ∘ j) p := by
  rcases (framing Γ p).eq_empty_or_nonempty with h | ⟨_, -, r, t, ht, rfl, -⟩
  · refine (congrArg _ h).trans ((image_empty _).trans
      (not_nonempty_iff_eq_empty.1 fun h₃ => ?_).symm)
    have h₄ : j p = D.symm (j p) :=
      (D.apply_symm_apply _).symm.trans (hD _ (mem_support_of_threading h₃))
    exact (h₂ p (h₄ ▸ h₃)).ne_empty h
  obtain ⟨c, hc, hct, hcr⟩ := h₁ r t ht
  have hl := (Γ.isThick_arc r).mdifferentiableAt_line (a := (1 / 2, t)) (mem_box ht)
  have hl₀ := (Γ.isThick_arc r).velocity_ne_zero (a := (1 / 2, t)) (mem_box ht)
  have hf : framing Γ (Γ.arc r (1 / 2, t, 0)) =
      {v | v ≠ 0 ∧ SameRay ℝ (velocity fun z => Γ.arc r (1 / 2, t, z)) v} :=
    Set.ext fun v => mem_framing_arc ht
  have hc₀ : velocity c ≠ 0 := (threading_eq_ray hct ▸ hct).1
  have hcd : MDifferentiableAt 𝓘(ℝ, ℝ) (𝓡∂ (2 + 1)) c 0 := by_contra fun h =>
    hc₀ (congrArg (fun D : ℝ →L[ℝ] EuclideanSpace ℝ (Fin (2 + 1)) => D 1)
      (mfderiv_zero_of_not_mdifferentiableAt h))
  have hjd := hj.contMDiff.mdifferentiable (by simp) (Γ.arc r (1 / 2, t, 0))
  have hDd : ∀ w, MDifferentiableAt (𝓡∂ (2 + 1)) (𝓡∂ (2 + 1)) D w := D.mdifferentiable (by simp)
  have hDs : ∀ w, MDifferentiableAt (𝓡∂ (2 + 1)) (𝓡∂ (2 + 1)) D.symm w :=
    D.symm.mdifferentiable (by simp)
  have hDc : MDifferentiableAt 𝓘(ℝ, ℝ) (𝓡∂ (2 + 1)) (fun z => D (c z)) 0 :=
    MDifferentiableAt.comp (0 : ℝ) (g := D) (hDd _) hcd
  have hD₀ : D (c 0) = c 0 := hD _ (mem_support_of_threading ⟨_, hct⟩)
  let A : EuclideanSpace ℝ (Fin (2 + 1)) →L[ℝ] EuclideanSpace ℝ (Fin (2 + 1)) :=
    mfderiv (𝓡∂ (2 + 1)) (𝓡∂ (2 + 1)) j (Γ.arc r (1 / 2, t, 0))
  let A' : EuclideanSpace ℝ (Fin (2 + 1)) →L[ℝ] EuclideanSpace ℝ (Fin (2 + 1)) :=
    mfderiv (𝓡∂ (2 + 1)) (𝓡∂ (2 + 1)) D.symm (D (c 0))
  have hA : Function.Injective A :=
    (FurtherTheorems.GraphHQFT.bijective_mfderiv_of_isPreserving hj.isPreserving _).1
  have hA' : Function.Injective A' :=
    (D.symm.isLocalDiffeomorph.mfderivToContinuousLinearEquiv (by simp) _).injective
  have hv : (velocity fun z => j (Γ.arc r (1 / 2, t, z))) =
      A (velocity fun z => Γ.arc r (1 / 2, t, z)) := velocity_map hjd hl
  have hv' : (velocity fun z => D.symm (D (c z))) = A' (velocity fun z => D (c z)) :=
    velocity_map (hDs _) hDc
  simp only [D.symm_apply_apply] at hv'
  have h₃ : (velocity fun z => D (c z)) ≠ 0 := fun h =>
    hc₀ (hv'.trans ((congrArg _ h).trans (map_zero _)))
  have h₄ : A '' framing Γ (Γ.arc r (1 / 2, t, 0)) =
      {v | v ≠ 0 ∧ SameRay ℝ (velocity fun z => D (c z)) v} := by
    rw [hf, image_ray hA hl₀, ← hv]
    exact ray_eq (hv ▸ (map_ne_zero_iff _ hA).2 hl₀) h₃ hcr.symm
  have h₅ : A' '' {v | v ≠ 0 ∧ SameRay ℝ (velocity fun z => D (c z)) v} = threading Λ B (c 0) := by
    rw [image_ray hA' h₃, ← hv', threading_eq_ray hct]
  have h₆ : j (Γ.arc r (1 / 2, t, 0)) = D (c 0) := hc.symm.trans hD₀.symm
  refine (mfderiv_comp_image hjd (hDs _) _).trans ((congrArg _ h₄).trans ?_)
  rw [h₆]
  exact h₅.trans (congrArg _ ((D.symm_apply_apply _).symm.trans (congrArg D.symm h₆.symm)))

theorem framing_nonempty {r : Fin Γ.arcs} {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) :
    (framing Γ (Γ.arc r (1 / 2, t, 0))).Nonempty :=
  ⟨_, (mem_framing_arc ht).2
    ⟨(Γ.isThick_arc r).velocity_ne_zero (a := (1 / 2, t)) (mem_box ht), .refl _⟩⟩

variable {X : Type v'} [TopologicalSpace X] {x : X} {k : Type w} [Field k] {G : Type w'} [Group G]
  {C : Type u} [Category.{v} C] [Preadditive C] [Linear k C] [MonoidalCategory C]
  [RightRigidCategory C] {S : BraidedGCrossed k G C} {φ : FundamentalGroup.Concat X x ≃* G}
  {L M N : ColouredSurface S φ} {P : ColouredCobordism L M} {R : ColouredCobordism M N}
  {Q : ColouredCobordism L N} (K : P.Composite R Q)

/-- The coupons that are inserted in a composite. -/
def inserted : Set (Fin Q.graph.coupons) :=
  range fun a => (K.junction a).coupon

/-- The arcs of both parts end in the same points of the surface between them. -/
theorem framing_nonempty_iff {p : P.space.W} {q : R.space.W} (h : K.j₀ p = K.j₁ q) :
    (framing P.graph p).Nonempty ↔ (framing R.graph q).Nonempty := by
  obtain ⟨m, rfl, rfl⟩ := exists_toFun_eq K h
  refine ⟨fun h => ?_, fun h => ?_⟩
  · have hm := (P.target.mem_marks m).1
      (mem_support_of_threading (B := ∅) (h.mono subset_union_left))
    exact (congrArg (fun w => (framing R.graph w).Nonempty) (R.source.apply_mark ⟨m, hm⟩)).mpr
      (framing_nonempty (RibbonGraph.level_mem _))
  · have hm := (R.source.mem_marks m).1
      (mem_support_of_threading (B := ∅) (h.mono subset_union_left))
    exact (congrArg (fun w => (framing P.graph w).Nonempty) (P.target.apply_mark ⟨m, hm⟩)).mpr
      (framing_nonempty (RibbonGraph.level_mem _))

/-- The framed lines of a composite consist of those of both parts. -/
theorem exists_framing_of_threading {w : Q.space.W}
    (h : (threading Q.graph (inserted K) w).Nonempty) :
    (∃ p, K.j₀ p = w ∧ (framing P.graph p).Nonempty) ∨
      ∃ q, K.j₁ q = w ∧ (framing R.graph q).Nonempty := by
  obtain ⟨_, ⟨-, i, t, ht, rfl, -⟩ | ⟨-, _, ⟨a, rfl⟩, t, ht, rfl, -⟩⟩ := h
  · obtain ⟨r | r, rfl⟩ := K.bijective_arc.2 i
    · obtain ⟨t', ht', h, -⟩ := K.part₀.isPart.2.2.1 r _ (mem_box ht)
      exact .inl ⟨_, h.symm, framing_nonempty ht'⟩
    · obtain ⟨t', ht', h, -⟩ := K.part₁.isPart.2.2.1 r _ (mem_box ht)
      exact .inr ⟨_, h.symm, framing_nonempty ht'⟩
  · rcases le_total t (1 / 2) with h | h
    · obtain ⟨t', ht', h, -⟩ := (K.junction a).bottom_eq t ⟨ht.1, h⟩
      exact .inl ⟨_, h.symm, framing_nonempty ht'⟩
    · obtain ⟨t', ht', h, -⟩ := (K.junction a).top_eq t ⟨h, ht.2⟩
      exact .inr ⟨_, h.symm, framing_nonempty ht'⟩

/-- The parameters of a point of an arc in a part are unique. -/
theorem arc_injective (hj : Function.Injective j) {r r' : Fin Γ.arcs} {t t' : ℝ}
    (ht : t ∈ Icc (0 : ℝ) 1) (ht' : t' ∈ Icc (0 : ℝ) 1)
    (h : j (Γ.arc r (1 / 2, t, 0)) = j (Γ.arc r' (1 / 2, t', 0))) : r = r' ∧ t = t' := by
  obtain rfl : r = r' := by_contra fun hn => disjoint_left.1 (Γ.arc_disjoint _ _ hn)
    (mem_image_of_mem _ (mem_box ht)) (hj h ▸ mem_image_of_mem _ (mem_box ht'))
  exact ⟨rfl, congrArg (fun p : ℝ × ℝ × ℝ => p.2.1)
    (Γ.injOn_thick (.inl r) (mem_box ht) (mem_box ht') (hj h))⟩

/-- **The parts of a composite with their framing**: an isotopy that fixes the graph corrects the
framing of the composite next to the inserted coupons, so that it is that of both parts. -/
theorem exists_straightParts {O : Set Q.space.W} (hO : IsOpen O) (hQO : Q.graph.support ⊆ O) :
    ∃ D : Clasper.SupportedIsotopy (𝓡∂ (2 + 1)) Q.space.W, D.support ⊆ O ∧
      (∀ u, ∀ w ∈ Q.graph.support, D.toFun u w = w) ∧
      (∀ u e, ∀ z ∈ Icc (0 : ℝ) 1,
        D.toFun u (Q.graph.rise e (1 / 2, 1 / 2) z) = Q.graph.rise e (1 / 2, 1 / 2) z) ∧
      (∀ c, ∀ p ∈ Q.graph.face (.inr c), SameRay ℝ (velocity (Q.graph.rise (.inr c) p))
        (velocity fun z => D.toFun 1 (Q.graph.rise (.inr c) p z))) ∧
      (∀ p, CarriesAt (𝓡∂ (2 + 1)) (𝓡∂ (2 + 1)) (framing P.graph) (threading Q.graph (inserted K))
        ((D.diffeo 1).symm ∘ K.j₀) p) ∧
      ∀ q, CarriesAt (𝓡∂ (2 + 1)) (𝓡∂ (2 + 1)) (framing R.graph) (threading Q.graph (inserted K))
        ((D.diffeo 1).symm ∘ K.j₁) q := by
  obtain ⟨D, hDO, hDs, hDm, hDc, h₀, h₁⟩ := exists_untilt K hO hQO
  refine ⟨D, hDO, hDs, hDm, hDc, ?_, ?_⟩
  · refine carriesAt_symm_comp (FurtherTheorems.GraphHQFT.isPiece_left K.toManifoldGluing)
      (D := D.diffeo 1) (hDs 1) (fun r t ht => ?_) fun p hp => ?_
    · obtain ⟨⟨s, t', z⟩, ⟨rfl : s = 1 / 2, ht' : t' ∈ Icc (0 : ℝ) 1, rfl : z = 0⟩, h⟩ | h :=
        image_arc_subset₀ K r ⟨_, ⟨(1 / 2, t, 0), ⟨rfl, ht, rfl⟩, rfl⟩, rfl⟩
      · obtain ⟨t'', ht'', h', hr⟩ := h₀ r t' ht'
        obtain ⟨-, rfl⟩ := arc_injective K.isClosedEmbedding₀.injective ht ht'' (h.symm.trans h')
        exact ⟨fun z => Q.graph.arc (K.part₀.arc r) (1 / 2, t', z), h,
          velocity_mem_threading_arc ht', hr⟩
      · obtain ⟨a, t', ht', h⟩ := mem_iUnion.1 h
        have hI : t' ∈ Icc (0 : ℝ) 1 := Icc_subset_Icc_right (by norm_num) ht'
        obtain ⟨t'', ht'', h', hr⟩ := (K.junction a).bottom_eq t' ht'
        obtain ⟨rfl, rfl⟩ := arc_injective K.isClosedEmbedding₀.injective ht ht'' (h.symm.trans h')
        have hv := (Q.graph.isThick_coupon (K.junction a).coupon).velocity_ne_zero
          (a := (1 / 2, t')) (mem_box hI)
        exact ⟨fun z => Q.graph.coupon (K.junction a).coupon (1 / 2, t', z), h,
          velocity_mem_threading_coupon (B := inserted K) (mem_range_self a) hI,
          (hDc _ (1 / 2, t') (mk_mem_prod (by norm_num) hI)).symm.trans hr fun h => (hv h).elim⟩
    · rcases exists_framing_of_threading K hp with ⟨p', h, hp'⟩ | ⟨q, h, hq⟩
      · exact K.isClosedEmbedding₀.injective h ▸ hp'
      · exact (framing_nonempty_iff K h.symm).2 hq
  · refine carriesAt_symm_comp (FurtherTheorems.GraphHQFT.isPiece_right K.toManifoldGluing)
      (D := D.diffeo 1) (hDs 1) (fun r t ht => ?_) fun q hq => ?_
    · obtain ⟨⟨s, t', z⟩, ⟨rfl : s = 1 / 2, ht' : t' ∈ Icc (0 : ℝ) 1, rfl : z = 0⟩, h⟩ | h :=
        image_arc_subset₁ K r ⟨_, ⟨(1 / 2, t, 0), ⟨rfl, ht, rfl⟩, rfl⟩, rfl⟩
      · obtain ⟨t'', ht'', h', hr⟩ := h₁ r t' ht'
        obtain ⟨-, rfl⟩ := arc_injective K.isClosedEmbedding₁.injective ht ht'' (h.symm.trans h')
        exact ⟨fun z => Q.graph.arc (K.part₁.arc r) (1 / 2, t', z), h,
          velocity_mem_threading_arc ht', hr⟩
      · obtain ⟨a, t', ht', h⟩ := mem_iUnion.1 h
        have hI : t' ∈ Icc (0 : ℝ) 1 := Icc_subset_Icc_left (by norm_num) ht'
        obtain ⟨t'', ht'', h', hr⟩ := (K.junction a).top_eq t' ht'
        obtain ⟨rfl, rfl⟩ := arc_injective K.isClosedEmbedding₁.injective ht ht'' (h.symm.trans h')
        have hv := (Q.graph.isThick_coupon (K.junction a).coupon).velocity_ne_zero
          (a := (1 / 2, t')) (mem_box hI)
        exact ⟨fun z => Q.graph.coupon (K.junction a).coupon (1 / 2, t', z), h,
          velocity_mem_threading_coupon (B := inserted K) (mem_range_self a) hI,
          (hDc _ (1 / 2, t') (mk_mem_prod (by norm_num) hI)).symm.trans hr fun h => (hv h).elim⟩
    · rcases exists_framing_of_threading K hq with ⟨p, h, hp⟩ | ⟨q', h, hq'⟩
      · exact (framing_nonempty_iff K h).1 hp
      · exact K.isClosedEmbedding₁.injective h ▸ hq'

end Supplements.GraphHQFT
