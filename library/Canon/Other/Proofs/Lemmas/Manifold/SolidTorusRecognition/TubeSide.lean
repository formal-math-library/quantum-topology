import Canon.Other.Proofs.Lemmas.Knot.CompanionTorus.BandTube
import Canon.Other.Proofs.Lemmas.Manifold.Tube.Exterior
import Canon.Other.Proofs.Lemmas.Topology.InvarianceOfDomain
import Canon.Other.Proofs.Manifold.Tube

/-!
# Tubes that fill a side of their boundary torus

A tube whose boundary is a bicollared torus is the closed connected side of that torus which
contains one of its inner points, and its extension to an open tube can be chosen inside any open
set around it.

## Main results

* `Canon.IsTube.range_eq_side`
* `Canon.IsTube.exists_extension_subset`
-/

noncomputable section

open Set Metric Topology

namespace Canon

variable {X : Type*} [TopologicalSpace X] {τ : SolidTorus → X}

/-- The open tube about a tube may be taken inside a given open set containing the tube. -/
theorem IsTube.exists_extension_subset (hτ : IsTube τ) {U : Set X} (hU : IsOpen U)
    (hsub : range τ ⊆ U) :
    ∃ f : Circle × ℂ → X, IsOpenEmbedding f ∧ range f ⊆ U ∧ ∀ p : SolidTorus,
      τ p = f (p.1, p.2) := by
  obtain ⟨f, hf, hτf⟩ := hτ
  obtain ⟨u, v, -, hv, hu, hv0, huv⟩ := generalized_tube_lemma (isCompact_univ (X := Circle))
    (isCompact_closedBall (0 : ℂ) 1) (hU.preimage hf.continuous) (by
      rintro ⟨z, w⟩ ⟨-, hw⟩
      exact hsub ⟨(z, ⟨w, hw⟩), hτf _⟩)
  obtain ⟨ε, hε, hεv⟩ := (isCompact_closedBall (0 : ℂ) 1).exists_thickening_subset_open hv hv0
  rw [thickening_closedBall hε zero_le_one] at hεv
  have hr : IsOpenEmbedding (CompanionTorus.squash ε) :=
    .of_continuous_injective_isOpenMap (CompanionTorus.continuous_squash ε)
      (CompanionTorus.injective_squash hε) fun W hW => isOpen_image_of_continuousOn_injOn hW
        (CompanionTorus.continuous_squash ε).continuousOn
        (CompanionTorus.injective_squash hε).injOn
  refine ⟨f ∘ Prod.map id (CompanionTorus.squash ε), hf.comp (IsOpenEmbedding.id.prodMap hr),
    range_subset_iff.2 fun p => huv ⟨hu (mem_univ p.1), hεv (mem_ball_zero_iff.2 (by
      rw [add_comm]; exact CompanionTorus.norm_squash_lt hε p.2))⟩, fun p => ?_⟩
  rw [hτf]
  simp [CompanionTorus.squash_of_le (mem_closedBall_zero_iff.1 p.2.2)]

/-- A tube whose boundary is a bicollared torus is the connected side of it that contains an inner
point of the tube. -/
theorem IsTube.range_eq_side [T2Space X] (hτ : IsTube τ) {e : Torus × ℝ → X}
    (he : IsOpenEmbedding e) {V : Set X} (hVc : IsPreconnected V)
    (hside : ∀ p, e p ∈ V ↔ 0 ≤ p.2) (hfr : frontier V = range fun x => e (x, 0))
    (hbd : τ '' range SolidTorus.boundaryMap = range fun x => e (x, 0)) {p₀ : SolidTorus}
    (hp₀ : p₀ ∈ SolidTorus.openPart) (hp₀V : τ p₀ ∈ interior V) : range τ = V := by
  obtain ⟨f, hf, hτf⟩ := id hτ
  set S := range fun x => e (x, 0)
  set O := τ '' SolidTorus.openPart
  have hO : IsOpen O := by
    rw [show O = f '' (univ ×ˢ ball 0 1) by
      ext y
      constructor
      · rintro ⟨p, hp, rfl⟩
        exact ⟨(p.1, p.2), ⟨trivial, mem_ball_zero_iff.2 hp⟩, (hτf p).symm⟩
      · rintro ⟨⟨z, w⟩, ⟨-, hw⟩, rfl⟩
        exact ⟨(z, ⟨w, ball_subset_closedBall hw⟩), mem_ball_zero_iff.1 hw, hτf _⟩]
    exact hf.isOpenMap _ (isOpen_univ.prod isOpen_ball)
  have hrange : range τ = O ∪ S := by
    rw [← hbd, ← image_union, openPart_union_range_boundaryMap, image_univ]
  have hOS : Disjoint O S := by
    rw [← hbd, disjoint_image_iff hτ.isEmbedding.injective]
    exact disjoint_left.2 fun p hp ⟨b, hb⟩ => SolidTorus.boundaryMap_notMem_openPart b (hb ▸ hp)
  have hOc : IsPreconnected O := by
    refine IsPreconnected.image ?_ τ hτ.isEmbedding.continuous.continuousOn
    have : PreconnectedSpace (ball (0 : ℂ) 1) :=
      isPreconnected_iff_preconnectedSpace.1 (convex_ball _ _).isPreconnected
    have : PreconnectedSpace Circle :=
      (Circle.exp_surjective.connectedSpace Circle.exp.continuous).toPreconnectedSpace
    convert isPreconnected_range (f := fun q : Circle × ball (0 : ℂ) 1 =>
      ((q.1, ⟨q.2, ball_subset_closedBall q.2.2⟩) : SolidTorus)) (by fun_prop) using 1
    ext p
    exact ⟨fun hp => ⟨(p.1, ⟨p.2, mem_ball_zero_iff.2 hp⟩), rfl⟩,
      fun ⟨q, hq⟩ => hq ▸ mem_ball_zero_iff.1 q.2.2⟩
  have hOV : O ⊆ interior V := by
    refine hOc.subset_left_of_subset_union isOpen_interior isClosed_closure.isOpen_compl
      (disjoint_left.2 fun y hy hy' => hy' (subset_closure (interior_subset hy))) (fun y hy => ?_)
      ⟨_, mem_image_of_mem τ hp₀, hp₀V⟩
    by_contra hn
    simp only [mem_union, mem_compl_iff, not_or, not_not] at hn
    exact disjoint_left.1 hOS hy (hfr ▸ (⟨hn.2, hn.1⟩ : y ∈ frontier V))
  have hSV : S ⊆ V := range_subset_iff.2 fun x => (hside (x, 0)).2 le_rfl
  refine Subset.antisymm (hrange ▸ union_subset (hOV.trans interior_subset) hSV) ?_
  -- the collar on the side lies in the tube
  have hK : IsClosed (range τ) := (isCompact_range hτ.isEmbedding.continuous).isClosed
  set C := e '' (univ ×ˢ Ioo 0 1)
  have hC : C ⊆ O := by
    have : PreconnectedSpace Circle :=
      (Circle.exp_surjective.connectedSpace Circle.exp.continuous).toPreconnectedSpace
    refine ((isPreconnected_univ.prod isPreconnected_Ioo).image _
      he.continuous.continuousOn).subset_left_of_subset_union hO hK.isOpen_compl
      (disjoint_left.2 fun y hy hy' => hy' (hrange.ge (Or.inl hy))) (fun y hy => ?_) ?_
    · rcases em (y ∈ range τ) with h | h
      · refine (hrange.le h).imp_right ?_
        rintro ⟨x, hx⟩
        obtain ⟨p, hp, rfl⟩ := hy
        exact absurd (congrArg Prod.snd (he.injective hx)) hp.2.1.ne
      · exact Or.inr h
    · obtain ⟨b, hb, hbe⟩ := hbd.ge (mem_range_self ((1, 1) : Torus))
      have hcl : b ∈ closure SolidTorus.openPart := by
        obtain ⟨⟨z, w⟩, rfl⟩ := hb
        let F : ℝ → SolidTorus := fun r => (z, ⟨((max 0 (min r 1) : ℝ) : ℂ) * w,
          mem_closedBall_zero_iff.2 (by
            rw [norm_mul, Complex.norm_real, Circle.norm_coe, mul_one, Real.norm_eq_abs,
              abs_of_nonneg (le_max_left _ _)]
            exact max_le zero_le_one (min_le_right _ _))⟩)
        have hF : Continuous F := by fun_prop
        refine closure_mono (s := F '' Ico 0 1) ?_ ?_
        · rintro _ ⟨r, hr, rfl⟩
          show ‖((max 0 (min r 1) : ℝ) : ℂ) * (w : ℂ)‖ < 1
          rw [norm_mul, Complex.norm_real, Circle.norm_coe, mul_one, Real.norm_eq_abs,
            min_eq_left hr.2.le, max_eq_right hr.1, abs_of_nonneg hr.1]
          exact hr.2
        · convert mem_closure_image (x := (1 : ℝ)) hF.continuousAt
            (show (1 : ℝ) ∈ closure (Ico 0 1) by
              rw [closure_Ico zero_ne_one]
              exact right_mem_Icc.2 zero_le_one) using 1
          exact Prod.ext rfl (Subtype.ext (by simp [F, SolidTorus.boundaryMap]))
      obtain ⟨y, hyU, hyO⟩ := mem_closure_iff.1 (image_closure_subset_closure_image
        hτ.isEmbedding.continuous (mem_image_of_mem τ hcl)) _
        (he.isOpenMap _ (isOpen_univ.prod (isOpen_Ioo (a := (-1 : ℝ)) (b := 1))))
        (hbe ▸ ⟨((1, 1), 0), ⟨trivial, by norm_num⟩, rfl⟩)
      obtain ⟨p, hp, rfl⟩ := hyU
      refine ⟨e p, ⟨p, ⟨trivial, lt_of_le_of_ne ((hside p).1 (interior_subset (hOV hyO)))
        fun h0 => ?_, hp.2.2⟩, rfl⟩, hyO⟩
      exact disjoint_left.1 hOS hyO ⟨p.1, by rw [h0]⟩
  intro y hy
  by_contra hyK
  obtain ⟨z, hzV, hz1, hz2⟩ := hVc (O ∪ e '' (univ ×ˢ Ioo (-1) 1)) (range τ)ᶜ
    (hO.union (he.isOpenMap _ (isOpen_univ.prod isOpen_Ioo))) hK.isOpen_compl
    (fun z _ => (em (z ∈ range τ)).imp (fun h => (hrange.le h).imp_right fun ⟨x, hx⟩ =>
      ⟨(x, 0), ⟨trivial, by norm_num⟩, hx⟩) id)
    ⟨_, interior_subset (hOV (mem_image_of_mem τ hp₀)), Or.inl (mem_image_of_mem τ hp₀)⟩
    ⟨y, hy, hyK⟩
  refine hz2 (hrange.ge ?_)
  rcases hz1 with h | ⟨p, ⟨-, hp⟩, rfl⟩
  · exact Or.inl h
  · rcases ((hside p).1 hzV).eq_or_lt with h | h
    · exact Or.inr ⟨p.1, by rw [h]⟩
    · exact Or.inl (hC ⟨p, ⟨trivial, h, hp.2⟩, rfl⟩)

end Canon

end
