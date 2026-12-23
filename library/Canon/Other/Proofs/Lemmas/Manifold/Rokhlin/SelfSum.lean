import Canon.Other.Proofs.Lemmas.Manifold.ConnectedSum.Disc
import Canon.Other.Proofs.Lemmas.Manifold.ConnectedSum.Flip
import Canon.Other.Proofs.Lemmas.Manifold.Descent
import Canon.Other.Proofs.Lemmas.Manifold.Rokhlin.SumDefs

/-!
# Sums of a manifold with itself exist

Two disjoint discs of opposite orientations in a closed oriented three-manifold give an involution
of the doubly punctured manifold, the identity outside the discs and the reversal of the radius
from one to the other. Its quotient is a closed oriented manifold, the sum of the manifold with
itself.

## Main result

* `Canon.exists_isSelfSumBy`.
-/

noncomputable section

open Set Metric Function Topology TopologicalSpace Module
open scoped Manifold ContDiff

namespace Canon

private abbrev E₃ := EuclideanSpace ℝ (Fin 3)

variable {P : Type} [TopologicalSpace P] [ChartedSpace E₃ P] [IsManifold (𝓡 3) ∞ P]
  {oP : ManifoldOrientation (𝓡 3) P} {a b : E₃ → P}

namespace SelfSumGlue

variable (a b) in
/-- The points of the manifold other than the two centres. -/
def Source : Opens P := puncturedAt (𝓡 3) (a 0) ⊓ puncturedAt (𝓡 3) (b 0)

open Classical in
variable (a b) in
/-- The exchange of the two punctured unit balls over the reversed radius, the identity outside
them. -/
def exchange (x : P) : P :=
  if x ∈ a '' puncturedUnitBall 3 then b (radiusFlip (invFun a x))
  else if x ∈ b '' puncturedUnitBall 3 then a (radiusFlip (invFun b x)) else x

variable (ha : IsOpenEmbedding a) (hb : IsOpenEmbedding b)
  (hd : Disjoint (a '' closedBall 0 1) (b '' closedBall 0 1))

/-- The punctured ball lies in the closed one. -/
theorem puncturedUnitBall_subset : puncturedUnitBall 3 ⊆ closedBall (0 : E₃) 1 :=
  sdiff_subset.trans ball_subset_closedBall

include ha hd

omit hd [ChartedSpace E₃ P] [IsManifold (𝓡 3) ∞ P] in
/-- On the first ball the exchange is the reversal into the second. -/
theorem exchange_left {v : E₃} (hv : v ∈ puncturedUnitBall 3) :
    exchange a b (a v) = b (radiusFlip v) := by
  rw [exchange, if_pos (mem_image_of_mem a hv), leftInverse_invFun ha.injective v]

include hb

omit ha [ChartedSpace E₃ P] [IsManifold (𝓡 3) ∞ P] in
/-- On the second ball the exchange is the reversal into the first. -/
theorem exchange_right {v : E₃} (hv : v ∈ puncturedUnitBall 3) :
    exchange a b (b v) = a (radiusFlip v) := by
  rw [exchange, if_neg, if_pos (mem_image_of_mem b hv), leftInverse_invFun hb.injective v]
  rintro ⟨w, hw, e⟩
  exact hd.le_bot ⟨⟨w, puncturedUnitBall_subset hw, e⟩,
    mem_image_of_mem b (puncturedUnitBall_subset hv)⟩

omit [ChartedSpace E₃ P] [IsManifold (𝓡 3) ∞ P] in
/-- The exchange is an involution. -/
theorem exchange_exchange (x : P) : exchange a b (exchange a b x) = x := by
  by_cases h₁ : x ∈ a '' puncturedUnitBall 3
  · obtain ⟨v, hv, rfl⟩ := h₁
    rw [exchange_left ha hv, exchange_right hb hd (radiusFlip_mem hv),
      radiusFlip_radiusFlip hv]
  by_cases h₂ : x ∈ b '' puncturedUnitBall 3
  · obtain ⟨v, hv, rfl⟩ := h₂
    rw [exchange_right hb hd hv, exchange_left ha (radiusFlip_mem hv),
      radiusFlip_radiusFlip hv]
  have : exchange a b x = x := by rw [exchange, if_neg h₁, if_neg h₂]
  rw [this, this]

omit hb [IsManifold (𝓡 3) ∞ P] in
/-- A point of a punctured ball is in the source. -/
theorem mem_source_left {v : E₃} (hv : v ∈ puncturedUnitBall 3) : a v ∈ Source a b :=
  ⟨fun e => hv.2 (ha.injective e), fun e => hd.le_bot
    ⟨⟨v, puncturedUnitBall_subset hv, e⟩, mem_image_of_mem b (mem_closedBall_self zero_le_one)⟩⟩

omit ha [IsManifold (𝓡 3) ∞ P] in
/-- A point of the second punctured ball is in the source. -/
theorem mem_source_right {v : E₃} (hv : v ∈ puncturedUnitBall 3) : b v ∈ Source a b :=
  ⟨fun e => hd.le_bot
    ⟨mem_image_of_mem a (mem_closedBall_self zero_le_one), ⟨v, puncturedUnitBall_subset hv, e⟩⟩,
    fun e => hv.2 (hb.injective e)⟩

omit [IsManifold (𝓡 3) ∞ P] in
/-- The exchange keeps the source. -/
theorem exchange_mem {x : P} (hx : x ∈ Source a b) : exchange a b x ∈ Source a b := by
  by_cases h₁ : x ∈ a '' puncturedUnitBall 3
  · obtain ⟨v, hv, rfl⟩ := h₁
    exact exchange_left ha hv ▸ mem_source_right hb hd (radiusFlip_mem hv)
  by_cases h₂ : x ∈ b '' puncturedUnitBall 3
  · obtain ⟨v, hv, rfl⟩ := h₂
    exact exchange_right hb hd hv ▸ mem_source_left ha hd (radiusFlip_mem hv)
  rwa [exchange, if_neg h₁, if_neg h₂]

end SelfSumGlue

open SelfSumGlue in
/-- Two disjoint discs of opposite orientations of a closed oriented three-manifold give a closed
oriented sum of the manifold with itself. -/
theorem exists_isSelfSumBy {P : ClosedOrientedManifold 3} {a b : E₃ → P.carrier}
    (hA : IsOrientedDisc P.orientation a) (hB : IsOrientedDisc (-P.orientation) b)
    (hd : Disjoint (a '' closedBall 0 1) (b '' closedBall 0 1)) :
    ∃ (N : ClosedOrientedManifold 3)
      (ψ : ↥(puncturedAt (𝓡 3) (a 0) ⊓ puncturedAt (𝓡 3) (b 0)) → N.carrier),
      IsSelfSumBy P.orientation N.orientation a b ψ := by
  classical
  have hn : (∞ : WithTop ℕ∞) ≠ 0 := by simp
  have ha := hA.isOpenEmbedding
  have hb := hB.isOpenEmbedding
  let D : Opens P.carrier := Source a b
  let sw : D → D := fun x => ⟨exchange a b x, exchange_mem ha hb hd x.2⟩
  have hsw : ∀ x, sw (sw x) = x := fun x => Subtype.ext (exchange_exchange ha hb hd x)
  let U : Opens E₃ := ⟨puncturedUnitBall 3, isOpen_puncturedUnitBall 3⟩
  let La : U → D := fun u => ⟨a u, mem_source_left ha hd u.2⟩
  let Lb : U → D := fun u => ⟨b u, mem_source_right hb hd u.2⟩
  let F : U → U := fun u => ⟨radiusFlip (u : E₃), radiusFlip_mem u.2⟩
  have hswa : sw ∘ La = Lb ∘ F := funext fun u => Subtype.ext (exchange_left ha u.2)
  have hswb : sw ∘ Lb = La ∘ F := funext fun u => Subtype.ext (exchange_right hb hd u.2)
  have hLa : IsLocalDiffeomorph (𝓡 3) (𝓡 3) ∞ La := fun u =>
    (D.isLocalDiffeomorph_val (La u)).of_comp
      ((ha.continuous.comp continuous_subtype_val).subtype_mk _).continuousAt
      ((U.isLocalDiffeomorph_val u).comp (K := 𝓡 3) (P := P.carrier) (hA.isLocalDiffeomorph u))
  have hLb : IsLocalDiffeomorph (𝓡 3) (𝓡 3) ∞ Lb := fun u =>
    (D.isLocalDiffeomorph_val (Lb u)).of_comp
      ((hb.continuous.comp continuous_subtype_val).subtype_mk _).continuousAt
      ((U.isLocalDiffeomorph_val u).comp (K := 𝓡 3) (P := P.carrier) (hB.isLocalDiffeomorph u))
  have hFc : Continuous F :=
    (contDiffOn_radiusFlip.continuousOn.comp_continuous continuous_subtype_val
      fun u => u.2).subtype_mk _
  have hF : IsLocalDiffeomorph (𝓡 3) (𝓡 3) ∞ F := fun u =>
    (U.isLocalDiffeomorph_val (F u)).of_comp hFc.continuousAt
      ((U.isLocalDiffeomorph_val u).comp (K := 𝓡 3) (P := E₃)
        (isLocalDiffeomorphAt_radiusFlip u.2))
  set W : Set D := range La ∪ range Lb
  have hWopen : IsOpen W :=
    hLa.isOpenMap.isOpen_range.union hLb.isOpenMap.isOpen_range
  have hmemW : ∀ x : D, x ∉ W → sw x = x := fun x hx => by
    refine Subtype.ext ?_
    have h₁ : (x : P.carrier) ∉ a '' puncturedUnitBall 3 := fun ⟨v, hv, e⟩ =>
      hx (.inl ⟨⟨v, hv⟩, Subtype.ext e⟩)
    have h₂ : (x : P.carrier) ∉ b '' puncturedUnitBall 3 := fun ⟨v, hv, e⟩ =>
      hx (.inr ⟨⟨v, hv⟩, Subtype.ext e⟩)
    show exchange a b x = x
    rw [exchange, if_neg h₁, if_neg h₂]
  have hswd : ∀ x ∈ W, IsLocalDiffeomorphAt (𝓡 3) (𝓡 3) ∞ sw x := by
    rintro _ (⟨u, rfl⟩ | ⟨u, rfl⟩)
    · exact (hLa u).of_comp_right (hswa ▸ (hF u).comp (K := 𝓡 3) (P := D) (hLb (F u)))
    · exact (hLb u).of_comp_right (hswb ▸ (hF u).comp (K := 𝓡 3) (P := D) (hLa (F u)))
  have hswW : ∀ x ∈ W, sw x ∈ W := by
    rintro _ (⟨u, rfl⟩ | ⟨u, rfl⟩)
    · exact .inr ⟨F u, (congrFun hswa u).symm⟩
    · exact .inl ⟨F u, (congrFun hswb u).symm⟩
  -- orientations
  set oD := P.orientation.restrict D
  have hswo : ∀ x ∈ W, PreservesOrientationAt oD oD sw x := by
    set s := (standardOrientation 3).restrict U
    have hFo : ∀ u, PreservesOrientationAt s (-s) F u := fun u => by
      refine preservesOrientationAt_neg_left_iff.1 (PreservesOrientationAt.of_comp_left
        (g := (Subtype.val : U → E₃)) (o'' := standardOrientation 3)
        ((standardOrientation 3).isOrientationPreserving_restrict U (F u)) ?_
        ((U.isLocalDiffeomorph_val _).mdifferentiableAt hn) ((hF u).mdifferentiableAt hn))
      refine PreservesOrientationAt.comp (o' := -standardOrientation 3) (g := radiusFlip)
        (preservesOrientationAt_neg_left_iff.2 (preservesOrientationAt_radiusFlip (m := 2) u.2))
        (preservesOrientationAt_neg_neg_iff.2
          ((standardOrientation 3).isOrientationPreserving_restrict U u))
        ((isLocalDiffeomorphAt_radiusFlip u.2).mdifferentiableAt hn)
        ((U.isLocalDiffeomorph_val u).mdifferentiableAt hn)
    have hLao : ∀ u, PreservesOrientationAt s oD La u := fun u =>
      PreservesOrientationAt.of_comp_left (g := (Subtype.val : D → P.carrier))
        (P.orientation.isOrientationPreserving_restrict D (La u))
        (PreservesOrientationAt.comp (g := a) (hA.preservesOrientationAt u)
          ((standardOrientation 3).isOrientationPreserving_restrict U u)
          ((hA.isLocalDiffeomorph _).mdifferentiableAt hn)
          ((U.isLocalDiffeomorph_val u).mdifferentiableAt hn))
        ((D.isLocalDiffeomorph_val _).mdifferentiableAt hn) ((hLa u).mdifferentiableAt hn)
    have hLbo : ∀ u, PreservesOrientationAt (-s) oD Lb u := fun u =>
      preservesOrientationAt_neg_left_iff.2 (PreservesOrientationAt.of_comp_left
        (g := (Subtype.val : D → P.carrier))
        (preservesOrientationAt_neg_neg_iff.2
          (P.orientation.isOrientationPreserving_restrict D (Lb u)))
        (PreservesOrientationAt.comp (g := b) (hB.preservesOrientationAt u)
          ((standardOrientation 3).isOrientationPreserving_restrict U u)
          ((hB.isLocalDiffeomorph _).mdifferentiableAt hn)
          ((U.isLocalDiffeomorph_val u).mdifferentiableAt hn))
        ((D.isLocalDiffeomorph_val _).mdifferentiableAt hn) ((hLb u).mdifferentiableAt hn))
    rintro _ (⟨u, rfl⟩ | ⟨u, rfl⟩)
    · refine PreservesOrientationAt.of_comp_right (g := sw) (hLao u) ?_
        ((hswd _ (.inl ⟨u, rfl⟩)).mdifferentiableAt hn) ((hLa u).mdifferentiableAt hn)
      rw [hswa]
      exact (hLbo (F u)).comp (hFo u) ((hLb _).mdifferentiableAt hn) ((hF u).mdifferentiableAt hn)
    · refine PreservesOrientationAt.of_comp_right (g := sw) (hLbo u) ?_
        ((hswd _ (.inr ⟨u, rfl⟩)).mdifferentiableAt hn) ((hLb u).mdifferentiableAt hn)
      rw [hswb]
      exact (hLao (F u)).comp (preservesOrientationAt_neg_left_iff.2 (hFo u))
        ((hLa _).mdifferentiableAt hn) ((hF u).mdifferentiableAt hn)
  -- the quotient
  let rel : Setoid D :=
    { r := fun x y => y = x ∨ y = sw x
      iseqv := by
        refine ⟨fun _ => .inl rfl, ?_, ?_⟩
        · rintro x y (rfl | rfl)
          exacts [.inl rfl, .inr (hsw x).symm]
        · rintro x y z (rfl | rfl) (rfl | rfl)
          exacts [.inl rfl, .inr rfl, .inr rfl, .inl (hsw x)] }
  let f : D → Quotient rel := Quotient.mk rel
  have hs : Surjective f := Quotient.mk_surjective
  have hfe : ∀ x y, f x = f y ↔ y = x ∨ y = sw x := fun x y => Quotient.eq
  have hquot : IsQuotientMap f := isQuotientMap_quotient_mk'
  have hopen : IsOpenMap f := fun V hV => by
    refine hquot.isOpen_preimage.1 ?_
    have e : f ⁻¹' (f '' V) = V ∪ W ∩ sw ⁻¹' V := by
      ext y
      constructor
      · rintro ⟨x, hx, e⟩
        rcases (hfe x y).1 e with rfl | rfl
        · exact .inl hx
        · by_cases h : x ∈ W
          · exact .inr ⟨hswW x h, by show sw (sw x) ∈ V; rwa [hsw]⟩
          · exact .inl ((hmemW x h).symm ▸ hx)
      · rintro (hy | ⟨-, hy⟩)
        exacts [⟨y, hy, rfl⟩, ⟨sw y, hy, (hfe _ _).2 (.inr (hsw y).symm)⟩]
    rw [e]
    exact hV.union (ContinuousOn.isOpen_inter_preimage
      (fun x hx => (hswd x hx).contMDiffAt.continuousAt.continuousWithinAt) hWopen hV)
  have hloc : IsLocalHomeomorph f := by
    rw [isLocalHomeomorph_iff_isOpenEmbedding_restrict]
    intro x
    obtain ⟨V, hV, hxV, hVinj⟩ : ∃ V : Set D, IsOpen V ∧ x ∈ V ∧
        ∀ y ∈ V, y ∈ W → sw y ∉ V := by
      by_cases hx : x ∈ W
      · have hne : sw x ≠ x := by
          intro e
          rcases hx with ⟨u, rfl⟩ | ⟨u, rfl⟩
          · exact hd.le_bot ⟨⟨u, puncturedUnitBall_subset u.2, rfl⟩, ⟨_,
              puncturedUnitBall_subset (F u).2, congrArg Subtype.val
                ((congrFun hswa u).symm.trans e)⟩⟩
          · exact hd.le_bot ⟨⟨_, puncturedUnitBall_subset (F u).2,
              congrArg Subtype.val ((congrFun hswb u).symm.trans e)⟩,
              ⟨u, puncturedUnitBall_subset u.2, rfl⟩⟩
        obtain ⟨V, V', hV, hV', hxV, hxV', hdis⟩ := t2_separation hne.symm
        refine ⟨V ∩ (W ∩ sw ⁻¹' V'), hV.inter (ContinuousOn.isOpen_inter_preimage
          (fun y hy => (hswd y hy).contMDiffAt.continuousAt.continuousWithinAt) hWopen hV'),
          ⟨hxV, hx, hxV'⟩, fun y hy _ h => hdis.le_bot ⟨h.1, hy.2.2⟩⟩
      · have hC : ∀ {c : E₃ → P.carrier}, Continuous c →
            IsOpen ((Subtype.val : D → P.carrier) ⁻¹' (c '' closedBall 0 (1 / 2))ᶜ) :=
          fun hc => (((isCompact_closedBall _ _).image hc).isClosed.isOpen_compl).preimage
            continuous_subtype_val
        refine ⟨_, (hC ha.continuous).inter (hC hb.continuous), ⟨?_, ?_⟩, ?_⟩
        · rintro ⟨v, hv, e⟩
          exact hx (.inl ⟨⟨v, closedBall_subset_ball (by norm_num) hv,
            fun h => x.2.1 (by rw [← e, mem_singleton_iff.1 h]; rfl)⟩, Subtype.ext e⟩)
        · rintro ⟨v, hv, e⟩
          exact hx (.inr ⟨⟨v, closedBall_subset_ball (by norm_num) hv,
            fun h => x.2.2 (by rw [← e, mem_singleton_iff.1 h]; rfl)⟩, Subtype.ext e⟩)
        · rintro _ ⟨hy₁, hy₂⟩ (⟨u, rfl⟩ | ⟨u, rfl⟩) ⟨h₁, h₂⟩
          · refine h₂ ⟨(F u : E₃), mem_closedBall_zero_iff.2 ?_,
              congrArg Subtype.val (congrFun hswa u).symm⟩
            rw [show (F u : E₃) = radiusFlip (u : E₃) from rfl, norm_radiusFlip u.2]
            by_contra hlt
            exact hy₁ ⟨u, mem_closedBall_zero_iff.2 (by linarith [not_le.1 hlt]), rfl⟩
          · refine h₁ ⟨(F u : E₃), mem_closedBall_zero_iff.2 ?_,
              congrArg Subtype.val (congrFun hswb u).symm⟩
            rw [show (F u : E₃) = radiusFlip (u : E₃) from rfl, norm_radiusFlip u.2]
            by_contra hlt
            exact hy₂ ⟨u, mem_closedBall_zero_iff.2 (by linarith [not_le.1 hlt]), rfl⟩
    refine ⟨V, hV.mem_nhds hxV, .of_continuous_injective_isOpenMap
      (hquot.continuous.comp continuous_subtype_val) (fun y z e => ?_) (hopen.domRestrict hV)⟩
    rcases (hfe _ _).1 e with h | h
    · exact Subtype.ext h.symm
    · by_cases hy : (y : D) ∈ W
      · exact absurd (h ▸ z.2) (hVinj _ y.2 hy)
      · exact Subtype.ext ((h.trans (hmemW _ hy)).symm)
  have hlifts : HasSmoothLifts (𝓡 3) ∞ f := fun x y e => by
    rcases (hfe x y).1 e with rfl | rfl
    · exact ⟨id, contMDiffAt_id, rfl, .rfl⟩
    by_cases hx : x ∈ W
    · exact ⟨sw, (hswd x hx).contMDiffAt, rfl,
        .of_forall fun z => (hfe _ _).2 (.inr (hsw z).symm)⟩
    · exact ⟨id, contMDiffAt_id, (hmemW x hx).symm, .rfl⟩
  let : ChartedSpace E₃ (Quotient rel) := hloc.chartedSpace hs
  have hman : IsManifold (𝓡 3) ∞ (Quotient rel) := hlifts.isManifold hloc hs
  have hld : IsLocalDiffeomorph (𝓡 3) (𝓡 3) ∞ f := hlifts.isLocalDiffeomorph hloc hs
  obtain ⟨o, ho⟩ : ∃ o : ManifoldOrientation (𝓡 3) (Quotient rel),
      IsOrientationPreserving oD o f := by
    let r : Quotient rel → Orientation ℝ E₃ (Fin (finrank ℝ E₃)) := fun z =>
      pushOrientation (LinearEquiv.ofBijective
        (differential (𝓡 3) (𝓡 3) f (hs z).choose).toLinearMap
        (bijective_differential (hld _) hn)) (oD.orient (hs z).choose)
    have hr : ∀ x, PreservesOrientation (differential (𝓡 3) (𝓡 3) f x).toLinearMap
        (oD.orient x) (r (f x)) := fun x => by
      have hp : PreservesOrientation
          (differential (𝓡 3) (𝓡 3) f (hs (f x)).choose).toLinearMap
          (oD.orient (hs (f x)).choose) (r (f x)) :=
        preservesOrientation_push (LinearEquiv.ofBijective
          (differential (𝓡 3) (𝓡 3) f (hs (f x)).choose).toLinearMap
          (bijective_differential (hld _) hn)) (oD.orient _)
      generalize (hs (f x)).choose = y, (hs (f x)).choose_spec = hy at hp
      rcases (hfe x y).1 hy.symm with rfl | rfl
      · exact hp
      by_cases hx : x ∈ W
      · have hcomp : differential (𝓡 3) (𝓡 3) f x =
            (differential (𝓡 3) (𝓡 3) f (sw x)).comp (differential (𝓡 3) (𝓡 3) sw x) := by
          rw [← differential_comp ((hld _).mdifferentiableAt hn)
            ((hswd x hx).mdifferentiableAt hn)]
          exact congrArg (fun g => differential (𝓡 3) (𝓡 3) g x)
            (funext fun z => (hfe _ _).2 (.inr rfl))
        rw [hcomp]
        exact PreservesOrientation.comp (hswo x hx) hp
      · rwa [hmemW x hx] at hp
    refine ⟨⟨r, fun z => ?_⟩, hr⟩
    obtain ⟨x, rfl⟩ := hs z
    exact oD.eventually_preserves_of_map r ((hld x).contMDiffAt.of_le (by simp))
      (hld.isOpenMap.nhds_le x) (.of_forall fun y => hr y)
  -- Hausdorff and compact
  have : T2Space (Quotient rel) := by
    rw [t2Space_iff_of_isOpenQuotientMap ⟨hs, hquot.continuous, hopen⟩]
    let K : Set (P.carrier × P.carrier) := (fun q : E₃ × E₃ => (a q.1, b q.2)) ''
      ((closedBall 0 1 ×ˢ closedBall 0 1) ∩ {q | ‖q.1‖ + ‖q.2‖ = 1 ∧ ‖q.1‖ • q.2 = ‖q.2‖ • q.1})
    have hK : IsClosed K := by
      refine (IsCompact.image (((isCompact_closedBall _ _).prod
        (isCompact_closedBall _ _)).inter_right ?_) ?_).isClosed
      · exact (isClosed_eq (by fun_prop) continuous_const).inter
          (isClosed_eq (by fun_prop) (by fun_prop))
      · exact (ha.continuous.comp continuous_fst).prodMk (hb.continuous.comp continuous_snd)
    have hKeq : ∀ x y : D, ((x : P.carrier), (y : P.carrier)) ∈ K ↔
        ∃ u : U, x = La u ∧ y = Lb (F u) := by
      intro x y
      constructor
      · rintro ⟨⟨v, w⟩, ⟨-, hsum, hray⟩, e⟩
        obtain ⟨e₁, e₂⟩ := Prod.mk.inj e
        have hv : v ≠ 0 := fun h => x.2.1 (by rw [← e₁, h]; rfl)
        have hw : w ≠ 0 := fun h => y.2.2 (by rw [← e₂, h]; rfl)
        have hnv := norm_pos_iff.2 hv
        have hU : v ∈ puncturedUnitBall 3 :=
          ⟨mem_ball_zero_iff.2 (by linarith [norm_pos_iff.2 hw]), hv⟩
        refine ⟨⟨v, hU⟩, Subtype.ext e₁.symm, Subtype.ext (e₂.symm.trans (congrArg b ?_))⟩
        show w = radiusFlip v
        rw [radiusFlip, div_eq_inv_mul, mul_smul, show 1 - ‖v‖ = ‖w‖ by linarith, ← hray,
          smul_smul, inv_mul_cancel₀ hnv.ne', one_smul]
      · rintro ⟨u, rfl, rfl⟩
        have hu := u.2
        refine ⟨((u : E₃), radiusFlip (u : E₃)), ⟨⟨puncturedUnitBall_subset hu,
          puncturedUnitBall_subset (radiusFlip_mem hu)⟩, ?_, ?_⟩, rfl⟩
        · rw [norm_radiusFlip hu]; ring
        · have h0 : ‖(u : E₃)‖ ≠ 0 := norm_ne_zero_iff.2 fun e => hu.2 e
          rw [norm_radiusFlip hu, radiusFlip, smul_smul]
          congr 1
          field_simp
    have e : {q : D × D | f q.1 = f q.2} = {q : D × D | q.1 = q.2} ∪
        (fun q : D × D => ((q.1 : P.carrier), (q.2 : P.carrier))) ⁻¹' K ∪
        (fun q : D × D => ((q.2 : P.carrier), (q.1 : P.carrier))) ⁻¹' K := by
      ext ⟨x, y⟩
      simp only [mem_ofPred_eq, mem_union, mem_preimage, hfe, hKeq]
      constructor
      · rintro (rfl | rfl)
        · exact .inl (.inl rfl)
        by_cases hx : x ∈ W
        · rcases hx with ⟨u, rfl⟩ | ⟨u, rfl⟩
          · exact .inl (.inr ⟨u, rfl, congrFun hswa u⟩)
          · exact .inr ⟨F u, congrFun hswb u,
              congrArg Lb (Subtype.ext (radiusFlip_radiusFlip u.2).symm)⟩
        · exact .inl (.inl (hmemW x hx).symm)
      · rintro ((rfl | ⟨u, rfl, rfl⟩) | ⟨u, rfl, rfl⟩)
        · exact .inl rfl
        · exact .inr (congrFun hswa u).symm
        · exact .inr ((congrFun hswb (F u)).trans
            (congrArg La (Subtype.ext (radiusFlip_radiusFlip u.2)))).symm
    show IsClosed {q : D × D | f q.1 = f q.2}
    rw [e]
    exact ((isClosed_eq continuous_fst continuous_snd).union
      (hK.preimage (by fun_prop))).union (hK.preimage (by fun_prop))
  have : CompactSpace (Quotient rel) := by
    set C : Set P.carrier := (a '' ball 0 (1 / 2) ∪ b '' ball 0 (1 / 2))ᶜ
    have hC : C ⊆ (D : Set P.carrier) := fun x hx =>
      ⟨fun e => hx (.inl ⟨0, mem_ball_self (by norm_num), e.symm⟩),
        fun e => hx (.inr ⟨0, mem_ball_self (by norm_num), e.symm⟩)⟩
    have hCc : IsCompact ((Subtype.val : D → P.carrier) ⁻¹' C) := by
      rw [Subtype.isCompact_iff, image_preimage_eq_of_subset (by
        rw [Subtype.range_coe]; exact hC)]
      exact
        ((ha.isOpenMap _ isOpen_ball).union (hb.isOpenMap _ isOpen_ball)).isClosed_compl.isCompact
    refine ⟨?_⟩
    convert hCc.image hquot.continuous
    refine (eq_univ_of_forall fun z => ?_).symm
    obtain ⟨x, rfl⟩ := hs z
    by_cases hx : (x : P.carrier) ∈ C
    · exact ⟨x, hx, rfl⟩
    rcases not_not.1 hx with ⟨v, hv, e⟩ | ⟨v, hv, e⟩
    · have hU : v ∈ puncturedUnitBall 3 := ⟨ball_subset_ball (by norm_num) hv,
        fun h => x.2.1 (by rw [← e, mem_singleton_iff.1 h]; rfl)⟩
      refine ⟨sw x, ?_, (hfe _ _).2 (.inr (hsw x).symm)⟩
      rw [show sw x = Lb (F ⟨v, hU⟩) from
        (congrArg sw (Subtype.ext e.symm : x = La ⟨v, hU⟩)).trans (congrFun hswa _)]
      rintro (⟨w, hw, ew⟩ | ⟨w, hw, ew⟩)
      · exact hd.le_bot ⟨⟨w, ball_subset_closedBall (ball_subset_ball (by norm_num) hw), ew⟩,
          ⟨_, puncturedUnitBall_subset (radiusFlip_mem hU), rfl⟩⟩
      · obtain rfl := hb.injective ew
        rw [mem_ball_zero_iff] at hw hv
        rw [show ((F ⟨v, hU⟩ : U) : E₃) = radiusFlip v from rfl, norm_radiusFlip hU] at hw
        linarith
    · have hU : v ∈ puncturedUnitBall 3 := ⟨ball_subset_ball (by norm_num) hv,
        fun h => x.2.2 (by rw [← e, mem_singleton_iff.1 h]; rfl)⟩
      refine ⟨sw x, ?_, (hfe _ _).2 (.inr (hsw x).symm)⟩
      rw [show sw x = La (F ⟨v, hU⟩) from
        (congrArg sw (Subtype.ext e.symm : x = Lb ⟨v, hU⟩)).trans (congrFun hswb _)]
      rintro (⟨w, hw, ew⟩ | ⟨w, hw, ew⟩)
      · obtain rfl := ha.injective ew
        rw [mem_ball_zero_iff] at hw hv
        rw [show ((F ⟨v, hU⟩ : U) : E₃) = radiusFlip v from rfl, norm_radiusFlip hU] at hw
        linarith
      · exact hd.le_bot ⟨⟨_, puncturedUnitBall_subset (radiusFlip_mem hU), rfl⟩,
          ⟨w, ball_subset_closedBall (ball_subset_ball (by norm_num) hw), ew⟩⟩
  refine ⟨{ carrier := Quotient rel, orientation := o }, f,
    { disc₁ := hA
      disc₂ := hB
      disjoint := hd
      isLocalDiffeomorph := hld
      orientation := ho
      surjective := hs
      eq_iff := fun p q => ?_ }⟩
  rw [hfe p q]
  constructor
  · rintro (rfl | rfl)
    · exact .inl rfl
    by_cases hp : p ∈ W
    · refine .inr ?_
      rcases hp with ⟨u, rfl⟩ | ⟨u, rfl⟩
      · obtain ⟨w, hw, t, ht, h₁, h₂⟩ := (exists_radiusFlip_iff
          (P := fun x y => (La u : P.carrier) = a x ∧ (sw (La u) : P.carrier) = b y)).2
            ⟨u, u.2, rfl, congrArg Subtype.val (congrFun hswa u)⟩
        exact ⟨w, hw, t, ht, .inl ⟨h₁, h₂⟩⟩
      · obtain ⟨w, hw, t, ht, h₁, h₂⟩ := (exists_radiusFlip_iff
          (P := fun x y => (sw (Lb u) : P.carrier) = a x ∧ (Lb u : P.carrier) = b y)).2
            ⟨F u, (F u).2, congrArg Subtype.val (congrFun hswb u),
              congrArg b (radiusFlip_radiusFlip u.2).symm⟩
        exact ⟨w, hw, t, ht, .inr ⟨h₁, h₂⟩⟩
    · exact .inl (hmemW p hp).symm
  · rintro (rfl | ⟨w, hw, t, ht, ⟨h₁, h₂⟩ | ⟨h₁, h₂⟩⟩)
    · exact .inl rfl
    · obtain ⟨v, hv, h₁', h₂'⟩ := (exists_radiusFlip_iff
        (P := fun x y => (p : P.carrier) = a x ∧ (q : P.carrier) = b y)).1
          ⟨w, hw, t, ht, h₁, h₂⟩
      obtain rfl : p = La ⟨v, hv⟩ := Subtype.ext h₁'
      exact .inr ((Subtype.ext h₂' : q = Lb (F ⟨v, hv⟩)).trans (congrFun hswa ⟨v, hv⟩).symm)
    · obtain ⟨v, hv, h₁', h₂'⟩ := (exists_radiusFlip_iff
        (P := fun x y => (q : P.carrier) = a x ∧ (p : P.carrier) = b y)).1
          ⟨w, hw, t, ht, h₁, h₂⟩
      obtain rfl : p = Lb (F ⟨v, hv⟩) := Subtype.ext h₂'
      obtain rfl : q = La ⟨v, hv⟩ := Subtype.ext h₁'
      exact .inr ((congrFun hswb (F ⟨v, hv⟩)).trans
        (congrArg La (Subtype.ext (radiusFlip_radiusFlip hv)))).symm

end Canon

end
