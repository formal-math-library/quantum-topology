/-
A transverse cut misses the corners of the cusp part.
-/
import Canon.Manifold3.Hyperbolisation.Proofs.Hierarchy.Triangulated.TowerShape.Ball

/-!
# Corners of the cusp part

A side that crosses a cut goes from one side of the band to the other, so it does not end there.
The sides end at the corners of the rectangles, so these are not on the cut.

## Main results

* `Manifold3.Hyperbolisation.disjoint_corners`: a transverse cut meets no side at a corner.
-/

open Set Metric Topology Geometry Geometry.SimplicialComplex TopManifold Canon

noncomputable section

namespace Manifold3.Hyperbolisation

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- **A transverse cut meets no side at a corner of the cusp part.** -/
theorem disjoint_corners {A C L P S H : Set E} (hl : IsTowerLevel A C L P)
    (hs : IsTowerShape A C L) (hband : IsPolyhedralBand A S H) (ht : IsTransverseBand S H L) :
    Disjoint (S ∩ L) (closure ((C ∩ outerBoundary A C) \ L)) := by
  rw [disjoint_left]
  rintro z ⟨hzS, hzL⟩ hz
  have hC := GluingSpines.isCompact_of_isCompactPolyhedron hl.cusp
  have hzC : z ∈ C := hl.sides_subset hzL
  set K := connectedComponentIn C z
  have hKC : K ⊆ C := connectedComponentIn_subset C z
  -- near the point the cusp part is one component
  obtain ⟨O₀, hO₀, hzO₀, hO₀C⟩ : ∃ O : Set E, IsOpen O ∧ z ∈ O ∧ C ∩ O ⊆ K := by
    set 𝒦 := {Q | ∃ y ∈ C, Q = connectedComponentIn C y} \ {K}
    have hcl : IsClosed (⋃ Q ∈ 𝒦, Q) := by
      refine (finite_cuspComponents hl.cusp).sdiff.isClosed_biUnion ?_
      rintro _ ⟨⟨y, hy, rfl⟩, -⟩
      exact (isPreconnected_connectedComponentIn.closure.subset_connectedComponentIn
        (subset_closure (mem_connectedComponentIn hy))
        (closure_minimal (connectedComponentIn_subset C y) hC.isClosed)).antisymm
          subset_closure |> closure_eq_iff_isClosed.1
    refine ⟨(⋃ Q ∈ 𝒦, Q)ᶜ, hcl.isOpen_compl, fun h => ?_, fun y hy => ?_⟩
    · obtain ⟨Q, ⟨⟨y, -, rfl⟩, hne⟩, hzy⟩ := mem_iUnion₂.1 h
      exact hne (connectedComponentIn_eq hzy)
    · by_contra hyK
      refine hy.2 (mem_biUnion ⟨⟨y, hy.1, rfl⟩, fun e => ?_⟩ (mem_connectedComponentIn hy.1))
      exact hyK ((e : connectedComponentIn C y = K) ▸ mem_connectedComponentIn hy.1)
  have hz' : z ∈ closure ((K ∩ outerBoundary A C) \ L) :=
    closure_mono (s := O₀ ∩ ((C ∩ outerBoundary A C) \ L)) (t := (K ∩ outerBoundary A C) \ L)
      (fun y hy => ⟨⟨hO₀C ⟨hy.2.1.1, hy.1⟩, hy.2.1.2⟩, hy.2.2⟩)
      (hO₀.inter_closure ⟨hzO₀, hz⟩)
  rcases hs.cusp_cases z hzC with ⟨hd, -⟩ | ⟨e, he⟩ | ⟨e, he⟩
  · exact disjoint_left.1 hd (mem_connectedComponentIn hzC) (Or.inl hzL)
  · have : (K ∩ outerBoundary A C) \ L = ∅ := by
      refine eq_empty_iff_forall_notMem.2 fun y hy => hy.2 ?_
      obtain ⟨m, hm⟩ := e.surjective ⟨y, hy.1.1⟩
      have := hy.1.2
      rw [← show (e m : E) = y from congrArg Subtype.val hm] at this ⊢
      exact (he m).1.2 ((he m).2.1 this)
    rw [this, closure_empty] at hz'
    exact hz'
  -- the point is a corner of a rectangle
  obtain ⟨⟨⟨a, ha'⟩, ⟨b, hb'⟩⟩, hab⟩ := e.surjective ⟨z, mem_connectedComponentIn hzC⟩
  replace hab : (e (⟨a, ha'⟩, ⟨b, hb'⟩) : E) = z := congrArg Subtype.val hab
  have ha : |a| = 1 := (he _).1.1 (hab.symm ▸ hzL)
  have hb : |b| = 1 := by
    set F : Set (Icc (-1 : ℝ) 1 × Icc (-1 : ℝ) 1) := {m | |(m.2 : ℝ)| = 1}
    have hF : IsClosed ((fun m => (e m : E)) '' F) :=
      ((isClosed_eq ((continuous_subtype_val.comp continuous_snd).abs)
        continuous_const).isCompact.image
          (continuous_subtype_val.comp e.continuous)).isClosed
    have hsub : (K ∩ outerBoundary A C) \ L ⊆ (fun m => (e m : E)) '' F := fun y hy => by
      obtain ⟨m, hm⟩ := e.surjective ⟨y, hy.1.1⟩
      replace hm : (e m : E) = y := congrArg Subtype.val hm
      exact ⟨m, ((he m).2.1 (hm.symm ▸ hy.1.2)).resolve_left
        fun h => hy.2 (hm ▸ (he m).1.2 h), hm⟩
    obtain ⟨m, hm, hmz⟩ := closure_minimal hsub hF hz'
    have := e.injective (Subtype.ext (hmz.trans hab.symm))
    rw [this] at hm
    exact hm
  set m₀ : Icc (-1 : ℝ) 1 × Icc (-1 : ℝ) 1 := (⟨a, ha'⟩, ⟨b, hb'⟩)
  -- the band near the point
  obtain ⟨c, hc, hc0, hcH⟩ := hband.exists_collar
  have hzA : z ∈ A := hband.subset (hband.surface_subset hzS)
  obtain ⟨O₁, hO₁, hO₁V⟩ := isOpen_induced_iff.1
    (hc.isOpenMap _ ((isOpen_Ioo (a := (-1 : ℝ)) (b := 1)).preimage continuous_snd))
  have hzO₁ : z ∈ O₁ := (Set.ext_iff.1 hO₁V ⟨z, hzA⟩).2
    ⟨(⟨⟨z, hzA⟩, hzS⟩, 0), by norm_num, hc0 _⟩
  -- the other crossings are away
  obtain ⟨O, hO, hzO, hOC, hOA, hOLS⟩ : ∃ O : Set E, IsOpen O ∧ z ∈ O ∧ C ∩ O ⊆ K ∧ O ⊆ O₁ ∧
      ∀ y ∈ O, y ∈ L → y ∈ S → y = z :=
    ⟨(O₀ ∩ O₁) \ ((L ∩ S) \ {z}),
      (hO₀.inter hO₁).sdiff (ht.1.sdiff).isClosed, ⟨⟨hzO₀, hzO₁⟩, fun h => h.2 rfl⟩,
      fun y hy => hO₀C ⟨hy.1, hy.2.1.1⟩, fun y hy => hy.1.2,
      fun y hy hL hS => not_not.1 fun hne => hy.2 ⟨⟨hL, hS⟩, hne⟩⟩
  obtain ⟨δ, hδ, hδO⟩ : ∃ δ ∈ Ioc (0 : ℝ) 1, ∀ m, dist m m₀ < δ → (e m : E) ∈ O := by
    obtain ⟨δ, hδ, h⟩ := Metric.mem_nhds_iff.1
      ((hO.preimage (continuous_subtype_val.comp e.continuous)).mem_nhds
        (show (e m₀ : E) ∈ O from hab.symm ▸ hzO))
    exact ⟨min δ 1, ⟨lt_min hδ one_pos, min_le_right _ _⟩,
      fun m hm => h (hm.trans_le (min_le_left _ _))⟩
  obtain ⟨O₂, hO₂, hO₂e⟩ := isOpen_induced_iff.1 (e.isOpenMap _ (isOpen_ball (x := m₀) (ε := δ)))
  have hzO₂ : z ∈ O₂ :=
    hab ▸ (Set.ext_iff.1 hO₂e (e m₀)).2 (mem_image_of_mem _ (mem_ball_self hδ.1))
  -- the side near the point
  set u : Set ℝ := {x | x ∈ Icc (-1 : ℝ) 1 ∧ b * x ∈ Ioo (1 - δ) 1}
  have hconv : u.OrdConnected := ⟨fun x hx y hy w hw => by
    refine ⟨⟨hx.1.1.trans hw.1, hw.2.trans hy.1.2⟩, ?_⟩
    rcases (abs_eq zero_le_one).1 hb with rfl | rfl <;>
      exact ⟨by linarith [hx.2.1, hy.2.1, hw.1, hw.2], by linarith [hx.2.2, hy.2.2, hw.1, hw.2]⟩⟩
  have hKA : ∀ y : K, (y : E) ∈ A := fun y =>
    setBoundary_subset A (hl.cusp_subset (hKC y.2))
  let J : Icc (-1 : ℝ) 1 → A := fun x => ⟨e (⟨a, ha'⟩, x), hKA _⟩
  set T : Set A := J '' (Subtype.val ⁻¹' u)
  have hT : IsPreconnected T := by
    refine IsPreconnected.image ?_ J
      ((continuous_subtype_val.comp (e.continuous.comp
        (continuous_const.prodMk continuous_id))).subtype_mk _).continuousOn
    rw [← IsInducing.subtypeVal.isPreconnected_image, Subtype.image_preimage_coe,
      inter_eq_right.2 fun x hx => hx.1]
    exact hconv.isPreconnected
  set U : Bool → Set A := fun s =>
    c '' {q | if s then q.2 ∈ Ioo (0 : ℝ) 1 else q.2 ∈ Ioo (-1 : ℝ) 0}
  have hU : ∀ s, IsOpen (U s) := fun s => hc.isOpenMap _ <| by
    cases s
    · exact (isOpen_Ioo (a := (-1 : ℝ)) (b := 0)).preimage continuous_snd
    · exact (isOpen_Ioo (a := (0 : ℝ)) (b := 1)).preimage continuous_snd
  -- a point of a side near the point
  have hnear : ∀ x : Icc (-1 : ℝ) 1, (x : ℝ) ∈ u →
      J x ∈ U true ∪ U false ∧ (J x ∈ U true → (J x : E) ∈ H) ∧
        (J x ∈ U false → (J x : E) ∉ H) := fun x hx => by
    have hxO : (J x : E) ∈ O := hδO _ <| by
      rw [Prod.dist_eq, dist_self, max_lt_iff]
      refine ⟨hδ.1, abs_lt.2 ?_⟩
      rcases (abs_eq zero_le_one).1 hb with rfl | rfl <;>
        exact ⟨by linarith [hx.2.1, hx.2.2, hδ.1], by linarith [hx.2.1, hx.2.2, hδ.1]⟩
    have hxS : (J x : E) ∉ S := fun hS => by
      have := hOLS _ hxO ((he _).1.2 ha) hS
      have hx' := congrArg Prod.snd (e.injective (Subtype.ext (this.trans hab.symm)))
      refine hx.2.2.ne ?_
      rw [show (x : ℝ) = b from congrArg Subtype.val hx']
      exact (abs_mul_abs_self b).symm.trans (by rw [hb, one_mul])
    obtain ⟨⟨y, t⟩, ht', hJ⟩ := (Set.ext_iff.1 hO₁V (J x)).1 (hOA hxO)
    have ht0 : t ≠ 0 := fun h => hxS <| by
      rw [← hJ, h, hc0]
      exact y.2
    refine ⟨?_, fun h => ?_, fun h hH => ?_⟩
    · rcases ht0.lt_or_gt with h | h
      exacts [Or.inr ⟨_, ⟨ht'.1, h⟩, hJ⟩, Or.inl ⟨_, ⟨h, ht'.2⟩, hJ⟩]
    · obtain ⟨q, hq, hqx⟩ := h
      exact hcH.subset ⟨_, ⟨q, ⟨hq.1.le, hq.2.le⟩, rfl⟩, congrArg Subtype.val hqx⟩
    · obtain ⟨q, hq, hqx⟩ := h
      obtain ⟨_, ⟨q', hq', rfl⟩, hq'x⟩ := hcH.superset hH
      obtain rfl := hc.injective ((Subtype.ext hq'x : c q' = J x).trans hqx.symm)
      exact absurd hq'.1 (not_le.2 hq.2)
  -- both sides of the band occur there
  have hex : ∀ y ∈ L, y ∈ O → y ∈ O₂ → y ≠ z →
      ∃ x : Icc (-1 : ℝ) 1, (x : ℝ) ∈ u ∧ (J x : E) = y := fun y hyL hyO hyO₂ hne => by
    obtain ⟨m, hm, hmy⟩ := (Set.ext_iff.1 hO₂e ⟨y, hOC ⟨hl.sides_subset hyL, hyO⟩⟩).1 hyO₂
    replace hmy : (e m : E) = y := congrArg Subtype.val hmy
    have hd₁ : |(m.1 : ℝ) - a| < δ := (le_max_left _ _).trans_lt (show dist m m₀ < δ from hm)
    have hd₂ : |(m.2 : ℝ) - b| < δ := (le_max_right _ _).trans_lt (show dist m m₀ < δ from hm)
    have hm₁ : m.1 = ⟨a, ha'⟩ := by
      refine Subtype.ext ?_
      show (m.1 : ℝ) = a
      rcases (abs_eq zero_le_one).1 ((he m).1.1 (hmy.symm ▸ hyL)) with h | h <;>
        rcases (abs_eq zero_le_one).1 ha with h' | h' <;>
          linarith [(abs_lt.1 hd₁).1, (abs_lt.1 hd₁).2, hδ.2]
    refine ⟨m.2, ⟨m.2.2, ?_⟩, ?_⟩
    · have hmb : (m.2 : ℝ) ≠ b := fun h => hne <| hmy.symm.trans <|
        (congrArg (fun m => (e m : E)) (Prod.ext hm₁ (Subtype.ext h))).trans hab
      rcases (abs_eq zero_le_one).1 hb with rfl | rfl
      · exact ⟨by linarith [(abs_lt.1 hd₂).1],
          by linarith [lt_of_le_of_ne m.2.2.2 hmb]⟩
      · exact ⟨by linarith [(abs_lt.1 hd₂).2],
          by linarith [lt_of_le_of_ne m.2.2.1 (Ne.symm hmb)]⟩
    · rw [← hmy]
      exact congrArg (fun m => (e m : E)) (Prod.ext hm₁.symm rfl)
  obtain ⟨hin, hout⟩ := ht.2 z ⟨hzL, hzS⟩
  obtain ⟨y₁, ⟨hy₁O, hy₁O'⟩, hy₁L, hy₁H, hy₁S⟩ :=
    mem_closure_iff.1 hin (O ∩ O₂) (hO.inter hO₂) ⟨hzO, hzO₂⟩
  obtain ⟨y₂, ⟨hy₂O, hy₂O'⟩, hy₂L, hy₂H⟩ :=
    mem_closure_iff.1 hout (O ∩ O₂) (hO.inter hO₂) ⟨hzO, hzO₂⟩
  obtain ⟨x₁, hx₁, hJ₁⟩ := hex y₁ hy₁L hy₁O hy₁O' fun h => hy₁S (h ▸ hzS)
  obtain ⟨x₂, hx₂, hJ₂⟩ :=
    hex y₂ hy₂L hy₂O hy₂O' fun h => hy₂H (hband.surface_subset (h ▸ hzS))
  have h₁ : J x₁ ∈ U true :=
    (hnear x₁ hx₁).1.resolve_right fun h => (hnear x₁ hx₁).2.2 h (hJ₁.symm ▸ hy₁H)
  have h₂ : J x₂ ∈ U false :=
    (hnear x₂ hx₂).1.resolve_left fun h => hy₂H (hJ₂ ▸ (hnear x₂ hx₂).2.1 h)
  obtain ⟨_, -, hU₁, hU₂⟩ := hT (U true) (U false) (hU _) (hU _)
    (image_subset_iff.2 fun x hx => (hnear x hx).1) ⟨_, mem_image_of_mem J hx₁, h₁⟩
    ⟨_, mem_image_of_mem J hx₂, h₂⟩
  obtain ⟨q, hq, rfl⟩ := hU₁
  obtain ⟨q', hq', hqq⟩ := hU₂
  obtain rfl := hc.injective hqq
  exact absurd hq.1 (not_lt.2 hq'.2.le)

end Manifold3.Hyperbolisation
