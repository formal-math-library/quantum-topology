import Canon.Other.Proofs.Lemmas.Manifold.HandlebodyExtension.ReplaceCurve
import Canon.Other.Proofs.Lemmas.Manifold.Waldhausen.TwistedBundle.BallSphere
import Canon.Other.Proofs.Lemmas.Manifold.Waldhausen.TwistedBundle.Minimal

/-!
# Replacing a slab by one which crosses the seam less

A banded circle in the sphere of a ball which parts the two faces of a slab spans a slab that may
take its place. So in a crossing minimal carving such a circle crosses the seam no less often than
the rim of the slab.

## Main results

* `Canon.Carving.exists_update_of_band`
* `Canon.Carving.IsCrossingMinimal.ncard_crossings_le`
-/

noncomputable section

open Set Metric Function Topology

namespace Canon

/-- The space. -/
private abbrev E3 := EuclideanSpace ℝ (Fin 3)

/-- The plane. -/
private abbrev E2 := EuclideanSpace ℝ (Fin 2)

/-- A disc times an interval. -/
private abbrev Slab : Type := closedBall (0 : E2) 1 × Icc (-1 : ℝ) 1

namespace Carving

variable {W : Type} [TopologicalSpace W] [T2Space W] (K : Carving W)

/-- The closed half of a rim on a side. -/
private def halfRim (q : Fin K.numSlabs × Bool) : Set W :=
  K.slab q.1 '' {w | ‖(w.1 : E2)‖ = 1 ∧ 0 ≤ (faceLevel q.2 : ℝ) * w.2}

omit [T2Space W] in
private theorem isCompact_halfRim (q : Fin K.numSlabs × Bool) : IsCompact (K.halfRim q) :=
  ((isClosed_eq (f := fun w : Slab => ‖(w.1 : E2)‖) (by fun_prop) continuous_const).inter
    (isClosed_le (g := fun w : Slab => (faceLevel q.2 : ℝ) * w.2) continuous_const
      (by fun_prop))).isCompact.image (K.slabsInBody.isEmbedding q.1).continuous

omit [T2Space W] in
/-- A point of a half rim outside the open slabs is on its face, unless it is in the middle. -/
private theorem exists_slabFace_eq_of_mem_halfRim {q : Fin K.numSlabs × Bool} {x : W}
    (hx : x ∈ K.halfRim q) (hb : x ∈ K.balls) : ∃ v, slabFace K.slab q v = x := by
  obtain ⟨w, ⟨-, hw⟩, rfl⟩ := hx
  obtain ⟨b, hb⟩ := (slab_mem_slabComplement_iff K.slabsInBody.isEmbedding
    K.slabsInBody.range_subset K.slabsInBody.disjoint).1 hb
  refine ⟨w.1, congrArg (K.slab q.1) (Prod.ext rfl ?_)⟩
  rw [hb] at hw ⊢
  rcases eq_or_ne q.2 b with h | h
  · rw [h]
  · exfalso
    cases b <;> cases h' : q.2 <;> simp [h', faceLevel] at hw h <;> linarith

variable {K}

/-- The side of the first face cut off by a circle parting the faces of a slab is a region of
the boundary of the body, on one side of the middle rim. -/
private theorem exists_region {j : Fin K.numSlabs}
    {a : E2 × ℝ → W} (ha : ContinuousOn a (sphere (0 : E2) 1 ×ˢ Icc (-1 : ℝ) 1))
    (haF : MapsTo a (sphere (0 : E2) 1 ×ˢ Icc (-1 : ℝ) 1) K.paint)
    (hoff : ∀ q ∈ sphere (0 : E2) 1 ×ˢ Icc (-1 : ℝ) 1, ∀ l (w : Slab), ‖(w.1 : E2)‖ = 1 →
      a q ≠ K.slab l w)
    {z₀ : closedBall (0 : E2) 1}
    (hsep : slabFace K.slab (j, false) z₀ ∉ connectedComponentIn
      (K.ballSphere (slabFace K.slab (j, true) z₀) \ (fun u => a (u, 0)) '' sphere 0 1)
      (slabFace K.slab (j, true) z₀)) :
    ∃ P O : Set W, IsClosed P ∧ IsOpen O ∧
      O ∩ K.paint = P \ ((fun u => a (u, 0)) '' sphere 0 1 ∪
        ⋃ i, K.slab i '' {w | ‖(w.1 : E2)‖ = 1 ∧ (w.2 : ℝ) = 0}) ∧
      K.slab j '' {w | ‖(w.1 : E2)‖ = 1 ∧ (w.2 : ℝ) = 0} ⊆ P ∧
      (K.slab j '' {w | ‖(w.1 : E2)‖ = 1 ∧ (w.2 : ℝ) = 0} ∩
        closure (P \ K.slab j '' {w | ‖(w.1 : E2)‖ = 1 ∧ (w.2 : ℝ) = 0})).Nonempty ∧
      (K.slab j '' {w | ‖(w.1 : E2)‖ = 1 ∧ (w.2 : ℝ) = 0} ∩ closure (K.paint \ P)).Nonempty := by
  classical
  have h := K.slabsInBody'
  set F := K.paint
  set x₀ := slabFace K.slab (j, true) z₀ with hx₀
  have hx₀B : x₀ ∈ K.balls := slabFace_mem_balls (K := K) _ _
  set B := connectedComponentIn K.balls x₀
  set S := K.ballSphere x₀ with hS
  set γ := (fun u => a (u, 0)) '' sphere (0 : E2) 1
  have hdom : ∀ {u}, u ∈ sphere (0 : E2) 1 → (u, (0 : ℝ)) ∈ sphere (0 : E2) 1 ×ˢ Icc (-1 : ℝ) 1 :=
    fun hu => ⟨hu, by norm_num⟩
  have hγc : IsClosed γ := ((isCompact_sphere _ _).image_of_continuousOn
    (ha.comp (by fun_prop) fun u hu => hdom hu)).isClosed
  have hγF : γ ⊆ F := by
    rintro _ ⟨u, hu, rfl⟩
    exact haF (hdom hu)
  have hface : ∀ q v, slabFace K.slab q v ∉ γ := by
    rintro q v ⟨u, hu, he⟩
    exact hoff _ (hdom hu) q.1 _ ((h.mem_iff q.1 (v, faceLevel q.2)).1
      (show slabFace K.slab q v ∈ F from he ▸ haF (hdom hu))) he
  -- the side of the first face in the sphere
  set T := connectedComponentIn (S \ γ) x₀
  obtain ⟨hST, hTγ⟩ := K.isClosed_ballSphere_sdiff_component hx₀B hγc x₀
  have hfaceS : ∀ q, range (slabFace K.slab q) ⊆ B → range (slabFace K.slab q) ⊆ S \ γ := by
    rintro q hq _ ⟨v, rfl⟩
    exact ⟨⟨hq (mem_range_self v), .inr (mem_iUnion.2 ⟨q, mem_range_self v⟩)⟩, hface q v⟩
  have hjB : ∀ b, range (slabFace K.slab (j, b)) ⊆ B := fun b =>
    K.range_slabFace_subset_ball (K.slabFace_mem_ball j true b z₀ z₀)
  have hx₀T : x₀ ∈ T := mem_connectedComponentIn (hfaceS _ (hjB true) (mem_range_self _))
  have hfaceT : ∀ q v, slabFace K.slab q v ∈ T → range (slabFace K.slab q) ⊆ T := fun q v hv => by
    show _ ⊆ connectedComponentIn (S \ γ) x₀
    rw [connectedComponentIn_eq hv]
    exact (h.isPreconnected_range_slabFace q).subset_connectedComponentIn (mem_range_self v)
      (hfaceS q (K.range_slabFace_subset_ball (connectedComponentIn_subset _ _ hv).1.1))
  set c : Fin K.numSlabs → Set W :=
    fun i => K.slab i '' {w | ‖(w.1 : E2)‖ = 1 ∧ (w.2 : ℝ) = 0}
  set inT : Set (Fin K.numSlabs × Bool) := {q | range (slabFace K.slab q) ⊆ T}
  set P := (T ∪ γ ∩ S) ∩ F ∪ γ ∪ ⋃ q ∈ inT, K.halfRim q
  set Q := γ ∪ (⋃ i, c i) ∪ (K.balls \ B) ∪ (S \ T) ∪ ⋃ q ∈ inTᶜ, K.halfRim q
  have hPc : IsClosed P :=
    ((hTγ.inter h.isClosed_surface).union hγc).union ((toFinite _).isClosed_biUnion fun q _ =>
      (K.isCompact_halfRim q).isClosed)
  have hcc : ∀ i, IsClosed (c i) := fun i =>
    (((isClosed_eq (f := fun w : Slab => ‖(w.1 : E2)‖) (by fun_prop) continuous_const).inter
      (isClosed_eq (f := fun w : Slab => (w.2 : ℝ)) (by fun_prop) continuous_const)).isCompact.image
        (h.isEmbedding i).continuous).isClosed
  have hQc : IsClosed Q :=
    (((hγc.union (isClosed_iUnion_of_finite hcc)).union (K.isClosed_balls_sdiff hx₀B)).union
      hST).union ((toFinite _).isClosed_biUnion fun q _ => (K.isCompact_halfRim q).isClosed)
  have hhalf : ∀ {q}, K.halfRim q ⊆ F := by
    rintro q _ ⟨w, hw, rfl⟩
    exact (h.mem_iff _ _).2 hw.1
  -- a point of a half rim in the side is on a face there
  have hTP : ∀ {x q}, x ∈ T → x ∈ K.halfRim q → q ∈ inT := fun {x q} hx hq => by
    obtain ⟨v, rfl⟩ := K.exists_slabFace_eq_of_mem_halfRim hq
      (connectedComponentIn_subset _ _ (connectedComponentIn_subset _ _ hx).1.1)
    exact hfaceT q v hx
  have hOP : Qᶜ ∩ F = P \ (γ ∪ ⋃ i, c i) := by
    ext x
    constructor
    · rintro ⟨hxQ, hxF⟩
      simp only [Q, mem_compl_iff, Set.mem_union, not_or] at hxQ
      obtain ⟨⟨⟨⟨hxγ, hxc⟩, hxB⟩, hxS⟩, hxH⟩ := hxQ
      refine ⟨?_, fun h' => h'.elim hxγ hxc⟩
      by_cases hb : x ∈ K.balls
      · have hxB' : x ∈ B := by_contra fun hn => hxB ⟨hb, hn⟩
        have : x ∈ T := by_contra fun hn => hxS ⟨⟨hxB', .inl hxF⟩, hn⟩
        exact .inl (.inl ⟨.inl this, hxF⟩)
      · obtain ⟨i, w, hw, rfl⟩ := mem_iUnion.1 (not_not.1 fun hn => hb ⟨h.subset hxF, hn⟩)
        have hn := (h.mem_iff _ _).1 hxF
        obtain ⟨b, hb'⟩ : ∃ b, 0 ≤ (faceLevel b : ℝ) * w.2 := by
          rcases le_total 0 (w.2 : ℝ) with h0 | h0
          · exact ⟨true, by simpa [faceLevel] using h0⟩
          · exact ⟨false, by simpa [faceLevel] using h0⟩
        refine .inr (mem_biUnion (x := (i, b)) ?_ ⟨w, ⟨hn, hb'⟩, rfl⟩)
        by_contra hi
        exact hxH (mem_biUnion (x := (i, b)) hi ⟨w, ⟨hn, hb'⟩, rfl⟩)
    · rintro ⟨hxP, hxn⟩
      simp only [Set.mem_union, not_or] at hxn
      have hxF : x ∈ F := by
        rcases hxP with (hx | hx) | hx
        · exact hx.2
        · exact absurd hx hxn.1
        · obtain ⟨q, -, hx⟩ := mem_iUnion₂.1 hx
          exact hhalf hx
      have hcase : x ∈ T ∨ ∃ q ∈ inT, x ∈ K.halfRim q := by
        rcases hxP with (hx | hx) | hx
        · exact .inl (hx.1.resolve_right fun h' => hxn.1 h'.1)
        · exact absurd hx hxn.1
        · exact .inr (by simpa using hx)
      have hTof : x ∈ K.balls → x ∈ T := fun hb => hcase.elim id fun ⟨q, hq, hx⟩ => by
        obtain ⟨v, rfl⟩ := K.exists_slabFace_eq_of_mem_halfRim hx hb
        exact hq (mem_range_self v)
      refine ⟨?_, hxF⟩
      simp only [Q, mem_compl_iff, Set.mem_union, not_or]
      refine ⟨⟨⟨hxn, fun h' => h'.2 (connectedComponentIn_subset _ _ (hTof h'.1)).1.1⟩,
        fun h' => h'.2 (hTof (connectedComponentIn_subset _ _ h'.1.1))⟩, fun h' => ?_⟩
      obtain ⟨q', hq', hx'⟩ := mem_iUnion₂.1 h'
      rcases hcase with hx | ⟨q, hq, hx⟩
      · exact hq' (hTP hx hx')
      · obtain ⟨w, hw, rfl⟩ := hx
        obtain ⟨w', hw', he⟩ := hx'
        obtain ⟨h1, h2⟩ := slab_apply_eq h.isEmbedding h.disjoint he
        subst h2
        rcases eq_or_ne q.2 q'.2 with h3 | h3
        · exact hq' ((Prod.ext h1.symm h3 : q = q') ▸ hq)
        · refine hxn.2 (mem_iUnion.2 ⟨q.1, w', ⟨hw.1, ?_⟩, rfl⟩)
          have a1 : 0 ≤ (faceLevel q.2 : ℝ) * w'.2 := hw.2
          have a2 : 0 ≤ (faceLevel q'.2 : ℝ) * w'.2 := hw'.2
          have a3 : (faceLevel q.2 : ℝ) = -(faceLevel q'.2 : ℝ) := by
            rw [Bool.eq_not_of_ne h3]
            cases q'.2 <;> simp [faceLevel]
          rw [a3, neg_mul] at a1
          exact (mul_eq_zero.1 (le_antisymm (neg_nonneg.1 a1) a2)).resolve_left fun h0 => by
            simpa [h0] using abs_faceLevel q'.2
  have hjT : (j, true) ∈ inT := hfaceT _ _ hx₀T
  have hjF : (j, false) ∉ inT := fun h' => hsep (h' (mem_range_self z₀))
  obtain ⟨θ, hθ⟩ := (NormedSpace.sphere_nonempty (x := (0 : E2)) (r := 1)).2 zero_le_one
  have hθn : ‖θ‖ = 1 := mem_sphere_zero_iff_norm.1 hθ
  set m : W := K.slab j (⟨θ, sphere_subset_closedBall hθ⟩, ⟨0, by norm_num⟩)
  have hlim : ∀ b : Bool, m ∈ closure (K.slab j '' {w | w.1 = ⟨θ, sphere_subset_closedBall hθ⟩ ∧
      0 < (faceLevel b : ℝ) * w.2}) := fun b => by
    have hc : Continuous fun t : ℝ => K.slab j (⟨θ, sphere_subset_closedBall hθ⟩,
        projIcc (-1) 1 (by norm_num) (faceLevel b * t)) :=
      (h.isEmbedding j).continuous.comp (by fun_prop)
    have h0 : (0 : ℝ) ∈ closure (Ioo (0 : ℝ) 1) := by
      rw [closure_Ioo zero_ne_one]
      exact ⟨le_rfl, zero_le_one⟩
    have := image_closure_subset_closure_image hc (mem_image_of_mem _ h0)
    simp only [mul_zero, projIcc_of_mem (h := (by norm_num : (-1 : ℝ) ≤ 1))
      (show (0 : ℝ) ∈ Icc (-1 : ℝ) 1 by norm_num)] at this
    refine closure_mono ?_ this
    rintro _ ⟨t, ht, rfl⟩
    refine ⟨_, ⟨rfl, ?_⟩, rfl⟩
    have hm : (faceLevel b : ℝ) * t ∈ Icc (-1 : ℝ) 1 :=
      abs_le.1 ((abs_faceLevel_mul b t).trans_le (by rw [abs_of_pos ht.1]; exact ht.2.le))
    rw [projIcc_of_mem _ hm]
    simpa [← mul_assoc, faceLevel_mul_self] using ht.1
  have hjP : c j ⊆ P := by
    rintro _ ⟨w, hw, rfl⟩
    exact .inr (mem_biUnion hjT ⟨w, ⟨hw.1, by rw [hw.2, mul_zero]⟩, rfl⟩)
  have hmc : m ∈ c j := mem_image_of_mem _ ⟨hθn, rfl⟩
  have hncj : ∀ w : Slab, (w.2 : ℝ) ≠ 0 → K.slab j w ∉ ⋃ i, c i := fun w hw hm => by
    obtain ⟨i, v, hv, he⟩ := mem_iUnion.1 hm
    obtain ⟨-, rfl⟩ := slab_apply_eq h.isEmbedding h.disjoint he
    exact hw hv.2
  have hin : (c j ∩ closure (P \ c j)).Nonempty := by
    refine ⟨m, hmc, closure_mono ?_ (hlim true)⟩
    rintro _ ⟨⟨v, t⟩, ⟨hv, hw⟩, rfl⟩
    obtain rfl : v = ⟨θ, sphere_subset_closedBall hθ⟩ := hv
    exact ⟨.inr (mem_biUnion hjT (mem_image_of_mem _ ⟨hθn, hw.le⟩)), fun hm =>
      hncj _ (fun h0 => hw.ne' (mul_eq_zero_of_right _ h0)) (mem_iUnion.2 ⟨j, hm⟩)⟩
  have hout : (c j ∩ closure (F \ P)).Nonempty := by
    refine ⟨m, hmc, closure_mono ?_ (hlim false)⟩
    rintro _ ⟨⟨v, t⟩, ⟨hv, hw⟩, rfl⟩
    obtain rfl : v = ⟨θ, sphere_subset_closedBall hθ⟩ := hv
    have hwF : K.slab j (⟨θ, sphere_subset_closedBall hθ⟩, t) ∈ F :=
      (h.mem_iff j (⟨θ, sphere_subset_closedBall hθ⟩, t)).2 hθn
    refine ⟨hwF, fun hP => ?_⟩
    have hnγ : K.slab j (⟨θ, sphere_subset_closedBall hθ⟩, t) ∉ γ := fun ⟨u, hu, he⟩ =>
      hoff _ (hdom hu) j (⟨θ, sphere_subset_closedBall hθ⟩, t) hθn he
    have hO := hOP.superset ⟨hP, fun h' => h'.elim hnγ
      (hncj _ fun h0 => hw.ne' (mul_eq_zero_of_right _ h0))⟩
    exact hO.1 (.inr (mem_biUnion hjF (mem_image_of_mem _ ⟨hθn, hw.le⟩)))
  exact ⟨P, Qᶜ, hPc, hQc.isOpen_compl, hOP, hjP, hin, hout⟩

/-- When one more slab in the ball of a slab parts the faces of that one, it may take its place
with still one ball in each piece of the body. -/
private theorem subset_ball_update (K : Carving W) {j : Fin K.numSlabs} {s : Slab → W}
    (h₂ : SlabsInBody (Fin.cons s K.slab : Fin (K.numSlabs + 1) → Slab → W) K.body K.paint)
    {z₀ : closedBall (0 : E2) 1}
    (hsB : range s ⊆ connectedComponentIn K.balls (slabFace K.slab (j, true) z₀))
    (hsplit : ∀ z w,
      slabFace (Fin.cons s K.slab : Fin (K.numSlabs + 1) → Slab → W) (j.succ, false) w ∉
        connectedComponentIn (slabComplement (Fin.cons s K.slab) K.body)
        (slabFace (Fin.cons s K.slab : Fin (K.numSlabs + 1) → Slab → W) (j.succ, true) z))
    {z : W} (hz : z ∈ slabComplement (update K.slab j s) K.body) :
    connectedComponentIn K.body z ∩ slabComplement (update K.slab j s) K.body ⊆
      connectedComponentIn (slabComplement (update K.slab j s) K.body) z := by
  classical
  have h := K.slabsInBody'
  set x₀ := slabFace K.slab (j, true) z₀ with hx₀
  set B := connectedComponentIn K.balls x₀
  have hjB : ∀ b, range (slabFace K.slab (j, b)) ⊆ B := fun b =>
    K.range_slabFace_subset_ball (K.slabFace_mem_ball j true b z₀ z₀)
  set e₂ : Fin (K.numSlabs + 1) → Slab → W := Fin.cons s K.slab
  set e' := update K.slab j s with he'
  set C₂ := slabComplement e₂ K.body
  set C' := slabComplement e' K.body
  have hsub₂ : C₂ ⊆ C' := fun y hy => ⟨hy.1, fun hm => hy.2 <| by
    obtain ⟨k, hk⟩ := mem_iUnion.1 hm
    rcases eq_or_ne k j with rfl | hk'
    · exact mem_iUnion.2 ⟨0, by simpa [slabInterior, e', e₂] using hk⟩
    · exact mem_iUnion.2 ⟨k.succ, by simpa [slabInterior, e', e₂, hk'] using hk⟩⟩
  have hC₂ : C₂ = K.balls \ s '' {w | |(w.2 : ℝ)| < 1} := slabComplement_cons
  have hs_emb : IsEmbedding s := by simpa [e₂] using h₂.isEmbedding 0
  have hsdisj : ∀ l, Disjoint (range s) (range (K.slab l)) := fun l => by
    simpa [Function.onFun, e₂] using h₂.disjoint (Fin.succ_ne_zero l).symm
  have hface' : ∀ b v, slabFace e₂ (j.succ, b) v = slabFace K.slab (j, b) v := fun b v => by
    simp [slabFace, e₂]
  have hjC₂ : ∀ b v, slabFace K.slab (j, b) v ∈ C₂ := fun b v => hface' b v ▸
    slabFace_mem_slabComplement h₂.isEmbedding h₂.range_subset h₂.disjoint _ _
  -- one ball in each piece of the body
  have hjoin : ∀ y ∈ B ∩ C₂, ∃ b,
      y ∈ connectedComponentIn C₂ (slabFace K.slab (j, b) z₀) := by
    have hD : IsCompact (B ∩ C₂) := (K.isCompact_ball x₀).inter_right
      h₂.isCompact_slabComplement.isClosed
    have hsf : ∀ b, range (slabFace e₂ (0, b)) ⊆ B ∩ C₂ := by
      rintro b _ ⟨v, rfl⟩
      exact ⟨hsB ⟨(v, faceLevel b), by simp [slabFace, e₂]⟩,
        slabFace_mem_slabComplement h₂.isEmbedding h₂.range_subset h₂.disjoint _ _⟩
    have hreach : ∀ y ∈ B ∩ C₂, ∃ b,
        y ∈ connectedComponentIn (B ∩ C₂) (slabFace e₂ (0, b) z₀) := fun y hy => by
      by_contra hn
      simp only [not_exists] at hn
      obtain ⟨V, hVD, hyV, hVc, hVc', hVt, hVf⟩ := exists_clopen_part hD hy (hn true) (hn false)
      have hs_int : s '' {w | |(w.2 : ℝ)| < 1} ⊆ range s := image_subset_range _ _
      have hcov : B ⊆ V ∪ ((B ∩ C₂) \ V ∪ range s) := fun v hv => by
        by_cases hvs : v ∈ range s
        · exact .inr (.inr hvs)
        · have hvC : v ∈ C₂ := hC₂ ▸ ⟨connectedComponentIn_subset _ _ hv, fun h' => hvs (hs_int h')⟩
          exact (em (v ∈ V)).imp id fun hV => .inl ⟨⟨hv, hvC⟩, hV⟩
      have hdisjV : B ∩ (V ∩ ((B ∩ C₂) \ V ∪ range s)) = ∅ := by
        refine eq_empty_of_forall_notMem fun v ⟨hvB, hvV, hv⟩ => ?_
        rcases hv with hv | ⟨w, rfl⟩
        · exact hv.2 hvV
        · obtain ⟨b, hb⟩ := (slab_mem_slabComplement_iff h₂.isEmbedding h₂.range_subset
            h₂.disjoint (i := 0)).1 (show e₂ 0 w ∈ C₂ by simpa [e₂] using (hVD hvV).2)
          have hw : s w = slabFace e₂ (0, b) w.1 := by simp [slabFace, e₂, ← hb]
          have hin : s w ∈ connectedComponentIn (B ∩ C₂) (slabFace e₂ (0, b) z₀) := hw ▸
            (h₂.isPreconnected_range_slabFace (0, b)).subset_connectedComponentIn
              (mem_range_self z₀) (hsf b) (mem_range_self w.1)
          cases b
          · exact disjoint_left.1 hVf hvV hin
          · exact disjoint_left.1 hVt hvV hin
      rcases isPreconnected_iff_subset_of_disjoint_closed.1 isPreconnected_connectedComponentIn _ _
        hVc.isClosed (hVc'.union (isCompact_range hs_emb.continuous)).isClosed hcov hdisjV
        with hB | hB
      · refine hn true ?_
        exact absurd ((hVD (hB (hsB (mem_range_self (z₀, faceLevel true)))))) fun _ =>
          disjoint_left.1 hVt (hB (hsB (mem_range_self (z₀, faceLevel true))))
            (by
              have : s (z₀, faceLevel true) = slabFace e₂ (0, true) z₀ := by simp [slabFace, e₂]
              rw [this]
              exact mem_connectedComponentIn (hsf true (mem_range_self z₀)))
      · rcases hB hy.1 with h' | ⟨w, rfl⟩
        · exact h'.2 hyV
        · obtain ⟨b, hb⟩ := (slab_mem_slabComplement_iff h₂.isEmbedding h₂.range_subset
            h₂.disjoint (i := 0)).1 (show e₂ 0 w ∈ C₂ by simpa [e₂] using hy.2)
          refine hn b ?_
          have hw : s w = slabFace e₂ (0, b) w.1 := by simp [slabFace, e₂, ← hb]
          exact hw ▸ (h₂.isPreconnected_range_slabFace (0, b)).subset_connectedComponentIn
            (mem_range_self z₀) (hsf b) (mem_range_self w.1)
    intro y hy
    obtain ⟨b, hb⟩ := hreach y hy
    obtain ⟨b₁, hb₁⟩ := hreach _ ⟨hjB true (mem_range_self z₀), hjC₂ true z₀⟩
    obtain ⟨b₂, hb₂⟩ := hreach _ ⟨hjB false (mem_range_self z₀), hjC₂ false z₀⟩
    have hmono : ∀ {p q : W}, p ∈ connectedComponentIn (B ∩ C₂) q →
        connectedComponentIn C₂ q = connectedComponentIn C₂ p := fun hp =>
      connectedComponentIn_eq (connectedComponentIn_mono _ inter_subset_right hp)
    have hne : b₁ ≠ b₂ := fun e => hsplit z₀ z₀ <| by
      rw [hface', hface', ← hmono hb₁, e, hmono hb₂]
      exact mem_connectedComponentIn (hjC₂ false z₀)
    obtain ⟨b', hb'⟩ : ∃ b', b = bif b' then b₁ else b₂ := by
      revert hne
      cases b <;> cases b₁ <;> cases b₂ <;> simp
    refine ⟨b', ?_⟩
    cases b'
    · rw [← hmono hb₂, ← (show b = b₂ by simpa using hb'), hmono hb]
      exact mem_connectedComponentIn hy.2
    · rw [← hmono hb₁, ← (show b = b₁ by simpa using hb'), hmono hb]
      exact mem_connectedComponentIn hy.2
  have hacross : ∀ b, connectedComponentIn C' (slabFace K.slab (j, b) z₀) =
      connectedComponentIn C' (slabFace K.slab (j, true) z₀) := fun b => by
    have : PreconnectedSpace (Icc (-1 : ℝ) 1) := Subtype.preconnectedSpace isPreconnected_Icc
    have hc : Continuous fun t => K.slab j (z₀, t) :=
      (h.isEmbedding j).continuous.comp (by fun_prop)
    refine (connectedComponentIn_eq ((isPreconnected_range hc).subset_connectedComponentIn
      ⟨faceLevel true, rfl⟩ (range_subset_iff.2 fun t => show K.slab j (z₀, t) ∈ C' from
        ⟨h.range_subset j (mem_range_self _), fun hm => ?_⟩) ⟨faceLevel b, rfl⟩)).symm
    obtain ⟨k, v, -, hv⟩ := mem_iUnion.1 hm
    rcases eq_or_ne k j with rfl | hk
    · rw [he', update_self] at hv
      exact disjoint_left.1 (hsdisj k) (mem_range_self v) ⟨(z₀, t), hv.symm⟩
    · rw [he', update_of_ne hk] at hv
      exact hk (slab_apply_eq h.isEmbedding h.disjoint hv).1
  have hreach₂ : ∀ y ∈ C', ∃ y' ∈ C₂, y' ∈ connectedComponentIn C' y := fun y hy => by
    by_cases hy₂ : y ∈ C₂
    · exact ⟨y, hy₂, mem_connectedComponentIn hy⟩
    · obtain ⟨k, hk⟩ := mem_iUnion.1 (not_not.1 fun hn => hy₂ ⟨hy.1, hn⟩)
      have hkj : k = j.succ := by
        by_contra hne
        refine hy.2 ?_
        cases k using Fin.cases with
        | zero => exact mem_iUnion.2 ⟨j, by simpa [slabInterior, e', e₂] using hk⟩
        | succ l =>
          have hl : l ≠ j := fun e => hne (e ▸ rfl)
          exact mem_iUnion.2 ⟨l, by simpa [slabInterior, e', e₂, hl] using hk⟩
      subst hkj
      obtain ⟨w, -, rfl⟩ := hk
      simp only [e₂, Fin.cons_succ] at hy ⊢
      have : PreconnectedSpace (Icc (-1 : ℝ) 1) := Subtype.preconnectedSpace isPreconnected_Icc
      refine ⟨slabFace K.slab (j, true) w.1, hjC₂ true w.1, ?_⟩
      have hc : Continuous fun t => K.slab j (w.1, t) :=
        (h.isEmbedding j).continuous.comp (by fun_prop)
      refine (isPreconnected_range hc).subset_connectedComponentIn ⟨w.2, rfl⟩
        (range_subset_iff.2 fun t => show K.slab j (w.1, t) ∈ C' from
          ⟨h.range_subset j (mem_range_self _), fun hm => ?_⟩)
        ⟨faceLevel true, rfl⟩
      obtain ⟨k, v, -, hv⟩ := mem_iUnion.1 hm
      rcases eq_or_ne k j with rfl | hk
      · rw [he', update_self] at hv
        exact disjoint_left.1 (hsdisj k) (mem_range_self v) ⟨(w.1, t), hv.symm⟩
      · rw [he', update_of_ne hk] at hv
        exact hk (slab_apply_eq h.isEmbedding h.disjoint hv).1
  have hone : ∀ p ∈ C₂, ∀ q ∈ C₂, q ∈ connectedComponentIn K.body p →
      q ∈ connectedComponentIn C' p := fun p hp q hq hpq => by
    have hpb : p ∈ K.balls := (hC₂ ▸ hp).1
    have hqb : q ∈ K.balls := (hC₂ ▸ hq).1
    have hpq' : q ∈ connectedComponentIn K.balls p := K.subset_ball p hpb ⟨hpq, hqb⟩
    by_cases hpB : p ∈ B
    · have hqB : q ∈ connectedComponentIn K.balls x₀ := by
        rw [connectedComponentIn_eq hpB]
        exact hpq'
      obtain ⟨b, hb⟩ := hjoin p ⟨hpB, hp⟩
      obtain ⟨b', hb'⟩ := hjoin q ⟨hqB, hq⟩
      rw [← connectedComponentIn_eq (connectedComponentIn_mono _ hsub₂ hb), hacross b,
        ← hacross b']
      exact connectedComponentIn_mono _ hsub₂ hb'
    · have hsub : connectedComponentIn K.balls p ⊆ C₂ := fun v hv =>
        hC₂ ▸ ⟨connectedComponentIn_subset _ _ hv, fun ⟨w, _, hw⟩ => hpB <| by
          show p ∈ connectedComponentIn K.balls x₀
          rw [connectedComponentIn_eq (hsB ⟨w, hw⟩), ← connectedComponentIn_eq hv]
          exact mem_connectedComponentIn hpb⟩
      exact connectedComponentIn_mono _ hsub₂ (isPreconnected_connectedComponentIn
        |>.subset_connectedComponentIn (mem_connectedComponentIn hpb) hsub hpq')
  intro y hy
  obtain ⟨z', hz', hzz'⟩ := hreach₂ z hz
  obtain ⟨y', hy', hyy'⟩ := hreach₂ y hy.2
  show y ∈ connectedComponentIn C' z
  have hyb : y ∈ connectedComponentIn K.body z := hy.1
  have hb : ∀ {p q}, q ∈ connectedComponentIn C' p → q ∈ connectedComponentIn K.body p :=
    fun {p q} hq => connectedComponentIn_mono p (fun v hv => hv.1) hq
  have h1 : y' ∈ connectedComponentIn C' z' := hone z' hz' y' hy' <| by
    rw [← connectedComponentIn_eq (hb hzz'), connectedComponentIn_eq hyb]
    exact hb hyy'
  rw [connectedComponentIn_eq hzz', connectedComponentIn_eq h1, ← connectedComponentIn_eq hyy']
  exact mem_connectedComponentIn hy.2


/-- A banded circle in the ball of a slab which bounds, with middle rims, a region on one side of
the rim of that slab, spans a slab that may take its place, with one ball in each piece of the
body. -/
theorem exists_update_of_band (K : Carving W) {j : Fin K.numSlabs}
    {a : E2 × ℝ → W} (ha : ContinuousOn a (sphere (0 : E2) 1 ×ˢ Icc (-1 : ℝ) 1))
    (hai : InjOn a (sphere (0 : E2) 1 ×ˢ Icc (-1 : ℝ) 1))
    (haF : MapsTo a (sphere (0 : E2) 1 ×ˢ Icc (-1 : ℝ) 1) K.paint)
    (hoff : ∀ q ∈ sphere (0 : E2) 1 ×ˢ Icc (-1 : ℝ) 1, ∀ l (w : Slab), ‖(w.1 : E2)‖ = 1 →
      a q ≠ K.slab l w)
    {z₀ : closedBall (0 : E2) 1}
    (hmem : ∀ u ∈ sphere (0 : E2) 1,
      a (u, 0) ∈ connectedComponentIn K.balls (slabFace K.slab (j, true) z₀))
    {P O : Set W} (hPc : IsClosed P) (hO : IsOpen O)
    (hOP : O ∩ K.paint = P \ ((fun u => a (u, 0)) '' sphere 0 1 ∪
      ⋃ i, K.slab i '' {w | ‖(w.1 : E2)‖ = 1 ∧ (w.2 : ℝ) = 0}))
    (hjP : K.slab j '' {w | ‖(w.1 : E2)‖ = 1 ∧ (w.2 : ℝ) = 0} ⊆ P)
    (hin : (K.slab j '' {w | ‖(w.1 : E2)‖ = 1 ∧ (w.2 : ℝ) = 0} ∩
      closure (P \ K.slab j '' {w | ‖(w.1 : E2)‖ = 1 ∧ (w.2 : ℝ) = 0})).Nonempty)
    (hout : (K.slab j '' {w | ‖(w.1 : E2)‖ = 1 ∧ (w.2 : ℝ) = 0} ∩
      closure (K.paint \ P)).Nonempty) :
    ∃ s : Slab → W, (∀ w : Slab, ‖(w.1 : E2)‖ = 1 → s w = a ((w.1 : E2), (w.2 : ℝ) / 2)) ∧
      SlabsInBody (update K.slab j s) K.body K.paint ∧
      (∀ z ∈ slabComplement (update K.slab j s) K.body, Nonempty
        (connectedComponentIn (slabComplement (update K.slab j s) K.body) z ≃ₜ
          closedBall (0 : E3) 1)) ∧
      ∀ z ∈ slabComplement (update K.slab j s) K.body,
        connectedComponentIn K.body z ∩ slabComplement (update K.slab j s) K.body ⊆
          connectedComponentIn (slabComplement (update K.slab j s) K.body) z := by
  classical
  have h := K.slabsInBody'
  obtain ⟨θ, hθ⟩ := (NormedSpace.sphere_nonempty (x := (0 : E2)) (r := 1)).2 zero_le_one
  have hθn : ‖θ‖ = 1 := mem_sphere_zero_iff_norm.1 hθ
  set B := connectedComponentIn K.balls (slabFace K.slab (j, true) z₀)
  obtain ⟨s, h₂, hball₂, hsa, hsplit⟩ := h.exists_insert_separating K.nonempty_homeomorph_ball
    (c := fun i => K.slab i '' {w | ‖(w.1 : E2)‖ = 1 ∧ (w.2 : ℝ) = 0}) (fun i => rfl) ha hai haF
    hoff hPc hO hOP hjP hin hout
  set e₂ : Fin (K.numSlabs + 1) → Slab → W := Fin.cons s K.slab
  set σ : Fin K.numSlabs → Fin (K.numSlabs + 1) := fun k => if k = j then 0 else k.succ with hσ
  have hσi : Injective σ := fun k l hkl => by
    simp only [hσ] at hkl
    split_ifs at hkl with hk hl hl
    · exact hk.trans hl.symm
    · exact absurd hkl.symm (Fin.succ_ne_zero _)
    · exact absurd hkl (Fin.succ_ne_zero _)
    · exact Fin.succ_injective _ hkl
  have hσr : range σ = range j.succ.succAbove := by
    rw [Fin.range_succAbove]
    ext k
    simp only [mem_range, mem_compl_iff, mem_singleton_iff, hσ]
    constructor
    · rintro ⟨l, rfl⟩
      split_ifs with hl
      · exact (Fin.succ_ne_zero j).symm
      · exact fun h' => hl (Fin.succ_injective _ h')
    · intro hk
      cases k using Fin.cases with
      | zero => exact ⟨j, if_pos rfl⟩
      | succ l => exact ⟨l, if_neg fun h' => hk (congrArg Fin.succ h')⟩
  set e' := update K.slab j s with he'
  have hupd : e' = e₂ ∘ σ := funext fun k => by
    rcases eq_or_ne k j with rfl | hk <;> simp [σ, e₂, e', *]
  have hC' : slabComplement e' K.body = slabComplement (e₂ ∘ j.succ.succAbove) K.body := by
    rw [hupd]
    exact slabComplement_comp_eq hσr
  have hs_emb : IsEmbedding s := by simpa [e₂] using h₂.isEmbedding 0
  have hsdisj : ∀ l, Disjoint (range s) (range (K.slab l)) := fun l => by
    simpa [Function.onFun, e₂] using h₂.disjoint (Fin.succ_ne_zero l).symm
  -- all of the new slab is in the ball
  have hsB : range s ⊆ B := by
    have hsK : range s ⊆ K.balls := by
      rintro _ ⟨w, rfl⟩
      refine ⟨by simpa [e₂] using h₂.range_subset 0 ⟨w, rfl⟩, fun hm => ?_⟩
      obtain ⟨l, v, -, hv⟩ := mem_iUnion.1 hm
      exact disjoint_left.1 (hsdisj l) (mem_range_self w) ⟨v, hv⟩
    have : PreconnectedSpace (closedBall (0 : E2) 1) :=
      Subtype.preconnectedSpace (convex_closedBall (0 : E2) 1).isPreconnected
    have : PreconnectedSpace (Icc (-1 : ℝ) 1) := Subtype.preconnectedSpace isPreconnected_Icc
    have hp := (isPreconnected_range hs_emb.continuous).subset_connectedComponentIn
      ⟨(⟨θ, sphere_subset_closedBall hθ⟩, ⟨0, by norm_num⟩), rfl⟩ hsK
    rw [hsa (⟨θ, sphere_subset_closedBall hθ⟩, ⟨0, by norm_num⟩) hθn, zero_div] at hp
    rwa [← connectedComponentIn_eq (hmem θ hθ)] at hp
  have hballs' : ∀ z ∈ slabComplement e' K.body, Nonempty
      (connectedComponentIn (slabComplement e' K.body) z ≃ₜ closedBall (0 : E3) 1) := by
    rw [hC']
    exact h₂.forall_nonempty_homeomorph_of_merge hball₂ (hsplit z₀ z₀)
  exact ⟨s, hsa, show SlabsInBody e' _ _ by rw [hupd]; exact h₂.comp hσi, hballs', fun z hz => subset_ball_update K h₂ hsB hsplit hz⟩

/-- A banded circle parting the two faces of a slab in the sphere of their ball crosses the seam
at least as often as the rim of the slab, if the carving is crossing minimal. -/
theorem IsCrossingMinimal.ncard_crossings_le (hK : K.IsCrossingMinimal) {j : Fin K.numSlabs}
    {a : E2 × ℝ → W} (ha : ContinuousOn a (sphere (0 : E2) 1 ×ˢ Icc (-1 : ℝ) 1))
    (hai : InjOn a (sphere (0 : E2) 1 ×ˢ Icc (-1 : ℝ) 1))
    (haF : MapsTo a (sphere (0 : E2) 1 ×ˢ Icc (-1 : ℝ) 1) K.paint)
    (hoff : ∀ q ∈ sphere (0 : E2) 1 ×ˢ Icc (-1 : ℝ) 1, ∀ l (w : Slab), ‖(w.1 : E2)‖ = 1 →
      a q ≠ K.slab l w)
    (hstraight : ∀ u ∈ sphere (0 : E2) 1, ∀ t ∈ Icc (-1 : ℝ) 1,
      a (u, t) ∈ K.seam ↔ a (u, 0) ∈ K.seam)
    (hfin : {u ∈ sphere (0 : E2) 1 | a (u, 0) ∈ K.seam}.Finite)
    {z₀ : closedBall (0 : E2) 1}
    (hmem : ∀ u ∈ sphere (0 : E2) 1,
      a (u, 0) ∈ connectedComponentIn K.balls (slabFace K.slab (j, true) z₀))
    (hsep : slabFace K.slab (j, false) z₀ ∉ connectedComponentIn
      (K.ballSphere (slabFace K.slab (j, true) z₀) \ (fun u => a (u, 0)) '' sphere 0 1)
      (slabFace K.slab (j, true) z₀)) :
    (K.crossings j).ncard ≤ {u ∈ sphere (0 : E2) 1 | a (u, 0) ∈ K.seam}.ncard := by
  classical
  obtain ⟨P, O, hPc, hO, hOP, hjP, hin, hout⟩ := exists_region ha haF hoff hsep
  obtain ⟨s, hsa, hslabs', hballs', hball'⟩ :=
    K.exists_update_of_band ha hai haF hoff hmem hPc hO hOP hjP hin hout
  set e' := update K.slab j s with he'
  let K' : Carving W :=
    { K with
      slab := e'
      slabsInBody := hslabs'
      nonempty_homeomorph_ball := hballs'
      subset_ball := hball' }
  -- its crossings
  have hseam_s : ∀ (v : closedBall (0 : E2) 1) t, ‖(v : E2)‖ = 1 →
      (s (v, t) ∈ K.seam ↔ a (v, 0) ∈ K.seam) := fun v t hv => by
    rw [hsa (v, t) hv]
    exact hstraight (v : E2) (mem_sphere_zero_iff_norm.2 hv) ((t : ℝ) / 2)
      ⟨by linarith [t.2.1], by linarith [t.2.2]⟩
  have hcross : Subtype.val '' K'.crossings j = {u ∈ sphere (0 : E2) 1 | a (u, 0) ∈ K.seam} := by
    ext u
    constructor
    · rintro ⟨v, ⟨hv, hv'⟩, rfl⟩
      refine ⟨mem_sphere_zero_iff_norm.2 hv, (hseam_s v ⟨0, by norm_num⟩ hv).1 ?_⟩
      simpa [K', e', Carving.seam] using hv'
    · rintro ⟨hu, hu'⟩
      have hv := mem_sphere_zero_iff_norm.1 hu
      refine ⟨⟨u, sphere_subset_closedBall hu⟩, ⟨hv, ?_⟩, rfl⟩
      simpa [K', e', Carving.seam] using
        (hseam_s ⟨u, sphere_subset_closedBall hu⟩ ⟨0, by norm_num⟩ hv).2 hu'
  have hrest : ∀ i, i ≠ j → K'.crossings i = K.crossings i := fun i hi => by
    simp only [Carving.crossings, K', e', update_of_ne hi]
    rfl
  have ht : K'.IsTransverse := by
    refine ⟨fun i => ?_, fun i v t hv => ?_⟩
    · rcases eq_or_ne i j with hi | hi
      · rw [hi]
        exact Finite.of_finite_image (hcross ▸ hfin) Subtype.val_injective.injOn
      · exact hrest i hi ▸ hK.isTransverse.finite_crossings i
    · show e' i (v, t) ∈ K.seam ↔ e' i (v, _) ∈ K.seam
      rcases eq_or_ne i j with hi | hi
      · rw [hi]
        simp only [e', update_self, hseam_s v _ hv]
      · simp only [e', update_of_ne hi]
        exact hK.isTransverse.slab_mem_seam_iff i v t hv
  have hle := hK.crossingCount_le K' rfl rfl rfl rfl ht
  replace hle : ∑ i : Fin K.numSlabs, (K.crossings i).ncard ≤
      ∑ i : Fin K.numSlabs, (K'.crossings i).ncard := hle
  have h1 := Finset.add_sum_erase Finset.univ (fun i => (K.crossings i).ncard) (Finset.mem_univ j)
  have h2 := Finset.add_sum_erase (Finset.univ : Finset (Fin K.numSlabs))
    (fun i => (K'.crossings i).ncard) (Finset.mem_univ j)
  have h3 : ∑ i ∈ Finset.univ.erase j, (K'.crossings i).ncard =
      ∑ i ∈ Finset.univ.erase j, (K.crossings i).ncard :=
    Finset.sum_congr rfl fun i hi => congrArg ncard (hrest i (Finset.ne_of_mem_erase hi))
  rw [← hcross, ncard_image_of_injective _ Subtype.val_injective]
  omega

end Carving

end Canon

end
