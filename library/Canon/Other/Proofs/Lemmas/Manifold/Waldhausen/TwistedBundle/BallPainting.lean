import Canon.Other.Proofs.Lemmas.Manifold.Waldhausen.TwistedBundle.Balls
import Canon.Other.Proofs.Lemmas.Topology.SphereArcs.PaintingCount

/-!
# The painted sphere of a ball

The sphere of a ball of a tight carving with a face on it is a painted sphere: the discs are the
faces, the arcs are the pieces of the seam, dark is the band and light the boundary of the
manifold. By the count for painted spheres each rim crosses the seam exactly four times.

## Main results

* `Canon.Carving.IsTight.exists_painting`
* `Canon.Carving.IsTight.ncard_crossings`
-/

noncomputable section

open Set Metric Function Topology
open scoped unitInterval

namespace Canon.Carving

/-- The plane. -/
private abbrev E2 := EuclideanSpace ℝ (Fin 2)

variable {W : Type} [TopologicalSpace W] [T2Space W] [SecondCountableTopology W] [CompactSpace W]
  {K : Carving W}

omit [SecondCountableTopology W] [CompactSpace W] in
/-- The sphere of a ball as an embedded sphere, with the inverse of the embedding. -/
private theorem exists_sphere_embedding {C : Set W} (hC : C ∈ K.ballComponents) :
    ∃ (e : Sphere2 → W) (inv : {x ∈ C | x ∈ K.outer ∪ K.bandSides ∨
        ∃ p, x ∈ range (slabFace K.slab p)} → Sphere2),
      IsEmbedding e ∧ Continuous inv ∧ (∀ x, e (inv x) = x) ∧
      range e = {x ∈ C | x ∈ K.outer ∪ K.bandSides ∨ ∃ p, x ∈ range (slabFace K.slab p)} := by
  obtain ⟨ψ, hψ⟩ := exists_ball_sphere hC
  set S : Set W := {x ∈ C | x ∈ K.outer ∪ K.bandSides ∨ ∃ p, x ∈ range (slabFace K.slab p)}
  let e : Sphere2 → W := fun u => (ψ.symm (inclusion sphere_subset_closedBall u) : W)
  have he : IsEmbedding e :=
    IsEmbedding.subtypeVal.comp (ψ.symm.isEmbedding.comp (IsEmbedding.inclusion _))
  have her : range e = S := by
    ext x
    constructor
    · rintro ⟨u, rfl⟩
      exact ⟨(ψ.symm _).2, (hψ _).1 (by simp)⟩
    · rintro ⟨hxC, hx⟩
      refine ⟨⟨(ψ ⟨x, hxC⟩).1, mem_sphere_zero_iff_norm.2 ((hψ _).2 hx)⟩, ?_⟩
      exact congrArg Subtype.val (ψ.symm_apply_apply ⟨x, hxC⟩)
  exact ⟨e, (he.toHomeomorph.trans (Homeomorph.setCongr her)).symm, he, Homeomorph.continuous _,
    fun x => congrArg Subtype.val
      ((he.toHomeomorph.trans (Homeomorph.setCongr her)).apply_symm_apply x), her⟩

omit [SecondCountableTopology W] [CompactSpace W] in
/-- Off the slabs, what is near a point of a ball in the body is in its ball. -/
private theorem mem_closure_inter_ball {C : Set W} (hC : C ∈ K.ballComponents) {x : W}
    (hx : x ∈ C) (hoff : ∀ p, x ∉ range (slabFace K.slab p)) {A : Set W} (hA : A ⊆ K.body)
    (hcl : x ∈ closure A) : x ∈ closure (A ∩ C) := by
  obtain ⟨OB, hOB, hOBeq⟩ := (exists_isOpen_inter_body (K := K) x).2
  have hxb := ballComponent_subset hC hx
  have hCeq : C = OB ∩ K.body ∩ K.balls := by
    rw [← hOBeq, ← connectedComponentIn_balls hxb, eq_ballComponent_of_mem hC hx]
  have hU : IsOpen (OB ∩ (⋃ j, range (K.slab j))ᶜ) := hOB.inter (isClosed_iUnion_of_finite
    fun j => (isCompact_range (K.slabsInBody.isEmbedding j).continuous).isClosed).isOpen_compl
  refine closure_mono ?_ (hU.inter_closure ⟨⟨(hCeq.le hx).1.1, ?_⟩, hcl⟩)
  · rintro y ⟨⟨hyO, hys⟩, hyA⟩
    exact ⟨hyA, hCeq.ge ⟨⟨hyO, hA hyA⟩, hA hyA,
      fun hm => hys (iUnion_mono (fun j => image_subset_range _ _) hm)⟩⟩
  · rw [mem_compl_iff, mem_iUnion]
    rintro ⟨j, w, hw⟩
    obtain ⟨b, hb⟩ := exists_slabFace_of_mem_balls (hw.symm ▸ hxb)
    exact hoff (j, b) ⟨w.1, hb.trans hw⟩

omit [T2Space W] [SecondCountableTopology W] [CompactSpace W] in
/-- A bound on the pieces of the part of a space in the range of an embedding bounds the pieces of
its preimage. -/
private theorem encard_pieces_le {X : Type*} [TopologicalSpace X] {e : X → W} (he : IsEmbedding e)
    {A : Set W} (hA : A ⊆ range e) {n : ℕ∞}
    (h : ∀ s : Set W, s ⊆ A → (∀ x ∈ s, ∀ y ∈ s, y ∈ connectedComponentIn A x → x = y) →
      s.encard ≤ n)
    {s : Set X} (hs : s ⊆ e ⁻¹' A)
    (hsep : ∀ x ∈ s, ∀ y ∈ s, y ∈ connectedComponentIn (e ⁻¹' A) x → x = y) :
    s.encard ≤ n := by
  rw [← he.injective.encard_image s]
  refine h _ (image_subset_iff.2 hs) ?_
  rintro _ ⟨u, hu, rfl⟩ _ ⟨u', hu', rfl⟩ hcomp
  refine congrArg e (hsep u hu u' hu' ?_)
  have hpre : IsPreconnected (e ⁻¹' connectedComponentIn A (e u)) := by
    rw [← he.isInducing.isPreconnected_image,
      image_preimage_eq_of_subset ((connectedComponentIn_subset _ _).trans hA)]
    exact isPreconnected_connectedComponentIn
  exact hpre.subset_connectedComponentIn (mem_connectedComponentIn (hs hu))
    (preimage_mono (connectedComponentIn_subset _ _)) hcomp

/-- The sphere of a ball with a face is a painted sphere. -/
theorem IsTight.exists_painting (hK : K.IsTight) {C : Set W} (hC : C ∈ K.ballComponents)
    {p₀ : Fin K.numSlabs × Bool} {w₀ : closedBall (0 : E2) 1} (h₀ : slabFace K.slab p₀ w₀ ∈ C) :
    ∃ (V E : Type) (_ : Finite V) (_ : Finite E) (_ : Nonempty V) (P : Sphere2.Painting V E)
      (e : Sphere2 → W) (face : V → Fin K.numSlabs × Bool),
      IsEmbedding e ∧ range e = {x ∈ C | x ∈ K.outer ∪ K.bandSides ∨
        ∃ p, x ∈ range (slabFace K.slab p)} ∧
      Injective face ∧ (∀ p, p ∈ range face ↔ range (slabFace K.slab p) ⊆ C) ∧
      (∀ v z, e (P.disc v z) = slabFace K.slab (face v) z) ∧
      (∀ x, x ∈ P.dark ↔ e x ∈ K.bandSides) ∧ (∀ x, x ∈ P.light ↔ e x ∈ K.outer) ∧
      ∀ i b, (i, b) ∈ range face → (K.crossings i).ncard ≤
        {q : E × Bool | (face (P.endDisc q.1 q.2)) = (i, b)}.ncard := by
  obtain ⟨e, inv, he, hinv, hei, her⟩ := exists_sphere_embedding hC
  let S : Set W := {x ∈ C | x ∈ K.outer ∪ K.bandSides ∨ ∃ p, x ∈ range (slabFace K.slab p)}
  -- the faces
  let V : Type := {p // range (slabFace K.slab p) ⊆ C}
  have : Finite V := Subtype.finite
  have hface : ∀ {p w}, slabFace K.slab p w ∈ C → range (slabFace K.slab p) ⊆ C := fun {p w} h =>
    range_slabFace_subset hC h
  have : Nonempty V := ⟨⟨p₀, hface h₀⟩⟩
  have hfc : ∀ p, Continuous (slabFace K.slab p) := fun p =>
    (K.slabsInBody.isEmbedding p.1).continuous.comp (continuous_id.prodMk continuous_const)
  have hfinj : ∀ {p q w w'}, slabFace K.slab p w = slabFace K.slab q w' → p = q ∧ w = w' :=
    fun h => slabFace_injective K.slabsInBody.isEmbedding K.slabsInBody.disjoint h
  let disc : V → C(closedBall (0 : E2) 1, Sphere2) := fun v =>
    ⟨fun z => inv ⟨slabFace K.slab v.1 z, v.2 (mem_range_self z), Or.inr ⟨v.1, z, rfl⟩⟩,
      hinv.comp ((hfc v.1).subtype_mk _)⟩
  have hdisc : ∀ v z, e (disc v z) = slabFace K.slab v.1 z := fun v z => hei _
  -- the arcs
  obtain ⟨E₀, hE₀, γ, ends, hγi, hγd, hγu, hγe, hγm, hγne⟩ := hK.exists_seam_arcs
  have hγS : ∀ a t, γ a t ∈ K.seam ∩ K.balls := fun a t =>
    hγu.ge (mem_iUnion.2 ⟨a, mem_range_self t⟩)
  have hsubC : ∀ {a t}, γ a t ∈ C → range (γ a) ⊆ C := fun {a t} h =>
    eq_ballComponent_of_mem hC h ▸
      (isPreconnected_range (γ a).continuous).subset_connectedComponentIn (mem_range_self t)
        (range_subset_iff.2 fun s => (hγS a s).2)
  let E : Type := {a : E₀ // γ a 0 ∈ C}
  have : Finite E := Subtype.finite
  have hmemS : ∀ (a : E) t, γ a.1 t ∈ S := fun a t =>
    ⟨hsubC a.2 (mem_range_self t), Or.inl (Or.inl (seam_subset_outer (hγS a.1 t).1))⟩
  let arc : E → ℝ → Sphere2 := fun a t => inv ⟨_, hmemS a (projIcc 0 1 zero_le_one t)⟩
  have harc : ∀ a (t : I), e (arc a t) = γ a.1 t := fun a t => (hei _).trans (by rw [projIcc_val])
  have hend : ∀ (a : E) b, range (slabFace K.slab (ends a.1 b)) ⊆ C := fun a b => by
    obtain ⟨w, hw⟩ := hγe a.1 b
    exact hface (hw.symm ▸ hsubC a.2 (mem_range_self _))
  have hpole : ∀ b : Bool, ((cond b 1 0 : I) : ℝ) = cond b 1 0 := fun b => by cases b <;> rfl
  have hclos : ∀ {A : Set W} (a : E) (t : I), t ≠ 0 → t ≠ 1 → A ⊆ K.body →
      (∀ y ∈ A, y ∈ K.outer ∪ K.bandSides) → γ a.1 t ∈ closure A →
      arc a t ∈ closure (e ⁻¹' A) := fun {A} a t h0 h1 hA hcol hcl => by
    rw [he.closure_eq_preimage_closure_image, mem_preimage, harc]
    refine closure_mono ?_ (mem_closure_inter_ball hC (hsubC a.2 (mem_range_self t))
      (fun p hp => (hγm _ _ _ hp).elim h0 h1) hA hcl)
    rintro y ⟨hyA, hyC⟩
    obtain ⟨u, rfl⟩ := her.ge (show y ∈ S from ⟨hyC, Or.inl (hcol y hyA)⟩)
    exact ⟨u, hyA, rfl⟩
  have hends : ∀ {p : Fin K.numSlabs × Bool} (hp : range (slabFace K.slab p) ⊆ C)
      {z}, z ∈ K.crossings p.1 → ∃ q : E × Bool, ends q.1.1 q.2 = p ∧
        γ q.1.1 (cond q.2 1 0) = slabFace K.slab p z := by
    intro p hp z hz
    have hzs : slabFace K.slab p z ∈ K.seam ∩ K.balls :=
      ⟨(hK.isTransverse.slab_mem_iff (w := (z, faceLevel p.2))).2 hz, slabFace_mem_balls p z⟩
    obtain ⟨a, t, ht⟩ := mem_iUnion.1 (hγu.le hzs)
    obtain ⟨b, hb⟩ : ∃ b : Bool, t = cond b 1 0 := by
      rcases hγm a t p ⟨z, ht.symm⟩ with rfl | rfl
      exacts [⟨false, rfl⟩, ⟨true, rfl⟩]
    subst hb
    have ha : γ a 0 ∈ C := hsubC (ht.symm ▸ hp (mem_range_self z)) (mem_range_self 0)
    obtain ⟨w, hw⟩ := hγe a b
    exact ⟨(⟨a, ha⟩, b), (hfinj (hw.trans ht)).1, ht⟩
  let P : Sphere2.Painting V E :=
    { disc := disc
      injective_disc := fun v z z' h =>
        (hfinj ((hdisc v z).symm.trans ((congrArg e h).trans (hdisc v z')))).2
      disjoint_disc := fun v v' hvv => disjoint_left.2 fun x ⟨z, hz⟩ ⟨z', hz'⟩ => hvv (Subtype.ext
        (hfinj ((hdisc v z).symm.trans ((congrArg e (hz.trans hz'.symm)).trans (hdisc v' z')))).1)
      arc := arc
      endDisc := fun a b => ⟨ends a.1 b, hend a b⟩
      continuousOn_arc := fun a => (hinv.comp (((γ a.1).continuous.comp
        continuous_projIcc).subtype_mk _)).continuousOn
      injOn_arc := fun a s hs t ht h => by
        have := congrArg e h
        rw [harc a ⟨s, hs⟩, harc a ⟨t, ht⟩] at this
        exact congrArg Subtype.val (hγi _ this)
      arc_end_mem := fun a b => by
        obtain ⟨w, hw⟩ := hγe a.1 b
        have hseam : slabFace K.slab (ends a.1 b) w ∈ K.seam := hw.symm ▸ (hγS _ _).1
        have hn : ‖(w : E2)‖ = 1 := (K.slabsInBody.mem_iff (ends a.1 b).1
          (w, faceLevel (ends a.1 b).2)).1 (Or.inl (seam_subset_outer hseam))
        refine ⟨w, hn, he.injective ?_⟩
        rw [hdisc, hw, ← hpole, harc]
      arc_notMem := fun a v t ht ⟨z, hz⟩ => by
        have h := congrArg e hz
        rw [hdisc, harc a ⟨t, Ioo_subset_Icc_self ht⟩] at h
        rcases hγm _ _ _ ⟨z, h⟩ with h | h
        exacts [ht.1.ne' (congrArg Subtype.val h), ht.2.ne (congrArg Subtype.val h)]
      arc_ne := fun a a' haa t ht s hs h => by
        have := congrArg e h
        rw [harc a ⟨t, ht⟩, harc a' ⟨s, hs⟩] at this
        exact (hγd fun h' => haa (Subtype.ext h')).ne_of_mem (mem_range_self _) (mem_range_self _)
          this
      endDisc_ne := fun a h => hγne a.1 (congrArg Subtype.val h)
      dark := e ⁻¹' K.bandSides
      light := e ⁻¹' K.outer
      isClosed_dark := isCompact_bandSides.isClosed.preimage he.continuous
      isClosed_light := isClosed_outer.preimage he.continuous
      cover := fun x => by
        obtain ⟨hxC, (h | h) | ⟨p, w, hw⟩⟩ := her.le (mem_range_self x)
        · exact Or.inl (Or.inr h)
        · exact Or.inl (Or.inl h)
        · exact Or.inr ⟨⟨p, hface (hw.symm ▸ hxC)⟩, w, he.injective ((hdisc _ _).trans hw)⟩
      notMem_of_norm_lt := fun v z hz h => by
        refine hz.ne ((K.slabsInBody.mem_iff v.1.1 (z, faceLevel v.1.2)).1 ?_)
        rw [mem_union, mem_preimage, mem_preimage, hdisc] at h
        exact h.symm
      dark_inter_light := by
        ext x
        refine ⟨fun ⟨hd, hl⟩ => ?_, fun hx => ?_⟩
        · have hxC := (her.le (mem_range_self x)).1
          obtain ⟨a, t, ht⟩ := mem_iUnion.1
            (hγu.le ⟨bandSides_inter_outer.le ⟨hd, hl⟩, ballComponent_subset hC hxC⟩)
          have ha : γ a 0 ∈ C := hsubC (ht.symm ▸ hxC) (mem_range_self 0)
          exact mem_iUnion.2 ⟨⟨a, ha⟩, t, t.2, he.injective ((harc ⟨a, ha⟩ t).trans ht)⟩
        · obtain ⟨a, t, ht, rfl⟩ := mem_iUnion.1 hx
          rw [mem_inter_iff, mem_preimage, mem_preimage, harc a ⟨t, ht⟩]
          exact bandSides_inter_outer.ge (hγS _ _).1
      mem_closure_dark := fun a t ht => hclos (A := K.bandSides \ K.outer) a
        ⟨t, Ioo_subset_Icc_self ht⟩ (fun h => ht.1.ne' (congrArg Subtype.val h))
        (fun h => ht.2.ne (congrArg Subtype.val h)) (sdiff_subset.trans bandSides_subset_body)
        (fun y hy => Or.inr hy.1) (mem_closure_bandSides_diff (hγS _ _).1)
      mem_closure_light := fun a t ht => hclos (A := K.outer \ K.bandSides) a
        ⟨t, Ioo_subset_Icc_self ht⟩ (fun h => ht.1.ne' (congrArg Subtype.val h))
        (fun h => ht.2.ne (congrArg Subtype.val h)) (sdiff_subset.trans outer_subset_body)
        (fun y hy => Or.inl hy.1) (mem_closure_outer_diff (hγS _ _).1)
      four_le := fun v => by
        choose q hq1 hq2 using fun z : K.crossings v.1.1 => hends v.2 z.2
        have hinj : Injective q := fun z z' h => Subtype.ext
          (hfinj ((hq2 z).symm.trans ((by rw [h] : _ = γ (q z').1.1 (cond (q z').2 1 0)).trans
            (hq2 z')))).2
        calc (4 : ℕ∞) ≤ (K.crossings v.1.1).encard := by
              rw [← (hK.isTransverse.finite_crossings _).cast_ncard_eq]
              exact_mod_cast hK.four_le_crossings _
          _ = ENat.card (K.crossings v.1.1) := rfl
          _ = (range q).encard := by rw [← image_univ, hinj.encard_image, encard_univ]
          _ ≤ _ := encard_le_encard (range_subset_iff.2 fun z => Subtype.ext (hq1 z))
      encard_light_pieces := fun s hs hsep => by
        obtain ⟨z₀, hz₀, rfl⟩ := hC
        have hpre : e ⁻¹' K.outer = e ⁻¹' (connectedComponentIn K.balls z₀ ∩ K.outer) :=
          Set.ext fun u => ⟨fun hu => ⟨(her.le (mem_range_self u)).1, hu⟩, fun hu => hu.2⟩
        rw [hpre] at hs hsep
        exact encard_pieces_le he (fun x hx => her.ge ⟨hx.1, Or.inl (Or.inl hx.2)⟩)
          (hK.encard_outer_pieces z₀ hz₀) hs hsep }
  refine ⟨V, E, ‹_›, ‹_›, ‹_›, P, e, Subtype.val, he, her, Subtype.val_injective,
    fun p => ⟨fun ⟨v, hv⟩ => hv ▸ v.2, fun h => ⟨⟨p, h⟩, rfl⟩⟩, hdisc, fun _ => Iff.rfl,
    fun _ => Iff.rfl, fun i b ⟨v, hv⟩ => ?_⟩
  choose q hq1 hq2 using fun z : K.crossings i =>
    hends (p := (i, b)) (hv ▸ v.2) (z := z.1) z.2
  have hinj : Injective q := fun z z' h => Subtype.ext
    (hfinj ((hq2 z).symm.trans ((by rw [h] : _ = γ (q z').1.1 (cond (q z').2 1 0)).trans
      (hq2 z')))).2
  rw [← Nat.card_coe_set_eq, ← Nat.card_range_of_injective hinj, Nat.card_coe_set_eq]
  exact Set.ncard_le_ncard (range_subset_iff.2 fun z => hq1 z) (Set.toFinite _)

/-- In a tight carving each rim crosses the seam exactly four times. -/
theorem IsTight.ncard_crossings (hK : K.IsTight) (i : Fin K.numSlabs) :
    (K.crossings i).ncard = 4 := by
  have hw := slabFace_mem_balls (K := K) (i, true) ⟨0, by simp⟩
  obtain ⟨V, E, _, _, _, P, e, face, -, -, hfi, hfr, -, -, -, hle⟩ := hK.exists_painting
    (mem_image_of_mem _ hw) (mem_connectedComponentIn hw)
  obtain ⟨v, hv⟩ := (hfr (i, true)).2 ((isPreconnected_range_slabFace _).subset_connectedComponentIn
    (mem_range_self _) (range_subset_iff.2 (slabFace_mem_balls _)))
  refine le_antisymm ((hle i true ⟨v, hv⟩).trans (le_of_eq ?_)) (hK.four_le_crossings i)
  rw [← hv]
  simpa only [hfi.eq_iff] using P.exists_exact_count.1 v

end Canon.Carving
