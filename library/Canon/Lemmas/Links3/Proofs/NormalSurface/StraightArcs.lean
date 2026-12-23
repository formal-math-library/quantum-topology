/-
The two descriptions of the normal arcs in a face of a tetrahedron agree.
-/
import Canon.Lemmas.Jordan.ConvexCrosscut
import Canon.Lemmas.Links3.NormalSurface.CornerArc
import Canon.Lemmas.NormalSurface.Skeleton.FaceIsotopy

/-!
# Normal arcs as images of straight arcs

The arcs of `NormalSurface.IsCornerArc` are the images of straight arcs under the homeomorphisms of
the face which keep its sides; those of `Published3.IsCornerArc` are the images of embedded paths.
By the Schoenflies theorem for a crosscut these are the same arcs, and so are the layouts of them.

## Main results

* `Published3.Links.StraightArcs.exists_isFaceMap_image_range`: two arcs with the same ends are
  exchanged by a homeomorphism of the face;
* `Published3.Links.StraightArcs.isCornerArc_iff`, `Published3.Links.StraightArcs.isArcLayout_iff`:
  the two notions of a normal arc, and of a layout of normal arcs, agree.
-/

open Set NormalSurface

namespace Published3.Links.StraightArcs

variable {a b : Fin 4} {A : Set (stdSimplex ℝ (Fin 4))}

/-- **A face as a triangle in the plane.** -/
theorem exists_homeomorph_convex (a : Fin 4) : ∃ (T : Set ℂ) (κ : faceSet a ≃ₜ T),
    Convex ℝ T ∧ IsCompact T ∧ ∀ x, (κ x : ℂ) ∈ frontier T ↔ x.1 ∈ faceBoundary a := by
  obtain ⟨hconv, hcomp, -, -⟩ := faceBody_properties
  obtain ⟨e, he, -⟩ := exists_faceBody_homeomorph a
  let L : (Fin 2 → ℝ) ≃L[ℝ] ℂ :=
    (ContinuousLinearEquiv.finTwoArrow ℝ ℝ).trans Complex.equivRealProdCLM.symm
  refine ⟨L.toHomeomorph '' faceBody, e.symm.trans (L.toHomeomorph.image faceBody),
    hconv.linear_image L.toLinearMap, hcomp.image L.continuous, fun x => ?_⟩
  rw [← L.toHomeomorph.image_frontier]
  exact (L.injective.mem_set_image (a := ((e.symm x : faceBody) : Fin 2 → ℝ))).trans
    ((he _).trans (by rw [e.apply_symm_apply]))

/-- **Moving an arc.**  Two arcs of a face with the same ends on its sides, which run otherwise
through its inside, are exchanged by a homeomorphism of the face that keeps its sides. -/
theorem exists_isFaceMap_image_range {γ γ' : C(unitInterval, stdSimplex ℝ (Fin 4))}
    (hγ : Function.Injective γ) (hγ' : Function.Injective γ') (h0 : γ 0 = γ' 0) (h1 : γ 1 = γ' 1)
    (hf : ∀ t, γ t ∈ faceSet a) (hf' : ∀ t, γ' t ∈ faceSet a)
    (hb : ∀ t, γ t ∈ faceBoundary a ↔ t = 0 ∨ t = 1)
    (hb' : ∀ t, γ' t ∈ faceBoundary a ↔ t = 0 ∨ t = 1) :
    ∃ ψ, IsFaceMap a ψ ∧ ψ '' range γ = range γ' := by
  classical
  obtain ⟨T, κ, hconv, hcomp, hκ⟩ := exists_homeomorph_convex a
  -- the arcs in the plane
  have key (γ : C(unitInterval, stdSimplex ℝ (Fin 4))) (hγ : Function.Injective γ)
      (hf : ∀ t, γ t ∈ faceSet a) (hb : ∀ t, γ t ∈ faceBoundary a ↔ t = 0 ∨ t = 1) :
      Jordan.IsArc (range fun t => (κ ⟨γ t, hf t⟩ : ℂ)) (κ ⟨γ 0, hf 0⟩ : ℂ) (κ ⟨γ 1, hf 1⟩ : ℂ) ∧
      (range fun t => (κ ⟨γ t, hf t⟩ : ℂ)) ⊆
        interior T ∪ {(κ ⟨γ 0, hf 0⟩ : ℂ), (κ ⟨γ 1, hf 1⟩ : ℂ)} := by
    refine ⟨Jordan.IsArc.of_path ⟨⟨fun t => (κ ⟨γ t, hf t⟩ : ℂ), by fun_prop⟩, rfl, rfl⟩
      fun s t e => hγ (congrArg Subtype.val (κ.injective (Subtype.ext e))), ?_⟩
    rintro _ ⟨t, rfl⟩
    by_cases ht : t = 0 ∨ t = 1
    · rcases ht with rfl | rfl
      exacts [.inr (.inl rfl), .inr (.inr rfl)]
    · left
      by_contra h
      refine ht ((hb t).1 ((hκ ⟨γ t, hf t⟩).1 ?_))
      rw [hcomp.isClosed.frontier_eq]
      exact ⟨(κ _).2, h⟩
  obtain ⟨hA, hAT⟩ := key γ hγ hf hb
  obtain ⟨hA', hAT'⟩ := key γ' hγ' hf' hb'
  simp only [← h0, ← h1] at hA' hAT'
  obtain ⟨Φ, hΦ, hΦA⟩ := Jordan.exists_homeomorph_crosscut_of_convex hconv hcomp hA hA'
    ((hκ _).2 ((hb 0).2 (.inl rfl))) ((hκ _).2 ((hb 1).2 (.inr rfl))) hAT hAT'
  have hT (z) : Φ z ∈ T ↔ z ∈ T := by
    constructor
    · intro h
      by_contra hz
      rw [hΦ z fun h' => hz (interior_subset h')] at h
      exact hz h
    · intro h
      by_contra hz
      have h' := Φ.injective (hΦ (Φ z) fun h' => hz (interior_subset h'))
      exact hz (h'.symm ▸ h)
  let ψ : stdSimplex ℝ (Fin 4) → stdSimplex ℝ (Fin 4) := fun x =>
    if hx : x ∈ faceSet a then κ.symm ⟨Φ (κ ⟨x, hx⟩), (hT _).2 (κ _).2⟩ else x
  have hψ (x : faceSet a) : ψ x = κ.symm ⟨Φ (κ x), (hT _).2 (κ _).2⟩ := dif_pos x.2
  have hψb (x) (hx : x ∈ faceBoundary a) : ψ x = x := by
    rw [hψ ⟨x, hx.1⟩]
    have h := hΦ (κ ⟨x, hx.1⟩) fun h => (hcomp.isClosed.frontier_eq ▸ (hκ ⟨x, hx.1⟩).2 hx).2 h
    simp only [h, Subtype.coe_eta, κ.symm_apply_apply]
  refine ⟨ψ, isFaceMap_of_bijective ?_ ⟨fun x hx => ?_, fun x hx y hy e => ?_, fun y hy => ?_⟩
    (fun x hx => ⟨x, hx, hψb x hx⟩) fun x hx i => by rw [hψb x hx], ?_⟩
  · rw [continuousOn_iff_continuous_domRestrict]
    exact (show Continuous fun x : faceSet a =>
      (κ.symm ⟨Φ (κ x), (hT _).2 (κ _).2⟩ : stdSimplex ℝ (Fin 4)) by fun_prop).congr
        fun x => (hψ x).symm
  · rw [hψ ⟨x, hx⟩]
    exact (κ.symm _).2
  · rw [hψ ⟨x, hx⟩, hψ ⟨y, hy⟩] at e
    have h := congrArg Subtype.val (κ.symm.injective (Subtype.ext e))
    exact congrArg Subtype.val (κ.injective (Subtype.ext (Φ.injective h)))
  · refine ⟨κ.symm ⟨Φ.symm (κ ⟨y, hy⟩), (hT _).1 (by rw [Φ.apply_symm_apply]; exact (κ _).2)⟩,
      (κ.symm _).2, ?_⟩
    rw [hψ]
    simp
  · have h (s t) (e : Φ (κ ⟨γ t, hf t⟩) = κ ⟨γ' s, hf' s⟩) : ψ (γ t) = γ' s := by
      simp only [hψ ⟨γ t, hf t⟩, e, Subtype.coe_eta, κ.symm_apply_apply]
    refine Subset.antisymm ?_ ?_
    · rintro _ ⟨_, ⟨t, rfl⟩, rfl⟩
      obtain ⟨s, hs⟩ := hΦA.subset ⟨_, ⟨t, rfl⟩, rfl⟩
      exact ⟨s, (h s t hs.symm).symm⟩
    · rintro _ ⟨s, rfl⟩
      obtain ⟨_, ⟨t, rfl⟩, ht⟩ := hΦA.superset ⟨s, rfl⟩
      exact ⟨_, ⟨t, rfl⟩, h s t ht⟩

/-- A path that satisfies the conditions of a normal arc runs in the face and meets the sides only
at its ends. -/
theorem mem_faceBoundary_iff {c d : Fin 4} (h : [a, b, c, d].Nodup)
    {γ : C(unitInterval, stdSimplex ℝ (Fin 4))}
    (h0 : ∀ i, (γ 0 : Fin 4 → ℝ) i = 0 ↔ i = a ∨ i = d)
    (h1 : ∀ i, (γ 1 : Fin 4 → ℝ) i = 0 ↔ i = a ∨ i = c)
    (ht : ∀ t ∈ Ioo 0 1, ∀ i, (γ t : Fin 4 → ℝ) i = 0 ↔ i = a) (t : unitInterval) :
    γ t ∈ faceSet a ∧ (γ t ∈ faceBoundary a ↔ t = 0 ∨ t = 1) := by
  simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, not_or] at h
  rcases eq_zero_or_eq_one_or_mem_Ioo t with rfl | rfl | h'
  · exact ⟨(h0 a).2 (.inl rfl), iff_of_true ⟨(h0 a).2 (.inl rfl), d, Ne.symm h.1.2.2,
      (h0 d).2 (.inr rfl)⟩ (.inl rfl)⟩
  · exact ⟨(h1 a).2 (.inl rfl), iff_of_true ⟨(h1 a).2 (.inl rfl), c, Ne.symm h.1.2.1,
      (h1 c).2 (.inr rfl)⟩ (.inr rfl)⟩
  · exact ⟨(ht t h' a).2 rfl, iff_of_false (fun ⟨_, i, hi, h0⟩ => hi ((ht t h' i).1 h0))
      fun e => e.elim h'.1.ne' h'.2.ne⟩

/-- **Normal arcs.**  The images of embedded paths in a face between inner points of two sides are
the images of the straight ones under the homeomorphisms of the face which keep its sides. -/
theorem isCornerArc_iff : NormalSurface.IsCornerArc a b A ↔ Published3.IsCornerArc a b A := by
  constructor
  · rintro ⟨hba, ψ, v, hψ, hb, hv, rfl⟩
    obtain ⟨c, d, h, γ, hγ, hE, h0, h1, ht⟩ :=
      isCornerArc_iff_exists_path.1 (isCornerArc_of_affine hba hb hv)
    have hf (t) : γ t ∈ faceSet a := (hE.subset ⟨t, rfl⟩).1
    refine isCornerArc_iff_exists_path.2 ⟨c, d, h,
      ⟨fun t => ψ (γ t), hψ.continuousOn.comp_continuous γ.continuous hf⟩,
      fun s t e => hγ (hψ.bijOn.injOn (hf s) (hf t) e), (range_comp ψ γ).trans (congrArg _ hE),
      fun i => (hψ.apply_eq_zero_iff _ (hf 0) i).trans (h0 i),
      fun i => (hψ.apply_eq_zero_iff _ (hf 1) i).trans (h1 i),
      fun t h i => (hψ.apply_eq_zero_iff _ (hf t) i).trans (ht t h i)⟩
  · intro hA
    have hba := hA.ne
    obtain ⟨c, d, h, γ, hγ, rfl, h0, h1, ht⟩ := isCornerArc_iff_exists_path.1 hA
    -- the segment between the ends, and the affine function that vanishes on it
    obtain ⟨γ', hγ', hE, h0', h1', ht'⟩ := exists_path_segment h h0 h1
    obtain ⟨v, hb, hv, hv0, hv1⟩ : ∃ v : Fin 4 → ℝ, v b < 0 ∧ (∀ i, i ≠ a → i ≠ b → 0 < v i) ∧
        affineValue v (γ 0) = 0 ∧ affineValue v (γ 1) = 0 := by
      have hi (i) : i = a ∨ i = b ∨ i = c ∨ i = d := by
        clear * - h
        revert a b c d i
        decide
      have h' := h
      simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, not_or] at h'
      have hpos {x : stdSimplex ℝ (Fin 4)} {e : Fin 4}
          (hx : ∀ i, (x : Fin 4 → ℝ) i = 0 ↔ i = a ∨ i = e) {i : Fin 4} (hia : i ≠ a)
          (hie : i ≠ e) : 0 < (x : Fin 4 → ℝ) i :=
        (coord_nonneg x i).lt_of_ne' fun h => ((hx i).1 h).elim hia hie
      have hb0 := hpos h0 (Ne.symm h'.1.1) h'.2.1.2
      have hc0 := hpos h0 (Ne.symm h'.1.2.1) h'.2.2.1
      have hb1 := hpos h1 (Ne.symm h'.1.1) h'.2.1.1
      have hd1 := hpos h1 (Ne.symm h'.1.2.2) (Ne.symm h'.2.2.1)
      let v (i : Fin 4) : ℝ := if i = b then -1 else if i = c then
        (γ 0 : Fin 4 → ℝ) b / (γ 0 : Fin 4 → ℝ) c else (γ 1 : Fin 4 → ℝ) b / (γ 1 : Fin 4 → ℝ) d
      have hvb : v b = -1 := if_pos rfl
      have hvc : v c = (γ 0 : Fin 4 → ℝ) b / (γ 0 : Fin 4 → ℝ) c :=
        (if_neg (Ne.symm h'.2.1.1)).trans (if_pos rfl)
      have hvd : v d = (γ 1 : Fin 4 → ℝ) b / (γ 1 : Fin 4 → ℝ) d :=
        (if_neg (Ne.symm h'.2.1.2)).trans (if_neg (Ne.symm h'.2.2.1))
      refine ⟨v, by rw [hvb]; norm_num, fun i hia hib => ?_, ?_, ?_⟩
      · rcases hi i with rfl | rfl | rfl | rfl
        exacts [(hia rfl).elim, (hib rfl).elim, hvc ▸ div_pos hb0 hc0, hvd ▸ div_pos hb1 hd1]
      · rw [affineValue, sum_corners h, (h0 a).2 (.inl rfl), (h0 d).2 (.inr rfl), hvb, hvc,
          div_mul_cancel₀ _ hc0.ne']
        ring
      · rw [affineValue, sum_corners h, (h1 a).2 (.inl rfl), (h1 c).2 (.inr rfl), hvb, hvd,
          div_mul_cancel₀ _ hd1.ne']
        ring
    have hf := mem_faceBoundary_iff h h0 h1 ht
    have hf' := mem_faceBoundary_iff h (fun i => h0' ▸ h0 i) (fun i => h1' ▸ h1 i) ht'
    obtain ⟨ψ, hψ, hψγ⟩ := exists_isFaceMap_image_range hγ' hγ h0' h1' (fun t => (hf' t).1)
      (fun t => (hf t).1) (fun t => (hf' t).2) fun t => (hf t).2
    refine ⟨hba, ψ, v, hψ, hb, hv, hψγ.symm.trans (congrArg _ (hE.trans (Set.ext fun x => ?_)))⟩
    exact mem_segment_iff h h0 h1 hb.ne hv0 hv1 x

/-- A point of a face with weight zero at the corner `c` is on the edge between the other two
corners. -/
theorem mem_edgeOf_of_apply_eq_zero {c d : Fin 4} (h : [a, b, c, d].Nodup)
    {x : stdSimplex ℝ (Fin 4)} (hx : x ∈ faceSet a) (hxc : (x : Fin 4 → ℝ) c = 0) :
    x ∈ edgeOf b d := fun i hib hid => by
  have hi : i = a ∨ i = b ∨ i = c ∨ i = d := by clear * - h; revert a b c d i; decide
  rcases hi with rfl | rfl | rfl | rfl
  exacts [hx, (hib rfl).elim, hxc, (hid rfl).elim]

/-- **Layouts of normal arcs.**  The two notions agree; the layouts of `NormalSurface.IsArcLayout`
list no arcs at the vertex opposite the face. -/
theorem isArcLayout_iff {n : Fin 4 → ℕ} {L : Fin 4 → ℕ → Set (stdSimplex ℝ (Fin 4))} :
    NormalSurface.IsArcLayout a n L ↔
      n a = 0 ∧ Published3.IsArcLayout a n fun b i => L b i := by
  constructor
  · intro h
    have hf {b k x} (hk : k < n b) (hx : x ∈ L b k) : x ∈ faceSet a :=
      (h.isCornerArc b k hk).subset_faceSet hx
    refine ⟨by_contra fun hne => (h.isCornerArc a 0 (Nat.pos_of_ne_zero hne)).1 rfl,
      fun b _ k => isCornerArc_iff.1 (h.isCornerArc b k k.2), fun p q _ _ hpq => ?_,
      fun b c hb hc hbc k l hkl x hx y hy hxc hyc => ?_⟩
    · refine h.disjoint _ _ p.2.2 _ _ q.2.2 fun e => hpq ?_
      obtain ⟨b, k⟩ := p
      obtain ⟨c, l⟩ := q
      obtain ⟨rfl, e⟩ := Prod.mk.inj e
      exact congrArg (Sigma.mk b) (Fin.ext e)
    · obtain ⟨d, h', hda, hdb⟩ : ∃ d, [a, b, c, d].Nodup ∧ d ≠ a ∧ d ≠ b := by
        clear * - hb hc hbc
        revert a b c
        decide
      have hx' := mem_edgeOf_of_apply_eq_zero h' (hf k.2 hx) hxc
      have hy' := mem_edgeOf_of_apply_eq_zero h' (hf l.2 hy) hyc
      have := h.ordered b d hda hdb k l hkl l.2 x ⟨hx, hx'⟩ y ⟨hy, hy'⟩
      linarith [add_eq_one_of_mem_edgeOf hdb.symm hx', add_eq_one_of_mem_edgeOf hdb.symm hy']
  · rintro ⟨ha, h⟩
    have hne {b k} (hk : k < n b) : b ≠ a := by
      rintro rfl
      omega
    refine ⟨fun b k hk => isCornerArc_iff.2 (h.isCornerArc b (hne hk) ⟨k, hk⟩),
      fun b k hk c l hl hbc => h.disjoint ⟨b, k, hk⟩ ⟨c, l, hl⟩ (hne hk) (hne hl) fun e => hbc ?_,
      fun b c hca hcb k l hkl hl x hx y hy => ?_⟩
    · cases e
      rfl
    · obtain ⟨d, hda, hdb, hdc⟩ :=
        (by decide : ∀ a b c : Fin 4, ∃ d, d ≠ a ∧ d ≠ b ∧ d ≠ c) a b c
      have := h.outward b d (hne hl) hda hdb.symm ⟨k, hkl.trans hl⟩ ⟨l, hl⟩ hkl x hx.1 y hy.1
        (hx.2 d hdb hdc) (hy.2 d hdb hdc)
      linarith [add_eq_one_of_mem_edgeOf hcb.symm hx.2, add_eq_one_of_mem_edgeOf hcb.symm hy.2]

end Published3.Links.StraightArcs
