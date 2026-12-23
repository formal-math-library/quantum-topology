import Canon.Other.Proofs.Knot.Diagram.Projection

/-!
# Diagrams and the elementary operations on links

Representing a link is invariant under isotopy and under renumbering of the crossings, and it
commutes with mirror image and reversal.
-/

noncomputable section

open scoped ContDiff

namespace Canon

namespace Link

lemma coe_zReflection : ∀ p : EuclideanSpace ℝ (Fin 3),
    zReflection p 0 = p 0 ∧ zReflection p 1 = p 1 ∧ zReflection p 2 = -p 2 := fun p => by
  simp [zReflection]

lemma shadow_mirror (L : Link) : L.mirror.shadow = L.shadow := by
  funext i t
  simp [shadow, mirror, coe_zReflection]

lemma contDiff_shadow_infty (L : Link) (i : Fin L.numComponents) :
    ContDiff ℝ ∞ (L.shadow i) :=
  (contDiff_euclidean.1 (L.smooth i) 0).prodMk (contDiff_euclidean.1 (L.smooth i) 1)

lemma shadow_periodic (L : Link) (i : Fin L.numComponents) :
    Function.Periodic (L.shadow i) 1 := fun t => by
  simp [shadow, L.periodic i t]

lemma shadow_add_int (L : Link) (i : Fin L.numComponents) (t : ℝ) (k : ℤ) :
    L.shadow i (t + k) = L.shadow i t := by
  simpa using (L.shadow_periodic i).int_mul k t

lemma curve_add_int (L : Link) (i : Fin L.numComponents) (t : ℝ) (k : ℤ) :
    L.curve i (t + k) = L.curve i t := by
  simpa using (L.periodic i).int_mul k t

lemma deriv_shadow_add_int (L : Link) (i : Fin L.numComponents) (t : ℝ) (k : ℤ) :
    deriv (L.shadow i) (t + k) = deriv (L.shadow i) t := by
  have : (fun u => L.shadow i (u + k)) = L.shadow i := funext fun u => L.shadow_add_int i u k
  rw [← deriv_comp_add_const (L.shadow i) (k : ℝ) t, this]

lemma isDoublePoint_mirror (L : Link) (p : Fin L.numComponents × ℝ) :
    L.mirror.IsDoublePoint p ↔ L.IsDoublePoint p := by
  simp only [IsDoublePoint, shadow_mirror]
  exact Iff.rfl

lemma IsGeneric.mirror {L : Link} (h : L.IsGeneric) : L.mirror.IsGeneric := by
  refine ⟨?_, ?_, ?_⟩ <;> simp only [shadow_mirror]
  · exact h.immersed
  · exact h.double
  · exact h.transverse

lemma isDoublePoint_iff_of_eq_add_int (L : Link) (i : Fin L.numComponents) (t : ℝ) (k : ℤ) :
    L.IsDoublePoint (i, t + k) ↔ L.IsDoublePoint (i, t) := by
  simp only [IsDoublePoint, shadow_add_int]
  refine exists_congr fun q => and_congr_right fun _ => and_congr_left fun _ => not_congr ?_
  refine and_congr_right fun _ => ⟨?_, ?_⟩
  · rintro ⟨m, hm⟩
    exact ⟨m - k, by push_cast; linarith⟩
  · rintro ⟨m, hm⟩
    exact ⟨m + k, by push_cast; linarith⟩

lemma reverse_reverse (L : Link) : L.reverse.reverse = L := by
  obtain ⟨n, c, _, _, _, _⟩ := L
  simp [reverse, reverseComponents]

lemma mirror_mirror (L : Link) : L.mirror.mirror = L := by
  obtain ⟨n, c, _, _, _, _⟩ := L
  simp [mirror, zReflection_zReflection]

lemma IsIsotopic.reverse {L L' : Link} (h : L.IsIsotopic L') :
    L.reverse.IsIsotopic L'.reverse := by
  obtain ⟨e, ψ, g, hg⟩ := h
  let g' : Fin L.numComponents → CircleReparam := fun i =>
    { toFun := fun t => -(g i).toFun (-t)
      smooth := ((g i).smooth.comp contDiff_neg).neg
      deriv_pos := fun t => by
        rw [deriv.fun_neg, deriv_comp_neg]
        simpa using (g i).deriv_pos (-t)
      map_add_one := fun t => by
        have := (g i).map_add_one (-(t + 1))
        rw [show -(t + 1) + 1 = -t by ring] at this
        linarith }
  exact ⟨e, ψ, g', fun i t => by
    have := hg i (-t)
    simp only [Link.reverse, Link.reverseComponents, g', if_true, neg_neg]
    exact this⟩

lemma IsIsotopic.mirror {L L' : Link} (h : L.IsIsotopic L') :
    L.mirror.IsIsotopic L'.mirror := by
  obtain ⟨e, ψ, g, hg⟩ := h
  obtain ⟨f, hf⟩ := zReflection_eq_linear
  have hs : ContDiff ℝ ⊤ zReflection := hf ▸ f.contDiff
  refine ⟨e,
    { toFun := fun t x => zReflection (ψ.toFun t (zReflection x))
      invFun := fun t x => zReflection (ψ.invFun t (zReflection x))
      smooth := (hs.of_le le_top).comp
        (ψ.smooth.comp (contDiff_fst.prodMk ((hs.of_le le_top).comp contDiff_snd)))
      smooth_inv := (hs.of_le le_top).comp
        (ψ.smooth_inv.comp (contDiff_fst.prodMk ((hs.of_le le_top).comp contDiff_snd)))
      left_inv := fun t x => by simp [zReflection_zReflection, ψ.left_inv]
      right_inv := fun t x => by simp [zReflection_zReflection, ψ.right_inv]
      map_zero := fun x => by simp [ψ.map_zero, zReflection_zReflection] }, g, fun i t => ?_⟩
  show zReflection (ψ.toFun 1 (zReflection (zReflection (L.curve i t)))) =
    zReflection (L'.curve (e i) ((g i).toFun t))
  rw [zReflection_zReflection, hg i t]

end Link

namespace LinkDiagram

variable {D D' : LinkDiagram} {L L' : Link}

/-- Representing a link depends on the link only up to isotopy. -/
lemma Represents.of_isIsotopic (hD : D.Represents L) (h : L.IsIsotopic L') : D.Represents L' := by
  obtain ⟨M, hM, hD⟩ := hD
  exact ⟨M, h.symm.trans hM, hD⟩

lemma represents_iff_of_isIsotopic (h : L.IsIsotopic L') :
    D.Represents L ↔ D.Represents L' :=
  ⟨fun hD => hD.of_isIsotopic h, fun hD => hD.of_isIsotopic h.symm⟩

lemma IsProjectionOf.represents (h : D.IsProjectionOf L) : D.Represents L :=
  ⟨L, L.isIsotopic_refl, h⟩

/-- Renumbering the crossings carries a placing of the strands along. -/
lemma IsProjectionVia.reindex {s : Fin D.numCrossings × Bool → Fin L.numComponents × ℝ}
    (hD : D.IsProjectionVia L s) (hfree : D.numFreeCircles = D'.numFreeCircles)
    (e : Fin D.numCrossings ≃ Fin D'.numCrossings)
    (hpos : ∀ c, D'.isPositive (e c) = D.isPositive c)
    (he : ∀ x, Prod.map e id (D.edge x) = D'.edge (Prod.map e id x)) :
    D'.IsProjectionVia L fun x => s (e.symm x.1, x.2) := by
  obtain ⟨hinj, hrange, hcross, hedge, hcirc⟩ := hD
  refine ⟨?_, fun p => ?_, fun c => ?_, fun c b => ?_, ?_⟩
  · intro x y hxy
    have := hinj hxy
    simp only [Prod.mk.injEq, EmbeddingLike.apply_eq_iff_eq] at this
    exact Prod.ext this.1 this.2
  · rw [← hrange p]
    exact ⟨fun ⟨x, hx⟩ => ⟨_, hx⟩, fun ⟨x, hx⟩ => ⟨(e x.1, x.2), by simpa using hx⟩⟩
  · have := hcross (e.symm c)
    have hc := hpos (e.symm c)
    rw [Equiv.apply_symm_apply] at hc
    exact ⟨this.1, this.2.1, hc ▸ this.2.2⟩
  · obtain ⟨c', b', h₁, h₂⟩ := hedge (e.symm c) b
    refine ⟨e c', b', ?_, by simpa using h₂⟩
    have hout : D'.outSlot c b = D.outSlot (e.symm c) b := by
      simp only [outSlot, ← hpos (e.symm c), Equiv.apply_symm_apply]
    have hin : D'.inSlot (e c') b' = D.inSlot c' b' := by simp only [inSlot, hpos c']
    have := he (e.symm c, D.outSlot (e.symm c) b)
    rw [h₁] at this
    simpa [hout, hin] using this.symm
  · rw [← hfree, hcirc]
    refine Nat.card_congr (Equiv.subtypeEquivRight fun i => ?_)
    exact ⟨fun H x => H (e.symm x.1, x.2), fun H x => by simpa using H (e x.1, x.2)⟩

/-- Renumbering the crossings gives a diagram of the same link. -/
lemma IsProjectionOf.of_isIso (hD : D.IsProjectionOf L) (h : D.IsIso D') :
    D'.IsProjectionOf L := by
  obtain ⟨hfree, e, hpos, he⟩ := h
  obtain ⟨hg, s, hs⟩ := hD
  exact ⟨hg, _, hs.reindex hfree e hpos he⟩

lemma Represents.of_isIso (hD : D.Represents L) (h : D.IsIso D') : D'.Represents L :=
  let ⟨M, hM, hD⟩ := hD
  ⟨M, hM, hD.of_isIso h⟩

lemma outSlot_mirror (D : LinkDiagram) (c : Fin D.numCrossings) (b : Bool) :
    D.mirror.outSlot c b + (if D.isPositive c then 3 else 1) = D.outSlot c (!b) := by
  rcases hb : D.isPositive c <;> cases b <;> simp [outSlot, mirror, hb]

lemma inSlot_mirror (D : LinkDiagram) (c : Fin D.numCrossings) (b : Bool) :
    D.mirror.inSlot c b + (if D.isPositive c then 3 else 1) = D.inSlot c (!b) := by
  rcases hb : D.isPositive c <;> cases b <;> simp [inSlot, mirror, hb]

/-- The placing of the strands of a diagram, the layers exchanged, places those of the mirror
image on the mirror image. -/
lemma IsProjectionVia.mirror {s : Fin D.numCrossings × Bool → Fin L.numComponents × ℝ}
    (hg : L.IsGeneric) (hD : D.IsProjectionVia L s) :
    D.mirror.IsProjectionVia L.mirror fun x => s (x.1, !x.2) := by
  obtain ⟨hinj, hrange, hcross, hedge, hcirc⟩ := hD
  refine ⟨?_, fun p => ?_, fun c => ?_, fun c b => ?_, ?_⟩
  · intro x y hxy
    have := hinj hxy
    exact Prod.ext (congrArg Prod.fst this :) (Bool.not_inj (congrArg Prod.snd this :))
  · refine Iff.trans ?_ ((hrange p).trans (and_congr_right fun _ =>
      (L.isDoublePoint_mirror p).symm))
    exact ⟨fun ⟨x, hx⟩ => ⟨(x.1, !x.2), hx⟩, fun ⟨x, hx⟩ =>
      ⟨(x.1, !x.2), show s (x.1, !!x.2) = p by rw [Bool.not_not]; exact hx⟩⟩
  · obtain ⟨h₁, h₂, h₃⟩ := hcross c
    simp only [Link.shadow_mirror, Bool.not_true, Bool.not_false]
    refine ⟨h₁.symm, ?_, ?_⟩
    · simpa [Link.mirror, Link.coe_zReflection] using h₂
    · have hne := hg.transverse (s (c, true)) (s (c, false))
        ((hrange _).1 ⟨_, rfl⟩).1 ((hrange _).1 ⟨_, rfl⟩).1
        (hinj.ne fun h => by simpa using congrArg Prod.snd h) h₁
      have hanti : ∀ u v : ℝ × ℝ, Link.planeCross v u = -Link.planeCross u v :=
        fun u v => by simp [Link.planeCross]; ring
      show (!D.isPositive c) = true ↔ _
      rw [hanti, Left.neg_pos_iff, Bool.not_eq_true', ← Bool.not_eq_true, h₃, not_lt]
      exact ⟨fun h => lt_of_le_of_ne h hne, le_of_lt⟩
  · obtain ⟨c', b', h₁, h₂⟩ := hedge c (!b)
    refine ⟨c', !b', ?_, ?_⟩
    · let k := fun c => if D.isPositive c then (3 : Fin 4) else 1
      show (D.rotateSlots k).symm (D.edge (D.rotateSlots k (c, D.mirror.outSlot c b))) =
        (c', D.mirror.inSlot c' (!b'))
      rw [Equiv.symm_apply_eq]
      show D.edge (c, D.mirror.outSlot c b + if D.isPositive c then 3 else 1) =
        (c', D.mirror.inSlot c' (!b') + if D.isPositive c' then 3 else 1)
      refine ((congrArg (fun x => D.edge (c, x)) (D.outSlot_mirror c b)).trans h₁).trans ?_
      exact Prod.ext rfl ((D.inSlot_mirror c' (!b')).trans (by rw [Bool.not_not])).symm
    · show (s (c', !!b')).1 = (s (c, !b)).1 ∧ ∃ δ : ℝ, 0 < δ ∧ δ ≤ 1 ∧
        (∃ k : ℤ, (s (c, !b)).2 + δ = (s (c', !!b')).2 + k) ∧
          ∀ u ∈ Set.Ioo (s (c, !b)).2 ((s (c, !b)).2 + δ),
            ¬ L.mirror.IsDoublePoint ((s (c, !b)).1, u)
      rw [Bool.not_not]
      obtain ⟨e₁, δ, e₂, e₃, e₄, e₅⟩ := h₂
      exact ⟨e₁, δ, e₂, e₃, e₄, fun u hu h => e₅ u hu ((L.isDoublePoint_mirror _).1 h)⟩
  · refine hcirc.trans (Nat.card_congr (Equiv.subtypeEquivRight fun i => ?_))
    exact ⟨fun H x => H (x.1, !x.2),
      fun H x h => H (x.1, !x.2) ((congrArg (fun y => (s y).1) (Prod.ext rfl (Bool.not_not _) :
        ((x.1, !!x.2) : Fin D.numCrossings × Bool) = x)).trans h)⟩

/-- The mirror image of a link projects to the mirror image of the diagram. -/
lemma IsProjectionOf.mirror (hD : D.IsProjectionOf L) : D.mirror.IsProjectionOf L.mirror :=
  let ⟨hg, _, hs⟩ := hD
  ⟨hg.mirror, _, hs.mirror hg⟩

/-- Mirror image respects representation. -/
lemma Represents.mirror (hD : D.Represents L) : D.mirror.Represents L.mirror :=
  let ⟨M, hM, hD⟩ := hD
  ⟨M.mirror, hM.mirror, hD.mirror⟩

end LinkDiagram

end Canon
