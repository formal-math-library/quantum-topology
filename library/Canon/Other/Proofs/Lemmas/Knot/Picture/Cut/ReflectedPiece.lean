import Canon.Other.Proofs.Lemmas.Knot.Picture.Cut.AgreeingLinks
import Canon.Other.Proofs.Lemmas.Knot.Picture.Cut.Discs
import Canon.Other.Proofs.Lemmas.Knot.Picture.Cut.RimMirror
import Canon.Other.Proofs.Lemmas.Knot.Picture.Cut.FilledHole
import Canon.Other.Proofs.Lemmas.Knot.Picture.Cut.RunsThroughPath
import Canon.Other.Proofs.Lemmas.Knot.Tangle.MirrorOutside

/-!
# The piece outside a disc of a reflected picture

When the picture over a disc is reflected in its rim, the piece outside the disc has a crossing
for each crossing of the tangle over the disc, with the opposite sign, and runs between them and
the rim as the tangle does, backwards: its arc diagram is the mirror image of the tangle.

## Main definitions

* `Canon.Link.RimMirror.twinEnds`: the ends at the reflection of a crossing.

## Main results

* `Canon.Link.RimMirror.exists_isPiece_isMirrorOutside`.
-/

noncomputable section

open Set Function

namespace Canon.Link.RimMirror

variable {L N : Link} {c : ℝ × ℝ} {r : ℝ} (Φ : L.RimMirror c r)

/-- The ends at the reflection of a crossing, numbered as slots there. -/
def twinEnds (e : Fin 4 → PictureEnd) (j : Fin 4) : PictureEnd :=
  (Φ.spaceMap (e (2 - j)).1, !(e (2 - j)).2)

theorem shadow_spaceMap (x : EuclideanSpace ℝ (Fin 3)) :
    ((Φ.spaceMap x 0, Φ.spaceMap x 1) : ℝ × ℝ) = Φ.plane (x 0, x 1) := by
  simp [spaceMap]

theorem shadow_spaceMap_curve (i : Fin L.numComponents) (s : ℝ) :
    ((Φ.spaceMap (L.curve i s) 0, Φ.spaceMap (L.curve i s) 1) : ℝ × ℝ) =
      Φ.plane (L.shadow i s) :=
  Φ.shadow_spaceMap _

theorem spaceMap_of_rim {i : Fin L.numComponents} {s : ℝ}
    (hs : L.shadow i s ∈ roundDisc c r \ openRoundDisc c r) :
    Φ.spaceMap (L.curve i s) = L.curve i s := by
  obtain ⟨τ, hτ, -, -, hev⟩ := Φ.reflects i s (le_antisymm hs.1 (not_lt.1 hs.2))
  obtain ⟨hplane, hz⟩ := hev.self_of_nhds
  rw [hτ] at hplane hz
  ext j
  fin_cases j
  · simpa [spaceMap, Link.shadow] using congrArg Prod.fst hplane
  · simpa [spaceMap, Link.shadow] using congrArg Prod.snd hplane
  · simpa [spaceMap, Link.shadow] using hz

theorem differentiableAt_spaceMap_curve {i : Fin L.numComponents} {s : ℝ}
    (hs : L.shadow i s ∈ roundDisc c r) :
    DifferentiableAt ℝ (fun u => Φ.spaceMap (L.curve i u)) s := by
  obtain ⟨h₁, h₂⟩ := Φ.smoothAt i s hs
  have hγ : DifferentiableAt ℝ (L.shadow i) s :=
    ((L.contDiff_shadow_infty i).differentiable (by simp)) s
  have hp : DifferentiableAt ℝ (fun u => Φ.plane (L.shadow i u)) s :=
    (h₁.differentiableAt (by simp)).comp s hγ
  have hr : DifferentiableAt ℝ (fun u => Φ.rise (L.shadow i u)) s :=
    (h₂.differentiableAt (by simp)).comp s hγ
  have hz : DifferentiableAt ℝ (fun u => L.curve i u 2) s :=
    (contDiff_euclidean.1 (L.smooth i) 2).differentiable (by simp) s
  refine differentiableAt_euclidean.2 fun j => ?_
  fin_cases j
  exacts [hp.fst, hp.snd, hz.add hr]

theorem injOn_spaceMap {i j : Fin L.numComponents} {s t : ℝ} (hs : L.shadow i s ∈ roundDisc c r)
    (ht : L.shadow j t ∈ roundDisc c r)
    (h : Φ.spaceMap (L.curve i s) = Φ.spaceMap (L.curve j t)) : L.curve i s = L.curve j t := by
  by_cases hs' : L.shadow i s ∈ openRoundDisc c r
  · by_cases ht' : L.shadow j t ∈ openRoundDisc c r
    · have hsh := Φ.injOn i j s t hs' ht' (by
        rw [← Φ.shadow_spaceMap_curve, ← Φ.shadow_spaceMap_curve, h])
      have hz := congrArg (fun x : EuclideanSpace ℝ (Fin 3) => x 2) h
      simp only [Link.shadow, Prod.mk.injEq] at hsh
      simp only [spaceMap, Fin.isValue, Matrix.cons_val, hsh.1, hsh.2] at hz
      ext k
      fin_cases k
      exacts [hsh.1, hsh.2, by simpa using hz]
    · refine absurd ?_ (Φ.notMem_disc i s hs')
      rw [← Φ.shadow_spaceMap_curve, h, Φ.spaceMap_of_rim ⟨ht, ht'⟩]
      exact ht
  · by_cases ht' : L.shadow j t ∈ openRoundDisc c r
    · refine absurd ?_ (Φ.notMem_disc j t ht')
      rw [← Φ.shadow_spaceMap_curve, ← h, Φ.spaceMap_of_rim ⟨hs, hs'⟩]
      exact hs
    · rwa [Φ.spaceMap_of_rim ⟨hs, hs'⟩, Φ.spaceMap_of_rim ⟨ht, ht'⟩] at h

variable {Φ} (hag : L.AgreesOn N (roundDisc c r)) (href : Φ.IsReflected N)

include hag href in
theorem spaceMap_mem_image {i : Fin L.numComponents} {s : ℝ}
    (hs : L.shadow i s ∈ roundDisc c r) : Φ.spaceMap (L.curve i s) ∈ N.image := by
  by_cases hs' : L.shadow i s ∈ openRoundDisc c r
  · refine (href.mem_iff _ ?_).2 ⟨i, s, hs', rfl⟩
    rw [Φ.shadow_spaceMap_curve]
    exact Φ.notMem_disc i s hs'
  · rw [Φ.spaceMap_of_rim ⟨hs, hs'⟩]
    exact (hag.mem_iff _ hs).2 (mem_iUnion.2 ⟨i, s, rfl⟩)

include hag href in
/-- A strand over the disc, reflected and read backwards, is a forward path in the reflected
link. -/
theorem exists_backward_path {i : Fin L.numComponents} {a b : ℝ}
    (hin : ∀ u ∈ Ioo a b, L.shadow i u ∈ openRoundDisc c r)
    (hcl : ∀ u ∈ Icc a b, L.shadow i u ∈ roundDisc c r) :
    let p := fun u => Φ.spaceMap (L.curve i (a + b - u))
    ContinuousOn p (Icc a b) ∧ (∀ t ∈ Icc a b, p t ∈ N.image) ∧
      ∀ t ∈ Ioo a b, ∀ j u, N.curve j u = p t →
        ∃ ρ : ℝ, 0 < ρ ∧ HasDerivAt p (ρ • deriv (N.curve j) u) t := by
  intro p
  have hmem : ∀ t ∈ Icc a b, a + b - t ∈ Icc a b := fun t ht =>
    ⟨by linarith [ht.2], by linarith [ht.1]⟩
  have hrev : ∀ t, HasDerivAt (fun u => a + b - u) (-1) t := fun t =>
    (hasDerivAt_id t).const_sub _
  refine ⟨fun t ht => ContinuousAt.continuousWithinAt
      (ContinuousAt.comp (f := fun u => a + b - u)
        (Φ.differentiableAt_spaceMap_curve (hcl _ (hmem t ht))).continuousAt
        (hrev t).continuousAt),
    fun t ht => spaceMap_mem_image hag href (hcl _ (hmem t ht)), fun t ht j u hju => ?_⟩
  have ht' : a + b - t ∈ Ioo a b := ⟨by linarith [ht.2], by linarith [ht.1]⟩
  obtain ⟨ρ, hρ, hd⟩ := href.backwards i _ (hin _ ht') j u hju
  refine ⟨-ρ, neg_pos.2 hρ, ?_⟩
  have h := (Φ.differentiableAt_spaceMap_curve
    (hcl _ (Ioo_subset_Icc_self ht'))).hasDerivAt.scomp t (hrev t)
  rw [hd] at h
  rw [neg_smul]
  simpa [p, Function.comp_def] using h

include hag href in
/-- The reflection of a crossing is a crossing of the opposite sign. -/
theorem isSlotList_twinEnds {P : ℝ × ℝ} (hP : P ∈ openRoundDisc c r) {e : Fin 4 → PictureEnd}
    (h : L.IsSlotList P e) : N.IsSlotList (Φ.plane P) (Φ.twinEnds e) := by
  obtain ⟨hk, ⟨i, s⟩, ⟨i', s'⟩, positive, hu, hw, hz, hcr, hpos, honly, hlist⟩ := h
  dsimp only at hu hw hz hcr hpos honly hlist
  have hs : L.shadow i s ∈ roundDisc c r := hu ▸ le_of_lt (α := ℝ) hP
  have hs' : L.shadow i' s' ∈ roundDisc c r := hw ▸ le_of_lt (α := ℝ) hP
  obtain ⟨j, t, hjt⟩ := mem_iUnion.1 (spaceMap_mem_image hag href hs)
  obtain ⟨j', t', hjt'⟩ := mem_iUnion.1 (spaceMap_mem_image hag href hs')
  have hsh : N.shadow j t = Φ.plane P := by
    rw [← hu, ← Φ.shadow_spaceMap_curve, ← hjt]; rfl
  have hsh' : N.shadow j' t' = Φ.plane P := by
    rw [← hw, ← Φ.shadow_spaceMap_curve, ← hjt']; rfl
  -- the shadows of the velocities
  have key : ∀ {k : Fin L.numComponents} {v : ℝ}, L.shadow k v = P → ∀ {m u},
      N.curve m u = Φ.spaceMap (L.curve k v) → ∃ a : ℝ, a < 0 ∧
        fderiv ℝ Φ.plane P (deriv (L.shadow k) v) = a • deriv (N.shadow m) u := by
    intro k v hkv m u hmu
    obtain ⟨a, ha, hd⟩ := href.backwards k v (hkv ▸ hP) m u hmu
    have hd' := (Φ.differentiableAt_spaceMap_curve (i := k) (s := v)
      (hkv ▸ le_of_lt (α := ℝ) hP)).hasDerivAt
    rw [hd] at hd'
    have h₁ := (((EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 3)).hasFDerivAt.comp_hasDerivAt v hd').prodMk
      ((EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 3)).hasFDerivAt.comp_hasDerivAt v hd'))
    have h₂ : HasDerivAt (fun w => Φ.plane (L.shadow k w))
        (fderiv ℝ Φ.plane P (deriv (L.shadow k) v)) v := by
      subst hkv
      exact ((Φ.smoothAt k v (le_of_lt (α := ℝ) hP)).1.differentiableAt
        (by simp)).hasFDerivAt.comp_hasDerivAt v
        (((L.contDiff_shadow_infty k).differentiable (by simp)) v).hasDerivAt
    refine ⟨a, ha, (h₂.unique ?_).trans (by rw [N.deriv_shadow])⟩
    refine h₁.congr_of_eventuallyEq (Filter.Eventually.of_forall fun w => ?_)
    simp [spaceMap, Link.shadow]
  obtain ⟨a, ha, hda⟩ := key hu hjt
  obtain ⟨a', ha', hda'⟩ := key hw hjt'
  have hsmul : ∀ (x y : ℝ) (u v : ℝ × ℝ),
      planeCross (x • u) (y • v) = x * y * planeCross u v := fun x y u v => by
    simp [planeCross]; ring
  have hanti : ∀ u v : ℝ × ℝ, planeCross u v = -planeCross v u := fun u v => by
    simp [planeCross]; ring
  have haa : 0 < a * a' := mul_pos_of_neg_of_neg ha ha'
  have hsign : planeCross (deriv (N.shadow j) t) (deriv (N.shadow j') t') ≠ 0 ∧
      ((!positive) = true ↔ 0 < planeCross (deriv (N.shadow j) t) (deriv (N.shadow j') t')) := by
    rcases lt_or_gt_of_ne hcr with hlt | hgt
    · have h := Φ.reverses i' i s' s (hw ▸ hP) (hw.trans hu.symm) (by rw [hanti]; linarith)
      rw [hw, hda', hda, hanti, hsmul] at h
      have hp : 0 < planeCross (deriv (N.shadow j) t) (deriv (N.shadow j') t') :=
        (mul_pos_iff_of_pos_left haa).1 (by linarith)
      have hb : positive = false := Bool.eq_false_iff.2 fun e => hlt.not_gt (hpos.1 e)
      exact ⟨hp.ne', by simp [hb, hp]⟩
    · have h := Φ.reverses i i' s s' (hu ▸ hP) (hu.trans hw.symm) hgt
      rw [hu, hda, hda', hsmul] at h
      have hn : planeCross (deriv (N.shadow j) t) (deriv (N.shadow j') t') < 0 :=
        (pos_iff_neg_of_mul_neg h).1 haa
      exact ⟨hn.ne, by simp [hpos.2 hgt, hn.le.not_gt]⟩
  refine ⟨rfl, (j, t), (j', t'), !positive, hsh, hsh', ?_, hsign.1, hsign.2, fun m v hv => ?_,
    fun o => ?_⟩
  · show N.curve j' t' 2 < N.curve j t 2
    have hrise : (L.curve i' s' 0, L.curve i' s' 1) = (L.curve i s 0, L.curve i s 1) :=
      hw.trans hu.symm
    simp only [hjt, hjt', spaceMap, Fin.isValue, Matrix.cons_val, hrise]
    linarith
  · have hout : ((N.curve m v 0, N.curve m v 1) : ℝ × ℝ) ∉ roundDisc c r := by
      rw [show ((N.curve m v 0, N.curve m v 1) : ℝ × ℝ) = Φ.plane P from hv]
      exact hu ▸ Φ.notMem_disc i s (hu ▸ hP)
    obtain ⟨k, w, hk, hkw⟩ := (href.mem_iff _ hout).1 (mem_iUnion.2 ⟨m, v, rfl⟩)
    have hPk : L.shadow k w = P := by
      refine (Φ.injOn k i w s hk (hu ▸ hP) ?_).trans hu
      rw [← Φ.shadow_spaceMap_curve, hkw, hu]
      exact hv
    show N.curve m v = N.curve j t ∨ N.curve m v = N.curve j' t'
    rw [hjt, hjt', ← hkw]
    exact (honly k w hPk).imp (congrArg _) (congrArg _)
  · fin_cases o <;> simp [twinEnds, hlist, hjt, hjt']

variable {b : ℕ} {T : VirtualTangleDiagram b} {point : Fin T.numCrossings → ℝ × ℝ}
  {ends : Fin T.numCrossings → Fin 4 → PictureEnd} {rim : Fin b → PictureEnd}
  {circle : Fin T.numFreeCircles → Set (EuclideanSpace ℝ (Fin 3))}
  {c' : ℝ × ℝ} {r' : ℝ}

include hag href in
/-- **The piece outside a reflected picture is the mirror image of the tangle inside.** -/
theorem exists_isPiece_isMirrorOutside (hN : N.IsGeneric)
    (h : L.IsTangleIn c r T point ends rim circle)
    (hsub : roundDisc c r ⊆ openRoundDisc c' r')
    (hbig : ∀ i s, N.shadow i s ∈ openRoundDisc c' r') (hr' : 0 < r') :
    ∃ (A : ArcCode (Fin.cons b fun _ => 4 : Fin (T.numCrossings + 1) → ℕ) 0)
      (arcCircle : Fin A.numFreeCircles → Set (EuclideanSpace ℝ (Fin 3))),
      T.IsMirrorOutside A (fun x => (Φ.twinEnds (ends x) 1).2) ∧
      N.IsPiece ⟨c', r', Fin.cons (.disc c r) fun x => .crossing (Φ.plane (point x))⟩
        (Fin.cases rim fun x => Φ.twinEnds (ends x)) (fun o => o.elim0) arcCircle A.arc := by
  have hW := h.isPiece
  have hr : 0 < r := hW.proper.radius_pos
  have hPin : ∀ x, point x ∈ openRoundDisc c r := fun x => hW.proper.subset x rfl
  have hsl : ∀ x, L.IsSlotList (point x) (ends x) := hW.isHoleList
  have hslN : ∀ x, N.IsSlotList (Φ.plane (point x)) (Φ.twinEnds (ends x)) := fun x =>
    isSlotList_twinEnds hag href (hPin x) (hsl x)
  have hshadow : ∀ x, ∃ i s, L.shadow i s = point x := fun x =>
    let ⟨_, u, _, _, hu, _⟩ := hsl x
    ⟨u.1, u.2, hu⟩
  have hinj : Injective point := fun x y hxy => by_contra fun hne =>
    Set.disjoint_left.1 (hW.proper.disjoint hne) (show point x ∈ ({point x} : Set (ℝ × ℝ)) from rfl)
      hxy
  have htwin_inj : Injective fun x => Φ.plane (point x) := fun x y hxy => by
    obtain ⟨i, s, hs⟩ := hshadow x
    obtain ⟨j, t, ht⟩ := hshadow y
    exact hinj (hs ▸ ht ▸ Φ.injOn i j s t (hs ▸ hPin x) (ht ▸ hPin y) (by rw [hs, ht]; exact hxy))
  have htwin_out : ∀ x, Φ.plane (point x) ∉ roundDisc c r := fun x => by
    obtain ⟨i, s, hs⟩ := hshadow x
    exact hs ▸ Φ.notMem_disc i s (hs ▸ hPin x)
  set R : PictureRegion (T.numCrossings + 1) :=
    ⟨c', r', Fin.cons (.disc c r) fun x => .crossing (Φ.plane (point x))⟩ with hR_def
  set hole : ∀ i, Fin ((Fin.cons b fun _ => 4 : Fin (T.numCrossings + 1) → ℕ) i) → PictureEnd :=
    Fin.cases rim fun x => Φ.twinEnds (ends x) with hhole_def
  have hR : R.IsProper := by
    refine ⟨hr', fun i c₁ r₁ => ?_, fun i => ?_, fun i j => ?_⟩
    · refine Fin.cases (fun e => ?_) (fun i e => ?_) i
      · obtain ⟨-, rfl⟩ : c = c₁ ∧ r = r₁ := by simpa [hR_def] using e
        exact hr
      · simp [hR_def] at e
    · refine Fin.cases ?_ (fun i => ?_) i
      · simpa [hR_def, PictureHole.carrier] using hsub
      · rintro Q rfl
        obtain ⟨-, u, -, -, hu, -⟩ := hslN i
        exact hu ▸ hbig u.1 u.2
    · refine Fin.cases ?_ (fun i => ?_) i <;> refine Fin.cases ?_ (fun j => ?_) j <;> intro hij
      · exact (hij rfl).elim
      · simpa [hR_def, PictureHole.carrier] using htwin_out j
      · simpa [hR_def, PictureHole.carrier] using htwin_out i
      · simpa [hR_def, PictureHole.carrier, eq_comm] using
          htwin_inj.ne fun e : i = j => hij (by rw [e])
  have hh : ∀ i, N.IsHoleList (R.hole i) (hole i) :=
    Fin.cases (hag.isRimList hW.isRimList sdiff_subset) hslN
  have hrimN : N.IsRimList c' r' fun o : Fin 0 => ((o.elim0 : PictureEnd)) :=
    ⟨fun o => o.elim0, fun i s hs => absurd hs (hbig i s).ne, fun o => o.elim0, fun o => o.elim0,
      fun o => o.elim0, fun o => o.elim0⟩
  -- where the reflection of a point lies
  have hinterior : ∀ i s, L.shadow i s ∈ roundDisc c r →
      (Φ.plane (L.shadow i s) ∈ R.interior ↔
        L.shadow i s ∈ (show PictureRegion _ from ⟨c, r, fun x => .crossing (point x)⟩).interior)
            := by
    intro i s hs
    obtain ⟨m, v, hmv⟩ := mem_iUnion.1 (spaceMap_mem_image hag href hs)
    have hmv' : N.shadow m v = Φ.plane (L.shadow i s) := by
      rw [← Φ.shadow_spaceMap_curve, ← hmv]; rfl
    rw [mem_interior_iff, mem_interior_iff, Fin.forall_fin_succ]
    simp only [hR_def, PictureRegion.hole_mk, Fin.cons_zero, Fin.cons_succ, PictureHole.carrier,
        mem_singleton_iff]
    constructor
    · rintro ⟨-, h0, hx⟩
      have hopen : L.shadow i s ∈ openRoundDisc c r := by
        by_contra hno
        refine h0 ?_
        rw [← Φ.shadow_spaceMap_curve, Φ.spaceMap_of_rim ⟨hs, hno⟩]
        exact hs
      exact ⟨hopen, fun x e => hx x (by rw [e])⟩
    · rintro ⟨hopen, hx⟩
      refine ⟨hmv' ▸ hbig m v, Φ.notMem_disc i s hopen, fun x e => hx x ?_⟩
      obtain ⟨j, t, hjt⟩ := hshadow x
      exact (Φ.injOn i j s t hopen (hjt ▸ hPin x) (by rw [hjt]; exact e)).trans hjt
  -- points over the outside come from inside
  have hback : ∀ m v, N.shadow m v ∈ R.interior → ∃ i s, L.shadow i s ∈ openRoundDisc c r ∧
      Φ.spaceMap (L.curve i s) = N.curve m v := fun m v hv =>
    (href.mem_iff _ fun hd => hv.2 (mem_iUnion.2 ⟨0, hd⟩)).1 (mem_iUnion.2 ⟨m, v, rfl⟩)
  have hsimple : ∀ i j s t, N.shadow i s ∈ R.interior → N.shadow i s = N.shadow j t →
      N.curve i s = N.curve j t := by
    intro i j s t hs hst
    obtain ⟨k, u, hu, hku⟩ := hback i s hs
    obtain ⟨k', u', hu', hku'⟩ := hback j t (hst ▸ hs)
    have hsh : ∀ {a x m v}, Φ.spaceMap (L.curve a x) = N.curve m v →
        Φ.plane (L.shadow a x) = N.shadow m v := fun e => by
      rw [← Φ.shadow_spaceMap_curve, e]; rfl
    rw [← hku, ← hku']
    exact congrArg _ (hW.simple k k' u u'
      ((hinterior k u (le_of_lt (α := ℝ) hu)).1 (hsh hku ▸ hs))
      (Φ.injOn k k' u u' hu hu' ((hsh hku).trans (hst.trans (hsh hku').symm))))
  obtain ⟨A, arcCircle, hA⟩ := Link.exists_isPiece hR hh hrimN hN hsimple
  refine ⟨A, arcCircle, ⟨Equiv.refl _, ?_, ?_, ?_⟩, hA⟩
  · intro x
    show (!(ends x (2 - 1)).2) = !T.isPositive x
    rw [h.isPositive_eq x]
    rfl
  · -- the circles
    have hset : range arcCircle = Set.image Φ.spaceMap '' range circle := by
      rw [hA.range_circle, hW.range_circle]
      ext X
      constructor
      · rintro ⟨m, rfl, hm⟩
        obtain ⟨i, s, hs, his⟩ := hback m 0 (hm 0)
        have hall : ∀ u, L.shadow i u ∈ openRoundDisc c r := by
          by_contra! hex
          obtain ⟨u, hu⟩ := hex
          obtain ⟨w, hw, hwu⟩ := (L.shadow_periodic i).exists_mem_Ico one_pos u s
          have hK : IsCompact (Icc s w ∩ {x | L.shadow i x ∉ openRoundDisc c r}) :=
            isCompact_Icc.inter_right
              ((isOpen_lt (by fun_prop) continuous_const).isClosed_compl.preimage
                (L.contDiff_shadow_infty i).continuous)
          obtain ⟨v, hv, hmin⟩ := hK.exists_isLeast ⟨w, right_mem_Icc.2 hw.1, by
            show L.shadow i w ∉ _; rwa [← hwu]⟩
          have hlt : ∀ x ∈ Ico s v, L.shadow i x ∈ openRoundDisc c r := fun x hx =>
            by_contra fun hno => not_le.2 hx.2 (hmin ⟨⟨hx.1, hx.2.le.trans hv.1.2⟩, hno⟩)
          have hsv : s < v := lt_of_le_of_ne hv.1.1 fun e => hv.2 (e ▸ hs)
          have hclv : L.shadow i v ∈ roundDisc c r := by
            have hcl : IsClosed (L.shadow i ⁻¹' roundDisc c r) :=
              (isClosed_le (by fun_prop) continuous_const).preimage
                (L.contDiff_shadow_infty i).continuous
            exact hcl.closure_subset_iff.2 (fun x hx => le_of_lt (α := ℝ) (hlt x hx))
              (by rw [closure_Ico hsv.ne]; exact right_mem_Icc.2 hsv.le)
          have hcl : ∀ x ∈ Icc s v, L.shadow i x ∈ roundDisc c r := fun x hx =>
            hx.2.lt_or_eq.elim (fun h => le_of_lt (α := ℝ) (hlt x ⟨hx.1, h⟩)) (fun h => h ▸ hclv)
          obtain ⟨hp, hpmem, -⟩ := exists_backward_path hag href
            (fun x hx => hlt x (Ioo_subset_Ico_self hx)) hcl
          obtain ⟨n, hn⟩ := N.exists_subset_range (isPreconnected_Icc.image _ hp)
            (nonempty_Icc.2 hsv.le |>.image _) (image_subset_iff.2 hpmem)
          obtain ⟨t, ht⟩ := hn ⟨v, right_mem_Icc.2 hsv.le, (show Φ.spaceMap (L.curve i (s + v - v)) = N.curve m 0 by rw [add_sub_cancel_right]; exact his)⟩
          obtain ⟨rfl, -⟩ := N.eq_imp n m t 0 ht
          obtain ⟨t', ht'⟩ := hn ⟨s, left_mem_Icc.2 hsv.le, rfl⟩
          simp only [add_sub_cancel_left] at ht'
          refine (hm t').2 (mem_iUnion.2 ⟨0, ?_⟩)
          rw [show N.shadow n t' = L.shadow i v from by
            rw [Φ.spaceMap_of_rim ⟨hclv, hv.2⟩] at ht'
            exact congrArg (fun x => (x 0, x 1)) ht']
          exact hclv
        obtain ⟨hp, hpmem, hpd⟩ := exists_backward_path hag href (a := s) (b := s + 1)
          (fun x _ => hall x) fun x _ => le_of_lt (α := ℝ) (hall x)
        obtain ⟨n, hn⟩ := range_curve_eq_of_loop (by linarith) hp hpmem hpd
          (by simp [L.periodic i s])
        have himg : Φ.spaceMap '' range (L.curve i) = range (N.curve n) := by
          rw [hn, ← (L.periodic i).image_Icc one_pos s, image_image]
          refine subset_antisymm ?_ ?_ <;> rintro _ ⟨x, hx, rfl⟩
          · exact ⟨s + (s + 1) - x, ⟨by linarith [hx.2], by linarith [hx.1]⟩, by simp⟩
          · exact ⟨s + (s + 1) - x, ⟨by linarith [hx.2], by linarith [hx.1]⟩, by simp⟩
        obtain ⟨t, ht⟩ : N.curve m 0 ∈ range (N.curve n) :=
          himg ▸ ⟨_, ⟨s, rfl⟩, his⟩
        obtain ⟨rfl, -⟩ := N.eq_imp n m t 0 ht
        refine ⟨range (L.curve i), ⟨i, rfl, fun u => ?_⟩, himg⟩
        obtain ⟨t', ht'⟩ : Φ.spaceMap (L.curve i u) ∈ range (N.curve n) := himg ▸ ⟨_, ⟨u, rfl⟩, rfl⟩
        refine (hinterior i u (le_of_lt (α := ℝ) (hall u))).1 ?_
        rw [← Φ.shadow_spaceMap_curve, ← ht']
        exact hm t'
      · rintro ⟨_, ⟨i, rfl, hi⟩, rfl⟩
        have hcl : ∀ x, L.shadow i x ∈ roundDisc c r := fun x => le_of_lt (α := ℝ) (hi x).1
        obtain ⟨hp, hpmem, hpd⟩ := exists_backward_path hag href (a := 0) (b := 1)
          (fun x _ => (hi x).1) fun x _ => hcl x
        obtain ⟨n, hn⟩ := range_curve_eq_of_loop one_pos hp hpmem hpd (by
          simp only [zero_add, sub_zero, sub_self]
          rw [show L.curve i 1 = L.curve i 0 by simpa using L.periodic i 0])
        have himg : Φ.spaceMap '' range (L.curve i) = range (N.curve n) := by
          rw [hn, ← (L.periodic i).image_Icc one_pos 0, image_image]
          refine subset_antisymm ?_ ?_ <;> rintro _ ⟨x, hx, rfl⟩ <;>
            exact ⟨1 - x, ⟨by linarith [hx.2], by linarith [hx.1]⟩, by simp⟩
        refine ⟨n, himg, fun t => ?_⟩
        obtain ⟨_, ⟨u, rfl⟩, hu⟩ := himg.symm.subset ⟨t, rfl⟩
        rw [show N.shadow n t = Φ.plane (L.shadow i u) by
          rw [← Φ.shadow_spaceMap_curve, hu]; rfl, hinterior i u (hcl u)]
        exact hi u
    have hinjimg : InjOn (Set.image Φ.spaceMap) (range circle) := by
      rw [hW.range_circle]
      rintro _ ⟨i, rfl, hi⟩ _ ⟨j, rfl, hj⟩ he
      obtain ⟨_, ⟨t, rfl⟩, ht⟩ := he.subset ⟨_, ⟨0, rfl⟩, rfl⟩
      have hij := (L.eq_imp _ _ _ _ (Φ.injOn_spaceMap (le_of_lt (α := ℝ) (hj t).1)
        (le_of_lt (α := ℝ) (hi 0).1) ht)).1
      subst hij
      rfl
    have := congrArg Set.ncard hset
    rw [hinjimg.ncard_image, ← image_univ, ← image_univ,
      ncard_image_of_injective _ hA.circle_injective,
      ncard_image_of_injective _ hW.circle_injective, ncard_univ, ncard_univ, Nat.card_fin,
      Nat.card_fin] at this
    exact this
  · -- the arcs
    have hout : ∀ z, setsOff hole (fun o : Fin 0 => ((o.elim0 : PictureEnd)))
        (T.mirrorPlace (Equiv.refl _) z) =
        (Φ.spaceMap (setsOff (fun x => ends x) rim z).1, !(setsOff (fun x => ends x) rim z).2) := by
      rintro (⟨x, j⟩ | o)
      · show Φ.twinEnds (ends x) (Equiv.swap 0 2 j) = _
        simp only [twinEnds]
        have h2 : ∀ j : Fin 4, (2 : Fin 4) - Equiv.swap 0 2 j = j := by decide
        rw [h2 j]
        rfl
      · obtain ⟨i, s, hi, -, -⟩ := hW.isRimList.1 o
        have hrimpt : L.shadow i s ∈ roundDisc c r \ openRoundDisc c r := by
          rw [show L.shadow i s = ((rim o).1 0, (rim o).1 1) by rw [← hi]; rfl]
          exact ⟨hW.isRimList.mem_roundDisc o, hW.isRimList.notMem_openRoundDisc o⟩
        show rim o = (Φ.spaceMap (rim o).1, !!(rim o).2)
        rw [← hi, Φ.spaceMap_of_rim hrimpt, Bool.not_not, hi]
    have hkey : ∀ z, (setsOff (fun x => ends x) rim z).2 = true →
        A.arc (T.mirrorPlace (Equiv.refl _) (tangleArc T z)) = T.mirrorPlace (Equiv.refl _) z := by
      intro z hz
      obtain ⟨i, s, δ, hδ, hs, he, hs', he', hin⟩ := hW.runsThrough z hz
      have hcl : ∀ x ∈ Icc s (s + δ), L.shadow i x ∈ roundDisc c r := by
        have hcl : IsClosed (L.shadow i ⁻¹' roundDisc c r) :=
          (isClosed_le (by fun_prop) continuous_const).preimage
            (L.contDiff_shadow_infty i).continuous
        rw [← closure_Ioo (by linarith : s ≠ s + δ)]
        exact hcl.closure_subset_iff.2 fun x hx => le_of_lt (α := ℝ) (hin x hx).1
      obtain ⟨hp, hpmem, hpd⟩ := exists_backward_path hag href (fun x hx => (hin x hx).1) hcl
      have hrun : N.RunsThrough R.interior
          (setsOff hole (fun o : Fin 0 => ((o.elim0 : PictureEnd)))
            (T.mirrorPlace (Equiv.refl _) (tangleArc T z))).1
          (setsOff hole (fun o : Fin 0 => ((o.elim0 : PictureEnd)))
            (T.mirrorPlace (Equiv.refl _) z)).1 := by
        rw [hout, hout]
        show N.RunsThrough _ (Φ.spaceMap _) (Φ.spaceMap _)
        rw [← hs, show (setsOff (fun x => ends x) rim (tangleArc T z)).1 = L.curve i (s + δ) from
          he.symm]
        convert RunsThrough.of_path (by linarith) hp hpmem hpd (U := R.interior) ?_ ?_ ?_ using 2
        · simp
        · simp
        · simp only [add_sub_cancel_left, Φ.shadow_spaceMap_curve]
          exact fun hm => he' ((hinterior i _ (hcl _ (right_mem_Icc.2 (by linarith)))).1 hm)
        · simp only [add_sub_cancel_right, Φ.shadow_spaceMap_curve]
          exact fun hm => hs' ((hinterior i _ (hcl _ (left_mem_Icc.2 (by linarith)))).1 hm)
        · intro t ht
          have ht' : s + (s + δ) - t ∈ Ioo s (s + δ) := ⟨by linarith [ht.2], by linarith [ht.1]⟩
          simp only [Φ.shadow_spaceMap_curve]
          exact (hinterior i _ (hcl _ (Ioo_subset_Icc_self ht'))).2 (hin _ ht')
      have hflag : (setsOff hole (fun o : Fin 0 => ((o.elim0 : PictureEnd)))
          (T.mirrorPlace (Equiv.refl _) (tangleArc T z))).2 = true := by
        rw [hout]
        have := hW.arc_flag z
        simp only [hz, Bool.not_true] at this
        exact congrArg not this
      refine hA.setsOff_injective (Prod.ext ((hA.runsThrough _ hflag).unique hrun) ?_)
      rw [hA.arc_flag, hflag, hout, hz]
    intro z
    cases hz : (setsOff (fun x => ends x) rim z).2
    · have hz' : (setsOff (fun x => ends x) rim (tangleArc T z)).2 = true := by
        have := hW.arc_flag z
        rw [hz] at this
        exact this
      have := hkey _ hz'
      rwa [show tangleArc T (tangleArc T z) = z from hW.arc_arc z] at this
    · rw [← hkey z hz]
      exact A.arc_arc _

end Canon.Link.RimMirror

end
