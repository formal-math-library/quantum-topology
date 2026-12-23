import Canon.Other.Proofs.Lemmas.Manifold.ChainMail.Picture.SortedTraced
import Canon.Other.Proofs.Lemmas.Manifold.CraneYetter.Picture.LevelStrands

/-!
# The Crane–Yetter word traced

The link of arcs, legs, arches and meridians of a row traces the meridians and caps of the word of
the manifold, and each of its components crosses a meridian. So the word is a diagram of the link
as soon as the row of blocks below is traced and the projection is immersed.

## Main results

* `Canon.CraneYetter.RowArcs.IsRowLink.exists_isDoublePoint`;
* `Canon.CraneYetter.RowArcs.IsRowLink.traced_caps`,
  `Canon.CraneYetter.RowArcs.IsRowLink.isProjectionOf_word`.
-/

noncomputable section

namespace Canon.CraneYetter

open Set Real SlicedTangle ChainMail

attribute [local instance high] instBEqOfDecidableEq

universe v

private abbrev E := EuclideanSpace ℝ (Fin 3)

/-- The four places serve for a bundle. -/
theorem isStrandPlacement_strandPlace : IsStrandPlacement strandPlace where
  strictMono := strictMono_strandPlace_fst
  rev m := Prod.ext (strandPlace_rev m).1 (strandPlace_rev m).2
  neg m := (strandPlace_circle m).1
  sq_add_sq_le m := by rw [(strandPlace_circle m).2]; norm_num

/-- From the first step on a strand is the strand of the generic picture. -/
theorem legStrand_eq_rowStrand {β : Type*} [DecidableEq β] {L L' : List β} (x : β) (m : Fin 4)
    {h : ℝ} (hh : 25 ≤ h) : legStrand strandPlace L L' x m h = rowStrand L L' x m h := by
  rw [legStrand, rowStrand, rowLeg_eq_legPoint x hh]

namespace RowArcs.IsRowLink

section Row

variable {σ : Type*} [DecidableEq σ] {L L' : List (σ × Bool)} {dir : Fin 4 → Bool} {ι : Type*}
  {B : RowArcs L L' dir ι} {K : Link}

/-- The link follows the generic strands from the first step up to the arches. -/
theorem follows_legStrand (hK : B.IsRowLink K) (x : σ × Bool) (m : Fin 4) :
    K.Follows (sideForward dir x m) (legStrand strandPlace L L' x m)
      (Ico 25 (archHeight L' - archRadius (L'.idxOf x) (strandPlace m).1)) :=
  ((hK.follows_leg x m).mono fun h hh =>
      show h ∈ rowInterval L' x m from ⟨by linarith [hh.1], hh.2⟩).congr
    (uniqueDiffOn_Ici 25) (fun _ hh => hh.1) (fun _ hh => legStrand_eq_rowStrand x m hh)
    fun h _ => ((contDiff_legStrand x m).differentiable (by simp)) h

/-- Between the first and the last step the link is on legs. -/
theorem exists_eq_legStrand (hK : B.IsRowLink K) (h : IsPairedRow L L') (q : E) (hq : q ∈ K.image)
    (h₀ : 25 ≤ (groundPoint q).2) (h₁ : (groundPoint q).2 ≤ stepStart L'.length) :
    ∃ a : (σ × Bool) × Fin 4, a.1 ∈ L ∧
      q = legStrand strandPlace L L' a.1 a.2 (groundPoint q).2 := by
  obtain ⟨x, m, e⟩ := hK.exists_eq_rowStrand_of_mid hq
    (show 45 / 2 < q 1 by linarith [show (groundPoint q).2 = q 1 from rfl]) h₁
  exact ⟨(x, m), h.mem x, e.trans (legStrand_eq_rowStrand x m h₀).symm⟩

/-- Above the last step it is on the arches and meridians of the pairs. -/
theorem exists_pair (hK : B.IsRowLink K) (h : IsPairedRow L L') (q : E) (hq : q ∈ K.image)
    (h₁ : stepStart L'.length ≤ (groundPoint q).2) :
    ∃ x ∈ L, L'.idxOf x % 2 = 0 ∧ ((∃ m t, q = archStrand strandPlace L' x m t) ∨
      ∃ θ, q = pairMeridian L' (L'.idxOf x) θ) := by
  rcases hK.exists_eq_of_high h hq h₁ with ⟨c, m, t, e⟩ | ⟨c, θ, e⟩
  · exact ⟨(c, true), h.mem _, h.even c, .inl ⟨m, t, e⟩⟩
  · exact ⟨(c, true), h.mem _, h.even c, .inr ⟨θ, e⟩⟩

/-- **Every component has a double point**, at a meridian. -/
theorem exists_isDoublePoint (hK : B.IsRowLink K) (h : IsPairedRow L L')
    (i : Fin K.numComponents) : ∃ u, K.IsDoublePoint (i, u) := by
  suffices ∃ q ∈ range (K.curve i), ¬K.IsSimplePoint q by
    obtain ⟨_, ⟨u, rfl⟩, hq⟩ := this
    refine ⟨u, by_contra fun hn => hq fun j w e hd => hn ?_⟩
    exact (Link.isDoublePoint_iff_of_curve_eq e).1 hd
  have hA := twentyFive_le_stepStart L'.length
  have crossed : ∀ c m, meridianHeight L' (crossingAngle strandPlace m) ∈
        rowInterval L' (c, true) m ∧
      ¬K.IsSimplePoint (ringedPoint strandPlace L L' (c, true)
        (crossingAngle strandPlace m) m) ∧
      ¬K.IsSimplePoint (meridianPath L' (c, true) (-crossingAngle strandPlace m)) ∧
      ringedPoint strandPlace L L' (c, true) (crossingAngle strandPlace m) m =
        rowStrand L L' (c, true) m (meridianHeight L' (crossingAngle strandPlace m)) := by
    intro c m
    obtain ⟨b₀, b₁⟩ := meridianHeight_mem (L' := L') (crossingAngle strandPlace m)
    obtain ⟨-, r1⟩ := rowRadius_mem (L' := L') ((c, true) : σ × Bool) m
    have hI : meridianHeight L' (crossingAngle strandPlace m) ∈ rowInterval L' (c, true) m :=
      ⟨by linarith, by simp only [archHeight]; linarith⟩
    have e : ringedPoint strandPlace L L' (c, true) (crossingAngle strandPlace m) m =
        rowStrand L L' (c, true) m (meridianHeight L' (crossingAngle strandPlace m)) :=
      legStrand_eq_rowStrand _ _ (by linarith)
    obtain ⟨n₁, n₂⟩ := not_isSimplePoint_ringedPoint (m := m) isStrandPlacement_strandPlace h.perm
      (e ▸ (hK.follows_leg (c, true) m).mem_image hI)
      ((hK.follows_meridian c).mem_image (mem_univ _))
    exact ⟨hI, n₁, n₂, e⟩
  have left : ∀ c m, ∀ u ∈ rowInterval L' (c, true) m,
      rowStrand L L' (c, true) m u ∈ range (K.curve i) →
      ∃ q ∈ range (K.curve i), ¬K.IsSimplePoint q := fun c m u hu e => by
    obtain ⟨hI, n₁, -, e'⟩ := crossed c m
    exact ⟨_, e' ▸ (hK.follows_leg (c, true) m).mem_range isPreconnected_Ioo hu hI e, n₁⟩
  have hjoin : ∀ c m, let r := rowRadius L' (c, true) m
      archHeight L' - 5 / 4 * r ∈ rowInterval L' (c, true) m ∧
      archHeight L' - 5 / 4 * r ∈ rowInterval L' (c, false) (Fin.rev m) ∧
      rowStrand L L' (c, true) m (archHeight L' - 5 / 4 * r) =
          rowArch L' (c, true) m (-(5 / 4)) ∧
        rowStrand L L' (c, false) (Fin.rev m) (archHeight L' - 5 / 4 * r) =
          rowArch L' (c, true) m (5 / 4) := by
    intro c m r
    obtain ⟨r0, r1⟩ := rowRadius_mem (L' := L') ((c, true) : σ × Bool) m
    have hH : archHeight L' = stepStart L'.length + 16 := rfl
    have hr : r = rowRadius L' (c, true) m := rfl
    obtain ⟨e₁, e₂⟩ := h.rowStrand_eq_rowArch c m (u := archHeight L' - 5 / 4 * r)
      (by linarith) (by linarith)
    have hdiv : (archHeight L' - (archHeight L' - 5 / 4 * r)) / rowRadius L' (c, true) m =
        5 / 4 := by
      rw [sub_sub_cancel, hr, mul_div_cancel_right₀ _ (by linarith)]
    rw [hdiv] at e₁ e₂
    refine ⟨⟨by linarith, by linarith⟩, ⟨by linarith, ?_⟩, e₁, e₂⟩
    rw [h.rowRadius_rev c m]
    linarith
  have arch : ∀ c m, ∀ t ∈ Ioo (-(3 / 2) : ℝ) (3 / 2),
      rowArch L' (c, true) m t ∈ range (K.curve i) →
      ∃ q ∈ range (K.curve i), ¬K.IsSimplePoint q := fun c m t ht e => by
    obtain ⟨hu, -, e₁, -⟩ := hjoin c m
    exact left c m _ hu
      (e₁ ▸ (hK.follows_arch c m).mem_range isPreconnected_Ioo ht
        ⟨by norm_num, by norm_num⟩ e)
  have leg : ∀ x m, ∀ u ∈ rowInterval L' x m, rowStrand L L' x m u ∈ range (K.curve i) →
      ∃ q ∈ range (K.curve i), ¬K.IsSimplePoint q := by
    rintro ⟨c, _ | _⟩ m u hu e
    · obtain ⟨-, hv, -, e₂⟩ := hjoin c m.rev
      rw [Fin.rev_rev] at hv e₂
      exact arch c m.rev (5 / 4) ⟨by norm_num, by norm_num⟩
        (e₂ ▸ (hK.follows_leg (c, false) m).mem_range isPreconnected_Ioo hu hv e)
    · exact left c m u hu e
  rcases hK.pieces (q := K.curve i 0) (mem_iUnion.2 ⟨i, 0, rfl⟩) with
    ⟨x, m, u, hu, e⟩ | ⟨c, m, t, ht, e⟩ | ⟨c, θ, e⟩ | ⟨a, t, ht, e⟩
  · exact leg x m u hu ⟨0, e⟩
  · exact arch c m t ht ⟨0, e⟩
  · exact ⟨_, (hK.follows_meridian c).mem_range isPreconnected_univ (mem_univ θ)
      (mem_univ (- -crossingAngle strandPlace 0)) ⟨0, e⟩, (crossed c 0).2.2.1⟩
  · obtain ⟨-, r1⟩ := rowRadius_mem (L' := L') (B.left a).1 (B.left a).2
    refine leg (B.left a).1 (B.left a).2 (45 / 2 - -(1 / 2))
      ⟨by norm_num, by simp only [archHeight]; linarith⟩ ?_
    rw [← B.eq_left a (-(1 / 2)) ⟨by norm_num, by norm_num⟩]
    exact (hK.follows_arc a).mem_range isPreconnected_Ioo ht ⟨by norm_num, by norm_num⟩ ⟨0, e⟩

end Row

section Word

variable {V : Type} [DecidableEq V] [Fintype V] {W : OrientedCombinatorialFourManifold V}
  {κ : Type v} (ec : W.Simplex 2 → κ) (dc : W.Simplex 3 → κ) {ι : Type*}
  {B : RowArcs (blockRow W) (capRow W) strandUp ι} {K : Link}

omit dc in
theorem sideForward_strandUp (x : W.Simplex 3 × Bool) (m : Fin 4) :
    sideForward strandUp x m = strandUp m := by
  obtain ⟨τ, _ | _⟩ := x <;> simp [sideForward, strandUp_rev]

/-- **The meridians and caps of a list of tetrahedra are traced.** -/
theorem traced_caps (hK : B.IsRowLink K) : ∀ ts : List (W.Simplex 3),
    Traced K (caps (Coupon := NoCoupon κ) W ec dc ts).slices
      ((rowStrands (ts.flatMap (tetrahedronSides W))).map
        (linePoint strandPlace (blockRow W) (capRow W) (capRow W).length)) []
      (ts.flatMap fun τ => pairCrossings strandPlace (blockRow W) (capRow W) (τ, true))
  | [] => .nil _
  | τ :: ts => by
    have h : IsPairedRow (blockRow W) (capRow W) := (isPairedRow_capRow W)
    have hfib := exists_eq_legStrand_of_mid (hK.exists_eq_legStrand h)
    have hpair := ChainMail.traced_pair isStrandPlacement_strandPlace h.perm h.nodup
      (hK.exists_pair h) hfib (x := (τ, true)) (y := (τ, false)) (mem_capRow _) (mem_capRow _)
      (idxOf_capRow τ).1 (idxOf_capRow τ).2 (d := strandUp) (d' := strandUp)
      (fun m => sideForward_strandUp (τ, true) m ▸ hK.follows_legStrand (τ, true) m)
      (fun m => sideForward_strandUp (τ, false) m ▸ hK.follows_legStrand (τ, false) m)
      strandUp_rev
      (fun m => (hK.follows_arch τ m).mono fun t ht => by rwa [neg_div] at ht)
      ((hK.follows_meridian τ).comp_neg.mono fun _ _ => trivial)
      (e := fun m => (ec (strandTriangle W (τ, true) m), strandUp m)) (fun _ => rfl) (dc τ)
    rw [← sideEnds_eq ec (τ, true)] at hpair
    have hr : (sideEnds W ec (τ, true)).reverse.map TangleEnd.flip = sideEnds W ec (τ, false) := by
      simp [sideEnds, bundle, TangleEnd.flip]
    have hc : nestedCaps (sideEnds W ec (τ, true)).reverse =
        (bundleCaps (Coupon := NoCoupon κ) (ec (τ.triangle 0 1 3 (by decide)))
          (ec (τ.triangle 1 2 3 (by decide))) (ec (τ.triangle 0 2 3 (by decide)))
          (ec (τ.triangle 0 1 2 (by decide)))).slices := rfl
    rw [hr, hc] at hpair
    have hw := hpair.whisker (l := []) (Pl := [])
      (r := (ts.flatMap (tetrahedronSides W)).flatMap (sideEnds W ec))
      (Pr := (rowStrands (ts.flatMap (tetrahedronSides W))).map
        (linePoint strandPlace (blockRow W) (capRow W) (capRow W).length)) rfl
      (by rw [← map_rowStrands (f := sideEnds W ec)
        (e := fun a => (ec (strandTriangle W a.1 a.2), strandUp a.2)) (sideEnds_eq ec),
        List.length_map, List.length_map]) (by simp)
      fun p hp' => by
        obtain ⟨a, -, rfl⟩ := List.mem_map.1 hp'
        exact isSimplePoint_linePoint isStrandPlacement_strandPlace h.perm h.nodup hfib le_rfl
          (mem_blockRow _)
    have := hw.append (R := []) (by simpa using traced_caps hK ts)
    simpa [caps, SlicedTangle.tensor, tetrahedronCaps, tetrahedronSides, rowStrands,
      SlicedTangle.copy, SlicedTangle.comp, whiskerRight, whiskerLeft] using this

/-- **The word of the manifold is a diagram of the link of the picture**, when the row of its
blocks is traced with all double points below the first step and the projection is immersed. -/
theorem isProjectionOf_word (hK : B.IsRowLink K) (himm : ∀ i t, deriv (K.shadow i) t ≠ 0)
    {Xb : List (E × E)}
    (hblocks : Traced K (blocks (Coupon := NoCoupon κ) W ec Finset.univ.toList).slices []
      ((rowStrands (blockRow W)).map (linePoint strandPlace (blockRow W) (capRow W) 0)) Xb)
    (hlow : ∀ q ∈ K.image, (groundPoint q).2 < 25 → ¬K.IsSimplePoint q →
      ∃ z ∈ Xb, q = z.1 ∨ q = z.2)
    (hXb : (Xb.map fun z => groundPoint z.1).Nodup ∧ ∀ z ∈ Xb, (groundPoint z.1).2 < 25) :
    (word (Coupon := NoCoupon κ) W ec dc).linkDiagram.IsProjectionOf K := by
  have h : IsPairedRow (blockRow W) (capRow W) := (isPairedRow_capRow W)
  refine isProjectionOf_of_sorted isStrandPlacement_strandPlace h.perm h.nodup
    (e := fun a => (ec (strandTriangle W a.1 a.2), strandUp a.2)) (sideEnds_eq ec)
    (fun a _ => sideForward_strandUp a.1 a.2 ▸ hK.follows_legStrand a.1 a.2)
    (hK.exists_eq_legStrand h) (hK.exists_pair h) (word W ec dc) rfl hblocks
    (xs := (Finset.univ : Finset (W.Simplex 3)).toList.map fun τ => (τ, true)) ?_
    ((Finset.nodup_toList _).map fun a b e => congrArg Prod.fst e) (fun x _ => mem_capRow x)
    ?_ hlow hXb himm (hK.exists_isDoublePoint h)
  · rw [List.flatMap_map]
    exact hK.traced_caps ec dc Finset.univ.toList
  · rintro ⟨τ, _ | _⟩ - hx
    · obtain ⟨h₀, h₁⟩ := idxOf_capRow (W := W) τ
      omega
    · exact List.mem_map.2 ⟨τ, by simp, rfl⟩

end Word

end RowArcs.IsRowLink

end Canon.CraneYetter
