import Canon.Other.Proofs.Lemmas.Knot.Tangle.TracedProjection
import Canon.Other.Proofs.Lemmas.Manifold.ChainMail.Picture.CapsTraced

/-!
# A word of sorted bundles is a diagram

A closed word made of a low part, the word that sorts a row of bundles, and meridians and caps
that close the sorted row pair by pair is a diagram of a link that runs along the legs, the arches
and the meridians, has no other points in their bands of height, and traces the low part.

## Main results

* `Canon.ChainMail.exists_eq_legStrand_of_mid`: the points over a leg are on legs;
* `Canon.ChainMail.not_isSimplePoint_ringedPoint`: a meridian crosses the bundle it rings;
* `Canon.ChainMail.isProjectionOf_of_sorted`.
-/

noncomputable section

namespace Canon.ChainMail

open Set Real SlicedTangle

universe u v

private abbrev E := EuclideanSpace ℝ (Fin 3)

variable {β : Type u} [DecidableEq β] {n : ℕ} {D : Fin n → ℝ × ℝ} {L L' : List β} {K : Link}

/-- If the link is on legs between the first and the last step, what lies over a leg there is on
a leg at the same height. -/
theorem exists_eq_legStrand_of_mid
    (hmid : ∀ q ∈ K.image, 25 ≤ (groundPoint q).2 → (groundPoint q).2 ≤ stepStart L'.length →
      ∃ a : β × Fin n, a.1 ∈ L ∧ q = legStrand D L L' a.1 a.2 (groundPoint q).2)
    (a : β × Fin n) (_ : a.1 ∈ L) (h : ℝ) (hh : h ∈ Icc (25 : ℝ) (stepStart L'.length))
    (q : E) (hq : q ∈ K.image) (eq : groundPoint q = groundPoint (legStrand D L L' a.1 a.2 h)) :
    ∃ b : β × Fin n, b.1 ∈ L ∧ q = legStrand D L L' b.1 b.2 h := by
  have h2 : (groundPoint q).2 = h := by rw [eq, groundPoint_legStrand]
  obtain ⟨b, hb, hb'⟩ := hmid q hq (h2 ▸ hh.1) (h2 ▸ hh.2)
  exact ⟨b, hb, h2 ▸ hb'⟩

/-- A meridian crosses each strand of the bundle it rings. -/
theorem not_isSimplePoint_ringedPoint (hD : IsStrandPlacement D) (hp : L.Perm L') {x : β}
    {m : Fin n}
    (hleg : ringedPoint D L L' x (crossingAngle D m) m ∈ K.image)
    (hmer : meridianPath L' x (-crossingAngle D m) ∈ K.image) :
    ¬K.IsSimplePoint (ringedPoint D L L' x (crossingAngle D m) m) ∧
      ¬K.IsSimplePoint (meridianPath L' x (-crossingAngle D m)) := by
  obtain ⟨hθ, hsin, hcos⟩ := (crossingAngle_props hD).1 m
  have hh := (meridianHeight_mem (L' := L') (crossingAngle D m)).1
  obtain ⟨hg, hdepth⟩ := groundPoint_legStrand_final hp x m
    (show stepStart L'.length ≤ meridianHeight L' (crossingAngle D m) by linarith)
  have e : groundPoint (ringedPoint D L L' x (crossingAngle D m) m) =
      groundPoint (meridianPath L' x (-crossingAngle D m)) := by
    rw [ringedPoint, hg, groundPoint_meridianPath, neg_neg]
    simp only [meridianShadow, meridianHeight, hcos]
  have hne : ringedPoint D L L' x (crossingAngle D m) m ≠
      meridianPath L' x (-crossingAngle D m) := fun e' => by
    have h2 := congrArg (fun q : E => q 2) e'
    have hlt := (depth_lt_pairMeridian_iff L' (p := L'.idxOf x) (hD.neg m) (hD.sq_add_sq_le m)
      hcos).1.2 hsin
    simp only [ringedPoint, hdepth, meridianPath, neg_neg] at h2
    exact hlt.ne h2
  exact ⟨Link.not_isSimplePoint_of_groundPoint_eq hleg hmer hne e,
    Link.not_isSimplePoint_of_groundPoint_eq hmer hleg hne.symm e.symm⟩

variable {κ : Type v}

/-- **A word of sorted bundles is a diagram of the link.** The word is the low part `wb`, the word
that sorts the row `L` into `L'`, and `wc`, which closes the pairs whose left ends are `xs`. -/
theorem isProjectionOf_of_sorted (hD : IsStrandPlacement D) (hp : L.Perm L') (hn : L'.Nodup)
    {e : β × Fin n → TangleEnd κ} {ends : β → List (TangleEnd κ)}
    (he : ∀ y, ends y = List.ofFn fun m => e (y, m))
    (hfollow : ∀ a : β × Fin n, a.1 ∈ L → K.Follows (e a).2 (legStrand D L L' a.1 a.2)
      (Ico 25 (archHeight L' - archRadius (L'.idxOf a.1) (D a.2).1)))
    (hmid : ∀ q ∈ K.image, 25 ≤ (groundPoint q).2 → (groundPoint q).2 ≤ stepStart L'.length →
      ∃ a : β × Fin n, a.1 ∈ L ∧ q = legStrand D L L' a.1 a.2 (groundPoint q).2)
    (hhigh : ∀ q ∈ K.image, stepStart L'.length ≤ (groundPoint q).2 →
      ∃ x ∈ L, L'.idxOf x % 2 = 0 ∧
        ((∃ m t, q = archStrand D L' x m t) ∨ ∃ θ, q = pairMeridian L' (L'.idxOf x) θ))
    (d : SlicedTangle κ (NoCoupon κ) [] []) {wb wc : List (Slice κ (NoCoupon κ))}
    (hd : d.slices = wb ++ ((sortBundles (Coupon := NoCoupon κ) ends L L' hp).slices ++ wc))
    {Xb : List (E × E)} (hwb : Traced K wb [] ((rowStrands L).map (linePoint D L L' 0)) Xb)
    {xs : List β}
    (hwc : Traced K wc ((rowStrands L').map (linePoint D L L' L'.length)) []
      (xs.flatMap (pairCrossings D L L')))
    (hxs : xs.Nodup) (hxs' : ∀ x ∈ xs, x ∈ L')
    (hmem : ∀ x ∈ L', L'.idxOf x % 2 = 0 → x ∈ xs)
    (hlow : ∀ q ∈ K.image, (groundPoint q).2 < 25 → ¬K.IsSimplePoint q →
      ∃ z ∈ Xb, q = z.1 ∨ q = z.2)
    (hXb : (Xb.map fun z => groundPoint z.1).Nodup ∧ ∀ z ∈ Xb, (groundPoint z.1).2 < 25)
    (himm : ∀ i t, deriv (K.shadow i) t ≠ 0) (hex : ∀ i, ∃ u, K.IsDoublePoint (i, u)) :
    d.linkDiagram.IsProjectionOf K := by
  have hfib := exists_eq_legStrand_of_mid hmid
  have hsort := traced_legs hD hp hn hfib (e := e) (fun a ha => (hfollow a ha).mono fun h hh => by
    have hr := (archRadius_mem (L'.idxOf a.1) (hD.abs_fst_le a.2)).2
    refine ⟨hh.1, ?_⟩
    simp only [archHeight]
    linarith [hh.2]) he
  obtain ⟨hs₁, hs₂⟩ := legCrossings_nodup hD hp hn
  obtain ⟨hc₁, hc₂⟩ := pairCrossings_nodup hD hp hxs hxs'
  refine Traced.isProjectionOf d (X := Xb ++ (sortCrossings L L' (meetPoint D L L')
    (meetPointBelow D L L') 0 ++ xs.flatMap (pairCrossings D L L'))) ?_ himm ?_ ?_ hex
  · rw [hd]
    exact hwb.append (hsort.append hwc)
  · simp only [List.map_append, List.nodup_append]
    refine ⟨hXb.1, ⟨hs₁, hc₁, fun p hp₁ p' hp₂ e => ?_⟩, fun p hp₁ p' hp₂ e => ?_⟩
    · obtain ⟨z, hz, rfl⟩ := List.mem_map.1 hp₁
      obtain ⟨z', hz', rfl⟩ := List.mem_map.1 hp₂
      have := (hs₂ z hz).2
      rw [e] at this
      linarith [hc₂ z' hz']
    · obtain ⟨z, hz, rfl⟩ := List.mem_map.1 hp₁
      have h₁ := hXb.2 z hz
      rw [e] at h₁
      rcases List.mem_append.1 hp₂ with h | h <;> obtain ⟨z', hz', rfl⟩ := List.mem_map.1 h
      · linarith [(hs₂ z' hz').1]
      · linarith [hc₂ z' hz', twentyFive_le_stepStart L'.length]
  · intro i u hdp
    set q := K.curve i u with hq'
    have hq : q ∈ K.image := mem_iUnion.2 ⟨i, u, rfl⟩
    have hns : ¬K.IsSimplePoint q := fun h => h i u rfl hdp
    simp only [List.mem_append]
    rcases lt_or_ge (groundPoint q).2 25 with h25 | h25
    · obtain ⟨z, hz, e⟩ := hlow q hq h25 hns
      exact ⟨z, .inl hz, e⟩
    rcases le_total (groundPoint q).2 (stepStart L'.length) with htop | htop
    · obtain ⟨a, ha, hq''⟩ := hmid q hq h25 htop
      rw [hq''] at hns ⊢
      obtain ⟨z, hz, e⟩ := exists_mem_legCrossings hD hp hn hfib ha ⟨h25, htop⟩ hns
      exact ⟨z, .inr (.inl hz), e⟩
    · obtain ⟨x, hx, hx2, z, hz, e⟩ := exists_mem_pairCrossings hD hp hhigh hq htop hns
      exact ⟨z, .inr (.inr (List.mem_flatMap.2 ⟨x, hmem x hx hx2, hz⟩)), e⟩

end Canon.ChainMail
