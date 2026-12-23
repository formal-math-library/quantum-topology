/-
Starring an edge by flips.
-/
import Canon.Lemmas.SpineCalculus.Moves.EdgeStarring.FirstMove
import Canon.Lemmas.SpineCalculus.Moves.EdgeStarring.Pieces
import Canon.Lemmas.SpineCalculus.Moves.Reroute

/-!
# Starring an edge by flips

An edge with an embedded ring of at least three tetrahedra is starred by a 1–4 move at one of
them, 2–3 moves, one 3–2 move and an isotopy. If the edge is in the link, the link is rerouted
through the new vertex before the last moves, so that these never remove an edge of it.

## Main results

* `SpineCalculus.LinkedTriangulation.exists_isStarring_flagPoint`: the edge is starred.
-/

noncomputable section

open Finset Equiv TuraevViro TuraevViro.GluedTetrahedra Relation SpineCalculus.EdgeStar
  SpineCalculus.EdgeStarring SpineCalculus.Flip

namespace SpineCalculus

/-- Three non-negative numbers with sum `1` are the coordinates of a point at three vertices. -/
theorem exists_point_of_three {i j k : Fin 4} (hij : i ≠ j) (hik : i ≠ k) (hjk : j ≠ k)
    {α β γ : ℝ} (hα : 0 ≤ α) (hβ : 0 ≤ β) (hγ : 0 ≤ γ) (h : α + β + γ = 1) :
    ∃ x : stdSimplex ℝ (Fin 4), x.1 i = α ∧ x.1 j = β ∧ x.1 k = γ ∧
      ∀ l, l ≠ i → l ≠ j → l ≠ k → x.1 l = 0 := by
  refine ⟨⟨Pi.single i α + Pi.single j β + Pi.single k γ, fun l => ?_, ?_⟩, ?_, ?_, ?_,
    fun l hi hj hk => by simp [hi, hj, hk]⟩
  · simp only [Pi.add_apply, Pi.single_apply]
    split_ifs <;> linarith
  · simp [Finset.sum_add_distrib, Finset.sum_pi_single', h]
  all_goals simp [hij, hij.symm, hik, hik.symm, hjk, hjk.symm]

namespace EdgeStarring

variable {M : Type*} [TopologicalSpace M] {T : GluedTetrahedra M} {hT : T.IsQuasiRegular}
  {φ₀ : T.Tet × Perm (Fin 4)} {m : M} {y : stdSimplex ℝ (Fin 4)}

/-- Weights without weight at the new vertex are not changed by starring. -/
theorem starWeight_of_eq_zero {u : M → ℝ} (h : u m = 0) : starWeight hT φ₀ m y u = u := by
  funext c
  rw [starWeight, h, zero_mul, add_zero]
  split_ifs with hc
  exacts [hc ▸ h.symm, rfl]

/-- No point has weight at a point that is no vertex. -/
theorem pointWeight_eq_zero_of_forall_ne (hm : ∀ t a, cornerPoint hT t a ≠ m) (q : M) :
    pointWeight hT q m = 0 := by
  obtain ⟨t, x, rfl⟩ := exists_tetMap_eq hT q
  exact pointWeight_tetMap_of_ne hT (hm t) x

end EdgeStarring

namespace LinkedTriangulation

variable {M : Type*} [TopologicalSpace M] {X Z : LinkedTriangulation M}
  {φ₀ : X.tri.Tet × Perm (Fin 4)} {m : M} {y : stdSimplex ℝ (Fin 4)}

/-- The middle of the edge is on the link exactly when the edge is in the link. -/
theorem middle_mem_carrier_iff :
    flagPoint X.quasiRegular φ₀ (edgeMiddle (show (0 : Fin 4) ≠ 1 by decide)) ∈ X.carrier ↔
      edgeOf X.tri φ₀.1 (φ₀.2 0) (φ₀.2 1) ∈ X.linkEdges :=
  mem_carrier_iff_of_inside X (φ₀.2.injective.ne (show (0 : Fin 4) ≠ 1 by decide)) fun k => by
    show (edgeMiddle (show (0 : Fin 4) ≠ 1 by decide) : Fin 4 → ℝ) (φ₀.2.symm k) ≠ 0 ↔ _
    rw [edgeMiddle_ne_zero_iff, Equiv.symm_apply_eq, Equiv.symm_apply_eq]

/-- After the first move a face has the new vertex and the two ends, so a link edge can be rerouted
through the new vertex. -/
theorem exists_touch (hn : 3 ≤ ringLength φ₀) (hm : ∀ t a, cornerPoint X.quasiRegular t a ≠ m)
    (H : Recut X (ringSet X.quasiRegular φ₀) (ringName X.quasiRegular φ₀ m)
      (keptFaces (ringLength φ₀)) (stageCells (ringLength φ₀) 0) Z)
    (hfree : Z.IsFree m) (he : edgeOf X.tri φ₀.1 (φ₀.2 0) (φ₀.2 1) ∈ X.linkEdges) :
    ∃ c : Z.Touch, c.tet ∈ cellsIn Z.quasiRegular (ringSet X.quasiRegular φ₀) ∧
      cornerPoint Z.quasiRegular c.tet c.fst = cornerPoint X.quasiRegular φ₀.1 (φ₀.2 0) ∧
      c.point = m ∧
      cornerPoint Z.quasiRegular c.tet c.snd = cornerPoint X.quasiRegular φ₀.1 (φ₀.2 1) := by
  obtain ⟨d, hd⟩ := exists_toNat_eq (n := ringLength φ₀) (x := 0) (y := 1) (z := 2)
    (w := ringLength φ₀ + 2) (by omega) (by omega) (by omega) le_rfl
  obtain ⟨t, ht, hr⟩ := H.exists_tet d
    (mem_quadCells.2 ⟨_, _, _, _, Or.inl ⟨rfl, rfl, rfl, Or.inl rfl⟩, hd⟩)
  rw [image_ringName, hd] at hr
  obtain ⟨i, hi⟩ := hr.symm.subset ⟨0, by simp, rfl⟩
  obtain ⟨j, hj⟩ := hr.symm.subset ⟨2, by simp, rfl⟩
  obtain ⟨k, hk⟩ := hr.symm.subset ⟨1, by simp, rfl⟩
  change cornerPoint Z.quasiRegular t i = cornerPoint X.quasiRegular φ₀.1 (φ₀.2 0) at hi
  change cornerPoint Z.quasiRegular t j = m at hj
  change cornerPoint Z.quasiRegular t k = cornerPoint X.quasiRegular φ₀.1 (φ₀.2 1) at hk
  have hik : i ≠ k := fun e => (cornerPoint_injective X.quasiRegular φ₀.1).ne
    (φ₀.2.injective.ne (show (0 : Fin 4) ≠ 1 by decide)) (hi.symm.trans (e ▸ hk))
  refine ⟨⟨t, i, j, k, fun e => hm _ _ (hi.symm.trans (e ▸ hj)),
    fun e => hm _ _ (hk.symm.trans (e ▸ hj)), hik, hj.symm ▸ hfree, ?_⟩, ht, hi, hj, hk⟩
  refine (mem_carrier_iff_of_inside Z hik (edgeMiddle_ne_zero_iff hik)).1 ?_
  show tetMap Z.quasiRegular t (edgeMiddle hik) ∈ Z.carrier
  rw [tetMap_edgeMiddle_eq (Recut.refl H.isRegion H.injOn H.exists_cell H.exists_tet)
    H.pointWeight_middle ht hi hk hik, H.carrier_eq]
  exact middle_mem_carrier_iff.2 he

variable [T2Space M] {r : LinkedTriangulation M → LinkedTriangulation M → Prop}
  (hiso : ∀ A B : LinkedTriangulation M, A.IsIsotopicTo B → r A B)
  (hflip : ∀ {A : LinkedTriangulation M} {P : Finset (Fin 5)} (s : A.FlipSite P)
    (ord : ↥Pᶜ → Perm (Fin 4)), P.card ≠ 1 → Pᶜ.card ≠ 1 → r A (s.flip ord))
  (hy2 : y.1 2 = 0) (hy3 : y.1 3 = 0) (hy0 : 0 < y.1 0) (hy1 : 0 < y.1 1)
  (hn : 3 ≤ ringLength φ₀)
  (hinj : Set.InjOn (ringVertex X.quasiRegular φ₀) (Set.Iio (ringLength φ₀)))
  (hm : ∀ t a, cornerPoint X.quasiRegular t a ≠ m)

include hiso hflip hy2 hy3 hy0 hy1 hn hinj hm in
/-- From a first stage whose link avoids the middle of the edge, and corresponds to the old link
when the weight at the new vertex is shared out over the ends, the starring is reached. -/
theorem exists_starring_of_start {Z₀ : LinkedTriangulation M}
    (H₀ : Recut Z₀ (ringSet X.quasiRegular φ₀) (ringName X.quasiRegular φ₀ m)
      (keptFaces (ringLength φ₀)) (stageCells (ringLength φ₀) 0) Z₀)
    (hoff : AgreesOff X Z₀ (ringSet X.quasiRegular φ₀))
    (hweight : pointWeight Z₀.quasiRegular
        (flagPoint X.quasiRegular φ₀ (edgeMiddle (show (0 : Fin 4) ≠ 1 by decide))) =
      pointWeight X.quasiRegular
        (flagPoint X.quasiRegular φ₀ (edgeMiddle (show (0 : Fin 4) ≠ 1 by decide))))
    (hends : ∀ q ∈ ringSet X.quasiRegular φ₀,
      (pointWeight X.quasiRegular q (cornerPoint X.quasiRegular φ₀.1 (φ₀.2 0)) = 0 ∨
        pointWeight X.quasiRegular q (cornerPoint X.quasiRegular φ₀.1 (φ₀.2 1)) = 0) →
          pointWeight Z₀.quasiRegular q = pointWeight X.quasiRegular q)
    (hlink : flagPoint X.quasiRegular φ₀ (edgeMiddle (show (0 : Fin 4) ≠ 1 by decide)) ∉
      Z₀.carrier)
    (hout : ∀ q ∉ ringSet X.quasiRegular φ₀, q ∈ Z₀.carrier ↔ q ∈ X.carrier)
    (hto : ∀ q ∈ ringSet X.quasiRegular φ₀, q ∈ Z₀.carrier →
      ∀ x ∈ ringSet X.quasiRegular φ₀, pointWeight X.quasiRegular x =
        starWeight X.quasiRegular φ₀ m y (pointWeight Z₀.quasiRegular q) → x ∈ X.carrier)
    (hfrom : ∀ x ∈ ringSet X.quasiRegular φ₀, x ∈ X.carrier →
      ∃ q ∈ ringSet X.quasiRegular φ₀, q ∈ Z₀.carrier ∧ pointWeight X.quasiRegular x =
        starWeight X.quasiRegular φ₀ m y (pointWeight Z₀.quasiRegular q)) :
    ∃ Y, EqvGen r Z₀ Y ∧ X.IsStarring (flagPoint X.quasiRegular φ₀ y) Y := by
  obtain ⟨Z, hZ, H⟩ := exists_coneState hflip hn hinj hm H₀ hoff hweight hlink
  have hend : ∀ q ∈ ringSet X.quasiRegular φ₀,
      pointWeight Z.quasiRegular q (cornerPoint X.quasiRegular φ₀.1 (φ₀.2 0)) = 0 ∨
        pointWeight Z.quasiRegular q (cornerPoint X.quasiRegular φ₀.1 (φ₀.2 1)) = 0 :=
      fun q hq => by
    obtain ⟨z, hz, x, rfl⟩ := H.isRegion.exists_tetMap_eq hq
    obtain ⟨c, hc, hzc⟩ := H.exists_cell z hz
    obtain ⟨i, k, hk, hV⟩ := exists_coneVertices_eq X.quasiRegular φ₀ m hc
    obtain ⟨ρ, hρ⟩ := exists_perm_of_range_eq Z.quasiRegular (hV.trans hzc.symm)
    exact eq_zero_or_eq_zero_of_coneVertices Z.quasiRegular hm hk hρ x
  obtain ⟨Y, hY, hst⟩ := exists_starring_of_cones hn hinj hy2 hy3 hy0 hy1 hm H.isRegion H.injOn
    H.exists_cell H.exists_tet (hoff.trans H.agreesOff)
    (fun q hq h => H.pointWeight_of_end subset_rfl hq (hends q hq h) h)
    (fun q hq => by rw [H.carrier_eq, hout q hq])
    fun q hq x hx hxq => by
      refine ⟨fun hqc => hto q hq (H.carrier_eq ▸ hqc) x hx ?_, fun hxc => ?_⟩
      · rwa [← H.weight_carrier q (H.carrier_eq ▸ hqc)]
      · obtain ⟨q', hq', hqc, hxq'⟩ := hfrom x hx hxc
        rw [hxq, ← H.weight_carrier q' hqc] at hxq'
        rw [H.carrier_eq, H.injOn hq hq' (eq_of_starWeight_eq hy0 hy1 hm
          (fun c => (pointWeight_mem_Icc _ _ c).1) (fun c => (pointWeight_mem_Icc _ _ c).1)
          (hend q hq) (hend q' hq') hxq')]
        exact hqc
  exact ⟨Y, hZ.trans _ _ _ (.rel _ _ (hiso _ _ hY)), hst⟩

include hiso hflip hy2 hy3 hy0 hy1 hn hinj hm in
/-- From the first stage with the link rerouted through the new vertex, the starring is
reached. -/
theorem exists_starring_of_touch
    (H : Recut X (ringSet X.quasiRegular φ₀) (ringName X.quasiRegular φ₀ m)
      (keptFaces (ringLength φ₀)) (stageCells (ringLength φ₀) 0) Z)
    (he : edgeOf X.tri φ₀.1 (φ₀.2 0) (φ₀.2 1) ∈ X.linkEdges) {c : Z.Touch}
    (ht : c.tet ∈ cellsIn Z.quasiRegular (ringSet X.quasiRegular φ₀))
    (ha : cornerPoint Z.quasiRegular c.tet c.fst = cornerPoint X.quasiRegular φ₀.1 (φ₀.2 0))
    (hc : c.point = m)
    (hb : cornerPoint Z.quasiRegular c.tet c.snd = cornerPoint X.quasiRegular φ₀.1 (φ₀.2 1)) :
    ∃ Y, EqvGen r c.reroute Y ∧ X.IsStarring (flagPoint X.quasiRegular φ₀ y) Y := by
  classical
  set R := ringSet X.quasiRegular φ₀ with hR
  set a := cornerPoint X.quasiRegular φ₀.1 (φ₀.2 0) with hadef
  set b := cornerPoint X.quasiRegular φ₀.1 (φ₀.2 1) with hbdef
  have hab : a ≠ b :=
    (cornerPoint_injective X.quasiRegular φ₀.1).ne (φ₀.2.injective.ne (by decide))
  have hedge : ∀ {i j : Fin 4}, i ≠ j → ∀ {q},
      q ∈ Z.tri.edgeSet (edgeOf Z.tri c.tet i j) → ∃ z : stdSimplex ℝ (Fin 4),
        (∀ k, k ≠ i → k ≠ j → z.1 k = 0) ∧ tetMap Z.quasiRegular c.tet z = q := by
    intro i j hij q hq
    rw [edgeSet_edgeOf Z.quasiRegular.1 hij] at hq
    exact hq
  have hmemR : ∀ {i j : Fin 4}, i ≠ j → ∀ {q},
      q ∈ Z.tri.edgeSet (edgeOf Z.tri c.tet i j) → q ∈ R := fun hij q hq => by
    obtain ⟨z, -, rfl⟩ := hedge hij hq
    exact H.isRegion.tetMap_mem ht z
  -- a point outside the changed edges is on both links or on neither
  have hrest : ∀ e ∈ Z.linkEdges \ {c.oldEdge}, Z.tri.edgeSet e ⊆ c.reroute.carrier := fun e he' =>
    by rw [Touch.carrier_reroute]
       exact fun q hq => Or.inr (Or.inr (Set.mem_biUnion he' hq))
  have hsplit : ∀ q ∈ Z.carrier, q ∈ c.reroute.carrier ∨ q ∈ Z.tri.edgeSet c.oldEdge := fun q hq =>
    by obtain ⟨e, he', hqe⟩ := Set.mem_iUnion₂.1 hq
       by_cases h : e = c.oldEdge
       · exact Or.inr (h ▸ hqe)
       · exact Or.inl (hrest e ⟨he', h⟩ hqe)
  have hnew : ∀ q ∈ c.reroute.carrier,
      (q ∈ Z.tri.edgeSet c.fstEdge ∨ q ∈ Z.tri.edgeSet c.sndEdge) ∨ q ∈ Z.carrier := fun q hq => by
    rw [Touch.carrier_reroute] at hq
    rcases hq with h | h | h
    · exact Or.inl (Or.inl h)
    · exact Or.inl (Or.inr h)
    · obtain ⟨e, he', hqe⟩ := Set.mem_iUnion₂.1 h
      exact Or.inr (Set.mem_biUnion he'.1 hqe)
  have hsame : ∀ q ∈ Z.carrier, starWeight X.quasiRegular φ₀ m y (pointWeight Z.quasiRegular q) =
      pointWeight X.quasiRegular q := fun q hq => by
    rw [H.weight_carrier q (H.carrier_eq ▸ hq),
      starWeight_of_eq_zero (pointWeight_eq_zero_of_forall_ne hm q)]
  refine exists_starring_of_start hiso hflip hy2 hy3 hy0 hy1 hn hinj hm (Z₀ := c.reroute)
    (Recut.refl H.isRegion H.injOn H.exists_cell H.exists_tet) H.agreesOff H.pointWeight_middle
    (fun q hq h => H.pointWeight_of_end (Finset.subset_insert _ _) hq rfl h) ?_
    (fun q hq => ?_) (fun q hqR hq x hx hxq => ?_) fun x hxR hx => ?_
  · rw [← tetMap_edgeMiddle_eq (Recut.refl H.isRegion H.injOn H.exists_cell H.exists_tet)
      H.pointWeight_middle ht ha hb c.fst_ne_snd]
    intro h
    rcases (mem_carrier_iff_of_inside c.reroute c.fst_ne_snd
      (edgeMiddle_ne_zero_iff c.fst_ne_snd)).1 h with e | e | ⟨-, e⟩
    · exact c.fstEdge_notMem (e ▸ c.mem)
    · exact c.sndEdge_notMem (e ▸ c.mem)
    · exact e rfl
  · rw [← H.carrier_eq]
    refine ⟨fun h => (hnew q h).resolve_left fun e => hq ?_,
      fun h => (hsplit q h).resolve_right fun e => hq (hmemR c.fst_ne_snd e)⟩
    exact e.elim (hmemR c.fst_ne_mid) (hmemR c.snd_ne_mid.symm)
  · change pointWeight X.quasiRegular x =
      starWeight X.quasiRegular φ₀ m y (pointWeight Z.quasiRegular q) at hxq
    rcases hnew q hq with h | h
    · refine mem_carrier_of_pointWeight he hx fun d hda hdb => ?_
      rw [hxq, starWeight, ← hadef, ← hbdef, if_neg hda, if_neg hdb, add_zero, mul_zero, add_zero]
      split_ifs with hdm
      · rfl
      change d ≠ m at hdm
      rcases h with h | h
      · obtain ⟨z, hz, rfl⟩ := hedge c.fst_ne_mid h
        exact pointWeight_tetMap_of_pair _ hz (ha ▸ hda) (hc.symm ▸ hdm : d ≠ c.point)
      · obtain ⟨z, hz, rfl⟩ := hedge c.snd_ne_mid.symm h
        exact pointWeight_tetMap_of_pair _ hz (hc.symm ▸ hdm : d ≠ c.point) (hb ▸ hdb)
    · rw [hsame q h] at hxq
      rw [injOn_pointWeight_ringSet X.quasiRegular hn hinj hx hqR hxq, ← H.carrier_eq]
      exact h
  · have hxZ : x ∈ Z.carrier := H.carrier_eq.symm ▸ hx
    rcases hsplit x hxZ with h | h
    · exact ⟨x, hxR, h, (hsame x hxZ).symm⟩
    obtain ⟨z, hz, rfl⟩ := hedge c.fst_ne_snd h
    have hsum : z.1 c.fst + z.1 c.snd = 1 := by
      rw [← z.2.2]
      exact (Fintype.sum_eq_add _ _ c.fst_ne_snd fun k hk => hz k hk.1 hk.2).symm
    -- a point of the new edges with the weights of the point after starring
    suffices h : ∃ z' : stdSimplex ℝ (Fin 4),
        tetMap Z.quasiRegular c.tet z' ∈ c.reroute.carrier ∧
          (∀ k, k ≠ c.fst → k ≠ c.mid → k ≠ c.snd → z'.1 k = 0) ∧
            z.1 c.fst = z'.1 c.fst + z'.1 c.mid * y.1 0 ∧
              z.1 c.snd = z'.1 c.snd + z'.1 c.mid * y.1 1 by
      obtain ⟨z', hz'c, hz', e₀, e₁⟩ := h
      refine ⟨_, H.isRegion.tetMap_mem ht z', hz'c, ?_⟩
      rw [← H.weight_carrier _ hx]
      show pointWeight Z.quasiRegular _ =
        starWeight X.quasiRegular φ₀ m y (pointWeight Z.quasiRegular _)
      have hval : ∀ (u : stdSimplex ℝ (Fin 4)),
          pointWeight Z.quasiRegular (tetMap Z.quasiRegular c.tet u) a = u.1 c.fst ∧
          pointWeight Z.quasiRegular (tetMap Z.quasiRegular c.tet u) b = u.1 c.snd ∧
          pointWeight Z.quasiRegular (tetMap Z.quasiRegular c.tet u) m = u.1 c.mid := fun u =>
        ⟨ha ▸ pointWeight_tetMap_cornerPoint _ _ u c.fst,
          hb ▸ pointWeight_tetMap_cornerPoint _ _ u c.snd,
          hc ▸ pointWeight_tetMap_cornerPoint _ _ u c.mid⟩
      have hne : a ≠ m ∧ b ≠ m := ⟨hm _ _, hm _ _⟩
      funext d
      rw [starWeight, ← hadef, ← hbdef, (hval z').2.2]
      rcases eq_or_ne d m with rfl | hdm
      · simp [(hval z).2.2, hne.1.symm, hne.2.symm, hz _ c.fst_ne_mid.symm c.snd_ne_mid.symm]
      rcases eq_or_ne d a with rfl | hda
      · simp [(hval z).1, (hval z').1, hne.1, hab, e₀]
      rcases eq_or_ne d b with rfl | hdb
      · simp [(hval z).2.1, (hval z').2.1, hne.2, hab.symm, e₁]
      rw [if_neg hdm, if_neg hda, if_neg hdb, add_zero, mul_zero, add_zero,
        pointWeight_tetMap_of_pair _ hz (ha ▸ hda) (hb ▸ hdb)]
      symm
      by_cases hd : ∃ k, cornerPoint Z.quasiRegular c.tet k = d
      · obtain ⟨k, rfl⟩ := hd
        rw [pointWeight_tetMap_cornerPoint]
        exact hz' k (fun e => hda (e ▸ ha)) (fun e => hdm (e ▸ hc)) fun e => hdb (e ▸ hb)
      · exact pointWeight_tetMap_of_ne _ (fun k e => hd ⟨k, e⟩) _
    have hy := sum_four y
    rw [hy2, hy3, add_zero, add_zero] at hy
    have hon : ∀ {i j : Fin 4} (z' : stdSimplex ℝ (Fin 4)), i ≠ j →
        (∀ k, k ≠ i → k ≠ j → z'.1 k = 0) →
          tetMap Z.quasiRegular c.tet z' ∈ Z.tri.edgeSet (edgeOf Z.tri c.tet i j) :=
      fun z' hij h' => by
        rw [edgeSet_edgeOf Z.quasiRegular.1 hij]
        exact ⟨z', h', rfl⟩
    rcases le_total (y.1 0) (z.1 c.fst) with hle | hle
    · obtain ⟨z', h₀, hm', h₁, h'⟩ := exists_point_of_three c.fst_ne_mid c.fst_ne_snd
        c.snd_ne_mid.symm (α := 1 - z.1 c.snd / y.1 1) (β := z.1 c.snd / y.1 1) (γ := 0)
        (by rw [sub_nonneg, div_le_one hy1]; linarith) (div_nonneg (z.2.1 _) hy1.le) le_rfl
        (by ring)
      refine ⟨z', ?_, h', ?_, ?_⟩
      · rw [Touch.carrier_reroute]
        refine Or.inl (hon z' c.fst_ne_mid fun k hk hk' => ?_)
        by_cases e : k = c.snd
        exacts [e ▸ h₁, h' k hk hk' e]
      · rw [h₀, hm', show y.1 0 = 1 - y.1 1 by linarith]
        field_simp
        nlinarith
      · rw [h₁, hm', zero_add, div_mul_cancel₀ _ hy1.ne']
    · obtain ⟨z', h₀, hm', h₁, h'⟩ := exists_point_of_three c.fst_ne_mid c.fst_ne_snd
        c.snd_ne_mid.symm (α := 0) (β := z.1 c.fst / y.1 0) (γ := 1 - z.1 c.fst / y.1 0)
        le_rfl (div_nonneg (z.2.1 _) hy0.le) (by rw [sub_nonneg, div_le_one hy0]; linarith)
        (by ring)
      refine ⟨z', ?_, h', ?_, ?_⟩
      · rw [Touch.carrier_reroute]
        refine Or.inr (Or.inl (hon z' c.snd_ne_mid.symm fun k hk hk' => ?_))
        by_cases e : k = c.fst
        exacts [e ▸ h₀, h' k e hk hk']
      · rw [h₀, hm', zero_add, div_mul_cancel₀ _ hy0.ne']
      · rw [h₁, hm', show y.1 1 = 1 - y.1 0 by linarith]
        field_simp
        nlinarith

include hiso hflip hy2 hy3 hy0 hy1 hn hinj hm in
/-- From the first stage, the starring is reached if the edge is not in the link. -/
theorem exists_starring_of_notMem
    (H : Recut X (ringSet X.quasiRegular φ₀) (ringName X.quasiRegular φ₀ m)
      (keptFaces (ringLength φ₀)) (stageCells (ringLength φ₀) 0) Z)
    (he : edgeOf X.tri φ₀.1 (φ₀.2 0) (φ₀.2 1) ∉ X.linkEdges) :
    ∃ Y, EqvGen r Z Y ∧ X.IsStarring (flagPoint X.quasiRegular φ₀ y) Y := by
  have hsame : ∀ q ∈ X.carrier, starWeight X.quasiRegular φ₀ m y (pointWeight Z.quasiRegular q) =
      pointWeight X.quasiRegular q := fun q hq => by
    rw [H.weight_carrier q hq, starWeight_of_eq_zero (pointWeight_eq_zero_of_forall_ne hm q)]
  refine exists_starring_of_start hiso hflip hy2 hy3 hy0 hy1 hn hinj hm
    (Recut.refl H.isRegion H.injOn H.exists_cell H.exists_tet) H.agreesOff H.pointWeight_middle
    (fun q hq h => H.pointWeight_of_end (Finset.subset_insert _ _) hq rfl h)
    (by rw [H.carrier_eq]; exact mt middle_mem_carrier_iff.1 he)
    (fun q _ => by rw [H.carrier_eq])
    (fun q hqR hq x hx hxq => ?_) fun x hxR hx => ⟨x, hxR, H.carrier_eq.symm ▸ hx,
      (hsame x hx).symm⟩
  rw [H.carrier_eq] at hq
  rw [hsame q hq] at hxq
  rwa [injOn_pointWeight_ringSet X.quasiRegular hn hinj hx hqR hxq]

include hiso hflip in
/-- **Starring an edge.** An edge with an embedded ring of at least three tetrahedra is starred at
a point inside it by 1–4, 2–3 and 3–2 moves, isotopies and, if it is in the link, rerouting the
link through the new vertex of a 1–4 move. -/
theorem exists_isStarring_flagPoint
    (hadd : ∀ {A : LinkedTriangulation M} {P : Finset (Fin 5)} (s : A.FlipSite P)
      (ord : ↥Pᶜ → Perm (Fin 4)), P.card = 1 → r A (s.flip ord))
    (hred : ∀ {A : LinkedTriangulation M} {P : Finset (Fin 5)} (s : A.FlipSite P)
      (ord : ↥Pᶜ → Perm (Fin 4)), P.card = 1 → ∀ c : (s.flip ord).Touch, c.point = s.centre →
        EqvGen r A c.reroute)
    (X : LinkedTriangulation M) (φ : X.tri.Tet × Perm (Fin 4)) (y : stdSimplex ℝ (Fin 4))
    (hy2 : y.1 2 = 0) (hy3 : y.1 3 = 0) (hy0 : 0 < y.1 0) (hy1 : 0 < y.1 1)
    (hn : 3 ≤ ringLength φ)
    (hinj : Set.InjOn (ringVertex X.quasiRegular φ) (Set.Iio (ringLength φ))) :
    ∃ Y, EqvGen r X Y ∧ X.IsStarring (flagPoint X.quasiRegular φ y) Y := by
  obtain ⟨t, π, hm, H⟩ := exists_firstState hn hinj
  by_cases he : edgeOf X.tri φ.1 (φ.2 0) (φ.2 1) ∈ X.linkEdges
  · obtain ⟨c, ht, ha, hc, hb⟩ := exists_touch hn hm H
      (((X.centreSite t π).isFree_flip_iff_or_centre _ (by decide) _).2 (Or.inr rfl)) he
    obtain ⟨Y, hY, hst⟩ :=
      exists_starring_of_touch hiso hflip hy2 hy3 hy0 hy1 hn hinj hm H he ht ha hc hb
    exact ⟨Y, (hred _ _ (by decide) c hc).trans _ _ _ hY, hst⟩
  · obtain ⟨Y, hY, hst⟩ := exists_starring_of_notMem hiso hflip hy2 hy3 hy0 hy1 hn hinj hm H he
    exact ⟨Y, (EqvGen.rel _ _ (hadd _ _ (by decide))).trans _ _ _ hY, hst⟩

end LinkedTriangulation

end SpineCalculus

end
