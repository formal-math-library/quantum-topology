import Canon.Other.Proofs.Lemmas.Knot.Tangle.ColourTrace
import Canon.Other.Proofs.Lemmas.Knot.Tangle.LabelledNumbering
import Canon.Other.Proofs.Lemmas.Knot.Tangle.RealisationColours
import Canon.Other.Proofs.Lemmas.Knot.Tangle.RealisationLines

/-!
# Labels drawn connected are those of the components

If every label of a closed diagram without coupons occurs and what is drawn in each label is
connected, a colouring of the same shape is constant on each label: the points drawn in one pair
of a label and a colour form a closed set, and a point is drawn in one pair only. So the labels
are those of the components.

## Main results

* `Canon.SlicedTangle.isComponentLabelled_of_isConnected`
-/

noncomputable section

open Set

namespace Canon.SlicedTangle

universe u u'

variable {κ : Type u} {κ' : Type u'}

private def noBox (f : κ → κ') {s t : List (TangleEnd κ)} (box : NoCoupon κ s t) :
    NoCoupon κ' (s.map (Prod.map f _root_.id)) (t.map (Prod.map f _root_.id)) :=
  nomatch box

private theorem mapColours_eq_colourStrands (f : κ → κ') (x : Slice κ (NoCoupon κ)) :
    x.mapColours f (noBox f) = x.colourStrands f := by
  obtain ⟨l, g, r⟩ := x
  cases g with
  | coupon box => exact nomatch box
  | _ => rfl

private theorem exists_piece_colour {x : Slice κ (NoCoupon κ)} (k : ℕ) {e : TangleEnd κ}
    (he : e ∈ x.src ++ x.tgt) : ∃ γ ∈ x.pieces k, γ.1 = e.1 := by
  obtain ⟨l, g, r⟩ := x
  have side : ∀ {s : List (TangleEnd κ)} {φ : ℕ → ℝ → EuclideanSpace ℝ (Fin 3)}, e ∈ s →
      ∃ γ ∈ s.mapIdx (fun j a => orientPiece a (φ j)), γ.1 = e.1 := fun {s φ} h => by
    obtain ⟨j, hj, rfl⟩ := List.getElem_of_mem h
    exact ⟨_, List.mem_mapIdx.2 ⟨j, hj, rfl⟩, rfl⟩
  have mid : e ∈ g.src ++ g.tgt → ∃ γ ∈ g.pieces (k : ℝ) l.length, γ.1 = e.1 := fun h => by
    suffices e.1 ∈ (g.pieces (k : ℝ) l.length).map Prod.fst from List.mem_map.1 this
    cases g with
    | coupon box => exact nomatch box
    | _ =>
      simp [Generator.src, Generator.tgt, Generator.pieces, orientPiece, TangleEnd.flip] at h ⊢
      rcases h with rfl | rfl | rfl | rfl <;> simp
  simp only [Slice.src, Slice.tgt, List.mem_append] at he mid
  rcases he with (h | h | h) | (h | h | h)
  · exact (side h).imp fun γ hγ => ⟨List.mem_append_left _ (List.mem_append_left _ hγ.1), hγ.2⟩
  · exact (mid (.inl h)).imp fun γ hγ =>
      ⟨List.mem_append_left _ (List.mem_append_right _ hγ.1), hγ.2⟩
  · exact (side h).imp fun γ hγ => ⟨List.mem_append_right _ hγ.1, hγ.2⟩
  · exact (side h).imp fun γ hγ => ⟨List.mem_append_left _ (List.mem_append_left _ hγ.1), hγ.2⟩
  · exact (mid (.inr h)).imp fun γ hγ =>
      ⟨List.mem_append_left _ (List.mem_append_right _ hγ.1), hγ.2⟩
  · exact (side h).imp fun γ hγ => ⟨List.mem_append_right _ hγ.1, hγ.2⟩

/-- If every label of a closed diagram occurs and the points drawn in each label form a connected
set, the labels are those of the components. -/
theorem isComponentLabelled_of_isConnected {m : ℕ}
    (d : SlicedTangle (Fin m) (NoCoupon (Fin m)) [] [])
    (hocc : ∀ i, ∃ x ∈ d.slices, ∃ a ∈ x.src ++ x.tgt, a.1 = i)
    (hconn : ∀ i, IsConnected {p | ∃ v, (i, p, v) ∈ d.drawnStrands}) :
    d.IsComponentLabelled := by
  classical
  refine isComponentLabelled_of_colourings d hocc fun {α} _ v hv hrec => ?_
  obtain ⟨u, hfst, hsnd⟩ := exists_pairedWord hrec.symm
  let D : SlicedTangle (Fin m × α) (NoCoupon (Fin m × α)) [] [] :=
    ⟨u, isPath_of_pairs (s := []) (t := []) (hfst ▸ d.isPath) (hsnd ▸ hv)⟩
  obtain ⟨w, hw⟩ := d
  obtain rfl : recolour Prod.fst u = w := hfst
  have hdrawn : drawnStrands (⟨recolour Prod.fst u, hw⟩ : SlicedTangle (Fin m) (NoCoupon (Fin m))
      [] []) = Prod.map Prod.fst _root_.id '' D.drawnStrands := by
    rw [← drawnStrands_mapColours (d := D) Prod.fst (noBox Prod.fst)]
    congr 1
    simp only [mapColours, recolour, D]
    congr 1
    exact List.map_congr_left fun x _ => (mapColours_eq_colourStrands _ x).symm
  -- the points drawn in one pair
  let K : Fin m × α → Set (EuclideanSpace ℝ (Fin 3)) := fun a =>
      {p | ∃ w, (a, p, w) ∈ D.drawnStrands}
  have hclosed : ∀ S : Set (Fin m × α), IsClosed (⋃ a ∈ S, K a) := fun S => by
    have e : (⋃ a ∈ S, K a) = ⋃ γ ∈ {γ | γ ∈ D.pieces ∧ γ.1 ∈ S}, γ.2 '' Icc 0 1 := by
      ext p
      simp only [K, drawnStrands, mem_iUnion, mem_ofPred_eq, mem_image, Prod.mk.injEq, exists_prop]
      constructor
      · rintro ⟨a, ha, w, γ, hγ, t, ht, e₁, e₂, -⟩
        exact ⟨γ, ⟨hγ, e₁ ▸ ha⟩, t, ht, e₂.symm⟩
      · rintro ⟨γ, ⟨hγ, hS⟩, t, ht, rfl⟩
        exact ⟨γ.1, hS, _, γ, hγ, t, ht, rfl, rfl, rfl⟩
    rw [e]
    have hfin : {γ | γ ∈ D.pieces ∧ γ.1 ∈ S}.Finite :=
      D.pieces.finite_toSet.subset fun γ h => h.1
    refine hfin.isClosed_biUnion fun γ hγ => (isCompact_Icc.image_of_continuousOn fun t ht =>
        ?_).isClosed
    refine (differentiableAt_of_deriv_ne_zero fun e => ?_).continuousAt.continuousWithinAt
    exact (velocity_of_mem_pieces hγ.1 t ht).1 (by
      ext j; fin_cases j <;> simp [e, planeFraming])
  have hdisj : ∀ {a b p}, p ∈ K a → p ∈ K b → a = b := by
    rintro a b p ⟨w, hw⟩ ⟨w', hw'⟩
    exact colour_eq_of_point_eq hw hw' rfl
  have hone : ∀ i a b, (K (i, a)).Nonempty → (K (i, b)).Nonempty → a = b := by
    rintro i a b ⟨p, hp⟩ ⟨q, hq⟩
    have hmem : ∀ {c x}, x ∈ K (i, c) → x ∈ {p | ∃ v, (i, p, v) ∈
        (⟨recolour Prod.fst u, hw⟩ : SlicedTangle (Fin m) (NoCoupon (Fin m)) [] []).drawnStrands} :=
      fun {c x} ⟨w, hw⟩ => ⟨w, hdrawn ▸ ⟨_, hw, rfl⟩⟩
    have hpre := (hconn i).isPreconnected
    rcases isPreconnected_iff_subset_of_disjoint_closed.1 hpre
        (⋃ c ∈ ({(i, a)} : Set (Fin m × α)), K c)
        (⋃ c ∈ ({(i, a)} : Set (Fin m × α))ᶜ, K c) (hclosed _) (hclosed _) (fun x ⟨w, hw⟩ => by
          rw [hdrawn] at hw
          obtain ⟨⟨⟨j, c⟩, y, z⟩, hy, e⟩ := hw
          simp only [Prod.map, _root_.id, Prod.mk.injEq] at e
          obtain ⟨rfl, rfl, rfl⟩ := e
          by_cases hc : c = a
          · exact .inl (mem_biUnion rfl (hc ▸ ⟨_, hy⟩))
          · exact .inr (mem_biUnion (x := (j, c)) (by simp [hc]) ⟨_, hy⟩))
        (eq_empty_iff_forall_notMem.2 fun x ⟨_, h₁, h₂⟩ => by
          obtain ⟨c, hc, hx⟩ := mem_iUnion₂.1 h₁
          obtain ⟨c', hc', hx'⟩ := mem_iUnion₂.1 h₂
          exact hc' ((hdisj hx' hx).trans hc)) with h | h
    · obtain ⟨c, hc, hx⟩ := mem_iUnion₂.1 (h (hmem hq))
      exact (congrArg Prod.snd ((hdisj hq hx).trans hc)).symm
    · obtain ⟨c, hc, hx⟩ := mem_iUnion₂.1 (h (hmem hp))
      exact absurd (hdisj hx hp) hc
  let g : Fin m → α := fun i => Classical.epsilon fun a => (K (i, a)).Nonempty
  refine ⟨g, fun x hx e he => ?_⟩
  rw [← hsnd] at hx
  obtain ⟨z, hz, rfl⟩ := List.mem_map.1 hx
  rw [Slice.src_colourStrands, Slice.tgt_colourStrands, ← List.map_append] at he
  obtain ⟨f, hf, rfl⟩ := List.mem_map.1 he
  obtain ⟨k, hk, rfl⟩ := List.getElem_of_mem hz
  obtain ⟨γ, hγ, hγ'⟩ := exists_piece_colour k hf
  have hne : (K f.1).Nonempty := by
    refine ⟨γ.2 0, directionOf (deriv γ.2 0), γ, ?_, 0, left_mem_Icc.2 zero_le_one,
      by rw [hγ']⟩
    rw [pieces_of_closed]
    exact List.mem_flatten.2 ⟨_, List.mem_mapIdx.2 ⟨k, hk, rfl⟩, hγ⟩
  exact ⟨f.1.1, hone _ _ _
    (Classical.epsilon_spec (p := fun a => (K (f.1.1, a)).Nonempty) ⟨f.1.2, hne⟩) hne⟩

end Canon.SlicedTangle
