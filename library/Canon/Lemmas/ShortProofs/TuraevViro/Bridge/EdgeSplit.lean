/-
An edge of a cell decomposition split at a new vertex joined to the two opposite corners.
-/
import Canon.Lemmas.CombinatorialMap.MoveExistence
import Canon.Lemmas.ShortProofs.TuraevViro.Bridge.FixedNets

/-!
# Splitting an edge between two triangles

A cell decomposition with an edge split at a new vertex, which is joined to the two opposite
corners of the 2-cells beside the edge, becomes the old one by erasing the two new chords and then
the new vertex.  So the extended surfaces of the two decompositions have isomorphic spaces of
fixed graphs.

## Main results

* `ShortProofs.TuraevViroExtended.IsEdgeSplit`: the relation between the two decompositions.
* `ShortProofs.TuraevViroExtended.IsEdgeSplit.nonempty_fixedNets_equiv`: the isomorphism.
-/

open CategoryTheory MonoidalCategory TensorCat StringNet

universe w v u t

noncomputable section

namespace ShortProofs.TuraevViroExtended

section Rot

variable {D V E F D' V' E' F' : Type t} [Finite D] [Finite D']
  {M : CombinatorialMapB D V E F} {M' : CombinatorialMapB D' V' E' F'} {ι : D' → D} {d : D}

/-- When the next dart around a vertex is kept, it stays the next one. -/
theorem rot_eq_of_rot (h : M.IsEdgeErasure M' ι d) {x y : D'} (hxy : M.rot (ι x) = ι y) :
    M'.rot x = y := by
  obtain ⟨n, hn, hm⟩ := h.rot_apply x
  rcases Nat.eq_zero_or_pos n with rfl | hpos
  · exact h.injective (hn.trans hxy)
  · rcases (show M.rot^[0 + 1] (ι x) ∈ ({d, M.flip d} : Set D) from hm 0 hpos) with h1 | h1
    · exact absurd (hxy.symm.trans h1) (h.ne_left y)
    · exact absurd (hxy.symm.trans h1) (h.ne_right y)

/-- An erased dart between two kept darts around a vertex is left out. -/
theorem rot_eq_of_rot_rot (h : M.IsEdgeErasure M' ι d) {x y : D'}
    (hx : M.rot (ι x) = d ∨ M.rot (ι x) = M.flip d) (hxy : M.rot (M.rot (ι x)) = ι y) :
    M'.rot x = y := by
  obtain ⟨n, hn, hm⟩ := h.rot_apply x
  match n with
  | 0 =>
    rcases hx with hx | hx
    · exact absurd (hn.trans hx) (h.ne_left _)
    · exact absurd (hn.trans hx) (h.ne_right _)
  | 1 => exact h.injective (hn.trans hxy)
  | n + 2 =>
    rcases (show M.rot^[1 + 1] (ι x) ∈ ({d, M.flip d} : Set D) from hm 1 (by omega)) with h1 | h1
    · exact absurd (hxy.symm.trans h1) (h.ne_left y)
    · exact absurd (hxy.symm.trans h1) (h.ne_right y)

end Rot

variable {D V E F D₁ V₁ E₁ F₁ : Type t} [Finite D] [Finite D₁]
  {M : CombinatorialMapB D V E F} {M₁ : CombinatorialMapB D₁ V₁ E₁ F₁}
  {φ : D → D₁} {u : D} {p q : D₁}

/-- The map `M₁` is `M` with the edge of `u` split at a new vertex, at which start the two halves
of the edge and the chords `p` and `q` to the opposite corners; `φ` sends a dart to the dart
that starts at the same end. -/
structure IsEdgeSplit (M : CombinatorialMapB D V E F) (M₁ : CombinatorialMapB D₁ V₁ E₁ F₁)
    (φ : D → D₁) (u : D) (p q : D₁) : Prop where
  injective : Function.Injective φ
  range_eq : Set.range φ = {M₁.flip (φ u), M₁.flip (φ (M.flip u)), p, q, M₁.flip p, M₁.flip q}ᶜ
  rot_fst : M₁.rot (M₁.flip (φ u)) = q
  rot_q : M₁.rot q = M₁.flip (φ (M.flip u))
  rot_snd : M₁.rot (M₁.flip (φ (M.flip u))) = p
  rot_p : M₁.rot p = M₁.flip (φ u)
  rot_apply : ∀ z, M₁.rot (φ z) = φ (M.rot z) ∨
    (M₁.rot (φ z) = M₁.flip p ∧ M₁.rot (M₁.flip p) = φ (M.rot z)) ∨
    (M₁.rot (φ z) = M₁.flip q ∧ M₁.rot (M₁.flip q) = φ (M.rot z))
  flip_apply : ∀ z, z ≠ u → z ≠ M.flip u → M₁.flip (φ z) = φ (M.flip z)
  vert_ne_p : M₁.vert p ≠ M₁.vert (M₁.flip p)
  vert_ne_q : M₁.vert q ≠ M₁.vert (M₁.flip q)
  face_ne_p : M₁.face p ≠ M₁.face (M₁.flip p)
  face_ne_q : M₁.face q ≠ M₁.face (M₁.flip q)
  face_q : M₁.face q ≠ M₁.face p ∧ M₁.face q ≠ M₁.face (M₁.flip p)
  exists_face : ∀ f, ∃ z, M₁.face (φ z) = f

variable (k : Type w) [Field k] [IsAlgClosed k] {C : Type u} [Category.{v} C] [Preadditive C]
  [Linear k C] [MonoidalCategory C] [MonoidalPreadditive C] [MonoidalLinear k C]
  [RigidCategory C] [PivotalCategoryB C] [IsSpherical C] [IsFusion k C]

/-- **Splitting an edge does not change the space of fixed graphs.**  The two 2-cells at each
chord are ordinary, every other 2-cell keeps its colour, and every disc its first side. -/
theorem IsEdgeSplit.nonempty_fixedNets_equiv (h : IsEdgeSplit M M₁ φ u p q)
    (hdim : PivotalCategoryB.categoryDim k (fun i : SimpleClass C => i.out) ≠ 0)
    (o : Orientation M) (o₁ : Orientation M₁) (base : {b : F → D // ∀ f, M.face (b f) = f})
    (base₁ : {b : F₁ → D₁ // ∀ f, M₁.face (b f) = f})
    (Y : F → Option (Center C)) (Y₁ : F₁ → Option (Center C))
    (hY : ∀ z, Y₁ (M₁.face (φ z)) = Y (M.face z))
    (hp : Y₁ (M₁.face p) = none) (hq : Y₁ (M₁.face q) = none)
    (hbase : ∀ z, Y (M.face z) ≠ none → base₁.1 (M₁.face (φ z)) = φ (base.1 (M.face z))) :
    Nonempty (fixedNets k M₁ o₁ base₁.1 Y₁ ≃ₗ[k] fixedNets k M o base.1 Y) := by
  classical
  -- the six new darts are no old darts
  have hnew : ∀ z, φ z ≠ M₁.flip (φ u) ∧ φ z ≠ M₁.flip (φ (M.flip u)) ∧ φ z ≠ p ∧ φ z ≠ q ∧
      φ z ≠ M₁.flip p ∧ φ z ≠ M₁.flip q := fun z => by
    have hz : φ z ∈ Set.range φ := ⟨z, rfl⟩
    rw [h.range_eq] at hz
    simpa using hz
  -- the chords are erased
  obtain ⟨Da, Va, Ea, Fa, _, Ma, ιa, ha⟩ := M₁.exists_isEdgeErasure h.vert_ne_p h.face_ne_p
  have hqp : q ≠ p := fun e => h.face_q.1 (by rw [e])
  have hqp' : q ≠ M₁.flip p := fun e => h.face_q.2 (by rw [e])
  obtain ⟨qa, hqa⟩ := ha.exists_eq hqp hqp'
  have hfqa : ιa (Ma.flip qa) = M₁.flip q := by rw [ha.flip_apply, hqa]
  have hva : Ma.vert qa ≠ Ma.vert (Ma.flip qa) := fun e =>
    h.vert_ne_q (by rw [← hqa, ← ha.flip_apply]; exact (ha.vert_eq_iff _ _).1 e)
  have hfa : Ma.face qa ≠ Ma.face (Ma.flip qa) := fun e => by
    rcases (ha.face_eq_iff _ _).1 e with e1 | ⟨e1, -⟩
    · exact h.face_ne_q (by rwa [hqa, hfqa] at e1)
    · rw [hqa] at e1
      exact e1.elim (fun e2 => h.face_q.1 e2.symm) fun e2 => h.face_q.2 e2.symm
  obtain ⟨Db, Vb, Eb, Fb, _, Mb, ιb, hb⟩ := Ma.exists_isEdgeErasure hva hfa
  let ι₂ : Db → D₁ := fun x => ιa (ιb x)
  have hι₂ : Function.Injective ι₂ := ha.injective.comp hb.injective
  have hι₂n : ∀ x, ι₂ x ≠ p ∧ ι₂ x ≠ q ∧ ι₂ x ≠ M₁.flip p ∧ ι₂ x ≠ M₁.flip q := fun x =>
    ⟨ha.ne_left _, fun e => hb.ne_left x (ha.injective (e.trans hqa.symm)), ha.ne_right _,
      fun e => hb.ne_right x (ha.injective (e.trans hfqa.symm))⟩
  have hι₂r : ∀ y, y ≠ p → y ≠ q → y ≠ M₁.flip p → y ≠ M₁.flip q → ∃ x, ι₂ x = y := by
    intro y h1 h2 h3 h4
    obtain ⟨a, rfl⟩ := ha.exists_eq h1 h3
    obtain ⟨b, rfl⟩ := hb.exists_eq (y := a) (fun e => h2 (by rw [e, hqa]))
      fun e => h4 (by rw [e, hfqa])
    exact ⟨b, rfl⟩
  have hflip : ∀ x, ι₂ (Mb.flip x) = M₁.flip (ι₂ x) := fun x => by
    simp only [ι₂, hb.flip_apply, ha.flip_apply]
  choose ψ hψ using fun z =>
    hι₂r (φ z) (hnew z).2.2.1 (hnew z).2.2.2.1 (hnew z).2.2.2.2.1 (hnew z).2.2.2.2.2
  have hsd : ∀ z, ι₂ (Mb.flip (ψ z)) = M₁.flip (φ z) := fun z => by rw [hflip, hψ]
  let a := Mb.flip (ψ u)
  let b := Mb.flip (ψ (M.flip u))
  -- the rotation that is left
  have hab : Mb.rot a = b := by
    have e1 : Ma.rot (ιb a) = qa := rot_eq_of_rot ha (by
      show M₁.rot (ι₂ a) = ιa qa
      rw [hsd, h.rot_fst, hqa])
    refine rot_eq_of_rot_rot hb (Or.inl e1) ?_
    rw [e1]
    refine rot_eq_of_rot ha ?_
    show M₁.rot (ιa qa) = ι₂ b
    rw [hqa, h.rot_q, hsd]
  have hba : Mb.rot b = a := by
    refine rot_eq_of_rot hb (rot_eq_of_rot_rot ha (Or.inl ?_) ?_)
    · show M₁.rot (ι₂ b) = p
      rw [hsd, h.rot_snd]
    · show M₁.rot (M₁.rot (ι₂ b)) = ι₂ a
      rw [hsd, h.rot_snd, h.rot_p, hsd]
  have hrot : ∀ z, ψ (M.rot z) = Mb.rot (ψ z) := fun z => by
    symm
    rcases h.rot_apply z with e | ⟨e, e'⟩ | ⟨e, e'⟩
    · refine rot_eq_of_rot hb (rot_eq_of_rot ha ?_)
      show M₁.rot (ι₂ _) = ι₂ _
      rw [hψ, hψ, e]
    · refine rot_eq_of_rot hb (rot_eq_of_rot_rot ha (Or.inr ?_) ?_)
      · show M₁.rot (ι₂ _) = M₁.flip p
        rw [hψ, e]
      · show M₁.rot (M₁.rot (ι₂ _)) = ι₂ _
        rw [hψ, e, e', hψ]
    · have e1 : Ma.rot (ιb (ψ z)) = Ma.flip qa := rot_eq_of_rot ha (by
        show M₁.rot (ι₂ _) = _
        rw [hψ, e, hfqa])
      refine rot_eq_of_rot_rot hb (Or.inr e1) ?_
      rw [e1]
      refine rot_eq_of_rot ha ?_
      show _ = ι₂ _
      rw [hfqa, e', hψ]
  -- the new vertex is erased
  have hψi : Function.Injective ψ := fun z z' e => h.injective (by rw [← hψ, ← hψ, e])
  have hv : Mb.IsVertexErasure M ψ a := by
    refine ⟨by rw [hab, hba], ?_, ?_, hψi, ?_, hrot, fun z h1 h2 => ?_, fun z hz => ?_⟩
    · rw [hab]
      exact fun e => M.flip_ne u (hψi (Mb.flip.injective e))
    · rw [hab, show Mb.flip a = ψ u from Mb.flip_flip _]
      intro e
      exact (hnew u).2.1 (by rw [← hsd, ← hψ u]; exact congrArg ι₂ e.symm)
    · ext x
      rw [hab]
      refine ⟨?_, fun hx => ?_⟩
      · rintro ⟨z, rfl⟩ (e | e)
        · exact (hnew z).1 (by rw [← hψ z, ← hsd u]; exact congrArg ι₂ e)
        · exact (hnew z).2.1 (by rw [← hψ z, ← hsd (M.flip u)]; exact congrArg ι₂ e)
      · simp only [Set.mem_compl_iff, Set.mem_insert_iff, Set.mem_singleton_iff, not_or] at hx
        have hm : ι₂ x ∈ Set.range φ := by
          rw [h.range_eq]
          simp only [Set.mem_compl_iff, Set.mem_insert_iff, Set.mem_singleton_iff, not_or]
          exact ⟨fun e => hx.1 (hι₂ (e.trans (hsd u).symm)),
            fun e => hx.2 (hι₂ (e.trans (hsd (M.flip u)).symm)), (hι₂n x).1, (hι₂n x).2.1,
            (hι₂n x).2.2.1, (hι₂n x).2.2.2⟩
        obtain ⟨z, hz⟩ := hm
        exact ⟨z, hι₂ ((hψ z).trans hz)⟩
    · refine hι₂ ?_
      rw [hψ, hflip, hψ, h.flip_apply z (fun e => h1 (by rw [e]; exact (Mb.flip_flip _).symm))
        (fun e => h2 (by rw [hab, e]; exact (Mb.flip_flip _).symm))]
    · have hzu : z = u := hψi (hz.trans (Mb.flip_flip _))
      rw [hzu, hab]
      exact (Mb.flip_flip _).symm
  -- the colours
  let Yb : Fb → Option (Center C) := fun f => Y ((firstSideFace hv base.2).symm f)
  have hsymm : ∀ z, (firstSideFace hv base.2).symm (Mb.face (ψ z)) = M.face z := fun z => by
    rw [Equiv.symm_apply_eq]
    exact (hv.face_eq_iff _ _).1 (base.2 (M.face z)).symm
  have hfaceb : ∀ z, hb.faceMap (ha.faceMap (M₁.face (φ z))) = Mb.face (ψ z) := fun z => by
    rw [← hψ z]
    show hb.faceMap (ha.faceMap (M₁.face (ιa _))) = _
    rw [ha.faceMap_face, hb.faceMap_face]
  have hcol : (fun f => Yb (hb.faceMap (ha.faceMap f))) = Y₁ := funext fun f => by
    obtain ⟨z, rfl⟩ := h.exists_face f
    simp only [Yb, hfaceb, hsymm, hY]
  have hna : Yb (hb.faceMap (ha.faceMap (M₁.face p))) = none := (congrFun hcol _).trans hp
  have hnb : Yb (hb.faceMap (Ma.face qa)) = none := by
    rw [← ha.faceMap_face, hqa]
    exact (congrFun hcol _).trans hq
  -- the moves, from the old map upwards
  obtain ⟨e₀⟩ := nonempty_fixedNets_equiv_eraseVertex k hdim hv o base.2 Y
  have hface_b := face_liftBase hv base.2
  have hface_mb := face_mergedFirstSide hb hface_b
  let ob₁ := restrictOrientation ha o₁
  obtain ⟨e₁⟩ := nonempty_fixedNets_equiv_reorient k (M := Mb)
    (restrictOrientation hb ob₁) (liftOrientation hv o) (liftBase hv base.2) Yb
  obtain ⟨e₂⟩ := nonempty_fixedNets_equiv_rebase k (M := Mb) (restrictOrientation hb ob₁)
    (base := mergedFirstSide hb (liftBase hv base.2)) (base' := liftBase hv base.2) Yb
    (fun f => (hface_mb f).trans (hface_b f).symm) fun f hf => by
      rw [mergedFirstSide, if_neg fun e => hf (by rw [e, hnb])]
  obtain ⟨e₃⟩ := nonempty_fixedNets_equiv_eraseEdge k
    (eraseCompatible_split_merged hb hface_b ob₁) Yb hnb
  let ba := splitFirstSide hb (liftBase hv base.2)
  have hface_a : ∀ f, Ma.face (ba f) = f := face_splitFirstSide hb hface_b
  have hface_ma := face_mergedFirstSide ha hface_a
  obtain ⟨e₄⟩ := nonempty_fixedNets_equiv_rebase k (M := Ma) ob₁
    (base := mergedFirstSide ha ba) (base' := ba) (fun f => Yb (hb.faceMap f))
    (fun f => (hface_ma f).trans (hface_a f).symm) fun f hf => by
      rw [mergedFirstSide, if_neg fun e => hf (by rw [e]; exact hna)]
  obtain ⟨e₅⟩ := nonempty_fixedNets_equiv_eraseEdge k
    (eraseCompatible_split_merged ha hface_a o₁) (fun f => Yb (hb.faceMap f)) hna
  obtain ⟨e₆⟩ := nonempty_fixedNets_equiv_rebase k (M := M₁) o₁
    (base := base₁.1) (base' := splitFirstSide ha ba) (fun f => Yb (hb.faceMap (ha.faceMap f)))
    (fun f => (base₁.2 f).trans (face_splitFirstSide ha hface_a f).symm) fun f hf => by
      obtain ⟨z, rfl⟩ := h.exists_face f
      have hp' := fun e : M₁.face (φ z) = M₁.face p => hf (by rw [e]; exact hna)
      have hp'' : M₁.face (φ z) ≠ M₁.face (M₁.flip p) := fun e => hf (by
        show Yb (hb.faceMap (ha.faceMap (M₁.face (φ z)))) = none
        rw [e, (ha.faceMap_eq_iff _ (M₁.face p)).2 (Or.inr ⟨Or.inr rfl, Or.inl rfl⟩)]
        exact hna)
      have hg : ha.faceMap (M₁.face (φ z)) ≠ Ma.face qa := fun e => hf (by
        show Yb (hb.faceMap (ha.faceMap (M₁.face (φ z)))) = none
        rw [e]
        exact hnb)
      have hg' : ha.faceMap (M₁.face (φ z)) ≠ Ma.face (Ma.flip qa) := fun e => hf (by
        show Yb (hb.faceMap (ha.faceMap (M₁.face (φ z)))) = none
        rw [e, (hb.faceMap_eq_iff _ (Ma.face qa)).2 (Or.inr ⟨Or.inr rfl, Or.inl rfl⟩)]
        exact hnb)
      have hz : Y (M.face z) ≠ none := fun e => hf (by
        show Yb (hb.faceMap (ha.faceMap (M₁.face (φ z)))) = none
        simp only [Yb, hfaceb, hsymm, e])
      rw [hbase z hz, splitFirstSide, if_neg hp', if_neg hp'']
      show _ = ιa (splitFirstSide hb (liftBase hv base.2) _)
      rw [splitFirstSide, if_neg hg, if_neg hg']
      show _ = ι₂ (liftBase hv base.2 _)
      rw [liftBase, hfaceb, hsymm, hψ]
  rw [← hcol]
  exact ⟨e₆.trans (e₅.trans (e₄.trans (e₃.trans (e₂.trans (e₁.trans e₀)))))⟩

end ShortProofs.TuraevViroExtended
