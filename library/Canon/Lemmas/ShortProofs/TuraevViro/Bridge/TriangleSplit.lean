/-
A triangle of a cell decomposition split at an inner vertex joined to its three corners.
-/
import Canon.Lemmas.StringNet.TransitionConnect
import Canon.Lemmas.ShortProofs.TuraevViro.Bridge.EdgeSplit

/-!
# Splitting a triangle at an inner vertex

A cell decomposition with a triangle split at a new vertex, which is joined to its corners,
becomes the old one by erasing one of the three new edges, then the new vertex, then the edge that
is left of the other two.  So the extended surfaces of the two decompositions have isomorphic
spaces of fixed graphs.

## Main results

* `ShortProofs.TuraevViroExtended.IsTriangleSplit`: the relation between the two decompositions.
* `ShortProofs.TuraevViroExtended.IsTriangleSplit.nonempty_fixedNets_equiv`: the isomorphism.
-/

open CategoryTheory MonoidalCategory TensorCat StringNet

universe w v u t

noncomputable section

namespace ShortProofs.TuraevViroExtended

variable {D V E F D₁ V₁ E₁ F₁ : Type t} [Finite D] [Finite D₁]
  {M : CombinatorialMapB D V E F} {M₁ : CombinatorialMapB D₁ V₁ E₁ F₁}
  {φ : D → D₁} {sa sb sc : D₁}

/-- The map `M₁` is `M` with a triangle split at a new vertex, at which the darts `sa`, `sb` and
`sc` to its corners start; `φ` is the inclusion of the old darts. -/
structure IsTriangleSplit (M : CombinatorialMapB D V E F) (M₁ : CombinatorialMapB D₁ V₁ E₁ F₁)
    (φ : D → D₁) (sa sb sc : D₁) : Prop where
  injective : Function.Injective φ
  range_eq : Set.range φ = {sa, sb, sc, M₁.flip sa, M₁.flip sb, M₁.flip sc}ᶜ
  ne : sb ≠ sc ∧ sb ≠ sa ∧ sc ≠ sa
  rot_b : M₁.rot sb = sc
  rot_c : M₁.rot sc = sa
  rot_a : M₁.rot sa = sb
  rot_apply : ∀ z, M₁.rot (φ z) = φ (M.rot z) ∨
    ((M₁.rot (φ z) = M₁.flip sa ∨ M₁.rot (φ z) = M₁.flip sb ∨ M₁.rot (φ z) = M₁.flip sc) ∧
      M₁.rot (M₁.rot (φ z)) = φ (M.rot z))
  flip_apply : ∀ z, M₁.flip (φ z) = φ (M.flip z)
  vert_ne : M₁.vert sa ≠ M₁.vert (M₁.flip sa) ∧
    M₁.vert (M₁.flip sb) ≠ M₁.vert (M₁.flip sc)
  face_ne : M₁.face sa ≠ M₁.face (M₁.flip sa)
  face_b : M₁.face (M₁.flip sb) ≠ M₁.face (M₁.flip sc)
  face_c : M₁.face (M₁.flip sc) ≠ M₁.face sa ∧ M₁.face (M₁.flip sc) ≠ M₁.face (M₁.flip sa)
  exists_face : ∀ f, ∃ z, M₁.face (φ z) = f

variable (k : Type w) [Field k] [IsAlgClosed k] {C : Type u} [Category.{v} C] [Preadditive C]
  [Linear k C] [MonoidalCategory C] [MonoidalPreadditive C] [MonoidalLinear k C]
  [RigidCategory C] [PivotalCategoryB C] [IsSpherical C] [IsFusion k C]

/-- **Splitting a triangle does not change the space of fixed graphs.**  The 2-cells of the three
pieces are ordinary, every other 2-cell keeps its colour, and every disc its first side. -/
theorem IsTriangleSplit.nonempty_fixedNets_equiv (h : IsTriangleSplit M M₁ φ sa sb sc)
    (hdim : PivotalCategoryB.categoryDim k (fun i : SimpleClass C => i.out) ≠ 0)
    (o : Orientation M) (o₁ : Orientation M₁) (base : {b : F → D // ∀ f, M.face (b f) = f})
    (base₁ : {b : F₁ → D₁ // ∀ f, M₁.face (b f) = f})
    (Y : F → Option (Center C)) (Y₁ : F₁ → Option (Center C))
    (hY : ∀ z, Y₁ (M₁.face (φ z)) = Y (M.face z))
    (hp : Y₁ (M₁.face sa) = none) (hq : Y₁ (M₁.face (M₁.flip sb)) = none)
    (hbase : ∀ z, Y (M.face z) ≠ none → base₁.1 (M₁.face (φ z)) = φ (base.1 (M.face z))) :
    Nonempty (fixedNets k M₁ o₁ base₁.1 Y₁ ≃ₗ[k] fixedNets k M o base.1 Y) := by
  classical
  have hnew : ∀ z, φ z ≠ sa ∧ φ z ≠ sb ∧ φ z ≠ sc ∧
      φ z ≠ M₁.flip sa ∧ φ z ≠ M₁.flip sb ∧ φ z ≠ M₁.flip sc := fun z => by
    have hz : φ z ∈ Set.range φ := ⟨z, rfl⟩
    rw [h.range_eq] at hz
    simpa using hz
  -- the ends at the new vertex
  have hvb : M₁.vert sb = M₁.vert sa := by rw [← h.rot_a, M₁.vert_rot_eq]
  have hvc : M₁.vert sc = M₁.vert sa := by rw [← h.rot_b, M₁.vert_rot_eq, hvb]
  have hbfa : sb ≠ M₁.flip sa := fun e => h.vert_ne.1 (by rw [← hvb, e])
  have hcfa : sc ≠ M₁.flip sa := fun e => h.vert_ne.1 (by rw [← hvc, e])
  have hcfb : sc ≠ M₁.flip sb := fun e => h.vert_ne.2 (by
    rw [← e, show M₁.flip sc = sb by rw [e, M₁.flip_flip], hvb, hvc])
  -- the edge to the first corner is erased
  obtain ⟨Da, Va, Ea, Fa, _, Ma, ιa, ha⟩ := M₁.exists_isEdgeErasure h.vert_ne.1 h.face_ne
  obtain ⟨b', hb'⟩ := ha.exists_eq h.ne.2.1 hbfa
  obtain ⟨c', hc'⟩ := ha.exists_eq h.ne.2.2 hcfa
  have hfb : ιa (Ma.flip b') = M₁.flip sb := by rw [ha.flip_apply, hb']
  have hfc : ιa (Ma.flip c') = M₁.flip sc := by rw [ha.flip_apply, hc']
  have hbc : Ma.rot b' = c' := rot_eq_of_rot ha (by rw [hb', h.rot_b, hc'])
  have hcb : Ma.rot c' = b' :=
    rot_eq_of_rot_rot ha (Or.inl (by rw [hc', h.rot_c])) (by rw [hc', h.rot_c, h.rot_a, hb'])
  -- the new vertex is erased
  obtain ⟨Db, Vb, Eb, Fb, _, Mb, ιv, hv⟩ := Ma.exists_isVertexErasure (d := b')
    (by rw [hbc, hcb]) (fun e => h.ne.1 (by rw [← hb', ← hc', ← hbc, e]))
    (fun e => hcfb (by rw [← hc', ← hfb, ← hbc, e]))
  let ι₂ : Db → D₁ := fun x => ιa (ιv x)
  have hι₂ : Function.Injective ι₂ := ha.injective.comp hv.injective
  have hι₂r : ∀ y, y ≠ sa → y ≠ M₁.flip sa → y ≠ sb → y ≠ sc → ∃ x, ι₂ x = y := by
    intro y h1 h2 h3 h4
    obtain ⟨a, rfl⟩ := ha.exists_eq h1 h2
    obtain ⟨b, rfl⟩ := hv.exists_eq (y := a) (fun e => h3 (by rw [e, hb']))
      fun e => h4 (by rw [e, hbc, hc'])
    exact ⟨b, rfl⟩
  choose ψ hψ using fun z =>
    hι₂r (φ z) (hnew z).1 (hnew z).2.2.2.1 (hnew z).2.1 (hnew z).2.2.1
  obtain ⟨db, hdb⟩ := hι₂r (M₁.flip sb)
    (fun e => hbfa (by rw [← e, M₁.flip_flip]))
    (fun e => h.ne.2.1 (M₁.flip.injective e)) (M₁.flip_ne sb) hcfb.symm
  have hdb' : ιv db = Ma.flip b' := ha.injective (hdb.trans hfb.symm)
  have hdc : ι₂ (Mb.flip db) = M₁.flip sc := by
    show ιa _ = _
    rw [hv.flip_apply_flip db hdb', hbc, hfc]
  have hψi : Function.Injective ψ := fun z z' e => h.injective (by rw [← hψ, ← hψ, e])
  have hψv : ∀ z, ιv (ψ z) ≠ Ma.flip b' ∧ ιv (ψ z) ≠ Ma.flip (Ma.rot b') := fun z =>
    ⟨fun e => (hnew z).2.2.2.2.1 (by rw [← hψ z, ← hfb, ← e]),
      fun e => (hnew z).2.2.2.2.2 (by rw [← hψ z, ← hfc, ← hbc, ← e])⟩
  have hrot₂ : ∀ x y, M₁.rot (ι₂ x) = ι₂ y ∨ (M₁.rot (ι₂ x) = M₁.flip sa ∧
      M₁.rot (M₁.flip sa) = ι₂ y) → Mb.rot x = y := fun x y e => hv.injective (by
    rw [hv.rot_apply]
    rcases e with e | ⟨e, e'⟩
    · exact rot_eq_of_rot ha e
    · exact rot_eq_of_rot_rot ha (Or.inr e) (e ▸ e'))
  -- the edge that is left is erased
  have he : Mb.IsEdgeErasure M ψ db := by
    refine ⟨fun e => h.vert_ne.2 ?_, fun e => ?_, hψi, ?_, fun z => ?_, fun z => ?_⟩
    · have := (ha.vert_eq_iff _ _).1 ((hv.vert_eq_iff _ _).1 e)
      rwa [← hdc, ← hdb]
    · rcases (ha.face_eq_iff _ _).1 ((hv.face_eq_iff _ _).1 e) with e1 | ⟨-, e1⟩
      · refine h.face_b ?_
        rwa [← hdc, ← hdb]
      · rw [show ιa (ιv (Mb.flip db)) = M₁.flip sc from hdc] at e1
        exact e1.elim (fun e2 => h.face_c.1 e2.symm) fun e2 => h.face_c.2 e2.symm
    · ext x
      simp only [Set.mem_compl_iff, Set.mem_insert_iff, Set.mem_singleton_iff, not_or]
      refine ⟨?_, fun hx => ?_⟩
      · rintro ⟨z, rfl⟩
        exact ⟨fun e => (hnew z).2.2.2.2.1 (by rw [← hψ z, e, hdb]),
          fun e => (hnew z).2.2.2.2.2 (by rw [← hψ z, e, hdc])⟩
      · have hm : ι₂ x ∈ Set.range φ := by
          rw [h.range_eq]
          simp only [Set.mem_compl_iff, Set.mem_insert_iff, Set.mem_singleton_iff, not_or]
          exact ⟨ha.ne_left _, fun e => hv.ne_left x (ha.injective (e.trans hb'.symm)),
            fun e => hv.ne_right x (ha.injective (e.trans (hc'.symm.trans (by rw [hbc])))),
            ha.ne_right _, fun e => hx.1 (hι₂ (e.trans hdb.symm)),
            fun e => hx.2 (hι₂ (e.trans hdc.symm))⟩
        obtain ⟨z, hz⟩ := hm
        exact ⟨z, hι₂ ((hψ z).trans hz)⟩
    · refine hι₂ ?_
      show _ = ιa _
      rw [hψ, hv.flip_apply _ (hψv z).1 (hψv z).2, ha.flip_apply]
      exact (h.flip_apply z).symm.trans (congrArg M₁.flip (hψ z).symm)
    · rcases h.rot_apply z with e | ⟨e | e | e, e'⟩
      · exact ⟨0, (hrot₂ _ _ (Or.inl (by rw [hψ, hψ, e]))).symm, fun m hm => absurd hm (by omega)⟩
      · exact ⟨0, (hrot₂ _ _ (Or.inr ⟨by rw [hψ, e], by rw [hψ, ← e', e]⟩)).symm,
          fun m hm => absurd hm (by omega)⟩
      · have h1 : Mb.rot (ψ z) = db := hrot₂ _ _ (Or.inl (by rw [hψ, e, hdb]))
        refine ⟨1, ?_, fun m hm => ?_⟩
        · show _ = Mb.rot (Mb.rot (ψ z))
          rw [h1]
          exact (hrot₂ _ _ (Or.inl (by rw [hdb, hψ, ← e', e]))).symm
        · obtain rfl : m = 0 := by omega
          exact Or.inl h1
      · have h1 : Mb.rot (ψ z) = Mb.flip db := hrot₂ _ _ (Or.inl (by rw [hψ, e, hdc]))
        refine ⟨1, ?_, fun m hm => ?_⟩
        · show _ = Mb.rot (Mb.rot (ψ z))
          rw [h1]
          exact (hrot₂ _ _ (Or.inl (by rw [hdc, hψ, ← e', e]))).symm
        · obtain rfl : m = 0 := by omega
          exact Or.inr h1
  -- the colours
  have hb₀ := face_splitFirstSide he base.2
  let Yb : Fb → Option (Center C) := fun f => Y (he.faceMap f)
  let Ya : Fa → Option (Center C) := fun f => Yb ((firstSideFace hv hb₀).symm f)
  have hsymm : ∀ x, (firstSideFace hv hb₀).symm (Ma.face (ιv x)) = Mb.face x := fun x => by
    rw [Equiv.symm_apply_eq]
    exact (hv.face_eq_iff _ _).1 (hb₀ (Mb.face x)).symm
  have hfaceb : ∀ x, (firstSideFace hv hb₀).symm (ha.faceMap (M₁.face (ι₂ x))) = Mb.face x :=
    fun x => by
      show (firstSideFace hv hb₀).symm (ha.faceMap (M₁.face (ιa _))) = _
      rw [ha.faceMap_face, hsymm]
  have hcol : (fun f => Ya (ha.faceMap f)) = Y₁ := funext fun f => by
    obtain ⟨z, rfl⟩ := h.exists_face f
    simp only [Ya, Yb]
    rw [← hψ z, hfaceb, he.faceMap_face, hψ z, hY]
  have hna : Ya (ha.faceMap (M₁.face sa)) = none := (congrFun hcol _).trans hp
  have hnb : Y (he.faceMap (Mb.face db)) = none := by
    rw [← hfaceb db, hdb]
    exact (congrFun hcol _).trans hq
  -- the moves, from the old map upwards
  obtain ⟨⟨ob⟩, -⟩ := nonempty_orientation_and_firstSides Mb
  have hface_mb := face_mergedFirstSide he base.2
  obtain ⟨e₀⟩ := nonempty_fixedNets_equiv_reorient k (M := M) (restrictOrientation he ob) o
    base.1 Y
  obtain ⟨e₁⟩ := nonempty_fixedNets_equiv_rebase k (M := M) (restrictOrientation he ob)
    (base := mergedFirstSide he base.1) (base' := base.1) Y
    (fun f => (hface_mb f).trans (base.2 f).symm) fun f hf => by
      rw [mergedFirstSide, if_neg fun e => hf (by rw [e, hnb])]
  obtain ⟨e₂⟩ := nonempty_fixedNets_equiv_eraseEdge k
    (eraseCompatible_split_merged he base.2 ob) Y hnb
  obtain ⟨e₃⟩ := nonempty_fixedNets_equiv_eraseVertex k hdim hv ob hb₀ Yb
  have hface_a := face_liftBase hv hb₀
  have hface_ma := face_mergedFirstSide ha hface_a
  obtain ⟨e₄⟩ := nonempty_fixedNets_equiv_reorient k (M := Ma)
    (restrictOrientation ha o₁) (liftOrientation hv ob) (liftBase hv hb₀) Ya
  obtain ⟨e₅⟩ := nonempty_fixedNets_equiv_rebase k (M := Ma) (restrictOrientation ha o₁)
    (base := mergedFirstSide ha (liftBase hv hb₀)) (base' := liftBase hv hb₀) Ya
    (fun f => (hface_ma f).trans (hface_a f).symm) fun f hf => by
      rw [mergedFirstSide, if_neg fun e => hf (by rw [e]; exact hna)]
  obtain ⟨e₆⟩ := nonempty_fixedNets_equiv_eraseEdge k
    (eraseCompatible_split_merged ha hface_a o₁) Ya hna
  obtain ⟨e₇⟩ := nonempty_fixedNets_equiv_rebase k (M := M₁) o₁
    (base := base₁.1) (base' := splitFirstSide ha (liftBase hv hb₀))
    (fun f => Ya (ha.faceMap f))
    (fun f => (base₁.2 f).trans (face_splitFirstSide ha hface_a f).symm) fun f hf => by
      obtain ⟨z, rfl⟩ := h.exists_face f
      have hz0 : Ya (ha.faceMap (M₁.face (φ z))) = Y (M.face z) :=
        (congrFun hcol _).trans (hY z)
      have hp' := fun e : M₁.face (φ z) = M₁.face sa => hf (by rw [e]; exact hna)
      have hp'' : M₁.face (φ z) ≠ M₁.face (M₁.flip sa) := fun e => hf (by
        show Ya (ha.faceMap (M₁.face (φ z))) = none
        rw [e, (ha.faceMap_eq_iff _ (M₁.face sa)).2 (Or.inr ⟨Or.inr rfl, Or.inl rfl⟩)]
        exact hna)
      have hg : Mb.face (ψ z) ≠ Mb.face db := fun e => hf (by
        show Ya (ha.faceMap (M₁.face (φ z))) = none
        rw [hz0, ← he.faceMap_face, e, hnb])
      have hg' : Mb.face (ψ z) ≠ Mb.face (Mb.flip db) := fun e => hf (by
        show Ya (ha.faceMap (M₁.face (φ z))) = none
        rw [hz0, ← he.faceMap_face, e,
          (he.faceMap_eq_iff _ (Mb.face db)).2 (Or.inr ⟨Or.inr rfl, Or.inl rfl⟩), hnb])
      rw [hbase z (fun e => hf (hz0.trans e)), splitFirstSide, if_neg hp', if_neg hp'']
      show _ = ι₂ (splitFirstSide he base.1
        ((firstSideFace hv hb₀).symm (ha.faceMap (M₁.face (φ z)))))
      rw [← hψ z, hfaceb, splitFirstSide, if_neg hg, if_neg hg', he.faceMap_face]
      exact (hψ _).symm
  rw [← hcol]
  exact ⟨e₇.trans (e₆.trans (e₅.trans (e₄.trans (e₃.trans (e₂.trans (e₁.trans e₀))))))⟩

end ShortProofs.TuraevViroExtended
