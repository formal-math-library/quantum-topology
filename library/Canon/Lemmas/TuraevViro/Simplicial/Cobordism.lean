/-
The free sides of a triangulated cobordism.
-/
import Canon.Lemmas.ShortProofs.TuraevViro.Composition.TrianglesAtEdge
import Canon.Lemmas.TuraevViro.Simplicial.EndFaces
import Canon.TuraevViro.Cobordism

/-!
# The free sides of a triangulated cobordism

The boundary of a triangulated cobordism without discs consists of the triangles of two surfaces.
Every dart of the surfaces, with the opposite orientation on the first one, lies on exactly one side
of a tetrahedron that is not glued to another one.

## Main definitions

* `TuraevViro.RelativeComplex.IsSideOf`: the side on which a dart lies.
* `TuraevViro.RelativeComplex.dartSide`: the free side of a dart.

## Main results

* `TuraevViro.RelativeComplex.exists_dart`: every free side is the side of a dart.
* `TuraevViro.RelativeComplex.dartSide_eq_nextSide`: the sides run around the triangles as the darts
  do.
-/

open PreAbstractSimplicialComplex

namespace TuraevViro.RelativeComplex

section Triangle

variable {p m : ℕ} {A : PreAbstractSimplicialComplex (Fin p)}
  {L : PreAbstractSimplicialComplex (Fin m)} {Q : Set (Fin 4 → Fin m)}

/-- The sides of a triangle, run through with a vertex on the right, are positive. -/
theorem mem_of_side (hQ : L.IsOrientation Q) {f : Fin p → Fin m} {t : A.OrdTriangle} {w : Fin m}
    (hinj : Function.Injective ![f t.1.1, f t.1.2.1, f t.1.2.2, w])
    (hf : Finset.univ.image ![f t.1.1, f t.1.2.1, f t.1.2.2, w] ∈ L.faces) {b : Bool}
    (hb : b = true ↔ ![f t.1.1, f t.1.2.1, f t.1.2.2, w] ∉ Q) (i : Fin 3) :
    ![w, f (t.side b i).1.1, f (t.side b i).1.2, f (t.side b (i + 1)).1.2] ∈ Q := by
  let c : Bool → Fin 3 → Fin 4 → Fin 4
    | true => ![![3, 0, 1, 2], ![3, 1, 2, 0], ![3, 2, 0, 1]]
    | false => ![![3, 2, 1, 0], ![3, 1, 0, 2], ![3, 0, 2, 1]]
  have hc : ∀ b i, ∃ π : Equiv.Perm (Fin 4), ⇑π = c b i ∧ (π.sign = 1 ↔ b = false) := by decide
  obtain ⟨π, hπ, hs⟩ := hc b i
  have key := (hQ.2.1 _ hinj hf π).2 (by rw [hs, ← Bool.not_eq_true, hb, not_not])
  rw [hπ] at key
  convert key using 1
  funext j
  cases b <;> fin_cases i <;> fin_cases j <;> rfl

/-- The sides of a triangle of a tetrahedron, run through with the tetrahedron on the right, are
sides of the tetrahedron. -/
theorem exists_side_of_triangle (hQ : L.IsOrientation Q) {f : Fin p → Fin m}
    (hf : Function.Injective f) {R : Set (Fin 3 → Fin p)}
    (hR : ∀ (u : Fin 3 → Fin p) (w : Fin m), StrictMono u → Finset.univ.image u ∈ A.faces →
      w ∉ Set.range (f ∘ u) → Finset.univ.image ![f (u 0), f (u 1), f (u 2), w] ∈ L.faces →
      (![f (u 0), f (u 1), f (u 2), w] ∈ Q ↔ u ∉ R))
    {t : A.OrdTriangle} {σ : L.OrdTetrahedron} (hσ : t.verts.image f ⊆ σ.verts) {b : Bool}
    (hb : b = true ↔ ![t.1.1, t.1.2.1, t.1.2.2] ∈ R) (i : Fin 3) :
    ∃ x : L.Side, x.1 = σ ∧ sideVertices Q x 1 = f (t.side b i).1.1 ∧
      sideVertices Q x 2 = f (t.side b i).1.2 ∧ sideTriangle Q x = t.verts.image f := by
  have hc : (t.verts.image f).card = 3 := by
    rw [Finset.card_image_of_injective _ hf, t.card_verts]
  obtain ⟨w, hw, hwσ⟩ := Finset.exists_eq_insert_iff.2 ⟨hσ, by rw [hc, σ.card_verts]⟩
  have himg : Finset.univ.image ![f t.1.1, f t.1.2.1, f t.1.2.2, w] = σ.verts := by
    rw [← hwσ]
    ext v
    simp [Fin.exists_fin_succ, OrdTriangle.verts, eq_comm]
    tauto
  have hinj : Function.Injective ![f t.1.1, f t.1.2.1, f t.1.2.2, w] := by
    rw [← Set.injOn_univ, ← Finset.coe_univ]
    exact Finset.injOn_of_card_image_eq (by rw [himg, σ.card_verts, Finset.card_fin])
  have hmem := himg ▸ σ.verts_mem
  have ht : Finset.univ.image ![t.1.1, t.1.2.1, t.1.2.2] = t.verts := by
    ext v
    simp [OrdTriangle.verts, Fin.exists_fin_succ, eq_comm]
  have h := hR ![t.1.1, t.1.2.1, t.1.2.2] w (Fin.strictMono_iff_lt_succ.2 fun i => by
    fin_cases i
    exacts [t.2.1, t.2.2.1]) (ht ▸ t.verts_mem) (fun ⟨j, hj⟩ => hw (hj ▸ Finset.mem_image_of_mem f
      (ht ▸ Finset.mem_image_of_mem _ (Finset.mem_univ j)))) hmem
  obtain ⟨x, hx, -⟩ := existsUnique_sideVertices hQ
    (mem_of_side hQ hinj hmem (hb.trans (not_iff_comm.1 h.symm).symm) i)
  have ht : sideTriangle Q x = t.verts.image f := by
    rw [sideTriangle, hx]
    have h := ShortProofs.TuraevViroExtended.triangleVertices_eq_side t b i
    exact (by simp : _ = Finset.image f _).trans (congrArg (Finset.image f) h.symm)
  refine ⟨x, OrdTetrahedron.verts_injective ?_, congrFun hx 1, congrFun hx 2, ht⟩
  rw [← insert_sideTriangle (P := Q), ht, ← hwσ, hx]
  rfl

/-- The sides of a triangle in the other direction. -/
theorem swap_side (t : A.OrdTriangle) (b : Bool) (i : Fin 3) :
    (t.side b i).swap = t.side (!b) (Equiv.swap 0 1 i) := by
  cases b <;> fin_cases i <;> rfl

end Triangle

variable {n n' m : ℕ} {ι : Type} [IsEmpty ι] {K : PreAbstractSimplicialComplex (Fin n)}
  {P : Set (Fin 3 → Fin n)} {v : ι → Fin n} {K' : PreAbstractSimplicialComplex (Fin n')}
  {P' : Set (Fin 3 → Fin n')} {v' : ι → Fin n'} {S : DiscClosure K P v} {S' : DiscClosure K' P' v'}
  {L : PreAbstractSimplicialComplex (Fin m)} {Q : Set (Fin 4 → Fin m)}
  (W : RelativeComplex S S' L Q)

/-- The ends of a dart of one of the surfaces. -/
def dartEnds : K.Dart ⊕ K'.Dart → Fin m × Fin m :=
  Sum.elim (fun d => (W.source d.1.1, W.source d.1.2)) fun d => (W.target d.1.1, W.target d.1.2)

variable (S S') in
/-- The triangle to the left of a dart, for the first surface with the opposite orientation. -/
def dartTriangle : K.Dart ⊕ K'.Dart → K.OrdTriangle ⊕ K'.OrdTriangle :=
  Sum.map (fun d => Equiv.sumEmpty _ _ (S.face d.swap)) fun d => Equiv.sumEmpty _ _ (S'.face d)

/-- `x` is the free side on which the dart `d` lies. -/
def IsSideOf (d : K.Dart ⊕ K'.Dart) (x : L.Side) : Prop :=
  (sideVertices Q x 1, sideVertices Q x 2) = W.dartEnds d ∧
    sideTriangle Q x = (W.endTriangle (dartTriangle S S' d)).verts

open Classical in
/-- Every dart lies on a free side. -/
theorem exists_isSideOf (d : K.Dart ⊕ K'.Dart) : ∃ x : L.Side, W.IsSideOf d x := by
  obtain ⟨σ, hσ, -⟩ := W.mem_range_endTriangle_iff.1 ⟨dartTriangle S S' d, rfl⟩
  obtain d | d := d
  · obtain ⟨t, ht⟩ : ∃ t, S.face d.swap = .inl t :=
      ⟨_, ((Equiv.sumEmpty _ _).symm_apply_apply _).symm⟩
    have hT : (W.endTriangle (dartTriangle S S' (.inl d))).verts = t.verts.image W.source := by
      rw [dartTriangle, Sum.map_inl, ht, Equiv.sumEmpty_apply_inl, verts_endTriangle_inl]
    obtain ⟨i, hi⟩ := ShortProofs.TuraevViroExtended.exists_eq_side S ht
    obtain rfl : d = _ := (congrArg Dart.swap hi).trans (swap_side t _ i)
    obtain ⟨x, -, h1, h2, h3⟩ := exists_side_of_triangle W.isOrientation
      W.source_strictMono.injective (R := Pᶜ)
      (fun u w h1 h2 h3 h4 => (W.source_orientation u w h1 h2 h3 h4).trans not_not.symm)
      (hT ▸ hσ) (b := !decide (![t.1.1, t.1.2.1, t.1.2.2] ∈ P)) (by simp) (Equiv.swap 0 1 i)
    exact ⟨x, Prod.ext h1 h2, h3.trans hT.symm⟩
  · obtain ⟨t, ht⟩ : ∃ t, S'.face d = .inl t :=
      ⟨_, ((Equiv.sumEmpty _ _).symm_apply_apply _).symm⟩
    have hT : (W.endTriangle (dartTriangle S S' (.inr d))).verts = t.verts.image W.target := by
      rw [dartTriangle, Sum.map_inr, ht, Equiv.sumEmpty_apply_inl, verts_endTriangle_inr]
    obtain ⟨i, rfl⟩ := ShortProofs.TuraevViroExtended.exists_eq_side S' ht
    obtain ⟨x, -, h1, h2, h3⟩ := exists_side_of_triangle W.isOrientation
      W.target_strictMono.injective W.target_orientation (hT ▸ hσ) decide_eq_true_iff i
    exact ⟨x, Prod.ext h1 h2, h3.trans hT.symm⟩

variable {W}

/-- The sides that darts lie on are free. -/
theorem IsSideOf.not_areGlued {d : K.Dart ⊕ K'.Dart} {x : L.Side} (h : W.IsSideOf d x) :
    ¬ ∃ y, AreGlued Q x y := fun hx => by
  obtain ⟨σ, hσ, hne⟩ := (exists_areGlued_iff_exists_ne W.isOrientation).1 hx
  refine hne ((W.mem_range_endTriangle_iff.1 ⟨dartTriangle S S' d, rfl⟩).unique (h.2 ▸ hσ)
    (h.2 ▸ ?_))
  exact insert_sideTriangle (P := Q) x ▸ Finset.subset_insert _ _

/-- A free side is determined by its triangle and the vertex at which it starts. -/
theorem side_eq_of_sideTriangle_eq (hQ : L.IsOrientation Q) {x y : L.Side}
    (hx : ¬ ∃ y, AreGlued Q x y) (h1 : sideVertices Q x 1 = sideVertices Q y 1)
    (ht : sideTriangle Q x = sideTriangle Q y) : y = x := by
  have he : ∀ z : L.Side, {sideVertices Q z 2, sideVertices Q z 3} =
      (sideTriangle Q z).erase (sideVertices Q z 1) := fun z => by
    have hinj := injective_sideVertices hQ z
    rw [sideTriangle, Finset.erase_insert]
    simp [hinj.eq_iff]
  exact (side_eq_or_eq hQ h1 (by rw [he, he, h1, ht])).resolve_right fun ⟨z, hz, _⟩ => hx ⟨z, hz⟩

/-- Different darts lie on different sides. -/
theorem IsSideOf.dart_eq {d d' : K.Dart ⊕ K'.Dart} {x : L.Side} (h : W.IsSideOf d x)
    (h' : W.IsSideOf d' x) : d = d' := by
  have ht := W.injective_endTriangle (OrdTriangle.verts_injective (h.2.symm.trans h'.2))
  have he := h.1.symm.trans h'.1
  obtain d | d := d <;> obtain d' | d' := d'
  · exact congrArg _ (Subtype.ext (Prod.ext (W.source_strictMono.injective (congrArg Prod.fst he))
      (W.source_strictMono.injective (congrArg Prod.snd he))))
  · cases ht
  · cases ht
  · exact congrArg _ (Subtype.ext (Prod.ext (W.target_strictMono.injective (congrArg Prod.fst he))
      (W.target_strictMono.injective (congrArg Prod.snd he))))

/-- Two sides of one triangle in opposite directions are glued. -/
theorem areGlued_of_sideTriangle_eq (hQ : L.IsOrientation Q) {x y : L.Side}
    (h1 : sideVertices Q y 1 = sideVertices Q x 2) (h2 : sideVertices Q y 2 = sideVertices Q x 1)
    (ht : sideTriangle Q y = sideTriangle Q x) : AreGlued Q x y := by
  have he : ∀ z : L.Side, {sideVertices Q z 3} =
      (sideTriangle Q z) \ {sideVertices Q z 1, sideVertices Q z 2} := fun z => by
    have hinj := injective_sideVertices hQ z
    ext v
    simp only [sideTriangle, Finset.mem_sdiff, Finset.mem_insert, Finset.mem_singleton]
    constructor
    · rintro rfl
      simp [hinj.eq_iff]
    · tauto
  have h3 : sideVertices Q y 3 = sideVertices Q x 3 := Finset.singleton_injective <| by
    rw [he, he, h1, h2, ht, Finset.pair_comm]
  intro i hi
  fin_cases i
  exacts [absurd rfl hi, h1, h2, h3]

/-- Every free side is the side of a dart. -/
theorem exists_dart (W : RelativeComplex S S' L Q) {x : L.Side} (hx : ¬ ∃ y, AreGlued Q x y) :
    ∃ d, W.IsSideOf d x := by
  have hT := verts_triangle_face W.isOrientation x
  obtain ⟨s, hs⟩ := W.mem_range_endTriangle_iff.2 ⟨x.1, by
    beta_reduce
    rw [hT, ← insert_sideTriangle (P := Q)]
    exact Finset.subset_insert _ _, fun σ hσ => by_contra fun hne =>
      hx ((exists_areGlued_iff_exists_ne W.isOrientation).2 ⟨σ, hT ▸ hσ, hne⟩)⟩
  rw [← hs] at hT
  have h1 : sideVertices Q x 1 ∈ sideTriangle Q x := Finset.mem_insert_self _ _
  have h2 : sideVertices Q x 2 ∈ sideTriangle Q x :=
    Finset.mem_insert_of_mem (Finset.mem_insert_self _ _)
  have hne : sideVertices Q x 1 ≠ sideVertices Q x 2 :=
    fun h => absurd (injective_sideVertices W.isOrientation x h) (by decide)
  obtain t | t := s
  · rw [← hT, verts_endTriangle_inl] at h1 h2
    obtain ⟨a, ha, ha'⟩ := Finset.mem_image.1 h1
    obtain ⟨b, hb, hb'⟩ := Finset.mem_image.1 h2
    have hab := Finset.insert_subset ha (Finset.singleton_subset_iff.2 hb)
    let d : K.Dart := ⟨(a, b), fun h => hne (ha'.symm.trans ((congrArg _ h).trans hb')),
      mem_faces_of_subset t.verts_mem hab (Finset.insert_nonempty _ _)⟩
    have key : ∀ e : K.Dart, S.face e.swap = .inl t →
        dartTriangle S S' (.inl e) = .inl t := fun e h => by
      rw [dartTriangle, Sum.map_inl, h, Equiv.sumEmpty_apply_inl]
    obtain h | h := ShortProofs.TuraevViroExtended.face_eq_or_face_swap_eq S (d := d) (t := t) hab
    · obtain ⟨y, hy, hy'⟩ := W.exists_isSideOf (.inl d.swap)
      rw [key d.swap h, hT] at hy'
      exact absurd ⟨y, areGlued_of_sideTriangle_eq W.isOrientation
          ((congrArg Prod.fst hy).trans hb')
        ((congrArg Prod.snd hy).trans ha') hy'⟩ hx
    · exact ⟨.inl d, Prod.ext ha'.symm hb'.symm, by rw [key _ h, hT]⟩
  · rw [← hT, verts_endTriangle_inr] at h1 h2
    obtain ⟨a, ha, ha'⟩ := Finset.mem_image.1 h1
    obtain ⟨b, hb, hb'⟩ := Finset.mem_image.1 h2
    have hab := Finset.insert_subset ha (Finset.singleton_subset_iff.2 hb)
    let d : K'.Dart := ⟨(a, b), fun h => hne (ha'.symm.trans ((congrArg _ h).trans hb')),
      mem_faces_of_subset t.verts_mem hab (Finset.insert_nonempty _ _)⟩
    have key : ∀ e : K'.Dart, S'.face e = .inl t →
        dartTriangle S S' (.inr e) = .inr t := fun e h => by
      rw [dartTriangle, Sum.map_inr, h, Equiv.sumEmpty_apply_inl]
    obtain h | h := ShortProofs.TuraevViroExtended.face_eq_or_face_swap_eq S' (d := d) (t := t) hab
    · exact ⟨.inr d, Prod.ext ha'.symm hb'.symm, by rw [key _ h, hT]⟩
    · obtain ⟨y, hy, hy'⟩ := W.exists_isSideOf (.inr d.swap)
      rw [key _ h, hT] at hy'
      exact absurd ⟨y, areGlued_of_sideTriangle_eq W.isOrientation
          ((congrArg Prod.fst hy).trans hb')
        ((congrArg Prod.snd hy).trans ha') hy'⟩ hx

variable (W) in
/-- The free side on which a dart lies. -/
noncomputable def dartSide (d : K.Dart ⊕ K'.Dart) : L.Side :=
  (W.exists_isSideOf d).choose

variable (W) in
/-- A dart lies on its side. -/
theorem isSideOf_dartSide (d : K.Dart ⊕ K'.Dart) : W.IsSideOf d (W.dartSide d) :=
  (W.exists_isSideOf d).choose_spec

/-- The next side of a triangle has the same triangle. -/
theorem sideTriangle_nextSide (x : L.Side) : sideTriangle Q (nextSide Q x) = sideTriangle Q x := by
  rw [sideTriangle, sideVertices_nextSide, sideTriangle]
  ext v
  simp only [Finset.mem_insert, Finset.mem_singleton, Function.comp_apply]
  exact or_rotate.symm

/-- The dart on the same triangle that starts where a dart ends lies on the next side. -/
theorem dartSide_eq_nextSide {d e : K.Dart ⊕ K'.Dart}
    (ht : dartTriangle S S' e = dartTriangle S S' d) (hv : (W.dartEnds e).1 = (W.dartEnds d).2) :
    W.dartSide e = nextSide Q (W.dartSide d) := by
  have hd := W.isSideOf_dartSide d
  have he := W.isSideOf_dartSide e
  refine (side_eq_of_sideTriangle_eq W.isOrientation he.not_areGlued ?_ ?_).symm
  · rw [sideVertices_nextSide]
    exact (congrArg Prod.fst he.1).trans (hv.trans (congrArg Prod.snd hd.1).symm)
  · rw [he.2, ht, ← hd.2, sideTriangle_nextSide]

/-- The dart on a free side is unique. -/
theorem IsSideOf.eq_dartSide {d : K.Dart ⊕ K'.Dart} {x : L.Side} (h : W.IsSideOf d x) :
    W.dartSide d = x :=
  side_eq_of_sideTriangle_eq W.isOrientation h.not_areGlued
    ((congrArg Prod.fst h.1).trans (congrArg Prod.fst (W.isSideOf_dartSide d).1).symm)
    (h.2.trans (W.isSideOf_dartSide d).2.symm)

end TuraevViro.RelativeComplex
