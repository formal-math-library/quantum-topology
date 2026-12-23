/-
The star of a vertex of a complex of tetrahedra and the link of the vertex.
-/
import Canon.Lemmas.FurtherTheory.RelativeModular.StateSum.Gauge.StarSphere
import Canon.Lemmas.Links3.Proofs.StateSum.LinkedComplex
import Canon.Lemmas.Links3.Proofs.StateSum.SphereMap
import Canon.Published3.Triangulation.VertexLink

/-!
# The link of a vertex of a complex of tetrahedra

The proof takes the star of a vertex as a triangulated sphere with incidences, by
`SpineCalculus.TetComplex.IsStarSphere`.  The official link `Published3.IsVertexLink` is the
combinatorial map of the triangles cut off at the vertex.  The star spheres are the triangulated
spheres with the incidences of this map, and there is one just when the map has genus zero.

## Main definitions

* `Published3.Links.VertexLinks.linkMap`: the map of the triangles cut off at a vertex.

## Main results

* `Published3.Links.VertexLinks.isVertexLink_linkMap`: it is the official link of the vertex.
* `Published3.Links.VertexLinks.isStarSphere_iff`: the star spheres have its incidences.
* `Published3.Links.VertexLinks.exists_isStarSphere_iff`: the vertices with a star sphere.
-/

open Equiv SpineCalculus SpineCalculus.TetComplex

noncomputable section

namespace Published3.Links.VertexLinks

section Orders

/-- A positive order is known from its beginning and one more place. -/
theorem eq_of_sign_eq : ∀ c : Fin 4, c ≠ 0 → ∀ π π' : Perm (Fin 4),
    Perm.sign π = Perm.sign π' ∧ π 0 = π' 0 ∧ π c = π' c → π = π' := by
  decide

/-- There is a positive order with a given beginning and one more given place. -/
theorem exists_sign_eq_one : ∀ {a b c : Fin 4}, a ≠ b → c ≠ 0 →
    ∃ π : Perm (Fin 4), Perm.sign π = 1 ∧ π 0 = a ∧ π c = b := by
  decide

/-- The positive orders with one beginning are three, which follow one another. -/
theorem eq_mul_pow_of_sign_eq_one : ∀ {π π' : Perm (Fin 4)}, Perm.sign π = 1 → Perm.sign π' = 1 →
    π 0 = π' 0 → ∃ n : Fin 3, π' = π * (swap 1 2 * swap 2 3) ^ n.1 := by
  decide

end Orders

open LinkedComplexes SphereMaps
open scoped Classical

variable (K : TetComplex) (v : K.Vertex)

/-- A tetrahedron at `v` with a positive order of its vertices that begins there. -/
abbrev Dart : Type :=
  {x : K.Tet × Perm (Fin 4) // Perm.sign x.2 = 1 ∧ K.vertex x.1 (x.2 0) = v}

variable {K v}

/-- The next side of the triangle cut off at `v`. -/
def next : Perm (Dart K v) where
  toFun d := ⟨(d.1.1, d.1.2 * swap 1 2 * swap 2 3), by simp [d.2.1], d.2.2⟩
  invFun d := ⟨(d.1.1, d.1.2 * swap 2 3 * swap 1 2), by simp [d.2.1], d.2.2⟩
  left_inv d := Subtype.ext (by simp [mul_assoc])
  right_inv d := Subtype.ext (by simp [mul_assoc])

/-- The same side of the triangle in the tetrahedron on the other side of the face. -/
def across (d : Dart K v) : Dart K v :=
  ⟨((K.mate (d.1.1, d.1.2 3)).1, K.gluing (d.1.1, d.1.2 3) * d.1.2 * swap 1 2), by
    simp [d.2.1, K.sign_gluing],
    ((K.vertex_gluing (d.1.1, d.1.2 3) (d.1.2 0) (d.1.2.injective.ne (by decide))).1).trans d.2.2⟩

/-- Crossing a face twice comes back. -/
theorem across_across (d : Dart K v) : across (across d) = d := by
  obtain ⟨⟨t, π⟩, h, h'⟩ := d
  have h3 : ((K.mate (t, π 3)).1, (K.gluing (t, π 3) * π * (swap 1 2 : Perm (Fin 4))) 3) =
      K.mate (t, π 3) := Prod.ext rfl (K.gluing_apex (t, π 3))
  refine Subtype.ext ?_
  simp only [across, h3, K.mate_mate, ← mul_assoc, K.gluing_mate_mul, one_mul]
  simp [mul_assoc]

/-- The exchange of the two sides at the faces. -/
def flip : Perm (Dart K v) :=
  Function.Involutive.toPerm across across_across

/-- The next dart around the edge where the side begins. -/
def turn : Perm (Dart K v) :=
  flip * next⁻¹

/-- The next dart around an edge lies across the face opposite to the third vertex. -/
theorem turn_val (d : Dart K v) : (turn d).1 = ((K.mate (d.1.1, d.1.2 2)).1,
    K.gluing (d.1.1, d.1.2 2) * d.1.2 * swap 2 3) := by
  obtain ⟨⟨t, π⟩, h⟩ := d
  have h : (π * swap 2 3 * swap 1 2 : Perm (Fin 4)) 3 = π 2 := by
    simp [swap_apply_of_ne_of_ne]
  change ((K.mate (t, (π * swap 2 3 * swap 1 2 : Perm (Fin 4)) 3)).1,
    K.gluing (t, (π * swap 2 3 * swap 1 2 : Perm (Fin 4)) 3) * (π * swap 2 3 * swap 1 2) *
      swap 1 2) = _
  rw [h]
  simp [mul_assoc]

/-- Turning back and crossing over leads to the next side. -/
theorem turn_inv_mul_flip : (turn⁻¹ * flip : Perm (Dart K v)) = next := by
  rw [turn, mul_inv_rev, inv_inv, inv_mul_cancel_right]

/-- A dart is known from its tetrahedron and one more place. -/
theorem Dart.ext {d d' : Dart K v} (ht : d.1.1 = d'.1.1) {c : Fin 4} (hc : c ≠ 0)
    (h : d.1.2 c = d'.1.2 c) : d = d' := by
  obtain ⟨⟨t, π⟩, hs, hv⟩ := d
  obtain ⟨⟨t', π'⟩, hs', hv'⟩ := d'
  obtain rfl : t = t' := ht
  exact Subtype.ext (Prod.ext rfl (eq_of_sign_eq _ hc _ _
    ⟨hs.trans hs'.symm, K.vertex_injective t (hv.trans hv'.symm), h⟩))

/-- There is a dart with a given beginning and one more given place. -/
theorem Dart.exists {t : K.Tet} {a b c : Fin 4} (ha : K.vertex t a = v) (hab : a ≠ b)
    (hc : c ≠ 0) : ∃ d : Dart K v, d.1.1 = t ∧ d.1.2 0 = a ∧ d.1.2 c = b := by
  obtain ⟨π, hs, rfl, hb⟩ := exists_sign_eq_one hab hc
  exact ⟨⟨(t, π), hs, ha⟩, rfl, rfl, hb⟩

/-- The edge where the side of a dart begins. -/
def vert (d : Dart K v) : {e : K.Edge // v ∈ K.ends e} :=
  ⟨K.edge d.1.1 (d.1.2 0) (d.1.2 1), by
    rw [K.ends_edge _ _ _ (d.1.2.injective.ne (by decide)), d.2.2]
    exact Sym2.mem_mk_left _ _⟩

/-- The face on which the side of a dart lies. -/
def face (d : Dart K v) : {f : K.Face // K.IsFaceAt v f} :=
  ⟨K.faceOf d.1.1 (d.1.2 3), (isFaceAt_faceOf _ _).2
    ⟨d.1.2 0, d.1.2.injective.ne (by decide), d.2.2⟩⟩

/-- The tetrahedron of a dart. -/
def tet (d : Dart K v) : {t : K.Tet // ∃ i, K.vertex t i = v} :=
  ⟨d.1.1, _, d.2.2⟩

/-- Darts on one face are those on its two sides. -/
theorem face_eq_iff (d d' : Dart K v) : face d = face d' ↔ d' = d ∨ d' = flip d := by
  constructor
  · intro h
    refine (K.eq_or_eq_mate (x := (d.1.1, d.1.2 3)) (y := (d'.1.1, d'.1.2 3))
      (congrArg Subtype.val h).symm).imp (fun h => ?_) fun h => ?_
    · obtain ⟨h1, h2⟩ := Prod.ext_iff.1 h
      exact Dart.ext (c := 3) h1 (by decide) h2
    · obtain ⟨h1, h2⟩ := Prod.ext_iff.1 h
      exact Dart.ext (c := 3) h1 (by decide) (h2.trans (K.gluing_apex (d.1.1, d.1.2 3)).symm)
  · rintro (rfl | rfl)
    · rfl
    · refine Subtype.ext ((K.faceOf_mate (d.1.1, d.1.2 3)).symm.trans ?_)
      rw [← K.gluing_apex]
      rfl

/-- The sides of the triangle follow one another. -/
theorem next_pow (d : Dart K v) (n : ℕ) :
    ((next ^ n) d).1 = (d.1.1, d.1.2 * (swap 1 2 * swap 2 3) ^ n) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [pow_succ', Perm.mul_apply]
    change (((next ^ n) d).1.1, ((next ^ n) d).1.2 * swap 1 2 * swap 2 3) = _
    rw [ih, pow_succ]
    simp only [mul_assoc]

/-- Darts in one tetrahedron follow one another. -/
theorem tet_eq_iff (d d' : Dart K v) : tet d = tet d' ↔ next.SameCycle d d' := by
  refine ⟨fun h => ?_, eq_of_sameCycle (F := tet) fun _ => rfl⟩
  obtain ⟨⟨t, π⟩, hs, hv⟩ := d
  obtain ⟨⟨t', π'⟩, hs', hv'⟩ := d'
  obtain rfl : t = t' := congrArg Subtype.val h
  obtain ⟨n, rfl⟩ := eq_mul_pow_of_sign_eq_one hs hs' (K.vertex_injective t (hv.trans hv'.symm))
  refine ⟨n.1, Subtype.ext ?_⟩
  rw [zpow_natCast, next_pow]

/-- The class of the darts whose side begins on a given edge of a tetrahedron. -/
def turnClass (t : K.Tet) (a b : Fin 4) :
    Option (Quotient (Perm.SameCycle.setoid (turn : Perm (Dart K v)))) :=
  if h : K.vertex t a = v ∧ a ≠ b then
    some ⟦(Dart.exists h.1 h.2 (c := 1) (by decide)).choose⟧
  else none

/-- The class of a dart is that of the edge where its side begins. -/
theorem turnClass_dart (d : Dart K v) :
    turnClass d.1.1 (d.1.2 0) (d.1.2 1) = some (Quotient.mk _ d) := by
  have h : K.vertex d.1.1 (d.1.2 0) = v ∧ d.1.2 0 ≠ d.1.2 1 :=
    ⟨d.2.2, d.1.2.injective.ne (by decide)⟩
  have hc := (Dart.exists h.1 h.2 (c := 1) (by decide)).choose_spec
  rw [turnClass, dif_pos h]
  congr 2
  exact Dart.ext hc.1 (by decide) hc.2.2

/-- Glued edges have one class. -/
theorem turnClass_across (t : K.Tet) (a b c : Fin 4) (ha : a ≠ c) (hb : b ≠ c) :
    (turnClass (K.mate (t, c)).1 (K.gluing (t, c) a) (K.gluing (t, c) b) :
      Option (Quotient (Perm.SameCycle.setoid (turn : Perm (Dart K v))))) =
        turnClass t a b := by
  by_cases h : K.vertex t a = v ∧ a ≠ b
  · obtain ⟨d, rfl, rfl, rfl⟩ := Dart.exists h.1 h.2 (c := 1) (by decide)
    obtain ⟨x, rfl⟩ := d.1.2.surjective c
    have hx : ∀ x : Fin 4, 0 ≠ x → 1 ≠ x → x = 2 ∨ x = 3 := by decide
    rw [turnClass_dart]
    rcases hx x (fun h => ha (congrArg _ h)) (fun h => hb (congrArg _ h)) with rfl | rfl
    · refine (turnClass_dart (turn d)).trans (congrArg some (Quotient.sound ?_))
      exact (Perm.sameCycle_apply_left (f := turn)).2 (Perm.SameCycle.refl _ _)
    · refine (turnClass_dart ((turn : Perm (Dart K v))⁻¹ d)).trans
        (congrArg some (Quotient.sound ?_))
      exact (Perm.sameCycle_symm_apply_left (f := turn)).2 (Perm.SameCycle.refl _ _)
  · have h' : ¬(K.vertex (K.mate (t, c)).1 (K.gluing (t, c) a) = v ∧
        K.gluing (t, c) a ≠ K.gluing (t, c) b) := by
      rwa [(K.vertex_gluing (t, c) a ha).1, (K.gluing (t, c)).injective.ne_iff]
    rw [turnClass, turnClass, dif_neg h, dif_neg h']

/-- Darts at one edge follow one another around it. -/
theorem vert_eq_iff (hK : IsGlued K) (d d' : Dart K v) :
    vert d = vert d' ↔ turn.SameCycle d d' := by
  constructor
  · intro h
    have h01 : ∀ d : Dart K v, d.1.2 0 ≠ d.1.2 1 := fun d => d.1.2.injective.ne (by decide)
    rcases edge_eq_iff.1 (hK.edge_eq _ _ _ (h01 d) _ _ _ (h01 d') (congrArg Subtype.val h)) with
      h | h
    · have := eq_of_endPair_eq (F := turnClass (v := v)) turnClass_across h
      rw [turnClass_dart, turnClass_dart] at this
      exact Quotient.exact (Option.some_injective _ this)
    · have := eq_of_endPair_eq (F := fun t a _ => K.vertex t a)
        (fun t a b c ha _ => (K.vertex_gluing (t, c) a ha).1) h
      exact absurd (K.vertex_injective _ (d'.2.2.trans (d.2.2.symm.trans this))) (h01 d')
  · refine eq_of_sameCycle (F := vert) fun d => Subtype.ext ?_
    have h := (K.vertex_gluing (d.1.1, d.1.2 2) (d.1.2 1) (d.1.2.injective.ne (by decide))).2
      (d.1.2 0) (d.1.2.injective.ne (by decide)) (d.1.2.injective.ne (by decide))
    change K.edge (turn d).1.1 ((turn d).1.2 0) ((turn d).1.2 1) = _
    rw [turn_val]
    exact h

/-- The map of the triangles cut off at a vertex. -/
def linkMap (hK : IsGlued K) (v : K.Vertex) : CombinatorialMapB (Dart K v)
    {e : K.Edge // v ∈ K.ends e} {f : K.Face // K.IsFaceAt v f}
    {t : K.Tet // ∃ i, K.vertex t i = v} where
  rot := turn
  flip := flip
  vert := vert
  edge := face
  face := tet
  flip_flip := across_across
  flip_ne d h := K.mate_fst_ne _ (congrArg (fun d : Dart K v => d.1.1) h)
  vert_surjective := by
    rintro ⟨e, he⟩
    obtain ⟨t, a, b, hab, rfl⟩ := K.exists_edge_eq e
    have he' := he
    rw [K.ends_edge t a b hab, Sym2.mem_iff] at he'
    rcases he' with h | h
    · obtain ⟨d, rfl, rfl, rfl⟩ := Dart.exists h.symm hab (c := 1) (by decide)
      exact ⟨d, rfl⟩
    · obtain ⟨d, rfl, rfl, rfl⟩ := Dart.exists h.symm hab.symm (c := 1) (by decide)
      exact ⟨d, Subtype.ext (K.edge_symm _ _ _)⟩
  edge_surjective := by
    rintro ⟨f, b, hb, hv⟩
    obtain ⟨d, h1, -, h2⟩ := Dart.exists hv hb (c := 3) (by decide)
    refine ⟨d, Subtype.ext ?_⟩
    change K.faceOf d.1.1 (d.1.2 3) = f
    rw [h1, h2, K.faceOf_side]
  face_surjective := by
    rintro ⟨t, i, hi⟩
    obtain ⟨d, rfl, -⟩ :=
      Dart.exists hi ((by decide : ∀ i : Fin 4, i ≠ i + 1) i) (c := 1) (by decide)
    exact ⟨d, rfl⟩
  vert_eq_iff := vert_eq_iff hK
  edge_eq_iff := face_eq_iff
  face_eq_iff d d' := by
    rw [tet_eq_iff, turn_inv_mul_flip]

/-- **The link map** is the official link of the vertex. -/
theorem isVertexLink_linkMap (hK : IsGlued K) {t : K.Tet} {a : Fin 4} (h : K.vertex t a = v) :
    IsVertexLink (LinkedComplexes.gluing K) ((LinkedComplexes.gluing K).vertex t a)
      (linkMap hK v) := by
  have he : ∀ x : K.Tet × Perm (Fin 4), Perm.sign x.2 = 1 ∧ K.vertex x.1 (x.2 0) = v ↔
      Perm.sign x.2 = 1 ∧ (LinkedComplexes.gluing K).vertex x.1 (x.2 0) =
        (LinkedComplexes.gluing K).vertex t a := fun x => and_congr_right fun _ =>
    ⟨fun hx => hK.vertex_eq _ _ _ _ (hx.trans h.symm), fun hx => (vertex_eq_of_eq hx).trans h⟩
  refine ⟨⟨t, a, rfl⟩, Equiv.subtypeEquivRight he, fun d => ⟨?_, ?_⟩⟩
  · change ((turn⁻¹ * flip : Perm (Dart K v)) d).1 = (d.1.1, d.1.2 * swap 1 2 * swap 2 3)
    rw [turn_inv_mul_flip]
    rfl
  · change (across d).1 = _
    rfl

/-- The other edge at the vertex of the face of a dart. -/
theorem vert_flip (d : Dart K v) : (vert (flip d)).1 = K.edge d.1.1 (d.1.2 0) (d.1.2 2) := by
  change K.edge (K.mate (d.1.1, d.1.2 3)).1 (K.gluing (d.1.1, d.1.2 3) (d.1.2 0))
    (K.gluing (d.1.1, d.1.2 3) (d.1.2 2)) = _
  exact ((K.vertex_gluing _ _ (d.1.2.injective.ne (by decide))).2 _
    (d.1.2.injective.ne (by decide)) (d.1.2.injective.ne (by decide)))

/-- The link map is triangulated. -/
theorem isTriangulation_linkMap (hK : IsGlued K) : IsTriangulation (linkMap hK v) where
  next_pow := by
    change (turn⁻¹ * flip) ^ 3 = 1
    rw [turn_inv_mul_flip]
    refine Equiv.ext fun d => Subtype.ext ?_
    rw [next_pow, (by decide : (swap 1 2 * swap 2 3 : Perm (Fin 4)) ^ 3 = 1), mul_one]
    rfl
  vert_flip_ne d h := by
    have h1 := congrArg (K.ends ·.1) h
    change K.ends (vert (flip d)).1 = K.ends (K.edge d.1.1 (d.1.2 0) (d.1.2 1)) at h1
    rw [vert_flip, K.ends_edge _ _ _ (d.1.2.injective.ne (by decide)),
      K.ends_edge _ _ _ (d.1.2.injective.ne (by decide)), Sym2.congr_right] at h1
    exact absurd (d.1.2.injective (K.vertex_injective _ h1)) (by decide)
  edge_next_ne d h := by
    change face ((turn⁻¹ * flip : Perm (Dart K v)) d) = face d at h
    rw [turn_inv_mul_flip] at h
    rcases (face_eq_iff _ _).1 h.symm with h | h
    · have h1 := DFunLike.congr_fun (congrArg (fun d : Dart K v => d.1.2) h) 1
      exact absurd (d.1.2.injective h1) (by decide)
    · exact K.mate_fst_ne _ (congrArg (fun d : Dart K v => d.1.1) h).symm
  face_flip_ne d h := K.mate_fst_ne _ (congrArg Subtype.val h)

/-- **The star spheres** of a vertex are the triangulated spheres with the incidences of its
link. -/
theorem isStarSphere_iff (hK : IsGlued K) (S : LinkSphere {t : K.Tet // ∃ i, K.vertex t i = v}
    {f : K.Face // K.IsFaceAt v f} {e : K.Edge // v ∈ K.ends e}) :
    K.IsStarSphere v S ↔ IsSphereOf (linkMap hK v) S := by
  have hs : ∀ (t : {t : K.Tet // ∃ i, K.vertex t i = v}) (f : {f : K.Face // K.IsFaceAt v f}),
      (∃ a, K.vertex t.1 a ≠ v ∧ K.faceOf t.1 a = f.1) ↔ ∃ d, tet d = t ∧ face d = f := by
    refine fun t f => ⟨fun ⟨a, ha, haf⟩ => ?_, fun ⟨d, hd, hf⟩ => ?_⟩
    · obtain ⟨t, i, hi⟩ := t
      obtain ⟨d, rfl, rfl, rfl⟩ :=
        Dart.exists (b := a) (c := 3) hi (fun h => ha (h ▸ hi)) (by decide)
      exact ⟨d, rfl, Subtype.ext haf⟩
    · subst hd hf
      exact ⟨d.1.2 3, fun h => absurd (d.1.2.injective (K.vertex_injective _ (h.trans d.2.2.symm)))
        (by decide), rfl⟩
  have hp : ∀ (f : {f : K.Face // K.IsFaceAt v f}) (e : {e : K.Edge // v ∈ K.ends e}),
      (∃ t a b c, K.faceOf t a = f.1 ∧ b ≠ a ∧ c ≠ a ∧ b ≠ c ∧ K.vertex t b = v ∧
        K.edge t b c = e.1) ↔ ∃ d, face d = f ∧ vert d = e := by
    refine fun f e => ⟨fun ⟨t, a, b, c, hf, hba, hca, hbc, hb, he⟩ => ?_, fun ⟨d, hd, he⟩ => ?_⟩
    · obtain ⟨d, rfl, rfl, rfl⟩ := Dart.exists (c := 3) hb hba (by decide)
      obtain ⟨x, rfl⟩ := d.1.2.surjective c
      rcases (by decide : ∀ x : Fin 4, 0 ≠ x → x ≠ 3 → x = 1 ∨ x = 2) x
        (fun h => hbc (congrArg _ h)) (fun h => hca (congrArg _ h)) with rfl | rfl
      · exact ⟨d, Subtype.ext hf, Subtype.ext he⟩
      · exact ⟨flip d, ((face_eq_iff _ _).2 (.inr rfl)).symm.trans (Subtype.ext hf),
          Subtype.ext ((vert_flip d).trans he)⟩
    · subst hd he
      exact ⟨d.1.1, d.1.2 3, d.1.2 0, d.1.2 1, rfl, d.1.2.injective.ne (by decide),
        d.1.2.injective.ne (by decide), d.1.2.injective.ne (by decide), d.2.2, rfl⟩
  exact ⟨fun h => ⟨fun t f => (h.mem_sides t f).trans (hs t f),
    fun f e => (h.mem_ends f e).trans (hp f e)⟩,
    fun h => ⟨fun t f => (h.mem_sides t f).trans (hs t f).symm,
    fun f e => (h.mem_ends f e).trans (hp f e).symm⟩⟩

/-- The official links of a vertex are isomorphic. -/
theorem exists_equiv_of_isVertexLink {τ D V E F D' V' E' F' : Type*} [Finite D] [Finite D']
    {g : TetrahedralGluing τ} {z : g.space} {M : CombinatorialMapB D V E F}
    {M' : CombinatorialMapB D' V' E' F'} (h : IsVertexLink g z M) (h' : IsVertexLink g z M') :
    ∃ e : D ≃ D', e.permCongr M.rot = M'.rot ∧ e.permCongr M.flip = M'.flip := by
  obtain ⟨-, e, he⟩ := h
  obtain ⟨-, e', he'⟩ := h'
  have hf : (e.trans e'.symm).permCongr M.flip = M'.flip := by
    refine Equiv.ext fun d => e'.injective (Subtype.ext ?_)
    rw [(he' d).2]
    simp [(he _).2]
  have hn : (e.trans e'.symm).permCongr (M.rot⁻¹ * M.flip) = M'.rot⁻¹ * M'.flip := by
    refine Equiv.ext fun d => e'.injective (Subtype.ext ?_)
    rw [(he' d).1, permCongr_apply, trans_apply, apply_symm_apply, (he _).1]
    simp
  refine ⟨e.trans e'.symm, ?_, hf⟩
  rw [show M.rot = M.flip * (M.rot⁻¹ * M.flip)⁻¹ by simp,
    show M'.rot = M'.flip * (M'.rot⁻¹ * M'.flip)⁻¹ by simp, ← hn, ← hf]
  exact (map_mul (e.trans e'.symm).permCongrHom M.flip _).trans
    (congrArg _ (map_inv (e.trans e'.symm).permCongrHom _))

/-- **A vertex has a star sphere** just when its official link is a sphere. -/
theorem exists_isStarSphere_iff (hK : IsGlued K) {t : K.Tet} {a : Fin 4} (h : K.vertex t a = v)
    {D V E F : Type*} [Finite D] {M : CombinatorialMapB D V E F}
    (hM : IsVertexLink (LinkedComplexes.gluing K) ((LinkedComplexes.gluing K).vertex t a) M) :
    (∃ S, K.IsStarSphere v S) ↔ M.HasGenus 0 := by
  simp only [isStarSphere_iff hK]
  refine (exists_isSphereOf_iff (isTriangulation_linkMap hK)).trans ⟨fun hg => ?_, fun hg => ?_⟩
  · obtain ⟨e, hr, hf⟩ := exists_equiv_of_isVertexLink (isVertexLink_linkMap hK h) hM
    exact hasGenus_of_equiv e hr hf hg
  · obtain ⟨e, hr, hf⟩ := exists_equiv_of_isVertexLink hM (isVertexLink_linkMap hK h)
    exact hasGenus_of_equiv e hr hf hg

end Published3.Links.VertexLinks
