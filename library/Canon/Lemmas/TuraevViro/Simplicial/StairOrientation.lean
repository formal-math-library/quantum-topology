/-
The orientation of the staircase over an oriented surface.
-/
import Canon.Lemmas.ShortProofs.TuraevViro.Composition.TrianglesAtEdge
import Canon.Lemmas.ShortProofs.TuraevViro.Staircase.Orientation

/-!
# The orientation of the staircase

Every tetrahedron of the staircase over a triangulated surface has one vertical edge.  Seen along
this edge, its two other vertices have the order of a triangle of the surface.

## Main results

* `TuraevViro.DiscClosure.exists_isOrientation_stair`
-/

open PreAbstractSimplicialComplex ShortProofs.TuraevViroExtended

namespace TuraevViro.DiscClosure

variable {n : ℕ} {ι : Type} {K : PreAbstractSimplicialComplex (Fin n)} {P : Set (Fin 3 → Fin n)}
  {v : ι → Fin n} (S : DiscClosure K P v) {a b c c' : Fin n}

/-- The triangle `abc` lies to the left of the edge from `a` to `b`. -/
def IsLeft (a b c : Fin n) : Prop :=
  ∃ (d : K.Dart) (t : K.OrdTriangle),
    d.1 = (a, b) ∧ S.face d = .inl t ∧ triangleVertices t = {a, b, c}

variable {S}

theorem IsLeft.ne (h : S.IsLeft a b c) : a ≠ b ∧ c ≠ a ∧ c ≠ b := by
  obtain ⟨d, t, hd, -, ht⟩ := h
  have h3 := (triangleVertices_mem t).2
  rw [ht] at h3
  have h₁ := Finset.card_le_two (a := a) (b := b)
  have h₂ := d.2.1
  rw [hd] at h₂
  refine ⟨h₂, ?_, ?_⟩ <;> rintro rfl
  · rw [Finset.insert_eq_of_mem (by simp), Finset.pair_comm] at h3
    omega
  · rw [Finset.pair_eq_singleton] at h3
    omega

theorem IsLeft.eq (h : S.IsLeft a b c) (h' : S.IsLeft a b c') : c = c' := by
  have hc := h.ne
  obtain ⟨d, t, hd, hdt, ht⟩ := h
  obtain ⟨d', t', hd', hdt', ht'⟩ := h'
  obtain rfl : d = d' := Subtype.ext (hd.trans hd'.symm)
  obtain rfl := Sum.inl_injective (hdt.symm.trans hdt')
  have : c ∈ ({a, b, c'} : Finset (Fin n)) := ht' ▸ ht ▸ by simp
  simpa [hc.2] using this

theorem IsLeft.rotate (h : S.IsLeft a b c) : S.IsLeft b c a := by
  classical
  have hc := h.ne
  obtain ⟨d, t, hd, hdt, ht⟩ := h
  obtain ⟨i, rfl⟩ := exists_eq_side S hdt
  have hv := triangleVertices_eq_side t (decide (![t.1.1, t.1.2.1, t.1.2.2] ∈ P)) i
  have hn : ∀ b i, (t.side b (i + 1)).1.1 = (t.side b i).1.2 := fun b i => by
    cases b <;> fin_cases i <;> rfl
  rw [hd] at hv
  have hc' : c ∈ triangleVertices t := ht ▸ by simp
  rw [hv] at hc'
  refine ⟨_, t, Prod.ext ((hn _ _).trans (congrArg Prod.snd hd)) ?_, face_side' S t (i + 1), ?_⟩
  · simpa [hc.2, eq_comm] using hc'
  · rw [ht]
    ext x
    simp only [Finset.mem_insert, Finset.mem_singleton]
    tauto

theorem IsLeft.not_swap (h : S.IsLeft a b c) : ¬ S.IsLeft b a c := fun h' => by
  obtain ⟨d, t, hd, hdt, ht⟩ := h
  obtain ⟨d', t', hd', hdt', ht'⟩ := h'
  obtain rfl : d' = d.swap := Subtype.ext (hd'.trans (congrArg Prod.swap hd).symm)
  obtain rfl : t = t' := triangleVertices_injective (by rw [ht, ht', Finset.insert_comm])
  exact face_ne_face_swap S hdt hdt'

variable (S) in
theorem isLeft_or (hab : a ≠ b) (hca : c ≠ a) (hcb : c ≠ b) (hf : {a, b, c} ∈ K.faces) :
    S.IsLeft a b c ∨ S.IsLeft b a c := by
  obtain ⟨t, ht⟩ := exists_triangle_of_mem_linkEdges (mem_linkEdges.2
    ⟨Finset.card_pair hcb.symm, by simp [hab, hca.symm], hf⟩)
  let d : K.Dart := ⟨(a, b), hab, mem_faces_of_subset hf (by simp [Finset.insert_subset_iff])
    (Finset.insert_nonempty _ _)⟩
  refine (face_eq_or_face_swap_eq S (d := d) (t := t) ?_).imp (fun h => ⟨d, t, rfl, h, ht⟩)
    fun h => ⟨d.swap, t, rfl, h, ht.trans (Finset.insert_comm _ _ _)⟩
  rw [ht]
  simp [d, Finset.insert_subset_iff]

/-- Across an edge of a triangle lies the other one. -/
theorem IsLeft.opposite (h : S.IsLeft a b c) (hf : {a, b, c'} ∈ K.faces) (ha : c' ≠ a)
    (hb : c' ≠ b) (hc : c' ≠ c) : S.IsLeft b a c' :=
  (isLeft_or S h.ne.1 ha hb hf).resolve_left fun h' => hc (h'.eq h)

variable (S) in
/-- The first edge of a positive triangle has the triangle on its left. -/
theorem isLeft_of_strictMono {t : Fin 3 → Fin n} (ht : StrictMono t)
    (hf : Finset.univ.image t ∈ K.faces) :
    t ∈ P ∧ S.IsLeft (t 0) (t 1) (t 2) ∨ t ∉ P ∧ S.IsLeft (t 2) (t 1) (t 0) := by
  classical
  have himg : Finset.univ.image t = {t 0, t 1, t 2} := by
    ext x
    simp [Fin.exists_fin_succ, eq_comm]
  let T : K.OrdTriangle := ⟨(t 0, t 1, t 2), ht (by decide), ht (by decide), himg ▸ hf⟩
  have hT : ![T.1.1, T.1.2.1, T.1.2.2] = t := by
    funext i
    fin_cases i <;> rfl
  have h := S.face_side T
  rw [hT] at h
  by_cases hP : t ∈ P
  · rw [decide_eq_true hP] at h
    exact .inl ⟨hP, _, T, rfl, h, rfl⟩
  · rw [decide_eq_false hP] at h
    refine .inr ⟨hP, _, T, rfl, h, ?_⟩
    ext x
    simp only [triangleVertices, T, Finset.mem_insert, Finset.mem_singleton]
    tauto

/-- In a simplex of the staircase no top copy comes before a bottom one. -/
theorem le_of_mem_collapseFaces {F : Set (Finset (Fin n))} {s : Finset (Fin (collapseCount ∅))}
    (hs : s ∈ collapseFaces ∅ F) (ha : bottomCopy ∅ a ∈ s) (hb : topCopy ∅ b ∈ s) : a ≤ b := by
  have h := hs.2 _ ha _ hb (Finset.notMem_empty _) (copyLevel_bottomCopy a)
    ((copyLevel_topCopy b).trans (by simp))
  rwa [copyBase_bottomCopy, copyBase_topCopy] at h

variable (S) in
/-- The first two of four vertices are the copies of one vertex of the surface, and the triangle
below lies to the left of the edge to the third one. -/
def IsUpright (x : Fin 4 → Fin (collapseCount (∅ : Finset (Fin n)))) : Prop :=
  ∃ a, x 0 = bottomCopy ∅ a ∧ x 1 = topCopy ∅ a ∧
    S.IsLeft a (copyBase ∅ (x 2)) (copyBase ∅ (x 3))

variable {x y : Fin 4 → Fin (collapseCount (∅ : Finset (Fin n)))}

/-- Two copies of a vertex. -/
theorem eq_copies {z z' : Fin (collapseCount (∅ : Finset (Fin n)))} (h : z ≠ z')
    (hz : copyBase ∅ z = a) (hz' : copyBase ∅ z' = a) :
    z = bottomCopy ∅ a ∧ z' = topCopy ∅ a ∨ z' = bottomCopy ∅ a ∧ z = topCopy ∅ a := by
  subst hz
  have h₁ := eq_bottomCopy_or_topCopy z
  have h₂ := eq_bottomCopy_or_topCopy z'
  rw [hz'] at h₂
  grind

/-- Two copies of another vertex are not on both sides of a vertical edge. -/
theorem copyBase_ne {F : Set (Finset (Fin n))} {s s' : Finset (Fin (collapseCount ∅))}
    (hs : s ∈ collapseFaces ∅ F) (hs' : s' ∈ collapseFaces ∅ F) (h₀ : bottomCopy ∅ a ∈ s)
    (h₁ : topCopy ∅ a ∈ s) (h₀' : bottomCopy ∅ a ∈ s') (h₁' : topCopy ∅ a ∈ s')
    {z z' : Fin (collapseCount ∅)} (hz : z ∈ s) (hz' : z' ∈ s') (hne : z ≠ z')
    (hza : copyBase ∅ z ≠ a) : copyBase ∅ z ≠ copyBase ∅ z' := fun h => hza (by
  obtain ⟨h, h'⟩ | ⟨h, h'⟩ := eq_copies hne rfl h.symm
  · exact (le_of_mem_collapseFaces hs (h ▸ hz) h₁).antisymm
      (le_of_mem_collapseFaces hs' h₀' (h' ▸ hz'))
  · exact (le_of_mem_collapseFaces hs' (h ▸ hz') h₁').antisymm
      (le_of_mem_collapseFaces hs h₀ (h' ▸ hz)))

theorem IsUpright.exists_perm (hx : S.IsUpright x)
    (hxf : Finset.univ.image x ∈ collapseFaces ∅ K.faces) (hy : Function.Injective y)
    (hyf : Finset.univ.image y ∈ collapseFaces ∅ K.faces) {i : Fin 4} (hi : x i ≠ y i)
    (hoff : ∀ j, j ≠ i → x j = y j) :
    ∃ τ : Equiv.Perm (Fin 4), τ.sign = -1 ∧ S.IsUpright (y ∘ τ) := by
  obtain ⟨a, h₀, h₁, hl⟩ := hx
  have hxm (j : Fin 4) : x j ∈ Finset.univ.image x := Finset.mem_image_of_mem x (Finset.mem_univ j)
  have hym (j : Fin 4) : y j ∈ Finset.univ.image y := Finset.mem_image_of_mem y (Finset.mem_univ j)
  have hyK {s : Finset (Fin n)} (hs : ∀ z ∈ s, ∃ j, copyBase ∅ (y j) = z) (hne : s.Nonempty) :
      s ∈ K.faces :=
    mem_faces_of_subset hyf.1 (fun z hz => by
      obtain ⟨j, rfl⟩ := hs z hz
      exact Finset.mem_image_of_mem _ (hym j)) hne
  obtain ⟨hab, hca, hcb⟩ := hl.ne
  have hx₀ := h₀ ▸ hxm 0
  have hx₁ := h₁ ▸ hxm 1
  by_cases hi' : i = 0 ∨ i = 1
  · have h₂ := hoff 2 (by rintro rfl; simp at hi')
    have h₃ := hoff 3 (by rintro rfl; simp at hi')
    rw [h₂, h₃] at hl hcb
    rw [h₂] at hab
    rw [h₃] at hca
    have key {e : Fin n} {p q r s : Fin 4} (τ : Equiv.Perm (Fin 4)) (hs : τ.sign = -1)
        (hτ : ∀ j, τ j = ![p, q, r, s] j) (hp : y p = bottomCopy ∅ e ∧ y q = topCopy ∅ e)
        (h : S.IsLeft e (copyBase ∅ (y r)) (copyBase ∅ (y s))) :
        ∃ τ : Equiv.Perm (Fin 4), τ.sign = -1 ∧ S.IsUpright (y ∘ τ) :=
      ⟨τ, hs, e, by rw [Function.comp_apply, hτ]; exact hp.1,
        by rw [Function.comp_apply, hτ]; exact hp.2, by
          rwa [Function.comp_apply, hτ, Function.comp_apply, hτ]⟩
    -- the new vertex lies over one of the others
    have hcard {k : Fin 4} (hk : copyBase ∅ (y k) = a) (hz : copyBase ∅ (y i) ≠ a) :
        copyBase ∅ (y 2) = copyBase ∅ (y i) ∨ copyBase ∅ (y 3) = copyBase ∅ (y i) := by
      by_contra! h
      have h4 := S.card_le_three _ (hyK (s := {copyBase ∅ (y i), a, copyBase ∅ (y 2),
        copyBase ∅ (y 3)}) (by simp [← hk]) (Finset.insert_nonempty _ _))
      rw [Finset.card_insert_of_notMem (by simp [hz, h.1.symm, h.2.symm]),
        Finset.card_eq_three.2 ⟨_, _, _, hab, hca.symm, hcb.symm, rfl⟩] at h4
      omega
    obtain rfl | rfl := hi'
    · have h₁' := (hoff 1 (by decide)).symm.trans h₁
      have hz : copyBase ∅ (y 0) ≠ a := fun h => by
        obtain h' | h' := eq_bottomCopy_or_topCopy (y 0) <;> rw [h] at h'
        exacts [hi (h₀.trans h'.symm), absurd (hy (h'.trans h₁'.symm)) (by decide)]
      have hcop {p} (hp : copyBase ∅ (y p) = copyBase ∅ (y 0)) (h0 : 0 ≠ p) (hxp : x p = y p) :
          y p = bottomCopy ∅ (copyBase ∅ (y p)) ∧ y 0 = topCopy ∅ (copyBase ∅ (y p)) :=
        (eq_copies (hy.ne h0) hp.symm rfl).resolve_left fun h => hz (hp.symm.trans
          ((le_of_mem_collapseFaces hyf (h.1 ▸ hym 0) (h₁' ▸ hym 1)).antisymm
            (le_of_mem_collapseFaces hxf hx₀ (h.2 ▸ hxp ▸ hxm p))))
      have ha : copyBase ∅ (y 1) = a := by rw [h₁', copyBase_topCopy]
      rw [← ha] at hl
      obtain h | h := hcard ha hz
      · exact key (p := 2) (q := 0) (.swap 0 2 * .swap 2 3 * .swap 3 1) (by decide) (by decide)
          (hcop h (by decide) h₂) hl.rotate
      · exact key (p := 3) (q := 0) (finRotate 4)⁻¹ (by decide) (by decide)
          (hcop h (by decide) h₃) hl.rotate.rotate
    · have h₀' := (hoff 0 (by decide)).symm.trans h₀
      have hz : copyBase ∅ (y 1) ≠ a := fun h => by
        obtain h' | h' := eq_bottomCopy_or_topCopy (y 1) <;> rw [h] at h'
        exacts [absurd (hy (h'.trans h₀'.symm)) (by decide), hi (h₁.trans h'.symm)]
      have hcop {p} (hp : copyBase ∅ (y p) = copyBase ∅ (y 1)) (h1 : 1 ≠ p) (hxp : x p = y p) :
          y 1 = bottomCopy ∅ (copyBase ∅ (y p)) ∧ y p = topCopy ∅ (copyBase ∅ (y p)) :=
        (eq_copies (hy.ne h1) hp.symm rfl).resolve_right fun h => hz (hp.symm.trans
          ((le_of_mem_collapseFaces hxf (h.1 ▸ hxp ▸ hxm p) hx₁).antisymm
            (le_of_mem_collapseFaces hyf (h₀' ▸ hym 0) (h.2 ▸ hym 1))))
      have ha : copyBase ∅ (y 0) = a := by rw [h₀', copyBase_bottomCopy]
      rw [← ha] at hl
      obtain h | h := hcard ha hz
      · exact key (p := 1) (q := 2) (finRotate 4) (by decide) (by decide)
          (hcop h (by decide) h₂) hl.rotate
      · exact key (p := 1) (q := 3) (.swap 1 3 * .swap 3 2 * .swap 2 0) (by decide) (by decide)
          (hcop h (by decide) h₃) hl.rotate.rotate
  · rw [not_or] at hi'
    have h₀' := (hoff 0 (Ne.symm hi'.1)).symm.trans h₀
    have h₁' := (hoff 1 (Ne.symm hi'.2)).symm.trans h₁
    have hy₀ := h₀' ▸ hym 0
    have hy₁ := h₁' ▸ hym 1
    have hya : copyBase ∅ (y i) ≠ a := fun h => by
      obtain h | h := eq_bottomCopy_or_topCopy (y i)
      · exact hi'.1 (hy (by rw [h, h₀', ‹copyBase ∅ (y i) = a›]))
      · exact hi'.2 (hy (by rw [h, h₁', ‹copyBase ∅ (y i) = a›]))
    have hxy : copyBase ∅ (y i) ≠ copyBase ∅ (x i) :=
      copyBase_ne hyf hxf hy₀ hy₁ hx₀ hx₁ (hym i) (hxm i) hi.symm hya
    have hyy {j} (hj : i ≠ j) : copyBase ∅ (y i) ≠ copyBase ∅ (y j) :=
      copyBase_ne hyf hyf hy₀ hy₁ hy₀ hy₁ (hym i) (hym j) (hy.ne hj) hya
    refine ⟨Equiv.swap 2 3, Equiv.Perm.sign_swap (by decide), a, h₀', h₁', ?_⟩
    change S.IsLeft a (copyBase ∅ (y 3)) (copyBase ∅ (y 2))
    have ha : copyBase ∅ (y 0) = a := by rw [h₀', copyBase_bottomCopy]
    obtain rfl | rfl : i = 2 ∨ i = 3 := by omega
    · rw [hoff 3 (by decide)] at hl
      exact hl.rotate.rotate.opposite (hyK (by simp [← ha]) (Finset.insert_nonempty _ _))
        (hyy (by decide)) hya hxy
    · rw [hoff 2 (by decide)] at hl
      exact (hl.opposite (hyK (by simp [← ha]) (Finset.insert_nonempty _ _)) hya
        (hyy (by decide)) hxy).rotate

variable (S) in
/-- A tetrahedron of the staircase is upright in one order. -/
theorem exists_isUpright (hx : Function.Injective x)
    (hxf : Finset.univ.image x ∈ collapseFaces ∅ K.faces) :
    ∃ π : Equiv.Perm (Fin 4), ∀ π' : Equiv.Perm (Fin 4), S.IsUpright (x ∘ π') ↔ π' = π := by
  have hxm (j : Fin 4) : x j ∈ Finset.univ.image x := Finset.mem_image_of_mem x (Finset.mem_univ j)
  obtain ⟨i, -, j, -, hij, h⟩ := Finset.exists_ne_map_eq_of_card_lt_of_maps_to
    (s := Finset.univ) (f := fun i => copyBase ∅ (x i)) ((S.card_le_three _ hxf.1).trans_lt
      (by simp)) fun i _ => Finset.mem_image_of_mem _ (hxm i)
  obtain ⟨a, i, j, hij, hi, hj⟩ : ∃ a i j, i ≠ j ∧ x i = bottomCopy ∅ a ∧ x j = topCopy ∅ a := by
    obtain h | h := eq_copies (hx.ne hij) rfl h.symm
    exacts [⟨_, i, j, hij, h⟩, ⟨_, j, i, hij.symm, h⟩]
  obtain ⟨π, rfl, rfl⟩ : ∃ π : Equiv.Perm (Fin 4), π 0 = i ∧ π 1 = j := by
    clear hi hj
    revert i j
    decide
  have h₀ := hi ▸ hxm (π 0)
  have h₁ := hj ▸ hxm (π 1)
  have ha {k : Fin 4} (hk0 : k ≠ π 0) (hk1 : k ≠ π 1) : copyBase ∅ (x k) ≠ a := fun h => by
    obtain h' | h' := eq_bottomCopy_or_topCopy (x k) <;> rw [h] at h'
    exacts [hk0 (hx (h'.trans hi.symm)), hk1 (hx (h'.trans hj.symm))]
  have h2 := ha (π.injective.ne (by decide : (2 : Fin 4) ≠ 0)) (π.injective.ne (by decide))
  have h3 := ha (π.injective.ne (by decide : (3 : Fin 4) ≠ 0)) (π.injective.ne (by decide))
  have h23 := copyBase_ne hxf hxf h₀ h₁ h₀ h₁ (hxm (π 3)) (hxm (π 2))
    (hx.ne (π.injective.ne (by decide))) h3
  have hf : {a, copyBase ∅ (x (π 2)), copyBase ∅ (x (π 3))} ∈ K.faces :=
    mem_faces_of_subset hxf.1 (by
      have h := Finset.mem_image_of_mem (copyBase ∅) h₀
      rw [copyBase_bottomCopy] at h
      simp only [Finset.insert_subset_iff, Finset.singleton_subset_iff]
      exact ⟨h, Finset.mem_image_of_mem _ (hxm _), Finset.mem_image_of_mem _ (hxm _)⟩)
      (Finset.insert_nonempty _ _)
  obtain ⟨π, hπ⟩ : ∃ π : Equiv.Perm (Fin 4), S.IsUpright (x ∘ π) := by
    obtain h | h := isLeft_or S h2.symm h3 h23 hf
    · exact ⟨π, a, hi, hj, h⟩
    · refine ⟨π * Equiv.swap 2 3, a, ?_⟩
      simp only [Function.comp_apply, Equiv.Perm.mul_apply]
      exact ⟨hi, hj, h.rotate⟩
  refine ⟨π, fun π' => ⟨fun h => ?_, fun h => h ▸ hπ⟩⟩
  obtain ⟨a, h₀, h₁, hl⟩ := hπ
  obtain ⟨a', h₀', h₁', hl'⟩ := h
  have hm (π : Equiv.Perm (Fin 4)) (j : Fin 4) : (x ∘ π) j ∈ Finset.univ.image x := hxm _
  obtain rfl : a' = a := by
    by_contra hne
    refine copyBase_ne hxf hxf (h₀ ▸ hm π 0) (h₁ ▸ hm π 1) (h₀ ▸ hm π 0) (h₁ ▸ hm π 1)
      (h₀' ▸ hm π' 0) (h₁' ▸ hm π' 1)
      (fun h => Finset.notMem_empty _ (mem_of_bottomCopy_eq_topCopy h).2)
      (by rwa [copyBase_bottomCopy]) ?_
    rw [copyBase_bottomCopy, copyBase_topCopy]
  have hσ : ∀ σ : Equiv.Perm (Fin 4), σ 0 = 0 → σ 1 = 1 → σ = 1 ∨ σ = Equiv.swap 2 3 := by decide
  obtain h | h := hσ (π⁻¹ * π') (Equiv.Perm.inv_eq_iff_eq.2 (hx (h₀'.trans h₀.symm)))
    (Equiv.Perm.inv_eq_iff_eq.2 (hx (h₁'.trans h₁.symm)))
  · exact (inv_mul_eq_one.1 h).symm
  · obtain rfl := inv_mul_eq_iff_eq_mul.1 h
    exact absurd hl'.rotate.rotate hl.not_swap

/-- The staircase over a surface has dimension three. -/
theorem card_le_four {F : Set (Finset (Fin n))} (hF : ∀ s ∈ F, s.card ≤ 3)
    {s : Finset (Fin (collapseCount ∅))} (hs : s ∈ collapseFaces ∅ F) : s.card ≤ 4 := by
  have h3 := hF _ hs.1
  by_cases h : Set.InjOn (copyBase (∅ : Finset (Fin n))) s
  · rw [← Finset.card_image_of_injOn h]
    omega
  obtain ⟨z, hz, z', hz', h, hne⟩ : ∃ z ∈ s, ∃ z' ∈ s, copyBase ∅ z = copyBase ∅ z' ∧ z ≠ z' := by
    simpa [Set.InjOn] using h
  obtain ⟨a, h₀, h₁⟩ : ∃ a, bottomCopy ∅ a ∈ s ∧ topCopy ∅ a ∈ s := by
    obtain h | h := eq_copies hne rfl h.symm
    exacts [⟨_, h.1 ▸ hz, h.2 ▸ hz'⟩, ⟨_, h.1 ▸ hz', h.2 ▸ hz⟩]
  have hi : Set.InjOn (copyBase (∅ : Finset (Fin n))) (s.erase (bottomCopy ∅ a)) := by
    intro z hz z' hz' h
    obtain ⟨hz, hzs⟩ := Finset.mem_erase.1 hz
    obtain ⟨hz', hzs'⟩ := Finset.mem_erase.1 hz'
    by_contra hne
    refine copyBase_ne hs hs h₀ h₁ h₀ h₁ hzs hzs' hne (fun ha => ?_) h
    obtain h | h := eq_copies hne ha (h.symm.trans ha)
    exacts [hz h.1, hz' h.1]
  have h4 := Finset.card_le_card (Finset.image_subset_image (f := copyBase ∅)
    (Finset.erase_subset (bottomCopy ∅ a) s))
  rw [Finset.card_image_of_injOn hi, Finset.card_erase_of_mem h₀] at h4
  omega

/-- **The staircase over an oriented surface is oriented.** -/
theorem exists_isOrientation_stair (S : DiscClosure K P v) :
    ∃ O : Set (Fin 4 → Fin (collapseCount (∅ : Finset (Fin n)))),
      (collapsePre ∅ K).IsOrientation O ∧ ∀ t : Fin 3 → Fin n, StrictMono t →
        Finset.univ.image t ∈ K.faces → (stairTetrahedron ∅ t 2 ∈ O ↔ t ∈ P) := by
  let O : Set (Fin 4 → Fin (collapseCount (∅ : Finset (Fin n)))) :=
    {x | Function.Injective x ∧ Finset.univ.image x ∈ collapseFaces ∅ K.faces ∧
      ∃ π : Equiv.Perm (Fin 4), π.sign = 1 ∧ S.IsUpright (x ∘ π)}
  have hO {x} (hx : Function.Injective x) (hf : Finset.univ.image x ∈ collapseFaces ∅ K.faces)
      {π : Equiv.Perm (Fin 4)} (hπ : S.IsUpright (x ∘ π)) : x ∈ O ↔ π.sign = 1 := by
    refine ⟨fun ⟨_, _, σ, hσ, hu⟩ => ?_, fun h => ⟨hx, hf, π, h, hπ⟩⟩
    obtain ⟨ρ, hρ⟩ := exists_isUpright S hx hf
    rw [(hρ π).1 hπ, ← (hρ σ).1 hu, hσ]
  refine ⟨O, ⟨fun x hx => ⟨hx.1, hx.2.1⟩, fun x hx hf π => ?_, fun x y hx hxf hy hyf h0 hoff => ?_,
    Set.toFinite _, fun s => card_le_four S.card_le_three⟩, fun t ht hf => ?_⟩
  · obtain ⟨ρ, hρ⟩ := exists_isUpright S hx hf
    have hu : S.IsUpright ((x ∘ π) ∘ ⇑(π⁻¹ * ρ)) := by
      have h := (hρ ρ).2 rfl
      rwa [← mul_inv_cancel_left π ρ] at h
    rw [hO hx hf ((hρ ρ).2 rfl), hO (hx.comp π.injective) (by rwa [image_comp_perm]) hu]
    rw [map_mul, Equiv.Perm.sign_inv]
    obtain h | h := Int.units_eq_one_or π.sign <;> obtain h' | h' := Int.units_eq_one_or ρ.sign <;>
      simp [h, h']
  · obtain ⟨ρ, hρ⟩ := exists_isUpright S hx hxf
    have hρ := (hρ ρ).2 rfl
    obtain ⟨τ, hτ, hu⟩ := hρ.exists_perm (y := y ∘ ρ) (i := ρ⁻¹ 0) (by rwa [image_comp_perm])
      (hy.comp ρ.injective) (by rwa [image_comp_perm]) (by simpa using h0) fun j hj =>
        hoff _ fun h => hj (Equiv.Perm.eq_inv_iff_eq.2 h)
    rw [hO hx hxf hρ, hO hy hyf (π := ρ * τ) hu, map_mul, hτ]
    obtain h' | h' := Int.units_eq_one_or ρ.sign <;> simp [h']
  · have hm := stairTetrahedron_mem (c := ∅) ht hf 2
    have hi := (strictMono_stairTetrahedron (c := ∅) ht (Finset.notMem_empty (t 2))).injective
    have hb (j : Fin 4) : copyBase ∅ (stairTetrahedron ∅ t 2 j) = ![t 0, t 1, t 2, t 2] j := by
      fin_cases j <;> simp [stairTetrahedron, copyBase_bottomCopy, copyBase_topCopy]
    obtain ⟨h, hl⟩ | ⟨h, hl⟩ := S.isLeft_of_strictMono ht hf
    · refine iff_of_true ((hO hi hm (π := Equiv.swap 0 2 * Equiv.swap 1 3)
        ⟨t 2, rfl, rfl, ?_⟩).2 (by decide)) h
      change S.IsLeft (t 2) (copyBase ∅ (stairTetrahedron ∅ t 2 0))
        (copyBase ∅ (stairTetrahedron ∅ t 2 1))
      rw [hb, hb]
      exact hl.rotate.rotate
    · refine iff_of_false (fun hx => absurd ((hO hi hm
        (π := Equiv.swap 0 2 * Equiv.swap 1 3 * Equiv.swap 2 3) ⟨t 2, rfl, rfl, ?_⟩).1 hx)
          (by decide)) h
      change S.IsLeft (t 2) (copyBase ∅ (stairTetrahedron ∅ t 2 1))
        (copyBase ∅ (stairTetrahedron ∅ t 2 0))
      rw [hb, hb]
      exact hl

end TuraevViro.DiscClosure
