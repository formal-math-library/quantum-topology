/-
The corners cut off by the sides of a piece and the sign of its polygon.
-/
import Canon.Lemmas.NormalSurface.Gluing.SurfacePolygons
import Canon.Lemmas.NormalSurface.Gluing.GluedLayouts
import Canon.Lemmas.NormalSurfaces.Surface.PieceFaces
import Canon.Lemmas.NormalSurfaces.OrbitCount.Cells

/-!
# The corners at the sides of a piece

A side of a piece lies on one of the arcs that the piece leaves in the face.  With the faces before
and after it this names all four labels, and their parity, corrected by the marked side of the
corner, is the same at all sides: it compares the polygon with the marked side.

## Main definitions and results

* `NormalSurfaces.sideCorner`, `NormalSurfaces.sideSign`: the corner and the sign read at a side.
* `NormalSurfaces.IsTrace`: the arcs of a piece in the faces.
* `NormalSurfaces.IsTrace.sideSign_eq`: the sign is the same at all sides.
-/

open Set Metric NormalSurface

namespace NormalSurfaces

open OrbitCount

/-- The label other than three given ones. -/
def fourthLabel (a p q : Fin 4) : Fin 4 :=
  if 0 ≠ a ∧ 0 ≠ p ∧ 0 ≠ q then 0
  else if 1 ≠ a ∧ 1 ≠ p ∧ 1 ≠ q then 1
  else if 2 ≠ a ∧ 2 ≠ p ∧ 2 ≠ q then 2 else 3

/-- The parity of the order `a, b, p, q` of the four labels. -/
def cornerParity (a b p q : Fin 4) : Bool :=
  decide (b < a) ^^ decide (p < a) ^^ decide (q < a) ^^ decide (p < b) ^^ decide (q < b) ^^
    decide (q < p)

/-- The corner cut off by the side `l`. -/
def sideCorner {n : ℕ} [NeZero n] (face : Fin n → Fin 4) (l : Fin n) : Fin 4 :=
  fourthLabel (face l) (face (l - 1)) (face (l + 1))

/-- The parity of the face, the corner and the faces before and after, corrected by the marked
side of the corner. -/
def sideSign {n : ℕ} [NeZero n] (k : Fin 10) (face : Fin n → Fin 4) (l : Fin n) : Bool :=
  cornerParity (face l) (sideCorner face l) (face (l - 1)) (face (l + 1)) ^^
    offSide k (sideCorner face l)

/-- A relabelling changes the parity by its own. -/
theorem cornerParity_map (σ : Equiv.Perm (Fin 4)) {a b p q : Fin 4}
    (hd : a ≠ b ∧ a ≠ p ∧ a ≠ q ∧ b ≠ p ∧ b ≠ q ∧ p ≠ q) :
    cornerParity (σ a) (σ b) (σ p) (σ q) =
      (cornerParity a b p q ^^ !decide (Equiv.Perm.sign σ = 1)) := by
  have key : ∀ π : Equiv.Perm (Fin 4),
      cornerParity (π 0) (π 1) (π 2) (π 3) = !decide (Equiv.Perm.sign π = 1) := by decide
  obtain ⟨π, rfl, rfl, rfl, rfl⟩ : ∃ π : Equiv.Perm (Fin 4), π 0 = a ∧ π 1 = b ∧ π 2 = p ∧
      π 3 = q := by
    have hinj : Function.Injective ![a, b, p, q] := by
      intro i j h
      fin_cases i <;> fin_cases j <;> simp_all
    exact ⟨Equiv.ofBijective _ (Finite.injective_iff_bijective.1 hinj), rfl, rfl, rfl, rfl⟩
  have h := key (σ * π)
  simp only [Equiv.Perm.mul_apply] at h
  rw [h, key π, map_mul]
  rcases Int.units_eq_one_or (Equiv.Perm.sign σ) with e | e <;>
    rcases Int.units_eq_one_or (Equiv.Perm.sign π) with e' | e' <;> simp [e, e']

/-- The arcs `A a b` of a piece of the type `k` at the corners `b` of the faces `a`. -/
structure IsTrace (k : Fin 10) (D : Set (stdSimplex ℝ (Fin 4)))
    (A : Fin 4 → Fin 4 → Set (stdSimplex ℝ (Fin 4))) : Prop where
  /-- They are corner arcs. -/
  isCornerArc : ∀ a b, arcNumber k a b = 1 → IsCornerArc a b (A a b)
  /-- There are no others. -/
  eq_empty : ∀ a b, arcNumber k a b ≠ 1 → A a b = ∅
  /-- They are disjoint in each face. -/
  disjoint : ∀ a b b', b ≠ b' → Disjoint (A a b) (A a b')
  /-- They are the trace of the piece. -/
  inter_faceSet : ∀ a, D ∩ faceSet a = ⋃ b, A a b

variable {k : Fin 10} {D : Set (stdSimplex ℝ (Fin 4))}
  {A : Fin 4 → Fin 4 → Set (stdSimplex ℝ (Fin 4))} {n : ℕ} [NeZero n]
  {h : ℂ → stdSimplex ℝ (Fin 4)} {face : Fin n → Fin 4}

/-- A nonempty arc is one of the arcs of the type. -/
theorem IsTrace.arcNumber_eq_one (hA : IsTrace k D A) {a b : Fin 4}
    {y : stdSimplex ℝ (Fin 4)} (hy : y ∈ A a b) : arcNumber k a b = 1 :=
  by_contra fun hne => by rw [hA.eq_empty a b hne] at hy; exact hy

/-- The closed side lies in its face. -/
theorem rim_mem_inter_faceSet (hP : IsPolygonPiece D h face) (l : Fin n) {t : ℝ}
    (ht : t ∈ Icc (0 : ℝ) 1) : h (Surface.rim n ((l : ℕ) + t)) ∈ D ∩ faceSet (face l) := by
  refine ⟨hP.image_eq ▸ mem_image_of_mem h (Surface.rim_mem_closedBall _ _), ?_⟩
  rcases eq_or_lt_of_le ht.1 with rfl | h0
  · exact (hP.start l _).2 (Or.inr rfl)
  rcases eq_or_lt_of_le ht.2 with rfl | h1
  · exact (hP.corner l _).2 (Or.inl rfl)
  · exact (hP.side l t ⟨h0, h1⟩ _).2 rfl

/-- The two ends of a side differ. -/
theorem rim_start_ne_end (hP : IsPolygonPiece D h face) (hn : 2 ≤ n) (l : Fin n) :
    h (Surface.rim n ((l : ℕ) + (0 : ℝ))) ≠ h (Surface.rim n ((l : ℕ) + 1)) := fun e => by
  obtain ⟨m, hm⟩ := (Surface.rim_eq_rim_iff (NeZero.ne n)).1
    (hP.injOn (Surface.rim_mem_closedBall _ _) (Surface.rim_mem_closedBall _ _) e)
  have h1 : ((-1 : ℤ) : ℝ) = ((m * n : ℤ) : ℝ) := by push_cast; linarith
  have h2 : (-1 : ℤ) = m * n := by exact_mod_cast h1
  have hn' : (2 : ℤ) ≤ n := by exact_mod_cast hn
  rcases lt_trichotomy m 0 with h3 | h3 | h3 <;> nlinarith

/-- **A side lies on one arc, at the label left by the three faces at it.** -/
theorem IsTrace.side_spec (hA : IsTrace k D A) (hP : IsPolygonPiece D h face) (hn : 2 ≤ n)
    (l : Fin n) :
    (face l ≠ sideCorner face l ∧ face l ≠ face (l - 1) ∧ face l ≠ face (l + 1) ∧
        sideCorner face l ≠ face (l - 1) ∧ sideCorner face l ≠ face (l + 1) ∧
        face (l - 1) ≠ face (l + 1)) ∧
      arcNumber k (face l) (sideCorner face l) = 1 ∧
      ∀ t ∈ Icc (0 : ℝ) 1,
        h (Surface.rim n ((l : ℕ) + t)) ∈ A (face l) (sideCorner face l) := by
  set a := face l
  set g : ℝ → stdSimplex ℝ (Fin 4) := fun t => h (Surface.rim n ((l : ℕ) + t))
  have hg : ∀ t ∈ Icc (0 : ℝ) 1, g t ∈ ⋃ b, A a b := fun t ht =>
    hA.inter_faceSet a ▸ rim_mem_inter_faceSet hP l ht
  obtain ⟨b, hb⟩ := mem_iUnion.1 (hg 0 (left_mem_Icc.2 zero_le_one))
  have hab := hA.arcNumber_eq_one hb
  have hcl : ∀ c, IsClosed (A a c) := fun c => by
    by_cases hc : arcNumber k a c = 1
    · exact (hA.isCornerArc a c hc).isClosed
    · rw [hA.eq_empty a c hc]; exact isClosed_empty
  have hside : ∀ t ∈ Icc (0 : ℝ) 1, g t ∈ A a b := by
    intro t ht
    have hpre : IsPreconnected (g '' Icc (0 : ℝ) 1) :=
      isPreconnected_Icc.image _ (hP.continuousOn.comp_continuous
        ((Surface.continuous_rim _).comp (by fun_prop))
          fun _ => Surface.rim_mem_closedBall _ _).continuousOn
    by_contra hne
    obtain ⟨c, hc⟩ := mem_iUnion.1 (hg t ht)
    obtain ⟨y, hy, hyb, hyo⟩ := isPreconnected_closed_iff.1 hpre (A a b)
      (⋃ c ∈ ({b}ᶜ : Set (Fin 4)), A a c) (hcl b)
      ((toFinite _).isClosed_biUnion fun c _ => hcl c)
      (by
        rintro _ ⟨u, hu, rfl⟩
        obtain ⟨c, hc⟩ := mem_iUnion.1 (hg u hu)
        by_cases hcb : c = b
        · exact Or.inl (hcb ▸ hc)
        · exact Or.inr (mem_biUnion (show c ∈ ({b}ᶜ : Set (Fin 4)) from hcb) hc))
      ⟨g 0, ⟨0, left_mem_Icc.2 zero_le_one, rfl⟩, hb⟩
      ⟨g t, ⟨t, ht, rfl⟩, mem_biUnion (show c ∈ ({b}ᶜ : Set (Fin 4)) from
        fun e => hne (mem_singleton_iff.1 e ▸ hc)) hc⟩
    obtain ⟨c, hcb, hyc⟩ := mem_iUnion₂.1 hyo
    exact Set.disjoint_left.1 (hA.disjoint a b c fun e => hcb e.symm) hyb hyc
  have harc := hA.isCornerArc a b hab
  have hend : ∀ (u : ℝ) (p : Fin 4), u ∈ Icc (0 : ℝ) 1 → p ≠ a →
      (∀ i, (g u : Fin 4 → ℝ) i = 0 ↔ i = p ∨ i = a) →
      b ≠ p ∧ ∃ c, c ≠ a ∧ c ≠ b ∧ c ≠ p ∧ g u ∈ edgeOf b c := by
    intro u p hu hpa hz
    obtain ⟨c, hca, hcb, hc⟩ := harc.exists_edge_of_mem (hside u hu)
      ⟨(hz a).2 (Or.inr rfl), p, hpa, (hz p).2 (Or.inl rfl)⟩
    obtain ⟨d, hda, hdb, hdc⟩ :=
      (by decide : ∀ a b c : Fin 4, ∃ d, d ≠ a ∧ d ≠ b ∧ d ≠ c) a b c
    obtain rfl : d = p := ((hz d).1 (hc d hdb hdc)).resolve_right hda
    exact ⟨hdb.symm, c, hca, hcb, hdc.symm, hc⟩
  have hp : face (l - 1) ≠ a := by
    have := hP.face_ne (l - 1)
    rwa [sub_add_cancel] at this
  obtain ⟨hbp, c, hca, hcb, hcp, hc⟩ :=
    hend 0 (face (l - 1)) (left_mem_Icc.2 zero_le_one) hp fun i => hP.start l i
  obtain ⟨hbq, d, hda, hdb, hdq, hd⟩ :=
    hend 1 (face (l + 1)) (right_mem_Icc.2 zero_le_one) (hP.face_ne l).symm
      fun i => (hP.corner l i).trans or_comm
  have hpq : face (l - 1) ≠ face (l + 1) := fun e => by
    obtain rfl : c = d := (by decide : ∀ a b p c d : Fin 4, b ≠ a → p ≠ a → b ≠ p → c ≠ a → c ≠ b →
      c ≠ p → d ≠ a → d ≠ b → d ≠ p → c = d) a b _ c d harc.1 hp hbp hca hcb hcp hda hdb (e ▸ hdq)
    exact rim_start_ne_end hP hn l ((harc.existsUnique_end hca hcb).unique
      ⟨hb, hc⟩ ⟨hside 1 (right_mem_Icc.2 zero_le_one), hd⟩)
  obtain rfl : b = sideCorner face l :=
    (by decide : ∀ a b p q : Fin 4, (b ≠ a ∧ b ≠ p ∧ b ≠ q ∧ p ≠ a ∧ q ≠ a ∧ p ≠ q) →
      b = fourthLabel a p q) a b _ _ ⟨harc.1, hbp, hbq, hp, (hP.face_ne l).symm, hpq⟩
  exact ⟨⟨harc.1.symm, hp.symm, hP.face_ne l, hbp, hbq, hpq⟩, hab, hside⟩

/-- Two arcs of an octagon that end on one edge in two faces are at the same end of it. -/
theorem IsTrace.corner_eq_of_mem_edgeOf (hA : IsTrace k D A) {a q b p : Fin 4}
    (hd : a ≠ b ∧ a ≠ p ∧ q ≠ b ∧ q ≠ p ∧ b ≠ p) {u : stdSimplex ℝ (Fin 4)} (hu : u ∈ A a b)
    (hu' : u ∈ A q p) (hue : u ∈ edgeOf b p) (h1 : arcNumber k a p = 1) : False := by
  obtain ⟨hab, hap, hqb, hqp, hbp⟩ := hd
  have hA1 := hA.isCornerArc a b (hA.arcNumber_eq_one hu)
  have hA2 := hA.isCornerArc a p h1
  have hA3 := hA.isCornerArc q p (hA.arcNumber_eq_one hu')
  obtain ⟨v, hv, -⟩ := hA2.existsUnique_end (c := b) hab.symm hbp
  rw [edgeOf_comm] at hv
  have hlt := hA1.end_lt_of_ne hA2 (hA.disjoint a b p hbp) hbp.symm ⟨hu, hue⟩ hv
  have hvD : v ∈ D ∩ faceSet q :=
    ⟨((hA.inter_faceSet a).superset (mem_iUnion.2 ⟨p, hv.1⟩)).1,
      edgeOf_subset_faceSet hqb.symm hqp.symm hv.2⟩
  obtain ⟨c, hvc⟩ := mem_iUnion.1 ((hA.inter_faceSet q).subset hvD)
  have hA4 := hA.isCornerArc q c (hA.arcNumber_eq_one hvc)
  by_cases hcp : c = p
  · subst hcp
    have := (hA3.existsUnique_end (c := b) hqb.symm hbp).unique
      ⟨hu', edgeOf_comm b c ▸ hue⟩ ⟨hvc, edgeOf_comm b c ▸ hv.2⟩
    exact hlt.ne (by rw [this])
  by_cases hcb : c = b
  · subst hcb
    exact lt_asymm hlt (hA4.end_lt_of_ne hA3 (hA.disjoint q c p hbp) hbp.symm
      ⟨hvc, hv.2⟩ ⟨hu', hue⟩)
  · exact hA4.notMem_edgeOf (Ne.symm hcb) (Ne.symm hcp) hvc hv.2

/-- The sign at the next side is the same. -/
theorem IsTrace.sideSign_add_one (hA : IsTrace k D A) (hP : IsPolygonPiece D h face) (hn : 2 ≤ n)
    (l : Fin n) : sideSign k face (l + 1) = sideSign k face l := by
  obtain ⟨hd, hab, hin⟩ := hA.side_spec hP hn l
  obtain ⟨hd', hab', hin'⟩ := hA.side_spec hP hn (l + 1)
  simp only [sideSign]
  rw [add_sub_cancel_right] at hd' ⊢
  set a := face l
  set b := sideCorner face l
  set p := face (l - 1)
  set q := face (l + 1)
  set r := face (l + 1 + 1)
  set b' := sideCorner face (l + 1)
  rcases (by decide : ∀ a b p q r b' : Fin 4,
      (a ≠ b ∧ a ≠ p ∧ a ≠ q ∧ b ≠ p ∧ b ≠ q ∧ p ≠ q) →
      (q ≠ b' ∧ q ≠ a ∧ q ≠ r ∧ b' ≠ a ∧ b' ≠ r ∧ a ≠ r) →
      (b' = b ∧ cornerParity q b' a r = cornerParity a b p q) ∨
        (b' = p ∧ cornerParity q b' a r = !cornerParity a b p q))
      a b p q r b' hd hd' with ⟨hbb, hpar⟩ | ⟨hbb, hpar⟩
  · rw [hpar, hbb]
  suffices hoff : offSide k b' = !offSide k b by rw [hpar, hoff]; simp
  by_contra hoff
  rw [hbb] at hab' hin' hoff
  have hexc := (by decide : ∀ (k : Fin 10) (a b p q : Fin 4),
      (a ≠ b ∧ a ≠ p ∧ a ≠ q ∧ b ≠ p ∧ b ≠ q ∧ p ≠ q) → arcNumber k a b = 1 →
        arcNumber k q p = 1 → offSide k p ≠ (!offSide k b) → arcNumber k a p = 1)
      k a b p q hd hab hab' hoff
  obtain ⟨hab0, hap, haq, hbp, hbq, hpq⟩ := hd
  have hu := hin 1 (right_mem_Icc.2 zero_le_one)
  refine hA.corner_eq_of_mem_edgeOf (q := q) ⟨hab0, hap, hbq.symm, hpq.symm, hbp⟩ hu ?_ ?_ hexc
  · have := hin' 0 (left_mem_Icc.2 zero_le_one)
    rwa [← rim_start_eq, add_sub_cancel_right] at this
  · intro i hib hip
    exact (hP.corner l i).2 ((by decide : ∀ a b p q i : Fin 4, a ≠ b → a ≠ p → a ≠ q → b ≠ p →
      b ≠ q → p ≠ q → i ≠ b → i ≠ p → i = a ∨ i = q) a b p q i hab0 hap haq hbp hbq hpq hib hip)

/-- **The sign is the same at all sides.** -/
theorem IsTrace.sideSign_eq (hA : IsTrace k D A) (hP : IsPolygonPiece D h face) (hn : 2 ≤ n)
    (l : Fin n) : sideSign k face l = sideSign k face 0 := by
  have key : ∀ (m : ℕ) (hm : m < n), sideSign k face ⟨m, hm⟩ = sideSign k face 0 := fun m => by
    induction m with
    | zero => exact fun hm => congrArg _ (Fin.ext rfl)
    | succ m ih =>
      intro hm
      have hsucc : (⟨m + 1, hm⟩ : Fin n) = ⟨m, by omega⟩ + 1 :=
        Fin.ext (by rw [Fin.val_add, Fin.val_one', Nat.add_mod_mod, Nat.mod_eq_of_lt hm])
      rw [hsucc, hA.sideSign_add_one hP hn, ih]
  exact key l.1 l.2

end NormalSurfaces
