/-
A tetrahedron as a cobordism between complementary parts of its boundary.
-/
import Canon.Lemmas.ShortProofs.TuraevViro.BordismTriangulation.RelativeFields.Proofs.DiscSides
import Canon.Lemmas.ShortProofs.TuraevViro.Composition.Proofs.GluedBoundary
import Canon.Lemmas.SimplicialComplex.SimplexBoundaryManifold
import Canon.Lemmas.SimplicialComplex.SquareCircle
import Canon.TuraevViro.ExtendedTheory.Proofs.Surfaces.Coherence

/-!
# A tetrahedron between two parts of its boundary

The facets of a tetrahedron opposite to a proper nonempty set `A` of its vertices form a disc,
and so do the others; with either orientation the tetrahedron is a relative complex from the first
disc to the second.

## Main definitions

* `facetPart j A`: the facets opposite `A`, on the vertices numbered by `j`.
* `facetPositive j A Q`: their positive orderings for an orientation `Q` of the tetrahedron.

## Main results

* `exists_tetrahedronComplex`: the relative complex.
-/

open Function PreAbstractSimplicialComplex Geometry Geometry.SimplicialComplex TuraevViro
open TuraevViro.Surfaces (IsFree IsCoherent IsTriangleOrder)

noncomputable section

namespace ShortProofs.TuraevViroExtended

/-- The facets of a tetrahedron opposite to the vertices `A`, with the vertices numbered by
`j`. -/
def facetPart {m : ℕ} (j : Fin m → Fin 4) (A : Finset (Fin 4)) :
    PreAbstractSimplicialComplex (Fin m) where
  faces := {s | s.Nonempty ∧ ∃ i ∈ A, i ∉ s.image j}
  isRelLowerSet_faces := fun _ hs => ⟨hs.1, fun _ ht hne => ⟨hne,
    hs.2.imp fun _ hi => ⟨hi.1, fun h => hi.2 (Finset.image_subset_image ht h)⟩⟩⟩

/-- The orderings of these facets that are positive for an orientation `Q` of the tetrahedron,
read with the opposite vertex last. -/
def facetPositive {m : ℕ} (j : Fin m → Fin 4) (A : Finset (Fin 4)) (Q : Set (Fin 4 → Fin 4)) :
    Set (Fin 3 → Fin m) :=
  {t | ∃ i ∈ A, ![j (t 0), j (t 1), j (t 2), i] ∈ Q}

/-- The third vertex of the triangle to the left of an edge, for the orientation of the boundary
of the tetrahedron in which `0, 1, 2` is positive. -/
private def third : Fin 4 → Fin 4 → Fin 4 :=
  ![![0, 2, 3, 1], ![3, 1, 0, 2], ![1, 3, 2, 0], ![2, 0, 1, 3]]

variable {Q : Set (Fin 4 → Fin 4)}
  (hQ : (⊤ : PreAbstractSimplicialComplex (Fin 4)).IsOrientation Q)

include hQ

/-- An ordering of the tetrahedron is positive according to its sign. -/
theorem mem_tetrahedronOrientation_iff (π : Equiv.Perm (Fin 4)) :
    (⇑π : Fin 4 → Fin 4) ∈ Q ↔ (id ∈ Q ↔ Equiv.Perm.sign π = 1) :=
  hQ.comp_perm_mem_iff (v := id) injective_id (Finset.univ_nonempty.image _) π

/-- A positive ordering is an ordering. -/
theorem injective_of_mem_tetrahedronOrientation {u : Fin 4 → Fin 4} (hu : u ∈ Q) : Injective u :=
  (hQ.1 u hu).1

omit hQ in
/-- The vertices of the tetrahedron are the values of an ordering. -/
theorem eq_or_of_injective {u : Fin 4 → Fin 4} (hu : Injective u) (i : Fin 4) :
    i = u 0 ∨ i = u 1 ∨ i = u 2 ∨ i = u 3 := by
  obtain ⟨k, rfl⟩ := Finite.injective_iff_surjective.1 hu i
  fin_cases k <;> simp

omit hQ in
/-- An even reordering. -/
private theorem swap_swap_apply (a b c d : Fin 4) :
    ![a, b, c, d] ∘ ⇑(Equiv.swap (0 : Fin 4) 1 * Equiv.swap (2 : Fin 4) 3) = ![b, a, d, c] := by
  funext k; fin_cases k <;> rfl

omit hQ in
/-- A rotation of the first three. -/
private theorem rotate_apply (a b c d : Fin 4) :
    ![a, b, c, d] ∘ ⇑(Equiv.swap (0 : Fin 4) 1 * Equiv.swap (1 : Fin 4) 2) = ![b, c, a, d] := by
  funext k; fin_cases k <;> rfl

omit hQ in
/-- An exchange of the second and the third. -/
private theorem swap_apply (a b c d : Fin 4) :
    ![a, b, c, d] ∘ ⇑(Equiv.swap (1 : Fin 4) 2) = ![a, c, b, d] := by
  funext k; fin_cases k <;> rfl

omit hQ in
/-- An exchange of the last two. -/
private theorem swapLast_apply (a b c d : Fin 4) :
    ![a, b, c, d] ∘ ⇑(Equiv.swap (2 : Fin 4) 3) = ![a, b, d, c] := by
  funext k; fin_cases k <;> rfl

/-- Reordering evenly keeps the sign, and one exchange changes it. -/
theorem tetrahedron_reorder {a b c d : Fin 4} (h : ![a, b, c, d] ∈ Q) :
    ![b, a, d, c] ∈ Q ∧ ![b, c, a, d] ∈ Q ∧ ![a, c, b, d] ∉ Q ∧ ![a, b, d, c] ∉ Q := by
  have key : ∀ π : Equiv.Perm (Fin 4), ![a, b, c, d] ∘ π ∈ Q ↔ Equiv.Perm.sign π = 1 :=
    fun π => (hQ.comp_perm_mem_iff (injective_of_mem_tetrahedronOrientation hQ h)
      (Finset.univ_nonempty.image _) π).trans (iff_true_left h)
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [← swap_swap_apply, key]; decide
  · rw [← rotate_apply, key]; decide
  · rw [← swap_apply, key]; decide
  · rw [← swapLast_apply, key]; decide

/-- The vertices on the two sides of an edge. -/
private theorem third_eq_of_mem {a b z w : Fin 4} (h : ![a, b, z, w] ∈ Q) :
    (id ∈ Q → z = third a b ∧ w = third b a) ∧ (id ∉ Q → z = third b a ∧ w = third a b) := by
  obtain ⟨π, hπ⟩ : ∃ π : Equiv.Perm (Fin 4), ⇑π = ![a, b, z, w] :=
    ⟨Equiv.ofBijective _ (Finite.injective_iff_bijective.1
      (injective_of_mem_tetrahedronOrientation hQ h)), rfl⟩
  have key : ∀ π : Equiv.Perm (Fin 4), (Equiv.Perm.sign π = 1 →
        π 2 = third (π 0) (π 1) ∧ π 3 = third (π 1) (π 0)) ∧
      (Equiv.Perm.sign π ≠ 1 → π 2 = third (π 1) (π 0) ∧ π 3 = third (π 0) (π 1)) := by
    decide +kernel
  have hs := (mem_tetrahedronOrientation_iff hQ π).1 (hπ ▸ h)
  have e := key π
  simp only [hπ, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val] at e
  exact ⟨fun hid => e.1 (hs.1 hid), fun hid => e.2 fun h1 => hid (hs.2 h1)⟩

omit hQ in
/-- A facet and the opposite vertex are an ordering of the tetrahedron. -/
theorem injective_facet_last {k : ℕ} {f : Fin k → Fin 4} (hf : Injective f) {t : Fin 3 → Fin k}
    (ht : Injective t) {w : Fin 4} (hw : w ∉ Set.range (f ∘ t)) :
    Injective ![f (t 0), f (t 1), f (t 2), w] := fun x y e => by
  fin_cases x <;> fin_cases y <;>
    simp_all [hf.eq_iff, ht.eq_iff, eq_comm (a := w), Set.mem_range]

/-- Every pair of vertices starts a positive ordering. -/
private theorem exists_mem_pair {a b : Fin 4} (hab : a ≠ b) :
    ∃ z w, ![a, b, z, w] ∈ Q := by
  have hex : ∀ a b : Fin 4, a ≠ b → ∃ z w, a ≠ z ∧ a ≠ w ∧ b ≠ z ∧ b ≠ w ∧ z ≠ w := by decide
  obtain ⟨z, w, h1, h2, h3, h4, h5⟩ := hex a b hab
  by_cases hm : ![a, b, z, w] ∈ Q
  · exact ⟨z, w, hm⟩
  refine ⟨w, z, ?_⟩
  have hinj : Injective ![a, b, z, w] := by
    intro i j e
    fin_cases i <;> fin_cases j <;> simp_all [hab.symm, h1.symm, h2.symm, h3.symm, h4.symm, h5.symm]
  rw [← swapLast_apply, hQ.comp_perm_mem_iff hinj (Finset.univ_nonempty.image _)]
  exact iff_of_false hm (by decide)

variable {m : ℕ} {j : Fin m → Fin 4} (hj : Injective j) {A : Finset (Fin 4)}

/-- A dart of a part has no triangle of it on its left exactly when the vertex on the right is
outside `A`; then the one on the left is in `A`. -/
theorem isFree_facetPart_iff (hrange : ∀ i ∈ A, ∀ l, l ≠ i → l ∈ Set.range j)
    (d : (facetPart j A).Dart) {z w : Fin 4} (h : ![j d.1.1, j d.1.2, z, w] ∈ Q) :
    (IsFree (facetPositive j A Q) d ↔ w ∉ A) ∧ (w ∉ A → z ∈ A) := by
  have hu := injective_of_mem_tetrahedronOrientation hQ h
  refine ⟨⟨fun hfree hw => ?_, ?_⟩, fun hw => ?_⟩
  · obtain ⟨c, rfl⟩ := hrange w hw z fun e =>
      hu.ne (show (2 : Fin 4) ≠ 3 by decide) (by simpa using e)
    exact hfree c ⟨w, hw, h⟩
  · rintro hw c ⟨i, hi, hc⟩
    have hc' : ![j d.1.1, j d.1.2, j c, i] ∈ Q := hc
    obtain ⟨h1, h2⟩ := third_eq_of_mem hQ hc'
    obtain ⟨h3, h4⟩ := third_eq_of_mem hQ h
    by_cases hid : id ∈ Q
    · exact hw ((h3 hid).2.trans (h1 hid).2.symm ▸ (h1 hid).2 ▸ hi)
    · exact hw ((h4 hid).2.trans (h2 hid).2.symm ▸ (h2 hid).2 ▸ hi)
  · obtain ⟨-, i, hi, hni⟩ := d.2.2
    simp only [Finset.image_insert, Finset.image_singleton, Finset.mem_insert,
      Finset.mem_singleton, not_or] at hni
    rcases eq_or_of_injective hu i with rfl | rfl | rfl | rfl
    exacts [absurd rfl hni.1, absurd rfl hni.2, hi, absurd hi hw]

include hj in
/-- The orderings of a part are coherent. -/
theorem isCoherent_facetPart (hcover : ∀ x, ∃ i ∈ A, i ≠ j x)
    (hrange : ∀ i ∈ A, ∀ l, l ≠ i → l ∈ Set.range j) :
    IsCoherent (facetPart j A) (facetPositive j A Q) := by
  classical
  have hcard : ∀ s ∈ (facetPart j A).faces, s.card ≤ 3 := fun s ⟨_, i, _, hi⟩ => by
    rw [← Finset.card_image_of_injective s hj]
    refine (Finset.card_le_card (Finset.subset_erase.2 ⟨Finset.subset_univ _, hi⟩)).trans ?_
    simp
  have hne : ∀ {a b c : Fin m} {i : Fin 4}, ![j a, j b, j c, i] ∈ Q →
      a ≠ b ∧ a ≠ c ∧ b ≠ c ∧ i ∉ ({a, b, c} : Finset _).image j := fun h => by
    have hu := injective_of_mem_tetrahedronOrientation hQ h
    refine ⟨fun e => hu.ne (show (0 : Fin 4) ≠ 1 by decide) (congrArg j e),
      fun e => hu.ne (show (0 : Fin 4) ≠ 2 by decide) (congrArg j e),
      fun e => hu.ne (show (1 : Fin 4) ≠ 2 by decide) (congrArg j e), ?_⟩
    simp only [Finset.image_insert, Finset.image_singleton, Finset.mem_insert,
      Finset.mem_singleton, not_or]
    exact ⟨(hu.ne (show (0 : Fin 4) ≠ 3 by decide)).symm,
      (hu.ne (show (1 : Fin 4) ≠ 3 by decide)).symm, (hu.ne (show (2 : Fin 4) ≠ 3 by decide)).symm⟩
  refine
    { rotate := fun a b c ⟨i, hi, h⟩ => ⟨i, hi, (tetrahedron_reorder hQ h).2.1⟩
      triangle := fun a b c ⟨i, hi, h⟩ => ⟨(hne h).1, (hne h).2.1, (hne h).2.2.1,
        Finset.insert_nonempty _ _, i, hi, (hne h).2.2.2⟩
      positive := fun a b c hab hac hbc ⟨_, i, hi, hni⟩ => ?_
      asymm := fun a b c ⟨i, hi, h⟩ ⟨i', hi', h'⟩ => ?_
      unique := fun a b c c' ⟨i, hi, h⟩ ⟨i', hi', h'⟩ => ?_
      oneSided := fun d hd hd' => ?_
      twoFree := fun d d' e hd hd' _ he _ => ?_
      card_le_three := hcard
      dart_at := fun x => ?_
      joined := fun w F hF s t hs ht hs3 ht3 hws hwt hFs => ?_ }
  · simp only [Finset.image_insert, Finset.image_singleton, Finset.mem_insert,
      Finset.mem_singleton, not_or] at hni
    obtain ⟨z, w, h⟩ := exists_mem_pair hQ (hj.ne hab)
    have hu := injective_of_mem_tetrahedronOrientation hQ h
    have hc4 : ∀ l : Fin 4, l ≠ j a → l ≠ j b → l = z ∨ l = w := fun l h1 h2 =>
      ((eq_or_of_injective hu l).resolve_left h1).resolve_left h2
    rcases hc4 (j c) (hj.ne hac.symm) (hj.ne hbc.symm) with e | e <;>
      rcases hc4 i hni.1 hni.2.1 with e' | e'
    · exact absurd (e'.trans e.symm) hni.2.2
    · exact Or.inl ⟨i, hi, by simpa [e, e'] using h⟩
    · refine Or.inr ⟨i, hi, ?_⟩
      obtain ⟨-, -, hn1, hn2⟩ := tetrahedron_reorder hQ h
      -- `a b w z` is negative, so `a w b z` is positive
      have hneg : ![j a, j b, w, z] ∉ Q := hn2
      have hinj : Injective ![j a, j b, w, z] := by
        rw [← swapLast_apply]; exact hu.comp (Equiv.injective _)
      have := (hQ.comp_perm_mem_iff hinj (Finset.univ_nonempty.image _)
        (Equiv.swap (1 : Fin 4) 2)).2 (iff_of_false hneg (by decide))
      rw [swap_apply] at this
      simpa [e, e'] using this
    · exact absurd (e'.trans e.symm) hni.2.2
  · obtain ⟨h1, h2, h3, h4⟩ := tetrahedron_reorder hQ h
    obtain ⟨-, -, -, hn⟩ := hne h
    obtain ⟨-, -, -, hn'⟩ := hne h'
    simp only [Finset.image_insert, Finset.image_singleton, Finset.mem_insert,
      Finset.mem_singleton, not_or] at hn hn'
    have hii : i' = i := by
      rcases eq_or_of_injective (injective_of_mem_tetrahedronOrientation hQ h) i' with e | e | e | e
      exacts [absurd e hn'.1, absurd e hn'.2.2, absurd e hn'.2.1, e]
    exact h3 (hii ▸ h')
  · have e := third_eq_of_mem hQ h
    have e' := third_eq_of_mem hQ h'
    refine hj ?_
    by_cases hid : id ∈ Q
    · exact (e.1 hid).1.trans (e'.1 hid).1.symm
    · exact (e.2 hid).1.trans (e'.2 hid).1.symm
  · obtain ⟨z, w, h⟩ := exists_mem_pair hQ (hj.ne d.2.1)
    obtain ⟨hiff, hz⟩ := isFree_facetPart_iff hQ hrange d h
    exact (isFree_facetPart_iff hQ hrange d.swap (tetrahedron_reorder hQ h).1).1.1 hd'
      (hz (hiff.1 hd))
  · by_contra hne'
    have hb : j d'.1.2 ≠ j d.1.2 := fun e =>
      hne' (Subtype.ext (Prod.ext he (hj e).symm))
    obtain ⟨z, w, h⟩ := exists_mem_pair hQ (hj.ne d.2.1)
    obtain ⟨hiff, hz⟩ := isFree_facetPart_iff hQ hrange d h
    obtain ⟨z', w', h'⟩ := exists_mem_pair hQ (hj.ne d'.2.1)
    obtain ⟨hiff', hz'⟩ := isFree_facetPart_iff hQ hrange d' h'
    have hu := injective_of_mem_tetrahedronOrientation hQ h
    have hzA := hz (hiff.1 hd)
    have hwA := hiff.1 hd
    have hzA' := hz' (hiff'.1 hd')
    have hwA' := hiff'.1 hd'
    have key : ∀ a b b' : Fin 4, a ≠ b → a ≠ b' → b ≠ b' →
        (third a b = third b' a ∨ third b a = third a b') := by decide
    obtain ⟨h1, h2⟩ := third_eq_of_mem hQ h
    have ha : j d'.1.1 = j d.1.1 := congrArg j he.symm
    obtain ⟨h3, h4⟩ := third_eq_of_mem hQ (ha ▸ h')
    rcases key (j d.1.1) (j d.1.2) (j d'.1.2) (hj.ne d.2.1) (ha ▸ hj.ne d'.2.1) hb.symm with e | e
    · by_cases hid : id ∈ Q
      · exact hwA' ((h3 hid).2.trans (e.symm.trans (h1 hid).1.symm) ▸ hzA)
      · exact hwA ((h2 hid).2.trans (e.trans (h4 hid).1.symm) ▸ hzA')
    · by_cases hid : id ∈ Q
      · exact hwA ((h1 hid).2.trans (e.trans (h3 hid).1.symm) ▸ hzA')
      · exact hwA' ((h4 hid).2.trans (e.symm.trans (h2 hid).1.symm) ▸ hzA)
  · obtain ⟨i, hi, hix⟩ := hcover x
    obtain ⟨l, hl1, hl2⟩ : ∃ l, l ≠ i ∧ l ≠ j x := by
      have : ∀ p q : Fin 4, ∃ l, l ≠ p ∧ l ≠ q := by decide
      exact this i (j x)
    obtain ⟨y, rfl⟩ := hrange i hi l hl1
    exact ⟨⟨(x, y), fun e => hl2 (congrArg j e.symm), Finset.insert_nonempty _ _, i, hi,
      by simp [hix, hl1.symm]⟩, rfl⟩
  · -- two facets at `w` have a side at `w` in common
    obtain ⟨i, hiA, his⟩ := hs.2
    obtain ⟨k, hkA, hkt⟩ := ht.2
    have himg : ∀ (u : Finset (Fin m)) (l : Fin 4), u.card = 3 → l ∉ u.image j →
        u.image j = Finset.univ.erase l := fun u l hu hl =>
      Finset.eq_of_subset_of_card_le (Finset.subset_erase.2 ⟨Finset.subset_univ _, hl⟩)
        (by simp [Finset.card_image_of_injective _ hj, hu])
    have es := himg s i hs3 his
    have et := himg t k ht3 hkt
    rcases eq_or_ne i k with rfl | hik
    · exact Finset.image_injective hj (es.trans et.symm) ▸ hFs
    have hwi : i ≠ j w := fun e => his (e ▸ Finset.mem_image_of_mem j hws)
    have hwk : k ≠ j w := fun e => hkt (e ▸ Finset.mem_image_of_mem j hwt)
    obtain ⟨l, hl1, hl2, hl3⟩ : ∃ l, l ≠ i ∧ l ≠ k ∧ l ≠ j w := by
      have : ∀ p q r : Fin 4, ∃ l, l ≠ p ∧ l ≠ q ∧ l ≠ r := by decide
      exact this i k (j w)
    obtain ⟨u, rfl⟩ := hrange i hiA l hl1
    obtain ⟨a, rfl⟩ := hrange i hiA k hik.symm
    obtain ⟨b, rfl⟩ := hrange (j a) hkA i hik
    have hset : ∀ (p q r s : Fin 4), p ≠ q → p ≠ r → p ≠ s → q ≠ r → q ≠ s → r ≠ s →
        ({q, r, s} : Finset (Fin 4)) = Finset.univ.erase p := by decide
    have es' : s = {a, u, w} := Finset.image_injective hj (es.trans (by
      simp only [Finset.image_insert, Finset.image_singleton]
      exact (hset _ _ _ _ hik hl1.symm hwi hl2.symm hwk hl3).symm))
    have et' : t = {b, u, w} := Finset.image_injective hj (et.trans (by
      simp only [Finset.image_insert, Finset.image_singleton]
      exact (hset _ _ _ _ hik.symm hl2.symm hwk hl1.symm hwi hl3).symm))
    have hiff := hF u a b (fun e => hl3 (congrArg j e)) (fun e => hl2 (congrArg j e.symm))
      (fun e => hwk (congrArg j e)) (fun e => hl1 (congrArg j e.symm))
      (fun e => hwi (congrArg j e)) (es' ▸ hs) (et' ▸ ht)
    rw [← es', ← et'] at hiff
    exact hiff.1 hFs

include hj in
/-- A facet is positive when it is, read with the opposite vertex last. -/
theorem mem_facetPositive_iff {t : Fin 3 → Fin m} (ht : Injective t)
    (hf : Finset.univ.image t ∈ (facetPart j A).faces) {w : Fin 4}
    (hw : w ∉ Set.range (j ∘ t)) :
    ![j (t 0), j (t 1), j (t 2), w] ∈ Q ↔ t ∈ facetPositive j A Q := by
  have hu := injective_facet_last hj ht hw
  have hlast : ∀ i, i ∉ Set.range (j ∘ t) → i = w := fun i hi => by
    rcases eq_or_of_injective hu i with e | e | e | e
    exacts [absurd ⟨0, e.symm⟩ hi, absurd ⟨1, e.symm⟩ hi, absurd ⟨2, e.symm⟩ hi, e]
  obtain ⟨-, i, hi, hni⟩ := hf
  have hiw : i = w := hlast i fun ⟨k, hk⟩ =>
    hni (Finset.mem_image.2 ⟨t k, Finset.mem_image_of_mem t (Finset.mem_univ k), hk⟩)
  refine ⟨fun h => ⟨w, hiw ▸ hi, h⟩, fun ⟨l, _, hl⟩ => ?_⟩
  have hlu := injective_of_mem_tetrahedronOrientation hQ hl
  obtain rfl : l = w := hlast l fun ⟨k, hk⟩ => by
    fin_cases k
    exacts [hlu.ne (show (0 : Fin 4) ≠ 3 by decide) hk, hlu.ne (show (1 : Fin 4) ≠ 3 by decide) hk,
      hlu.ne (show (2 : Fin 4) ≠ 3 by decide) hk]
  exact hl

omit hQ in
/-- The tetrahedron is a manifold with boundary. -/
theorem isCombinatorialManifoldWithBoundary_tetrahedron :
    (onFinsupp (𝕜 := ℝ) (⊤ : PreAbstractSimplicialComplex (Fin 4))
      ).IsCombinatorialManifoldWithBoundary 3 := by
  have hlink : ∀ (k : Fin 4) (u : Finset (Fin 4)),
      (∃ w : Finset (Fin 3), w.Nonempty ∧ w.image k.succAbove = u) ↔
        u.Nonempty ∧ Disjoint {k} u ∧ ({k} ∪ u).Nonempty := by decide
  refine ⟨finite_faces_onFinsupp _, fun v hv => ?_⟩
  obtain ⟨k, -, rfl⟩ := exists_single_eq_of_mem_vertices_onFinsupp hv
  refine Or.inr ?_
  rw [link_single_onFinsupp ⊤
    ((⊤ : PreAbstractSimplicialComplex (Fin 3)).map k.succAbove) k (hlink k)]
  exact nonempty_plEquiv_onFinsupp_map ⊤ (Fin.succAbove_right_injective (p := k))

include hj in
/-- The free darts of a part are one cycle. -/
theorem eqvGen_isFree_facetPart (hrange : ∀ i ∈ A, ∀ l, l ≠ i → l ∈ Set.range j)
    (d d' : {d : (facetPart j A).Dart // IsFree (facetPositive j A Q) d}) :
    Relation.EqvGen (fun a b : {d : (facetPart j A).Dart // IsFree (facetPositive j A Q) d} =>
      a.1.1.2 = b.1.1.1) d d' := by
  let side : Bool → Fin 4 → Fin 4 → Fin 4 := fun ε a b => bif ε then third a b else third b a
  have key : ∀ (ε : Bool) (a b : Fin 4) (A : Finset (Fin 4)),
      (a ≠ b ∧ (bif ε then third a b else third b a) ∈ A ∧
        (bif ε then third b a else third a b) ∉ A) → ∀ c e : Fin 4,
      (c ≠ e ∧ (bif ε then third c e else third e c) ∈ A ∧
        (bif ε then third e c else third c e) ∉ A) →
      (a = c ∧ b = e) ∨ b = c ∨ e = a ∨
        (b ≠ c ∧ (bif ε then third b c else third c b) ∈ A ∧
          (bif ε then third c b else third b c) ∉ A) := by
    decide +kernel
  classical
  have hside : ∀ {a b z w : Fin 4}, ![a, b, z, w] ∈ Q →
      z = side (decide (id ∈ Q)) a b ∧ w = side (decide (id ∈ Q)) b a := fun h => by
    obtain ⟨h1, h2⟩ := third_eq_of_mem hQ h
    by_cases hid : id ∈ Q
    · simpa [side, hid] using h1 hid
    · simpa [side, hid] using h2 hid
  have hcond : ∀ d : {d : (facetPart j A).Dart // IsFree (facetPositive j A Q) d},
      j d.1.1.1 ≠ j d.1.1.2 ∧ side (decide (id ∈ Q)) (j d.1.1.1) (j d.1.1.2) ∈ A ∧
        side (decide (id ∈ Q)) (j d.1.1.2) (j d.1.1.1) ∉ A := fun d => by
    obtain ⟨z, w, h⟩ := exists_mem_pair hQ (hj.ne d.1.2.1)
    obtain ⟨hiff, hz⟩ := isFree_facetPart_iff hQ hrange d.1 h
    obtain ⟨e1, e2⟩ := hside h
    exact ⟨hj.ne d.1.2.1, e1 ▸ hz (hiff.1 d.2), e2 ▸ hiff.1 d.2⟩
  rcases key (decide (id ∈ Q)) _ _ A (hcond d) _ _ (hcond d') with ⟨h1, h2⟩ | h | h | ⟨hne, h⟩
  · obtain rfl : d = d' := Subtype.ext (Subtype.ext (Prod.ext (hj h1) (hj h2)))
    exact .refl _
  · exact .rel _ _ (hj h)
  · exact .symm _ _ (.rel _ _ (hj h))
  · obtain ⟨hzA, hwA⟩ := h
    obtain ⟨z, w, hmem⟩ := exists_mem_pair hQ hne
    obtain ⟨e1, e2⟩ := hside hmem
    have hu := injective_of_mem_tetrahedronOrientation hQ hmem
    let f : (facetPart j A).Dart := ⟨(d.1.1.2, d'.1.1.1), fun e => hne (congrArg j e),
      Finset.insert_nonempty _ _, z, e1 ▸ hzA, by
        simp only [Finset.image_insert, Finset.image_singleton, Finset.mem_insert,
          Finset.mem_singleton, not_or]
        exact ⟨(hu.ne (show (0 : Fin 4) ≠ 2 by decide)).symm,
          (hu.ne (show (1 : Fin 4) ≠ 2 by decide)).symm⟩⟩
    have hfree : IsFree (facetPositive j A Q) f :=
      (isFree_facetPart_iff hQ hrange f hmem).1.2 (e2 ▸ hwA)
    exact .trans _ (⟨f, hfree⟩ : {d // IsFree (facetPositive j A Q) d}) _ (.rel _ _ rfl)
      (.rel _ _ rfl)

include hj in
/-- A part closed by one disc marked at the start of a free dart. -/
theorem exists_facetClosure (hcover : ∀ x, ∃ i ∈ A, i ≠ j x)
    (hrange : ∀ i ∈ A, ∀ l, l ≠ i → l ∈ Set.range j)
    {d : (facetPart j A).Dart} (hd : IsFree (facetPositive j A Q) d) :
    ∃ S : DiscClosure (facetPart j A) (facetPositive j A Q) (fun _ : Unit => d.1.1),
      ∀ e, IsFree (facetPositive j A Q) e ↔ S.face e = Sum.inr () := by
  have h := isCoherent_facetPart hQ hj hcover hrange
  obtain ⟨S⟩ := h.nonempty_discClosure (v := fun _ : Unit => d.1.1) (fun _ => ())
    (fun _ _ _ => rfl) (fun a b _ => eqvGen_isFree_facetPart hQ hj hrange a b)
    (fun _ => ⟨⟨d, hd⟩, rfl, rfl⟩)
  refine ⟨S, fun e => ⟨fun he => ?_, fun he => ?_⟩⟩
  · obtain ⟨k, hk⟩ := (Surfaces.isFree_iff ⟨h.rotate, h.triangle, h.positive, h.asymm⟩ S e).1 he
    exact hk
  · exact (Surfaces.isFree_iff ⟨h.rotate, h.triangle, h.positive, h.asymm⟩ S e).2 ⟨(), he⟩

omit hj
variable {m' : ℕ} {j' : Fin m' → Fin 4}

open Classical in
/-- **A tetrahedron is a relative complex** from the facets opposite `A` to the other ones, each
closed by a disc, for either orientation. -/
theorem exists_tetrahedronComplex (hj : StrictMono j) (hj' : StrictMono j') (hA : A.Nonempty)
    (hA' : A ≠ Finset.univ) (hcover : ∀ x, ∃ i ∈ A, i ≠ j x)
    (hrange : ∀ i ∈ A, ∀ l, l ≠ i → l ∈ Set.range j) (hcover' : ∀ x, ∃ i ∉ A, i ≠ j' x)
    (hrange' : ∀ i ∉ A, ∀ l, l ≠ i → l ∈ Set.range j') :
    ∃ (v : Unit → Fin m) (v' : Unit → Fin m')
      (S : DiscClosure (facetPart j A) (facetPositive j A Q) v)
      (S' : DiscClosure (facetPart j' Aᶜ)
        (facetPositive j' Aᶜ {u | Injective u ∧ u ∉ Q}) v')
      (R : RelativeComplex S S' (⊤ : PreAbstractSimplicialComplex (Fin 4)) Q),
      R.source = j ∧ R.target = j' := by
  have hQ' : (⊤ : PreAbstractSimplicialComplex (Fin 4)).IsOrientation
      {u | Injective u ∧ u ∉ Q} := by
    convert hQ.opposite using 1
    ext u
    exact ⟨fun h => ⟨h.1, Finset.univ_nonempty.image _, h.2⟩, fun h => ⟨h.1, h.2.2⟩⟩
  have hneg : ∀ {a b z w : Fin 4}, ![a, b, z, w] ∈ Q →
      ![a, b, w, z] ∈ {u | Injective u ∧ u ∉ Q} := fun h => ⟨by
    rw [← swapLast_apply]
    exact (injective_of_mem_tetrahedronOrientation hQ h).comp (Equiv.injective _),
      (tetrahedron_reorder hQ h).2.2.2⟩
  have hcoverB : ∀ x, ∃ i ∈ Aᶜ, i ≠ j' x := fun x =>
    (hcover' x).imp fun i hi => ⟨Finset.mem_compl.2 hi.1, hi.2⟩
  have hrangeB : ∀ i ∈ Aᶜ, ∀ l, l ≠ i → l ∈ Set.range j' := fun i hi =>
    hrange' i (Finset.mem_compl.1 hi)
  -- a dart of the common rim
  have hrim : ∀ {a b : Fin 4}, a ≠ b → ∀ {i k : Fin 4}, i ∈ A → k ∉ A → i ≠ a → i ≠ b → k ≠ a →
      k ≠ b → ∃ p q, ({p, q} : Finset (Fin 4)) = {a, b} ∧ ![p, q, i, k] ∈ Q := by
    intro a b hab i k hi hk hia hib hka hkb
    have hik : i ≠ k := fun e => hk (e ▸ hi)
    have hinj : Injective ![a, b, i, k] := fun x y e => by
      fin_cases x <;> fin_cases y <;>
        simp_all [hab.symm, hia.symm, hib.symm, hka.symm, hkb.symm, hik.symm]
    by_cases hm : ![a, b, i, k] ∈ Q
    · exact ⟨a, b, rfl, hm⟩
    refine ⟨b, a, Finset.pair_comm b a, ?_⟩
    have := (hQ.comp_perm_mem_iff hinj (Finset.univ_nonempty.image _)
      (Equiv.swap (0 : Fin 4) 1)).2 (iff_of_false hm (by decide))
    convert this using 1
    funext x; fin_cases x <;> rfl
  have hdart : ∀ {p q i k : Fin 4}, ![p, q, i, k] ∈ Q → i ∈ A → k ∉ A →
      ∃ (d : (facetPart j A).Dart) (d' : (facetPart j' Aᶜ).Dart),
        j d.1.1 = p ∧ j d.1.2 = q ∧ j' d'.1.1 = p ∧ j' d'.1.2 = q ∧
          IsFree (facetPositive j A Q) d ∧
          IsFree (facetPositive j' Aᶜ {u | Injective u ∧ u ∉ Q}) d' := by
    intro p q i k h hi hk
    have hu := injective_of_mem_tetrahedronOrientation hQ h
    have h01 : p ≠ q := hu.ne (show (0 : Fin 4) ≠ 1 by decide)
    have h02 : p ≠ i := hu.ne (show (0 : Fin 4) ≠ 2 by decide)
    have h12 : q ≠ i := hu.ne (show (1 : Fin 4) ≠ 2 by decide)
    have h03 : p ≠ k := hu.ne (show (0 : Fin 4) ≠ 3 by decide)
    have h13 : q ≠ k := hu.ne (show (1 : Fin 4) ≠ 3 by decide)
    obtain ⟨x, rfl⟩ := hrange i hi p h02
    obtain ⟨y, rfl⟩ := hrange i hi q h12
    obtain ⟨x', hx'⟩ := hrange' k hk (j x) h03
    obtain ⟨y', hy'⟩ := hrange' k hk (j y) h13
    let d : (facetPart j A).Dart :=
      ⟨(x, y), fun e => h01 (congrArg j e), Finset.insert_nonempty _ _, i, hi,
        by simp [h02.symm, h12.symm]⟩
    let d' : (facetPart j' Aᶜ).Dart :=
      ⟨(x', y'), fun e => h01 (hx'.symm.trans ((congrArg j' e).trans hy')),
        Finset.insert_nonempty _ _, k, Finset.mem_compl.2 hk,
        by simp [hx', hy', h03.symm, h13.symm]⟩
    exact ⟨d, d', rfl, rfl, hx', hy', (isFree_facetPart_iff hQ hrange d h).1.2 hk,
      (isFree_facetPart_iff hQ' hrangeB d' (z := k) (w := i)
        (by rw [hx', hy']; exact hneg h)).1.2 (by simpa using hi)⟩
  obtain ⟨i₀, hi₀⟩ := hA
  obtain ⟨k₀, hk₀⟩ : ∃ k, k ∉ A := by
    by_contra! h
    exact hA' (Finset.eq_univ_of_forall h)
  obtain ⟨a₀, b₀, hab₀, ha₀, hb₀⟩ : ∃ a b : Fin 4, a ≠ b ∧ (i₀ ≠ a ∧ k₀ ≠ a) ∧ i₀ ≠ b ∧ k₀ ≠ b := by
    have : ∀ i k : Fin 4, ∃ a b : Fin 4, a ≠ b ∧ (i ≠ a ∧ k ≠ a) ∧ i ≠ b ∧ k ≠ b := by decide
    exact this i₀ k₀
  obtain ⟨p₀, q₀, -, hpq⟩ := hrim hab₀ hi₀ hk₀ ha₀.1 hb₀.1 ha₀.2 hb₀.2
  obtain ⟨d₀, d₀', e1, -, e2, -, hd₀, hd₀'⟩ := hdart hpq hi₀ hk₀
  obtain ⟨S, hS⟩ := exists_facetClosure hQ hj.injective hcover hrange hd₀
  obtain ⟨S', hS'⟩ := exists_facetClosure hQ' hj'.injective hcoverB hrangeB hd₀'
  have himg : ∀ a ∈ (facetPart j A).faces, a.image j ∈
      (⊤ : PreAbstractSimplicialComplex (Fin 4)).faces := fun a ha => ha.1.image _
  have himg' : ∀ a ∈ (facetPart j' Aᶜ).faces, a.image j' ∈
      (⊤ : PreAbstractSimplicialComplex (Fin 4)).faces := fun a ha => ha.1.image _
  -- a proper face is in one of the parts
  have hproper : ∀ s : Finset (Fin 4), s.Nonempty → s.card ≤ 3 →
      (∃ a ∈ (facetPart j A).faces, a.image j = s) ∨
        ∃ a ∈ (facetPart j' Aᶜ).faces, a.image j' = s := by
    intro s hs h3
    obtain ⟨l, hl⟩ : ∃ l, l ∉ s := by
      by_contra! h
      rw [Finset.eq_univ_of_forall h, Finset.card_univ, Fintype.card_fin] at h3
      omega
    by_cases hlA : l ∈ A
    · obtain ⟨a, -, rfl⟩ := Finset.subset_image_iff.1
        (fun x hx => Finset.mem_image.2 ((hrange l hlA x fun e => hl (e ▸ hx)).imp
          fun _ hy => ⟨Finset.mem_univ _, hy⟩) : s ⊆ Finset.univ.image j)
      exact Or.inl ⟨a, ⟨Finset.image_nonempty.1 hs, l, hlA, hl⟩, rfl⟩
    · obtain ⟨a, -, rfl⟩ := Finset.subset_image_iff.1
        (fun x hx => Finset.mem_image.2 ((hrange' l hlA x fun e => hl (e ▸ hx)).imp
          fun _ hy => ⟨Finset.mem_univ _, hy⟩) : s ⊆ Finset.univ.image j')
      exact Or.inr ⟨a, ⟨Finset.image_nonempty.1 hs, l, Finset.mem_compl.2 hlA, hl⟩, rfl⟩
  have hle : ∀ {k : ℕ} {f : Fin k → Fin 4} {C : Finset (Fin 4)} {a : Finset (Fin k)},
      a ∈ (facetPart f C).faces → (a.image f).card ≤ 3 := fun ha => by
    obtain ⟨-, l, -, hl⟩ := ha
    refine (Finset.card_le_card (Finset.subset_erase.2 ⟨Finset.subset_univ _, hl⟩)).trans ?_
    simp
  have huniq : ∀ u : Finset (Fin 4), u.card = 3 → ∃! w, w ∈
      (⊤ : PreAbstractSimplicialComplex (Fin 4)).faces ∧ u ⊆ w ∧ w.card = 4 := fun u _ =>
    ⟨Finset.univ, ⟨Finset.univ_nonempty, Finset.subset_univ _, rfl⟩,
      fun w hw => (Finset.card_eq_iff_eq_univ w).1 (hw.2.2.trans (Fintype.card_fin 4).symm)⟩
  -- a common face is on the rim
  have hcommon : ∀ a ∈ (facetPart j A).faces, ∀ a' ∈ (facetPart j' Aᶜ).faces,
      a.image j = a'.image j' → ∃ d : (facetPart j A).Dart,
        S.face d = Sum.inr () ∧ a ⊆ {d.1.1, d.1.2} := by
    rintro a ⟨-, i, hi, hia⟩ a' ⟨-, k, hk, hka⟩ he
    rw [Finset.mem_compl] at hk
    rw [← he] at hka
    have : ∀ i k : Fin 4, ∃ p q : Fin 4, p ≠ q ∧ i ≠ p ∧ i ≠ q ∧ k ≠ p ∧ k ≠ q ∧
        ∀ l, l = p ∨ l = q ∨ l = i ∨ l = k ∨ i = k := by decide
    obtain ⟨p, q, hpq, hip, hiq, hkp, hkq, hall⟩ := this i k
    obtain ⟨p', q', hset, h⟩ := hrim hpq hi hk hip hiq hkp hkq
    obtain ⟨d, -, rfl, rfl, -, -, hd, -⟩ := hdart h hi hk
    refine ⟨d, (hS d).1 hd, fun x hx => ?_⟩
    have hjx : j x ∈ ({j d.1.1, j d.1.2} : Finset (Fin 4)) := by
      rw [hset]
      have hxm : j x ∈ a.image j := Finset.mem_image_of_mem j hx
      rcases hall (j x) with e | e | e | e | e
      exacts [by simp [e], by simp [e], absurd (e ▸ hxm) hia, absurd (e ▸ hxm) hka,
        absurd (e ▸ hi) hk]
    simp only [Finset.mem_insert, Finset.mem_singleton] at hjx ⊢
    exact hjx.imp (fun e => hj.injective e) fun e => hj.injective e
  have hsrc : ∀ (t : Fin 3 → Fin m) (w : Fin 4), StrictMono t →
      Finset.univ.image t ∈ (facetPart j A).faces → w ∉ Set.range (j ∘ t) →
      Finset.univ.image ![j (t 0), j (t 1), j (t 2), w] ∈
        (⊤ : PreAbstractSimplicialComplex (Fin 4)).faces →
        (![j (t 0), j (t 1), j (t 2), w] ∈ Q ↔ t ∈ facetPositive j A Q) :=
    fun t w ht hf hw _ => mem_facetPositive_iff hQ hj.injective ht.injective hf hw
  have htgt : ∀ (t : Fin 3 → Fin m') (w : Fin 4), StrictMono t →
      Finset.univ.image t ∈ (facetPart j' Aᶜ).faces → w ∉ Set.range (j' ∘ t) →
      Finset.univ.image ![j' (t 0), j' (t 1), j' (t 2), w] ∈
        (⊤ : PreAbstractSimplicialComplex (Fin 4)).faces →
        (![j' (t 0), j' (t 1), j' (t 2), w] ∈ Q ↔
          t ∉ facetPositive j' Aᶜ {u | Injective u ∧ u ∉ Q}) := by
    intro t w ht hf hw _
    rw [← mem_facetPositive_iff hQ' hj'.injective ht.injective hf hw]
    simp [injective_facet_last hj'.injective ht.injective hw]
  refine ⟨_, _, S, S', {
    source := j
    target := j'
    source_strictMono := hj
    target_strictMono := hj'
    singleton_mem := fun x => Finset.singleton_nonempty x
    isManifold := isCombinatorialManifoldWithBoundary_tetrahedron
    isOrientation := hQ
    boundary_faces := fun s => ?_
    common_faces := fun a ha a' ha' he => ?_
    source_orientation := hsrc
    target_orientation := htgt
    disc_sides := fun _ => ?_ }, rfl, rfl⟩
  · rw [mem_boundary_onFinsupp_iff]
    constructor
    · rintro ⟨hs, u, -, hsu, hu3, -⟩
      exact hproper s hs ((Finset.card_le_card hsu).trans hu3.le)
    · rintro (⟨a, ha, rfl⟩ | ⟨a, ha, rfl⟩) <;>
      · obtain ⟨u, hu, hu3⟩ :=
          Finset.exists_superset_card_eq (hle ha) (by simp : 3 ≤ Fintype.card (Fin 4))
        exact ⟨ha.1.image _, u, Finset.card_pos.1 (by omega), hu, hu3, huniq u hu3⟩
  · obtain ⟨d, hd, hsub⟩ := hcommon a ha a' ha' he
    exact ⟨(), d, (StringNet.mem_walk_base_iff S.toMap S.base.2 _ _).2 hd, hsub⟩
  · refine disc_sides_of_orientations hQ S S' hj hj' (fun s hs hs' => ?_) himg himg'
      (fun a ha a' ha' he => ?_) hsrc htgt (fun d i hd => ?_) (fun _ => e2.trans e1.symm) ()
    · exact iff_of_true (huniq s hs) (hproper s hs' hs.le)
    · obtain ⟨d, -, hsub⟩ := hcommon a ha a' ha' he
      exact (Finset.card_le_card hsub).trans Finset.card_le_two
    · obtain ⟨z, w, h⟩ := exists_mem_pair hQ (hj.injective.ne d.2.1)
      obtain ⟨hiff, hz⟩ := isFree_facetPart_iff hQ hrange d h
      have hw := hiff.1 ((hS d).2 hd)
      obtain ⟨d₁, d₁', h1, h2, h3, h4, -, -⟩ := hdart h (hz hw) hw
      exact ⟨d₁', h3, h4⟩

end ShortProofs.TuraevViroExtended
