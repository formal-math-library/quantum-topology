/-
The boundary and the orientation of two relative complexes glued along their common end.
-/
import Canon.Lemmas.ShortProofs.TuraevViro.Composition.Proofs.CircleVertexLink
import Canon.Lemmas.ShortProofs.TuraevViro.Excision.Pushout
import Canon.Lemmas.TuraevViro.Extended.Composition.CommonCells

/-!
# Boundary and orientation of a vertical union of relative complexes

Let relative complexes from `S` to `S'` and from `S'` to `S''` be glued along `S'`.  The free
triangles of the union are those of `S` and those of `S''`, so these two surfaces are its
boundary; the tetrahedra on the two sides of a triangle of `S'` induce opposite orientations on
it, as `S'` is a target of one piece and a source of the other; and the discs of `S` and `S''`
have the same sides, both being those of `S'`.

## Main definitions

* `gluedOrientation`: the positive orderings of the two pieces, moved to the union.

## Main results

* `isOrientation_glued`: they orient the union.
* `boundary_faces_glued`, `common_faces_glued`, `disc_sides_glued`: the ends of the union.
* `source_orientation_glued`, `target_orientation_glued`: the orientations of the ends.
-/

noncomputable section

open Function PreAbstractSimplicialComplex TuraevViro

namespace ShortProofs.TuraevViroExtended

/-- The positively ordered tetrahedra of a union: those of the two pieces, moved by the maps of
vertices. -/
def gluedOrientation {m m' m'' : ℕ} (f : Fin m → Fin m'') (g : Fin m' → Fin m'')
    (Q : Set (Fin 4 → Fin m)) (Q' : Set (Fin 4 → Fin m')) : Set (Fin 4 → Fin m'') :=
  (f ∘ ·) '' Q ∪ (g ∘ ·) '' Q'

/-- An ordered list of the vertices of the image of a set lifts to an ordered list of that set. -/
theorem exists_lift {p q k : ℕ} {φ : Fin p → Fin q} (hφ : Injective φ) {v : Fin k → Fin q}
    (hv : Injective v) {t : Finset (Fin p)} (ht : t.image φ = Finset.univ.image v) :
    ∃ a : Fin k → Fin p, Injective a ∧ Finset.univ.image a = t ∧ φ ∘ a = v := by
  have h : ∀ i, ∃ x ∈ t, φ x = v i := fun i =>
    Finset.mem_image.1 (ht ▸ Finset.mem_image_of_mem v (Finset.mem_univ i))
  choose a hat ha using h
  refine ⟨a, fun i j he => hv (by rw [← ha i, ← ha j, he]), ?_, funext ha⟩
  refine Finset.image_injective hφ ?_
  rw [ht, Finset.image_image]
  exact congrArg (fun u => Finset.univ.image u) (funext ha)

open Classical in
/-- A simplex of an abstract complex is in the boundary of its realisation on the basis vectors
exactly when it lies in a triangle of a single tetrahedron. -/
theorem mem_boundary_onFinsupp_iff {m : ℕ} (P : PreAbstractSimplicialComplex (Fin m))
    (s : Finset (Fin m)) :
    (s.image fun x => Finsupp.single x (1 : ℝ)) ∈
        ((Geometry.SimplicialComplex.onFinsupp (𝕜 := ℝ) P).boundary 3).faces ↔
      s ∈ P.faces ∧ ∃ u ∈ P.faces, s ⊆ u ∧ u.card = 3 ∧
        ∃! w, w ∈ P.faces ∧ u ⊆ w ∧ w.card = 4 := by
  have hi : Injective fun x : Fin m => Finsupp.single x (1 : ℝ) :=
    Finsupp.single_left_injective one_ne_zero
  have hmem : ∀ t, (t.image fun x => Finsupp.single x (1 : ℝ)) ∈
      (Geometry.SimplicialComplex.onFinsupp (𝕜 := ℝ) P).faces ↔ t ∈ P.faces := fun t =>
    ⟨RelativeComplex.mem_of_image_single_mem, fun h => ⟨t, h, rfl⟩⟩
  constructor
  · rintro ⟨hs, _, ⟨u, hu, rfl⟩, hsu, hc, _, ⟨⟨w, hw, rfl⟩, huw, hw4⟩, huniq⟩
    rw [Finset.card_image_of_injective _ hi] at hc hw4
    rw [Finset.image_subset_image_iff hi] at hsu huw
    refine ⟨(hmem s).1 hs, u, hu, hsu, hc, w, ⟨hw, huw, hw4⟩, fun w' hw' => ?_⟩
    exact Finset.image_injective hi (huniq _ ⟨(hmem w').2 hw'.1, Finset.image_subset_image hw'.2.1,
      (Finset.card_image_of_injective _ hi).trans hw'.2.2⟩)
  · rintro ⟨hs, u, hu, hsu, hc, w, ⟨hw, huw, hw4⟩, huniq⟩
    refine ⟨(hmem s).2 hs, _, (hmem u).2 hu, Finset.image_subset_image hsu,
      (Finset.card_image_of_injective _ hi).trans hc, _, ⟨(hmem w).2 hw,
      Finset.image_subset_image huw, (Finset.card_image_of_injective _ hi).trans hw4⟩, ?_⟩
    rintro _ ⟨⟨w', hw', rfl⟩, huw', hw'4⟩
    rw [Finset.card_image_of_injective _ hi] at hw'4
    rw [Finset.image_subset_image_iff hi] at huw'
    rw [huniq w' ⟨hw', huw', hw'4⟩]

variable {n n' n'' m m' m'' : ℕ} {ι : Type} {K : PreAbstractSimplicialComplex (Fin n)}
  {P : Set (Fin 3 → Fin n)} {v : ι → Fin n} {K' : PreAbstractSimplicialComplex (Fin n')}
  {P' : Set (Fin 3 → Fin n')} {v' : ι → Fin n'} {K'' : PreAbstractSimplicialComplex (Fin n'')}
  {P'' : Set (Fin 3 → Fin n'')} {v'' : ι → Fin n''}
  {S : DiscClosure K P v} {S' : DiscClosure K' P' v'} {S'' : DiscClosure K'' P'' v''}
  {L : PreAbstractSimplicialComplex (Fin m)} {Q : Set (Fin 4 → Fin m)}
  {L' : PreAbstractSimplicialComplex (Fin m')} {Q' : Set (Fin 4 → Fin m')}
  {L'' : PreAbstractSimplicialComplex (Fin m'')}
  {W : RelativeComplex S S' L Q} {W' : RelativeComplex S' S'' L' Q'}
  {f : Fin m → Fin m''} {g : Fin m' → Fin m''}
  (h : TuraevViro.Excision.IsPushout K' L L' L'' W.target W'.source f g)

/-- Every simplex of a surface lies in a triangle of it. -/
theorem exists_triangle_superset (S : DiscClosure K P v) {s : Finset (Fin n)} (hs : s ∈ K.faces) :
    ∃ u ∈ K.faces, s ⊆ u ∧ u.card = 3 := by
  obtain hc | hc := Nat.lt_or_ge s.card 3
  · obtain ⟨x, hx⟩ := (K.isRelLowerSet_faces hs).1
    obtain ⟨d, hd⟩ : ∃ d : K.Dart, s ⊆ {d.1.1, d.1.2} := by
      by_cases h2 : s.card = 2
      · obtain ⟨a, b, hab, rfl⟩ := Finset.card_eq_two.1 h2
        exact ⟨⟨(a, b), hab, hs⟩, le_rfl⟩
      · obtain ⟨a, rfl⟩ := Finset.card_eq_one.1
          (by have := (K.isRelLowerSet_faces hs).1.card_pos; omega : s.card = 1)
        obtain ⟨d, rfl⟩ := S.vert_surjective a
        exact ⟨d, by simp⟩
    obtain ⟨t, ht⟩ := exists_triangle_of_dart S d
    exact ⟨triangleVertices t, t.2.2.2, hd.trans ht, Finset.card_eq_three.2
      ⟨_, _, _, t.2.1.ne, (t.2.1.trans t.2.2.1).ne, t.2.2.1.ne, rfl⟩⟩
  · exact ⟨s, hs, le_rfl, le_antisymm (S.card_le_three s hs) hc⟩

/-- A triangle of the source of a relative complex is no simplex of its target. -/
theorem image_source_ne_image_target {a : Finset (Fin n)} (ha : a ∈ K.faces) (hc : a.card = 3)
    {c : Finset (Fin n')} (hc' : c ∈ K'.faces) : a.image W.source ≠ c.image W.target := by
  intro he
  obtain ⟨j, d, -, hsub⟩ := W.common_faces a ha c hc' he
  have := (Finset.card_le_card hsub).trans Finset.card_le_two
  omega

include h in
/-- The two pieces share no tetrahedron. -/
theorem card_le_three_of_image_eq {s : Finset (Fin m)} (hs : s ∈ L.faces) {s' : Finset (Fin m')}
    (hs' : s' ∈ L'.faces) (he : s.image f = s'.image g) : s.card ≤ 3 := by
  obtain ⟨c, hc, rfl⟩ := h.common s hs s' hs' he
  exact Finset.card_image_le.trans (S'.card_le_three c hc)

include h in
/-- An ordered tetrahedron of the first piece is positive in the union exactly when it is in the
piece. -/
theorem comp_mem_gluedOrientation_left {a : Fin 4 → Fin m} (ha : Injective a)
    (haL : Finset.univ.image a ∈ L.faces) :
    f ∘ a ∈ gluedOrientation f g Q Q' ↔ a ∈ Q := by
  refine ⟨?_, fun hQ => Or.inl ⟨a, hQ, rfl⟩⟩
  rintro (⟨b, hb, he⟩ | ⟨b, hb, he⟩)
  · exact h.strictMono_inl.injective.comp_left he ▸ hb
  · have hc := card_le_three_of_image_eq h haL (W'.isOrientation.1 b hb).2
      (by rw [Finset.image_image, Finset.image_image]
          exact congrArg (fun u => Finset.univ.image u) he.symm)
    rw [Finset.card_image_of_injective _ ha] at hc
    simp at hc

include h in
/-- An ordered tetrahedron of the second piece is positive in the union exactly when it is in the
piece. -/
theorem comp_mem_gluedOrientation_right {a : Fin 4 → Fin m'}
    (haL : Finset.univ.image a ∈ L'.faces) :
    g ∘ a ∈ gluedOrientation f g Q Q' ↔ a ∈ Q' := by
  refine ⟨?_, fun hQ => Or.inr ⟨a, hQ, rfl⟩⟩
  rintro (⟨b, hb, he⟩ | ⟨b, hb, he⟩)
  · have hb' := W.isOrientation.1 b hb
    have hc := card_le_three_of_image_eq h hb'.2 haL
      (by rw [Finset.image_image, Finset.image_image]
          exact congrArg (fun u => Finset.univ.image u) he)
    rw [Finset.card_image_of_injective _ hb'.1] at hc
    simp at hc
  · exact h.strictMono_inr.injective.comp_left he ▸ hb

include h in
/-- The tetrahedra on the two sides of a triangle of the middle surface induce opposite
orientations on it. -/
theorem mem_iff_notMem_of_meet {a : Fin 4 → Fin m} {b : Fin 4 → Fin m'} (ha : Injective a)
    (haL : Finset.univ.image a ∈ L.faces) (hb : Injective b)
    (hbL : Finset.univ.image b ∈ L'.faces) (he : ∀ i, i ≠ 0 → f (a i) = g (b i)) :
    a ∈ Q ↔ b ∉ Q' := by
  classical
  let u : Finset (Fin 4) := Finset.univ.erase 0
  have hu : u.Nonempty := ⟨1, by simp [u]⟩
  obtain ⟨c, hc, hca⟩ := h.common (u.image a)
    (mem_faces_of_subset haL (Finset.image_subset_image (Finset.subset_univ u)) (hu.image _))
    (u.image b)
    (mem_faces_of_subset hbL (Finset.image_subset_image (Finset.subset_univ u)) (hu.image _))
    (by rw [Finset.image_image, Finset.image_image]
        exact Finset.image_congr fun i hi => he i (Finset.ne_of_mem_erase hi))
  have hx : ∀ i : Fin 3, ∃ x ∈ c, W.target x = a i.succ := fun i =>
    Finset.mem_image.1 (hca ▸ Finset.mem_image_of_mem a
      (Finset.mem_erase.2 ⟨Fin.succ_ne_zero i, Finset.mem_univ _⟩))
  choose x hxc hxa using hx
  have hxi : Injective x := fun i j hij =>
    Fin.succ_injective 3 (ha (by rw [← hxa i, ← hxa j, hij]))
  have hxb : ∀ i, W'.source (x i) = b i.succ := fun i => h.strictMono_inr.injective
    (by rw [← h.comp_eq, hxa, he _ (Fin.succ_ne_zero i)])
  let σ := Tuple.sort x
  have ht : StrictMono (x ∘ σ) :=
    (Tuple.monotone_sort x).strictMono_of_injective (hxi.comp σ.injective)
  have hts : Finset.univ.image (x ∘ σ) ∈ K'.faces :=
    mem_faces_of_subset hc (fun z hz => by
      obtain ⟨i, -, rfl⟩ := Finset.mem_image.1 hz
      exact hxc _) (Finset.univ_nonempty.image _)
  let p : Fin 4 → Fin 4 := ![(σ 0).succ, (σ 1).succ, (σ 2).succ, 0]
  have hp : Injective p := by
    intro i j hij
    fin_cases i <;> fin_cases j <;>
      simp_all [p, Fin.succ_ne_zero, (Fin.succ_ne_zero _).symm, Fin.succ_inj, σ.injective.eq_iff]
  let π : Equiv.Perm (Fin 4) := Equiv.ofBijective p (Finite.injective_iff_bijective.1 hp)
  have hπ : ∀ {q : ℕ} (l : Fin 4 → Fin q), Finset.univ.image (l ∘ π) = Finset.univ.image l :=
    fun l => by rw [← Finset.image_image, Finset.image_univ_equiv]
  have hae : a ∘ π = ![W.target ((x ∘ σ) 0), W.target ((x ∘ σ) 1), W.target ((x ∘ σ) 2), a 0] := by
    funext i
    fin_cases i <;> simp [π, p, hxa]
  have hbe : b ∘ π =
      ![W'.source ((x ∘ σ) 0), W'.source ((x ∘ σ) 1), W'.source ((x ∘ σ) 2), b 0] := by
    funext i
    fin_cases i <;> simp [π, p, hxb]
  have hw : a 0 ∉ Set.range (W.target ∘ (x ∘ σ)) := by
    rintro ⟨i, hi⟩
    exact Fin.succ_ne_zero (σ i) (ha ((hxa (σ i)).symm.trans hi))
  have hw' : b 0 ∉ Set.range (W'.source ∘ (x ∘ σ)) := by
    rintro ⟨i, hi⟩
    exact Fin.succ_ne_zero (σ i) (hb ((hxb (σ i)).symm.trans hi))
  have h₁ := W.target_orientation (x ∘ σ) (a 0) ht hts hw (by rw [← hae, hπ]; exact haL)
  have h₂ := W'.source_orientation (x ∘ σ) (b 0) ht hts hw' (by rw [← hbe, hπ]; exact hbL)
  rw [← hae, W.isOrientation.2.1 a ha haL π] at h₁
  rw [← hbe, W'.isOrientation.2.1 b hb hbL π] at h₂
  tauto

include h in
/-- The positive orderings of the two pieces orient the union. -/
theorem isOrientation_glued : L''.IsOrientation (gluedOrientation f g Q Q') := by
  have hl : ∀ v : Fin 4 → Fin m'', Injective v → Finset.univ.image v ∈ L''.faces →
      (∃ a, Injective a ∧ Finset.univ.image a ∈ L.faces ∧ f ∘ a = v) ∨
        ∃ a, Injective a ∧ Finset.univ.image a ∈ L'.faces ∧ g ∘ a = v := by
    intro v hv hvL
    rcases (h.faces_iff _).1 hvL with ⟨t, ht, he⟩ | ⟨t, ht, he⟩
    · obtain ⟨a, ha, hat, hav⟩ := exists_lift h.strictMono_inl.injective hv he
      exact Or.inl ⟨a, ha, hat ▸ ht, hav⟩
    · obtain ⟨a, ha, hat, hav⟩ := exists_lift h.strictMono_inr.injective hv he
      exact Or.inr ⟨a, ha, hat ▸ ht, hav⟩
  refine ⟨?_, fun v hv hvL π => ?_, fun v w hv hvL hw hwL h0 he => ?_, Set.toFinite _, ?_⟩
  · rintro _ (⟨a, ha, rfl⟩ | ⟨a, ha, rfl⟩)
    · refine ⟨h.strictMono_inl.injective.comp (W.isOrientation.1 a ha).1, ?_⟩
      rw [← Finset.image_image]
      exact h.image_inl_mem _ (W.isOrientation.1 a ha).2
    · refine ⟨h.strictMono_inr.injective.comp (W'.isOrientation.1 a ha).1, ?_⟩
      rw [← Finset.image_image]
      exact h.image_inr_mem _ (W'.isOrientation.1 a ha).2
  · rcases hl v hv hvL with ⟨a, ha, haL, rfl⟩ | ⟨a, ha, haL, rfl⟩
    · have hπ : Finset.univ.image (a ∘ π) = Finset.univ.image a := by
        rw [← Finset.image_image, Finset.image_univ_equiv]
      rw [comp_assoc, comp_mem_gluedOrientation_left h (ha.comp π.injective) (hπ ▸ haL),
        comp_mem_gluedOrientation_left h ha haL]
      exact W.isOrientation.2.1 a ha haL π
    · have hπ : Finset.univ.image (a ∘ π) = Finset.univ.image a := by
        rw [← Finset.image_image, Finset.image_univ_equiv]
      rw [comp_assoc, comp_mem_gluedOrientation_right h (hπ ▸ haL),
        comp_mem_gluedOrientation_right h haL]
      exact W'.isOrientation.2.1 a ha haL π
  · rcases hl v hv hvL with ⟨a, ha, haL, rfl⟩ | ⟨a, ha, haL, rfl⟩ <;>
      rcases hl w hw hwL with ⟨b, hb, hbL, rfl⟩ | ⟨b, hb, hbL, rfl⟩
    · rw [comp_mem_gluedOrientation_left h ha haL, comp_mem_gluedOrientation_left h hb hbL]
      exact W.isOrientation.2.2.1 a b ha haL hb hbL (fun e => h0 (congrArg f e))
        fun i hi => h.strictMono_inl.injective (he i hi)
    · rw [comp_mem_gluedOrientation_left h ha haL, comp_mem_gluedOrientation_right h hbL]
      exact mem_iff_notMem_of_meet h ha haL hb hbL he
    · rw [comp_mem_gluedOrientation_right h haL, comp_mem_gluedOrientation_left h hb hbL,
        mem_iff_notMem_of_meet h hb hbL ha haL fun i hi => (he i hi).symm, not_not]
    · rw [comp_mem_gluedOrientation_right h haL, comp_mem_gluedOrientation_right h hbL]
      exact W'.isOrientation.2.2.1 a b ha haL hb hbL (fun e => h0 (congrArg g e))
        fun i hi => h.strictMono_inr.injective (he i hi)
  · intro s hs
    rcases (h.faces_iff s).1 hs with ⟨t, ht, rfl⟩ | ⟨t, ht, rfl⟩
    exacts [Finset.card_image_le.trans (W.isOrientation.2.2.2.2 t ht),
      Finset.card_image_le.trans (W'.isOrientation.2.2.2.2 t ht)]

/-- The roles of the two parts of a union along a common subcomplex can be interchanged. -/
theorem isPushout_swap {a b c d : ℕ} {J : PreAbstractSimplicialComplex (Fin c)}
    {A : PreAbstractSimplicialComplex (Fin a)} {B : PreAbstractSimplicialComplex (Fin b)}
    {D : PreAbstractSimplicialComplex (Fin d)} {i : Fin c → Fin a} {j : Fin c → Fin b}
    {f : Fin a → Fin d} {g : Fin b → Fin d}
    (h : TuraevViro.Excision.IsPushout J A B D i j f g) :
    TuraevViro.Excision.IsPushout J B A D j i g f where
  strictMono_left := h.strictMono_right
  strictMono_right := h.strictMono_left
  strictMono_inl := h.strictMono_inr
  strictMono_inr := h.strictMono_inl
  image_left_mem := h.image_right_mem
  image_right_mem := h.image_left_mem
  comp_eq x := (h.comp_eq x).symm
  faces_iff s := (h.faces_iff s).trans or_comm
  common t ht t' ht' he := by
    obtain ⟨s, hs, rfl⟩ := h.common t' ht' t ht he.symm
    refine ⟨s, hs, Finset.image_injective h.strictMono_inr.injective ?_⟩
    rw [he, Finset.image_image, Finset.image_image]
    exact Finset.image_congr fun x _ => (h.comp_eq x).symm
  singleton_mem_left := h.singleton_mem_right
  singleton_mem_right := h.singleton_mem_left
  singleton_mem := h.singleton_mem

/-- When the triangles of the common subcomplex are free in both parts, a triangle of the first
part is free in the union exactly when it is free in the part and not one of them. -/
theorem existsUnique_image_iff {a b c d : ℕ} {J : PreAbstractSimplicialComplex (Fin c)}
    {A : PreAbstractSimplicialComplex (Fin a)} {B : PreAbstractSimplicialComplex (Fin b)}
    {D : PreAbstractSimplicialComplex (Fin d)} {i : Fin c → Fin a} {j : Fin c → Fin b}
    {f : Fin a → Fin d} {g : Fin b → Fin d}
    (h : TuraevViro.Excision.IsPushout J A B D i j f g) (hJ : ∀ s ∈ J.faces, s.card ≤ 3)
    (hA : ∀ s ∈ J.faces, s.card = 3 → ∃! w, w ∈ A.faces ∧ s.image i ⊆ w ∧ w.card = 4)
    (hB : ∀ s ∈ J.faces, s.card = 3 → ∃! w, w ∈ B.faces ∧ s.image j ⊆ w ∧ w.card = 4)
    {u : Finset (Fin a)} (hu : u ∈ A.faces) (hc : u.card = 3) :
    (∃! w, w ∈ D.faces ∧ u.image f ⊆ w ∧ w.card = 4) ↔
      (∃! w, w ∈ A.faces ∧ u ⊆ w ∧ w.card = 4) ∧ ∀ s ∈ J.faces, s.image i ≠ u := by
  have hcard : ∀ t : Finset (Fin a), (t.image f).card = t.card :=
    fun t => Finset.card_image_of_injective t h.strictMono_inl.injective
  have himg : ∀ {w : Finset (Fin a)}, w ∈ A.faces → u ⊆ w → w.card = 4 →
      w.image f ∈ D.faces ∧ u.image f ⊆ w.image f ∧ (w.image f).card = 4 := fun hw huw hw4 =>
    ⟨h.image_inl_mem _ hw, Finset.image_subset_image huw, (hcard _).trans hw4⟩
  have hright : ∀ w : Finset (Fin d), u.image f ⊆ w → (∀ t ∈ B.faces, t.image g = w →
      ∃ s ∈ J.faces, s.image i = u) := fun w huw t ht he => by
    obtain ⟨t', ht', he'⟩ := Finset.subset_image_iff.1 (he.symm ▸ huw : u.image f ⊆ t.image g)
    exact h.common u hu t' (mem_faces_of_subset ht ht'
      (Finset.image_nonempty.1 (he' ▸ (A.isRelLowerSet_faces hu).1.image f))) he'.symm
  constructor
  · rintro ⟨w₀, hw₀, huniq⟩
    have hmid : ∀ s ∈ J.faces, s.image i ≠ u := by
      rintro s hs rfl
      rw [Finset.card_image_of_injective _ h.strictMono_left.injective] at hc
      obtain ⟨w₁, ⟨hw₁, hs₁, h4₁⟩, -⟩ := hA s hs hc
      obtain ⟨w₂, ⟨hw₂, hs₂, h4₂⟩, -⟩ := hB s hs hc
      have he : (s.image i).image f ⊆ w₂.image g := by
        refine le_of_eq_of_le ?_ (Finset.image_subset_image hs₂)
        rw [Finset.image_image, Finset.image_image]
        exact Finset.image_congr fun z _ => h.comp_eq z
      obtain ⟨s', hs', he'⟩ := h.common w₁ hw₁ w₂ hw₂
        ((huniq _ (himg hw₁ hs₁ h4₁)).trans (huniq _ ⟨h.image_inr_mem _ hw₂, he,
          (Finset.card_image_of_injective _ h.strictMono_inr.injective).trans h4₂⟩).symm)
      have hle := hJ s' hs'
      rw [← he', Finset.card_image_of_injective _ h.strictMono_left.injective] at h4₁
      omega
    refine ⟨?_, hmid⟩
    rcases (h.faces_iff w₀).1 hw₀.1 with ⟨t, ht, rfl⟩ | ⟨t, ht, he⟩
    · refine ⟨t, ⟨ht, (Finset.image_subset_image_iff h.strictMono_inl.injective).1 hw₀.2.1,
        (hcard t).symm.trans hw₀.2.2⟩, fun t' ht' => ?_⟩
      exact Finset.image_injective h.strictMono_inl.injective
        (huniq _ (himg ht'.1 ht'.2.1 ht'.2.2))
    · obtain ⟨s, hs, hsu⟩ := hright w₀ hw₀.2.1 t ht he
      exact absurd hsu (hmid s hs)
  · rintro ⟨⟨w₀, hw₀, huniq⟩, hmid⟩
    refine ⟨w₀.image f, himg hw₀.1 hw₀.2.1 hw₀.2.2, fun w hw => ?_⟩
    rcases (h.faces_iff w).1 hw.1 with ⟨t, ht, rfl⟩ | ⟨t, ht, he⟩
    · rw [huniq t ⟨ht, (Finset.image_subset_image_iff h.strictMono_inl.injective).1 hw.2.1,
        (hcard t).symm.trans hw.2.2⟩]
    · obtain ⟨s, hs, hsu⟩ := hright w hw.2.1 t ht he
      exact absurd hsu (hmid s hs)

/-- The triangles of the target of a relative complex are free in it. -/
theorem existsUnique_image_target {c : Finset (Fin n')} (hc : c ∈ K'.faces) (h3 : c.card = 3)
    (W : RelativeComplex S S' L Q) :
    ∃! w, w ∈ L.faces ∧ c.image W.target ⊆ w ∧ w.card = 4 := by
  obtain ⟨-, u, -, hsub, hu, hex⟩ :=
    (mem_boundary_onFinsupp_iff L _).1 ((W.boundary_faces _).2 (Or.inr ⟨c, hc, rfl⟩))
  rwa [Finset.eq_of_subset_of_card_le hsub
    (by rw [hu, Finset.card_image_of_injective _ W.target_strictMono.injective, h3])]

/-- The triangles of the source of a relative complex are free in it. -/
theorem existsUnique_image_source {c : Finset (Fin n)} (hc : c ∈ K.faces) (h3 : c.card = 3)
    (W : RelativeComplex S S' L Q) :
    ∃! w, w ∈ L.faces ∧ c.image W.source ⊆ w ∧ w.card = 4 := by
  obtain ⟨-, u, -, hsub, hu, hex⟩ :=
    (mem_boundary_onFinsupp_iff L _).1 ((W.boundary_faces _).2 (Or.inl ⟨c, hc, rfl⟩))
  rwa [Finset.eq_of_subset_of_card_le hsub
    (by rw [hu, Finset.card_image_of_injective _ W.source_strictMono.injective, h3])]

include h in
open Classical in
/-- The boundary of the union consists of the first and the last surface. -/
theorem boundary_faces_glued (s : Finset (Fin m'')) :
    (s.image fun x => Finsupp.single x (1 : ℝ)) ∈
        ((Geometry.SimplicialComplex.onFinsupp (𝕜 := ℝ) L'').boundary 3).faces ↔
      (∃ a ∈ K.faces, a.image (f ∘ W.source) = s) ∨
        ∃ a ∈ K''.faces, a.image (g ∘ W'.target) = s := by
  have hl := fun (u : Finset (Fin m)) (hu : u ∈ L.faces) (hc : u.card = 3) =>
    existsUnique_image_iff h S'.card_le_three (fun c hc h3 => existsUnique_image_target hc h3 W)
      (fun c hc h3 => existsUnique_image_source hc h3 W') hu hc
  have hr := fun (u : Finset (Fin m')) (hu : u ∈ L'.faces) (hc : u.card = 3) =>
    existsUnique_image_iff (isPushout_swap h) S'.card_le_three
      (fun c hc h3 => existsUnique_image_source hc h3 W')
      (fun c hc h3 => existsUnique_image_target hc h3 W) hu hc
  rw [mem_boundary_onFinsupp_iff]
  constructor
  · rintro ⟨hs, u, hu, hsu, hu3, hex⟩
    rcases (h.faces_iff u).1 hu with ⟨t, ht, rfl⟩ | ⟨t, ht, rfl⟩
    · rw [Finset.card_image_of_injective _ h.strictMono_inl.injective] at hu3
      obtain ⟨ht', hmid⟩ := (hl t ht hu3).1 hex
      rcases (W.boundary_faces t).1 ((mem_boundary_onFinsupp_iff L t).2
          ⟨ht, t, ht, le_rfl, hu3, ht'⟩) with ⟨a, ha, rfl⟩ | ⟨a, ha, he⟩
      · rw [Finset.image_image] at hsu
        obtain ⟨a', ha', rfl⟩ := Finset.subset_image_iff.1 hsu
        exact Or.inl ⟨a', mem_faces_of_subset ha ha'
          (Finset.image_nonempty.1 (L''.isRelLowerSet_faces hs).1), rfl⟩
      · exact absurd he (hmid a ha)
    · rw [Finset.card_image_of_injective _ h.strictMono_inr.injective] at hu3
      obtain ⟨ht', hmid⟩ := (hr t ht hu3).1 hex
      rcases (W'.boundary_faces t).1 ((mem_boundary_onFinsupp_iff L' t).2
          ⟨ht, t, ht, le_rfl, hu3, ht'⟩) with ⟨a, ha, he⟩ | ⟨a, ha, rfl⟩
      · exact absurd he (hmid a ha)
      · rw [Finset.image_image] at hsu
        obtain ⟨a', ha', rfl⟩ := Finset.subset_image_iff.1 hsu
        exact Or.inr ⟨a', mem_faces_of_subset ha ha'
          (Finset.image_nonempty.1 (L''.isRelLowerSet_faces hs).1), rfl⟩
  · rintro (⟨a, ha, rfl⟩ | ⟨a, ha, rfl⟩)
    · obtain ⟨u, hu, hau, hu3⟩ := exists_triangle_superset S ha
      have hu3' : (u.image W.source).card = 3 :=
        (Finset.card_image_of_injective _ W.source_strictMono.injective).trans hu3
      have hex := (hl _ (W.image_source_mem u hu) hu3').2 ⟨existsUnique_image_source hu hu3 W,
        fun c hc e => image_source_ne_image_target hu hu3 hc e.symm⟩
      refine ⟨?_, _, h.image_inl_mem _ (W.image_source_mem u hu), ?_, ?_, hex⟩
      · rw [← Finset.image_image]
        exact h.image_inl_mem _ (W.image_source_mem a ha)
      · rw [← Finset.image_image]
        exact Finset.image_subset_image (Finset.image_subset_image hau)
      · rw [Finset.card_image_of_injective _ h.strictMono_inl.injective, hu3']
    · obtain ⟨u, hu, hau, hu3⟩ := exists_triangle_superset S'' ha
      have hu3' : (u.image W'.target).card = 3 :=
        (Finset.card_image_of_injective _ W'.target_strictMono.injective).trans hu3
      have hmid : ∀ c ∈ K'.faces, c.image W'.source ≠ u.image W'.target := fun c hc e => by
        have hc3 : c.card = 3 :=
          (Finset.card_image_of_injective _ W'.source_strictMono.injective).symm.trans
            ((congrArg Finset.card e).trans hu3')
        exact image_source_ne_image_target hc hc3 hu e
      have hex := (hr _ (W'.image_target_mem u hu) hu3').2
        ⟨existsUnique_image_target hu hu3 W', hmid⟩
      refine ⟨?_, _, h.image_inr_mem _ (W'.image_target_mem u hu), ?_, ?_, hex⟩
      · rw [← Finset.image_image]
        exact h.image_inr_mem _ (W'.image_target_mem a ha)
      · rw [← Finset.image_image]
        exact Finset.image_subset_image (Finset.image_subset_image hau)
      · rw [Finset.card_image_of_injective _ h.strictMono_inr.injective, hu3']

include h in
/-- The first and the last surface share the circles only. -/
theorem common_faces_glued (a : Finset (Fin n)) (ha : a ∈ K.faces) (a' : Finset (Fin n''))
    (ha' : a' ∈ K''.faces) (he : a.image (f ∘ W.source) = a'.image (g ∘ W'.target)) :
    ∃ j : ι, ∃ d ∈ StringNet.walk S.toMap (S.base.1 (Sum.inr j)), a ⊆ {d.1.1, d.1.2} := by
  rw [← Finset.image_image, ← Finset.image_image] at he
  obtain ⟨c, hc, hca⟩ := h.common _ (W.image_source_mem a ha) _ (W'.image_target_mem a' ha') he
  exact W.common_faces a ha c hc hca.symm

include h in
/-- The discs of the first and of the last surface have the same sides. -/
theorem disc_sides_glued (j : ι) :
    (StringNet.walk S.toMap (S.base.1 (Sum.inr j))).map
        (fun d => ((f ∘ W.source) d.1.1, (f ∘ W.source) d.1.2)) =
      (StringNet.walk S''.toMap (S''.base.1 (Sum.inr j))).map
        fun d => ((g ∘ W'.target) d.1.1, (g ∘ W'.target) d.1.2) := by
  have h₁ := congrArg (List.map (Prod.map f f)) (W.disc_sides j)
  have h₂ := congrArg (List.map (Prod.map g g)) (W'.disc_sides j)
  simp only [List.map_map] at h₁ h₂
  refine h₁.trans (Eq.trans ?_ h₂)
  exact List.map_congr_left fun d _ => Prod.ext (h.comp_eq _) (h.comp_eq _)

include h in
/-- The first surface has the opposite of the orientation that the union induces. -/
theorem source_orientation_glued (t : Fin 3 → Fin n) (w : Fin m'') (ht : StrictMono t)
    (htK : Finset.univ.image t ∈ K.faces) (hw : w ∉ Set.range ((f ∘ W.source) ∘ t))
    (hL : Finset.univ.image ![(f ∘ W.source) (t 0), (f ∘ W.source) (t 1), (f ∘ W.source) (t 2), w]
      ∈ L''.faces) :
    ![(f ∘ W.source) (t 0), (f ∘ W.source) (t 1), (f ∘ W.source) (t 2), w] ∈
        gluedOrientation f g Q Q' ↔ t ∈ P := by
  have h3 : (Finset.univ.image t).card = 3 :=
    (Finset.card_image_of_injective _ ht.injective).trans (Fintype.card_fin 3)
  have hsub : ((Finset.univ.image t).image W.source).image f ⊆
      Finset.univ.image ![(f ∘ W.source) (t 0), (f ∘ W.source) (t 1), (f ∘ W.source) (t 2), w] := by
    intro z hz
    simp only [Finset.mem_image, Finset.mem_univ, true_and, exists_exists_eq_and] at hz ⊢
    obtain ⟨i, rfl⟩ := hz
    exact ⟨i.castSucc, by fin_cases i <;> rfl⟩
  rcases (h.faces_iff _).1 hL with ⟨s, hs, he⟩ | ⟨s, hs, he⟩
  · obtain ⟨w₁, hw₁, rfl⟩ := Finset.mem_image.1
      (he.symm ▸ Finset.mem_image.2 ⟨3, Finset.mem_univ _, rfl⟩ : w ∈ s.image f)
    have hv : ![(f ∘ W.source) (t 0), (f ∘ W.source) (t 1), (f ∘ W.source) (t 2), f w₁] =
        f ∘ ![W.source (t 0), W.source (t 1), W.source (t 2), w₁] := by
      funext i
      fin_cases i <;> rfl
    have hw₁' : w₁ ∉ Set.range (W.source ∘ t) := fun ⟨i, hi⟩ => hw ⟨i, congrArg f hi⟩
    have hinj : Injective ![W.source (t 0), W.source (t 1), W.source (t 2), w₁] := by
      convert Fin.snoc_injective_iff.2 ⟨W.source_strictMono.injective.comp ht.injective, hw₁'⟩
        using 1
      funext i
      fin_cases i <;> rfl
    have hs' : Finset.univ.image ![W.source (t 0), W.source (t 1), W.source (t 2), w₁] ∈
        L.faces := by
      refine (Finset.image_injective h.strictMono_inl.injective ?_ :
        Finset.univ.image ![W.source (t 0), W.source (t 1), W.source (t 2), w₁] = s) ▸ hs
      rw [Finset.image_image, he, hv]
    rw [hv, comp_mem_gluedOrientation_left h hinj hs']
    exact W.source_orientation t w₁ ht htK hw₁' hs'
  · obtain ⟨s', hs', he'⟩ := Finset.subset_image_iff.1 (he.symm ▸ hsub)
    obtain ⟨c, hc, hce⟩ := h.common _ (W.image_source_mem _ htK) s'
      (mem_faces_of_subset hs hs' (Finset.image_nonempty.1
        (he' ▸ ((Finset.univ_nonempty.image t).image _).image f))) he'.symm
    exact absurd hce.symm (image_source_ne_image_target htK h3 hc)

include h in
/-- The last surface has the orientation that the union induces. -/
theorem target_orientation_glued (t : Fin 3 → Fin n'') (w : Fin m'') (ht : StrictMono t)
    (htK : Finset.univ.image t ∈ K''.faces) (hw : w ∉ Set.range ((g ∘ W'.target) ∘ t))
    (hL : Finset.univ.image
      ![(g ∘ W'.target) (t 0), (g ∘ W'.target) (t 1), (g ∘ W'.target) (t 2), w]
      ∈ L''.faces) :
    ![(g ∘ W'.target) (t 0), (g ∘ W'.target) (t 1), (g ∘ W'.target) (t 2), w] ∈
        gluedOrientation f g Q Q' ↔ t ∉ P'' := by
  have hsub : ((Finset.univ.image t).image W'.target).image g ⊆
      Finset.univ.image
        ![(g ∘ W'.target) (t 0), (g ∘ W'.target) (t 1), (g ∘ W'.target) (t 2), w] := by
    intro z hz
    simp only [Finset.mem_image, Finset.mem_univ, true_and, exists_exists_eq_and] at hz ⊢
    obtain ⟨i, rfl⟩ := hz
    exact ⟨i.castSucc, by fin_cases i <;> rfl⟩
  rcases (h.faces_iff _).1 hL with ⟨s, hs, he⟩ | ⟨s, hs, he⟩
  · obtain ⟨s', hs', he'⟩ := Finset.subset_image_iff.1 (he.symm ▸ hsub)
    obtain ⟨c, hc, hce⟩ := (isPushout_swap h).common _ (W'.image_target_mem _ htK) s'
      (mem_faces_of_subset hs hs' (Finset.image_nonempty.1
        (he' ▸ ((Finset.univ_nonempty.image t).image _).image g))) he'.symm
    have hc3 : c.card = 3 :=
      (Finset.card_image_of_injective _ W'.source_strictMono.injective).symm.trans
        ((congrArg Finset.card hce).trans
          ((Finset.card_image_of_injective _ W'.target_strictMono.injective).trans
            ((Finset.card_image_of_injective _ ht.injective).trans (Fintype.card_fin 3))))
    exact absurd hce (image_source_ne_image_target hc hc3 htK)
  · obtain ⟨w₁, hw₁, rfl⟩ := Finset.mem_image.1
      (he.symm ▸ Finset.mem_image.2 ⟨3, Finset.mem_univ _, rfl⟩ : w ∈ s.image g)
    have hv : ![(g ∘ W'.target) (t 0), (g ∘ W'.target) (t 1), (g ∘ W'.target) (t 2), g w₁] =
        g ∘ ![W'.target (t 0), W'.target (t 1), W'.target (t 2), w₁] := by
      funext i
      fin_cases i <;> rfl
    have hw₁' : w₁ ∉ Set.range (W'.target ∘ t) := fun ⟨i, hi⟩ => hw ⟨i, congrArg g hi⟩
    have hs' : Finset.univ.image ![W'.target (t 0), W'.target (t 1), W'.target (t 2), w₁] ∈
        L'.faces := by
      refine (Finset.image_injective h.strictMono_inr.injective ?_ :
        Finset.univ.image ![W'.target (t 0), W'.target (t 1), W'.target (t 2), w₁] = s) ▸ hs
      rw [Finset.image_image, he, hv]
    rw [hv, comp_mem_gluedOrientation_right h hs']
    exact W'.target_orientation t w₁ ht htK hw₁' hs'

end ShortProofs.TuraevViroExtended
