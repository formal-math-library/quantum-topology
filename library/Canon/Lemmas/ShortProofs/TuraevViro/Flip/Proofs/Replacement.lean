/-
The tetrahedron of a bistellar move as a replacement of a part of a surface.
-/
import Canon.Lemmas.ShortProofs.TuraevViro.Flip.Proofs.Relative
import Canon.Lemmas.ShortProofs.TuraevViro.Flip.Proofs.TetrahedronComplex
import Canon.Lemmas.ShortProofs.TuraevViro.GeneratorValues.FlipSum

/-!
# The tetrahedron of a bistellar move

A relative complex into the changed surface that is the old one with a tetrahedron added is the
old one glued to the relative complex of that tetrahedron.  The tetrahedron is read in places
`π` in which the old edge `π 1 → π 3` has `π 2` on the left and `π 0` across, so that it is
positively oriented exactly when `π` is even.

## Main results

* `IsBistellar.exists_replacement`: the replacement of a move, for a numbering of the tetrahedron.
* `IsFlip.exists_replacement`: the replacement of a flip, between its two cuts.
* `IsBistellar.exists_mergeReplacement`: the replacement of three triangles by one.
-/

open Function PreAbstractSimplicialComplex TuraevViro
open TuraevViro.Excision (IsPushout IsReplacement IsPartialComposite)

noncomputable section

namespace ShortProofs.TuraevViroExtended

variable {n n' n₀ m m'' : ℕ} {ι : Type} {K₀ : PreAbstractSimplicialComplex (Fin n₀)}
  {P₀ : Set (Fin 3 → Fin n₀)} {v₀ : ι → Fin n₀} {K : PreAbstractSimplicialComplex (Fin n)}
  {P : Set (Fin 3 → Fin n)} {v : ι → Fin n} {K' : PreAbstractSimplicialComplex (Fin n')}
  {P' : Set (Fin 3 → Fin n')} {v' : ι → Fin n'} {S₀ : DiscClosure K₀ P₀ v₀}
  {S : DiscClosure K P v} {S' : DiscClosure K' P' v'}
  {L : PreAbstractSimplicialComplex (Fin m)} {Q : Set (Fin 4 → Fin m)}
  {L'' : PreAbstractSimplicialComplex (Fin m'')} {Q'' : Set (Fin 4 → Fin m'')}

/-- The triangle to the left of a side, read from that side, is positive. -/
theorem exists_perm_of_face_eq (S : DiscClosure K P v) {t : K.OrdTriangle} {d : K.Dart}
    (hface : S.face d = Sum.inl t) {c : Fin n} (hc : c ∈ triangleVertices t) (h₁ : c ≠ d.1.1)
    (h₂ : c ≠ d.1.2) {α : Type*} (F : Fin n → α) (w : α) :
    ∃ ρ : Equiv.Perm (Fin 4), (Equiv.Perm.sign ρ = 1 ↔ ![t.1.1, t.1.2.1, t.1.2.2] ∈ P) ∧
      ![F d.1.1, F d.1.2, F c, w] = ![F t.1.1, F t.1.2.1, F t.1.2.2, w] ∘ ⇑ρ := by
  classical
  set b := decide (![t.1.1, t.1.2.1, t.1.2.2] ∈ P) with hb
  obtain ⟨i, rfl⟩ : ∃ i, t.side b i = d := by
    have hmem : d ∈ StringNet.walk S.toMap (S.base.1 (Sum.inl t)) :=
      (StringNet.mem_walk_iff _ _ _).2 (hface.trans (S.face_side t).symm)
    rw [S.walk_triangle t] at hmem
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hmem
    rcases hmem with rfl | rfl | rfl
    exacts [⟨0, rfl⟩, ⟨1, rfl⟩, ⟨2, rfl⟩]
  simp only [triangleVertices, Finset.mem_insert, Finset.mem_singleton] at hc
  have hP : b = true ↔ ![t.1.1, t.1.2.1, t.1.2.2] ∈ P := by simp [hb]
  rw [← hP]
  clear hP hb hface
  clear_value b
  cases b <;> fin_cases i
  · obtain rfl : c = t.1.1 := hc.resolve_right (not_or.2 ⟨h₂, h₁⟩)
    exact ⟨Equiv.swap 0 2, by decide, by funext k; fin_cases k <;> rfl⟩
  · obtain rfl : c = t.1.2.2 := (hc.resolve_left h₂).resolve_left h₁
    exact ⟨Equiv.swap 0 1, by decide, by funext k; fin_cases k <;> rfl⟩
  · obtain rfl : c = t.1.2.1 := (hc.resolve_left h₁).resolve_right h₂
    exact ⟨Equiv.swap 1 2, by decide, by funext k; fin_cases k <;> rfl⟩
  · obtain rfl : c = t.1.2.2 := (hc.resolve_left h₁).resolve_left h₂
    exact ⟨1, by decide, by funext k; fin_cases k <;> rfl⟩
  · obtain rfl : c = t.1.1 := hc.resolve_right (not_or.2 ⟨h₁, h₂⟩)
    exact ⟨Equiv.swap 0 1 * Equiv.swap 1 2, by decide, by funext k; fin_cases k <;> rfl⟩
  · obtain rfl : c = t.1.2.1 := (hc.resolve_left h₂).resolve_right h₁
    exact ⟨Equiv.swap 1 2 * Equiv.swap 0 1, by decide, by funext k; fin_cases k <;> rfl⟩

/-- The orderings of the tetrahedron that an orientation makes positive through an injection. -/
theorem isOrientation_preimage_tetrahedron (hQ : L''.IsOrientation Q'') {F : Fin 4 → Fin m''}
    (hF : Injective F) (hmem : Finset.univ.image F ∈ L''.faces) :
    (⊤ : PreAbstractSimplicialComplex (Fin 4)).IsOrientation
      {u | Injective u ∧ F ∘ u ∈ Q''} := by
  have himg : ∀ u : Fin 4 → Fin 4, Injective u → Finset.univ.image u = Finset.univ := fun u hu =>
    Finset.image_univ_of_surjective (Finite.injective_iff_surjective.1 hu)
  refine ⟨fun u hu => ⟨hu.1, Finset.univ_nonempty.image _⟩, fun u hu _ π => ?_,
    fun u w hu _ hw _ h0 hoff => absurd ?_ h0, Set.toFinite _,
    fun s _ => (Finset.card_le_univ s).trans (by simp)⟩
  · have := hQ.comp_perm_mem_iff (hF.comp hu)
      (by rw [← Finset.image_image, himg u hu]; exact hmem) π
    rw [Function.comp_assoc] at this
    simpa [hu, hu.comp π.injective] using this
  · obtain ⟨i, hi⟩ := Finite.injective_iff_surjective.1 hw (u 0)
    by_cases hi0 : i = 0
    · exact hi0 ▸ hi.symm
    · exact absurd (hu ((hoff i hi0).trans hi)) hi0

/-- The places without one are the other three. -/
theorem subset_places_iff (π : Equiv.Perm (Fin 4)) (s : Finset (Fin 4)) :
    (s ⊆ {π 1, π 2, π 3} ↔ π 0 ∉ s) ∧ (s ⊆ {π 0, π 2, π 3} ↔ π 1 ∉ s) ∧
      (s ⊆ {π 0, π 1, π 3} ↔ π 2 ∉ s) ∧ (s ⊆ {π 0, π 1, π 2} ↔ π 3 ∉ s) := by
  have key : ∀ i j k l : Fin 4, (∀ x, x = i ∨ x = j ∨ x = k ↔ x ≠ l) →
      (s ⊆ {π i, π j, π k} ↔ π l ∉ s) := fun i j k l h => by
    refine ⟨fun hs hl => (h l).1 ?_ rfl, fun hl x hx => ?_⟩
    · simpa only [Finset.mem_insert, Finset.mem_singleton, π.injective.eq_iff] using hs hl
    · obtain ⟨y, rfl⟩ := π.surjective x
      simpa only [Finset.mem_insert, Finset.mem_singleton, π.injective.eq_iff] using
        (h y).2 fun e => hl (e ▸ hx)
  exact ⟨key _ _ _ _ (by decide), key _ _ _ _ (by decide), key _ _ _ _ (by decide),
    key _ _ _ _ (by decide)⟩

namespace IsBistellar

variable {A B : Finset (Fin n)} {φ : Fin n' → Fin n} (h : IsBistellar K K' A B φ)
  (W : RelativeComplex S₀ S L Q) {f : Fin m → Fin m''} (hf : StrictMono f)
  (hfaces : ∀ s, s ∈ L''.faces ↔ (∃ t ∈ L.faces, t.image f = s) ∨
    s.Nonempty ∧ s ⊆ (A ∪ B).image (f ∘ W.target))
  (hQ : L''.IsOrientation Q'')
  (hold : ∀ u : Fin 4 → Fin m, Injective u → Finset.univ.image u ∈ L.faces →
    (f ∘ u ∈ Q'' ↔ u ∈ Q))
  (hnew : A.image W.target ∉ L.faces)

include h hf hfaces hQ hold hnew in
/-- A replaced triangle, read from a side of it on whose left it is, with the opposite vertex
last, is positive. -/
theorem tetrahedron_mem_of_face {t : K.OrdTriangle} {e : K.Dart}
    (hface : S.face e = Sum.inl t) {c d : Fin n} (hd : d ∈ A)
    (ht : triangleVertices t = (A ∪ B).erase d) (hc : c ∈ (A ∪ B).erase d) (h₁ : c ≠ e.1.1)
    (h₂ : c ≠ e.1.2) :
    ![f (W.target e.1.1), f (W.target e.1.2), f (W.target c), f (W.target d)] ∈ Q'' := by
  obtain ⟨ρ, hρ, he⟩ := exists_perm_of_face_eq S hface (ht ▸ hc) h₁ h₂
    (f ∘ W.target) (f (W.target d))
  have hmono : StrictMono ![t.1.1, t.1.2.1, t.1.2.2] := by
    refine Fin.strictMono_iff_lt_succ.2 fun i => ?_
    fin_cases i
    exacts [t.2.1, t.2.2.1]
  have himg : Finset.univ.image ![t.1.1, t.1.2.1, t.1.2.2] = (A ∪ B).erase d := by
    rw [← ht]; ext x; simp [triangleVertices, Fin.exists_fin_succ, eq_comm]
  have key := h.tetrahedron_mem_iff W hf hfaces hQ hold hnew hd hmono himg
  have hne : ∀ z ∈ triangleVertices t, f (W.target d) ≠ f (W.target z) := fun z hz e' =>
    Finset.notMem_erase d _ (by
      have hz' := ht ▸ hz
      rwa [← (hf.injective.comp W.target_strictMono.injective) e'] at hz')
  simp only [Function.comp_apply] at he
  have hinj : Injective
      ![f (W.target t.1.1), f (W.target t.1.2.1), f (W.target t.1.2.2), f (W.target d)] :=
    have hi := hf.injective.comp W.target_strictMono.injective
    injective_tuple (hi.ne t.2.1.ne) (hi.ne (t.2.1.trans t.2.2.1).ne) (hi.ne t.2.2.1.ne)
      (hne _ (by simp [triangleVertices])) (hne _ (by simp [triangleVertices]))
      (hne _ (by simp [triangleVertices]))
  rw [he, hQ.comp_perm_mem_iff hinj
    ((hfaces _).2 (Or.inr ⟨Finset.univ_nonempty.image _, fun z hz => ?_⟩))]
  · simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val] at key
    exact key.trans hρ.symm
  · rw [image_tuple] at hz
    simp only [Finset.mem_insert, Finset.mem_singleton] at hz
    have hsub : triangleVertices t ⊆ A ∪ B := ht ▸ Finset.erase_subset _ _
    simp only [triangleVertices, Finset.insert_subset_iff, Finset.singleton_subset_iff] at hsub
    rcases hz with rfl | rfl | rfl | rfl
    exacts [Finset.mem_image_of_mem _ hsub.1, Finset.mem_image_of_mem _ hsub.2.1,
      Finset.mem_image_of_mem _ hsub.2.2,
      Finset.mem_image_of_mem (f ∘ W.target) (Finset.mem_union_left B hd)]

include h hf hfaces hQ hold hnew in
/-- **Places of the tetrahedron**: with `a b c` on the left of `a → b` and `d` across, the places
of `d a c b` are even exactly when the tetrahedron is positive in its own order. -/
theorem exists_places {a b c d : Fin n} (hU : A ∪ B = {a, b, c, d}) (hd : d ∈ A) {e : K.Dart}
    (he : e.1 = (a, b)) {t : K.OrdTriangle} (hface : S.face e = Sum.inl t)
    (ht : triangleVertices t = {a, b, c}) :
    ∃ (g : Fin 4 → Fin n) (π : Equiv.Perm (Fin 4)), StrictMono g ∧
      Finset.univ.image g = A ∪ B ∧ g (π 1) = a ∧ g (π 3) = b ∧ g (π 2) = c ∧ g (π 0) = d ∧
      (f ∘ W.target ∘ g ∈ Q'' ↔ Equiv.Perm.sign π = 1) := by
  classical
  let g := (A ∪ B).orderEmbOfFin h.card_union
  have hgimg : Finset.univ.image g = A ∪ B := Finset.image_orderEmbOfFin_univ _ _
  have hsurj : ∀ x ∈ A ∪ B, ∃ k, g k = x := fun x hx => by
    simpa using (hgimg.symm ▸ hx : x ∈ Finset.univ.image g)
  have hcard := h.card_union
  rw [hU] at hcard
  have hne : a ≠ b ∧ a ≠ c ∧ a ≠ d ∧ b ≠ c ∧ b ≠ d ∧ c ≠ d := by
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩ <;> rintro rfl <;> simp at hcard
    all_goals
      have := hcard.symm.trans_le Finset.card_le_three
      omega
  obtain ⟨hab, hac, had, hbc, hbd, hcd⟩ := hne
  obtain ⟨ka, hka⟩ := hsurj a (by simp [hU])
  obtain ⟨kb, hkb⟩ := hsurj b (by simp [hU])
  obtain ⟨kc, hkc⟩ := hsurj c (by simp [hU])
  obtain ⟨kd, hkd⟩ := hsurj d (by simp [hU])
  have hinj : Injective ![kd, ka, kc, kb] := Injective.of_comp (f := g) (by
    rw [show g ∘ ![kd, ka, kc, kb] = ![d, a, c, b] by funext k; fin_cases k <;> assumption]
    exact injective_tuple had.symm hcd.symm hac hbd hab.symm hbc)
  let π := Equiv.ofBijective _ (Finite.injective_iff_bijective.1 hinj)
  refine ⟨g, π, g.strictMono, hgimg, hka, hkb, hkc, hkd, ?_⟩
  have herase : (A ∪ B).erase d = {a, b, c} := by rw [hU]; ext; simp; grind
  have hpos := h.tetrahedron_mem_of_face W hf hfaces hQ hold hnew hface hd (ht.trans herase.symm)
    (c := c) (herase.symm ▸ by simp) (by rw [he]; exact hac.symm) (by rw [he]; exact hbc.symm)
  have hFi : Injective (f ∘ W.target ∘ g) :=
    hf.injective.comp (W.target_strictMono.injective.comp g.injective)
  have hFm : Finset.univ.image (f ∘ W.target ∘ g) ∈ L''.faces :=
    (hfaces _).2 (Or.inr ⟨Finset.univ_nonempty.image _, by
      rw [← comp_assoc, ← Finset.image_image, hgimg]⟩)
  have heq : (f ∘ W.target ∘ g) ∘ ⇑(π * (Equiv.swap 0 1 * Equiv.swap 1 3 : Equiv.Perm (Fin 4))) =
      ![f (W.target e.1.1), f (W.target e.1.2), f (W.target c), f (W.target d)] := by
    rw [he]
    funext k
    fin_cases k
    exacts [congrArg (f ∘ W.target) hka, congrArg (f ∘ W.target) hkb,
      congrArg (f ∘ W.target) hkc, congrArg (f ∘ W.target) hkd]
  rw [← heq, hQ.comp_perm_mem_iff hFi hFm, Equiv.Perm.sign_mul,
    show Equiv.Perm.sign (Equiv.swap 0 1 * Equiv.swap 1 3 : Equiv.Perm (Fin 4)) = 1 by decide,
    mul_one] at hpos
  exact hpos

include h hf hfaces hQ hold hnew in
open Classical in
/-- **The replacement of a bistellar move**: the tetrahedron, numbered by `g`, between the facets
opposite the places `A₄` of `A` and the other ones, their vertices numbered by `j'` on the second
side, carries the old complex to the new one. -/
theorem exists_replacement (W'' : RelativeComplex S₀ S' L'' Q'')
    (hsource : ∀ x, W''.source x = f (W.source x))
    (htarget : ∀ x, W''.target x = f (W.target (φ x))) {g : Fin 4 → Fin n} (hg : StrictMono g)
    (hgimg : Finset.univ.image g = A ∪ B) {A₄ : Finset (Fin 4)} (hA₄ : ∀ i, i ∈ A₄ ↔ g i ∈ A)
    {Q₄ : Set (Fin 4 → Fin 4)} (hQ₄ : Q₄ = {u | Injective u ∧ (f ∘ W.target ∘ g) ∘ u ∈ Q''})
    {nB : ℕ} {j' : Fin nB → Fin 4} (hj' : StrictMono j')
    (hj'range : ∀ i, i ∈ Set.range j' ↔ g i ∈ Set.range φ) :
    ∃ (vS : Unit → Fin 4) (vS' : Unit → Fin nB)
      (SA : DiscClosure (facetPart id A₄) (facetPositive id A₄ Q₄) vS)
      (SB : DiscClosure (facetPart j' A₄ᶜ)
        (facetPositive j' A₄ᶜ {u | Injective u ∧ u ∉ Q₄}) vS')
      (R : RelativeComplex SA SB (⊤ : PreAbstractSimplicialComplex (Fin 4)) Q₄)
      (M : PreAbstractSimplicialComplex (Fin n)) (e' : Fin nB → Fin n')
      (hR : IsReplacement R S S' M g e' id φ g),
      R.source = id ∧ R.target = j' ∧ (∀ x, φ (e' x) = g (j' x)) ∧
        ∃ p, IsPartialComposite W'' W hR f p := by
  have hFi : Injective (f ∘ W.target ∘ g) :=
    hf.injective.comp (W.target_strictMono.injective.comp hg.injective)
  have hFm : Finset.univ.image (f ∘ W.target ∘ g) ∈ L''.faces :=
    (hfaces _).2 (Or.inr ⟨Finset.univ_nonempty.image _, by
      rw [← comp_assoc, ← Finset.image_image, hgimg]⟩)
  have hQR : (⊤ : PreAbstractSimplicialComplex (Fin 4)).IsOrientation Q₄ :=
    hQ₄ ▸ isOrientation_preimage_tetrahedron hQ hFi hFm
  have hgmem : ∀ i, g i ∈ A ∪ B := fun i => hgimg ▸ Finset.mem_image_of_mem g (Finset.mem_univ i)
  have hgsurj : ∀ x ∈ A ∪ B, ∃ i, g i = x := fun x hx => by
    simpa using (hgimg.symm ▸ hx : x ∈ Finset.univ.image g)
  have hB₄ : ∀ i, i ∉ A₄ ↔ g i ∈ B := fun i => by
    rw [hA₄]
    exact ⟨(Finset.mem_union.1 (hgmem i)).resolve_left,
      fun hi hiA => Finset.disjoint_left.1 h.disjoint hiA hi⟩
  have herase : ∀ {s : Finset (Fin 4)} {i : Fin 4}, i ∉ s → s.image g ⊆ (A ∪ B).erase (g i) :=
    fun {s i} hi z hz => by
      obtain ⟨x, hx, rfl⟩ := Finset.mem_image.1 hz
      exact Finset.mem_erase.2 ⟨hg.injective.ne fun e => hi (e ▸ hx), hgmem x⟩
  obtain ⟨i₀, hi₀⟩ := h.nonempty_left
  obtain ⟨x₀, rfl⟩ := hgsurj i₀ (Finset.mem_union_left B hi₀)
  have hcover : ∀ x, ∃ i ∈ A₄, i ≠ id x := fun x => by
    by_contra! hx
    refine h.notMem (?_ : A ∈ K.faces)
    have : A = {g x} := Finset.eq_singleton_iff_unique_mem.2
      ⟨(show x₀ = x from hx x₀ ((hA₄ x₀).2 hi₀)) ▸ hi₀, fun z hz => by
        obtain ⟨k, rfl⟩ := hgsurj z (Finset.mem_union_left B hz)
        exact congrArg g (hx k ((hA₄ k).2 hz))⟩
    rw [this]
    exact DiscClosure.singleton_mem_faces S _
  have hcover' : ∀ x, ∃ i ∉ A₄, i ≠ j' x := fun x => by
    by_contra! hx
    obtain ⟨y, hy⟩ := (hj'range (j' x)).1 ⟨x, rfl⟩
    rcases (h.faces_iff {y}).1 (DiscClosure.singleton_mem_faces S' y) with ⟨-, hk⟩ | ⟨-, i, hi, hk⟩
    · refine hk fun z hz => ?_
      obtain ⟨k, rfl⟩ := hgsurj z (Finset.mem_union_right A hz)
      simp [hy, hx k ((hB₄ k).2 hz)]
    · obtain ⟨k, rfl⟩ := hgsurj i (Finset.mem_union_right A hi)
      rw [hx k ((hB₄ k).2 hi), ← hy] at hk
      exact Finset.notMem_erase (φ y) _ (hk (by simp))
  have hrange' : ∀ i ∉ A₄, ∀ l, l ≠ i → l ∈ Set.range j' := fun i hi l hl => (hj'range l).2 (by
    by_contra hcon
    have := h.eq_singleton _ hcon ▸ (hB₄ i).1 hi
    exact hl (hg.injective (Finset.mem_singleton.1 this)).symm)
  have hA₄ne : A₄ ≠ Finset.univ := fun e => by
    obtain ⟨z, hz⟩ := h.nonempty_right
    obtain ⟨k, rfl⟩ := hgsurj z (Finset.mem_union_right A hz)
    exact (hB₄ k).2 hz (e ▸ Finset.mem_univ k)
  obtain ⟨vS, vS', SA, SB, R, hRs, hRt⟩ := exists_tetrahedronComplex hQR (j := id) (j' := j')
    strictMono_id hj' ⟨x₀, (hA₄ x₀).2 hi₀⟩ hA₄ne hcover (fun _ _ l _ => ⟨l, rfl⟩) hcover' hrange'
  choose e' he' using fun x => (hj'range (j' x)).1 ⟨x, rfl⟩
  let M : PreAbstractSimplicialComplex (Fin n) :=
    { faces := {s | s ∈ K.faces ∨ s.Nonempty ∧ s ⊆ A ∪ B}
      isRelLowerSet_faces := fun s hs => ⟨hs.elim (fun hs => (K.isRelLowerSet_faces hs).1) (·.1),
        fun t ht hne => hs.imp (fun hs => mem_faces_of_subset hs ht hne)
          fun hs => ⟨hne, ht.trans hs.2⟩⟩ }
  have himgAB : ∀ s : Finset (Fin 4), s.image g ⊆ A ∪ B := fun s =>
    hgimg ▸ Finset.image_subset_image (Finset.subset_univ s)
  have hM : ∀ {s : Finset (Fin n)}, s.Nonempty → s ⊆ A ∪ B →
      ∃ t ∈ (⊤ : PreAbstractSimplicialComplex (Fin 4)).faces, t.image g = s := fun {s} hne hs => by
    obtain ⟨t, -, rfl⟩ := Finset.subset_image_iff.1 (hgimg.symm ▸ hs : s ⊆ Finset.univ.image g)
    exact ⟨t, Finset.image_nonempty.1 hne, rfl⟩
  have hsrc : IsPushout (facetPart id A₄) K ⊤ M g R.source id g := by
    rw [hRs]
    refine
      { strictMono_left := hg, strictMono_right := strictMono_id, strictMono_inl := strictMono_id
        strictMono_inr := hg, image_left_mem := fun s hs => ?_
        image_right_mem := fun s hs => hs.1.image _
        comp_eq := fun _ => rfl, faces_iff := fun s => ?_, common := fun u hu t ht he => ?_
        singleton_mem_left := DiscClosure.singleton_mem_faces S
        singleton_mem_right := fun x => Finset.singleton_nonempty x
        singleton_mem := fun x => Or.inl (DiscClosure.singleton_mem_faces S x) }
    · obtain ⟨hne, i, hi, his⟩ := hs
      rw [Finset.image_id] at his
      exact mem_faces_of_subset (h.facet_mem _ ((hA₄ i).1 hi)) (herase his) (hne.image g)
    · refine ⟨fun hs => hs.elim (fun hs => Or.inl ⟨s, hs, Finset.image_id⟩)
        fun hs => Or.inr (hM hs.1 hs.2), ?_⟩
      rintro (⟨t, ht, rfl⟩ | ⟨t, ht, rfl⟩)
      · rw [Finset.image_id]; exact Or.inl ht
      · exact Or.inr ⟨Finset.Nonempty.image ht g, himgAB t⟩
    · rw [Finset.image_id] at he
      subst he
      refine ⟨t, ⟨ht, ?_⟩, rfl⟩
      by_contra! hcon
      refine h.notMem (mem_faces_of_subset hu (fun z hz => ?_) h.nonempty_left)
      obtain ⟨i, rfl⟩ := hgsurj z (Finset.mem_union_left B hz)
      exact Finset.mem_image_of_mem g (by simpa using hcon i ((hA₄ i).2 hz))
  have htgt : IsPushout (facetPart j' A₄ᶜ) K' ⊤ M e' R.target φ g := by
    rw [hRt]
    refine
      { strictMono_left := fun x y hxy => h.strictMono.lt_iff_lt.1 (by
          rw [he', he']; exact hg (hj' hxy))
        strictMono_right := hj', strictMono_inl := h.strictMono
        strictMono_inr := hg, image_left_mem := fun s hs => ?_
        image_right_mem := fun s hs => hs.1.image _
        comp_eq := he', faces_iff := fun s => ?_, common := fun u hu t ht he => ?_
        singleton_mem_left := DiscClosure.singleton_mem_faces S'
        singleton_mem_right := fun x => Finset.singleton_nonempty x
        singleton_mem := fun x => Or.inl (DiscClosure.singleton_mem_faces S x) }
    · obtain ⟨hne, i, hi, his⟩ := hs
      refine (h.faces_iff _).2 (Or.inr ⟨hne.image e', g i, (hB₄ i).1 (Finset.mem_compl.1 hi), ?_⟩)
      rw [Finset.image_image, show φ ∘ e' = g ∘ j' from funext he', ← Finset.image_image]
      exact herase his
    · constructor
      · rintro (hs | hs)
        · by_cases hB : B ⊆ s
          · exact Or.inr (hM (K.isRelLowerSet_faces hs).1 (h.subset_union s hs hB))
          obtain ⟨t, ht⟩ : ∃ t : Finset (Fin n'), t.image φ = s := by
            refine ⟨s.preimage φ h.strictMono.injective.injOn,
              (Finset.image_preimage φ s _).trans (Finset.filter_true_of_mem fun z hz => ?_)⟩
            by_contra hzr
            exact hB ((h.eq_singleton z hzr).trans_subset (Finset.singleton_subset_iff.2 hz))
          exact Or.inl ⟨t, (h.faces_iff t).2 (Or.inl (ht ▸ ⟨hs, hB⟩)), ht⟩
        · exact Or.inr (hM hs.1 hs.2)
      · rintro (⟨t, ht, rfl⟩ | ⟨t, ht, rfl⟩)
        · exact ((h.faces_iff t).1 ht).imp (·.1) fun ⟨hne, i, _, hi⟩ =>
            ⟨hne.image φ, hi.trans (Finset.erase_subset _ _)⟩
        · exact Or.inr ⟨Finset.Nonempty.image ht g, himgAB t⟩
    · obtain ⟨i, hi, his⟩ : ∃ i ∈ B, i ∉ u.image φ := by
        rcases (h.faces_iff u).1 hu with ⟨-, hk⟩ | ⟨-, i, hi, hk⟩
        · exact Finset.not_subset.1 hk
        · exact ⟨i, hi, fun hiu => Finset.notMem_erase i _ (hk hiu)⟩
      obtain ⟨x, rfl⟩ := hgsurj i (Finset.mem_union_right A hi)
      obtain ⟨r, -, rfl⟩ := Finset.subset_image_iff.1 (fun k hk => by
        obtain ⟨y, -, hy⟩ := Finset.mem_image.1 (he ▸ Finset.mem_image_of_mem g hk)
        simpa using (hj'range k).2 ⟨y, hy⟩ : t ⊆ Finset.univ.image j')
      rw [Finset.image_image, show g ∘ j' = φ ∘ e' from (funext he').symm, ← Finset.image_image]
        at he
      refine ⟨r, ⟨Finset.image_nonempty.1 ht, x, Finset.mem_compl.2 ((hB₄ x).2 hi), ?_⟩,
        (Finset.image_injective h.strictMono.injective he).symm⟩
      intro hxr
      refine his ?_
      have := Finset.mem_image_of_mem g hxr
      rwa [Finset.image_image, show g ∘ j' = φ ∘ e' from (funext he').symm, ← Finset.image_image,
        ← he] at this
  have hTf : Injective (Prod.map (f ∘ W.target) (f ∘ W.target)) :=
    (hf.injective.comp W.target_strictMono.injective).prodMap
      (hf.injective.comp W.target_strictMono.injective)
  have hdiscs : ∀ j : ι,
      (StringNet.walk S.toMap (S.base.1 (Sum.inr j))).map (fun d => (id d.1.1, id d.1.2)) =
        (StringNet.walk S'.toMap (S'.base.1 (Sum.inr j))).map fun d => (φ d.1.1, φ d.1.2) := by
    intro j
    refine List.map_injective_iff.2 hTf ?_
    have h1 := congrArg (List.map (Prod.map f f)) (W.disc_sides j)
    have h2 := W''.disc_sides j
    simp only [List.map_map] at h1 h2 ⊢
    simp only [hsource, htarget] at h2
    exact h1.symm.trans h2
  let hR : IsReplacement R S S' M g e' id φ g := ⟨hsrc, htgt, hdiscs⟩
  refine ⟨vS, vS', SA, SB, R, M, e', hR, hRs, hRt, he', ?_⟩
  have hti : Finset.univ.image x₀.succAbove = Finset.univ.erase x₀ := by
    ext y; simp
  have htA : Finset.univ.image x₀.succAbove ∈ (facetPart id A₄).faces :=
    ⟨Finset.univ_nonempty.image _, x₀, (hA₄ x₀).2 hi₀, by simp [hti]⟩
  have hte : Finset.univ.image (g ∘ x₀.succAbove) = (A ∪ B).erase (g x₀) := by
    rw [← Finset.image_image, hti, Finset.image_erase hg.injective, hgimg]
  refine h.exists_isPartialComposite W hf hfaces hQ hold hnew hR (fun _ => rfl) W'' hsource
    htarget (by rw [hgimg, Finset.image_id]) (Finset.univ_nonempty)
    (Fin.strictMono_succAbove x₀) htA hi₀ hte ?_
  have hsg := hg.comp (Fin.strictMono_succAbove x₀)
  rw [← mem_facetPositive_iff hQR injective_id (Fin.succAbove_right_injective (p := x₀)) htA
    (w := x₀) (fun ⟨k, hk⟩ => Fin.succAbove_ne x₀ k hk),
    ← h.tetrahedron_mem_iff W hf hfaces hQ hold hnew hi₀ hsg hte, hQ₄, Set.mem_ofPred_eq]
  have hu := injective_facet_last injective_id (Fin.succAbove_right_injective (p := x₀))
    (w := x₀) (fun ⟨k, hk⟩ => Fin.succAbove_ne x₀ k hk)
  rw [and_iff_right hu]
  refine iff_of_eq (congrArg (· ∈ Q'') ?_)
  funext k
  fin_cases k <;> rfl

include h hf hfaces hQ hold hnew in
/-- **The replacement of three triangles by one**: with `a b c` on the left of `a → b` and
`a → d` following across, the vertex `a` is removed. -/
theorem exists_mergeReplacement {a b c d : Fin n} (hA : A = {b, c, d}) (hB : B = {a})
    (W'' : RelativeComplex S₀ S' L'' Q'') (hsource : ∀ x, W''.source x = f (W.source x))
    (htarget : ∀ x, W''.target x = f (W.target (φ x))) {e : K.Dart} (he : e.1 = (a, b))
    {t : K.OrdTriangle} (hface : S.face e = Sum.inl t) (ht : triangleVertices t = {a, b, c}) :
    ∃ (π : Equiv.Perm (Fin 4)) (KS : PreAbstractSimplicialComplex (Fin 4))
      (KS' : PreAbstractSimplicialComplex (Fin 3)) (PS : Set (Fin 3 → Fin 4))
      (PS' : Set (Fin 3 → Fin 3)) (vS : Unit → Fin 4) (vS' : Unit → Fin 3)
      (SA : DiscClosure KS PS vS) (SB : DiscClosure KS' PS' vS') (QR : Set (Fin 4 → Fin 4))
      (R : RelativeComplex SA SB (⊤ : PreAbstractSimplicialComplex (Fin 4)) QR)
      (M : PreAbstractSimplicialComplex (Fin n)) (i : Fin 4 → Fin n) (i' : Fin 3 → Fin n')
      (hR : IsReplacement R S S' M i i' id φ i),
      i (π 1) = a ∧ i (π 3) = b ∧ i (π 2) = c ∧ i (π 0) = d ∧
      R.source = id ∧ R.target = (π 1).succAbove ∧ (∀ x, φ (i' x) = i ((π 1).succAbove x)) ∧
      (∀ s, s ∈ KS.faces ↔ s.Nonempty ∧
        (s ⊆ {π 1, π 2, π 3} ∨ s ⊆ {π 0, π 1, π 3} ∨ s ⊆ {π 0, π 1, π 2})) ∧
      (∀ s, s ∈ KS'.faces ↔ s.Nonempty) ∧
      (id ∈ QR ↔ Equiv.Perm.sign π = 1) ∧ ∃ p, IsPartialComposite W'' W hR f p := by
  classical
  have hU : A ∪ B = {a, b, c, d} := by rw [hA, hB]; ext; simp; tauto
  obtain ⟨g, π, hg, hgimg, hga, hgb, hgc, hgd, hsign⟩ :=
    h.exists_places W hf hfaces hQ hold hnew hU (by simp [hA]) he hface ht
  have hπ : ∀ i, ∃ k, π k = i := π.surjective
  have hA₄ : ∀ i, i ∈ ({π 0, π 2, π 3} : Finset (Fin 4)) ↔ g i ∈ A := fun i => by
    simp only [hA, Finset.mem_insert, Finset.mem_singleton, ← hgb, ← hgc, ← hgd,
      hg.injective.eq_iff]
    tauto
  have hrange : ∀ i, i ∈ Set.range (π 1).succAbove ↔ g i ∈ Set.range φ := fun i => by
    rw [Fin.range_succAbove, Set.mem_compl_iff, Set.mem_singleton_iff]
    refine ⟨fun hi => by_contra fun hr => hi ?_, fun ⟨y, hy⟩ hi => ?_⟩
    · have := h.eq_singleton _ hr
      rw [hB, Finset.singleton_inj, ← hga] at this
      exact (hg.injective this).symm
    · rw [hi, hga] at hy
      rcases (h.faces_iff {y}).1 (DiscClosure.singleton_mem_faces S' y) with ⟨-, hk⟩ | ⟨-, z, hz, hk⟩
      · exact hk (by simp [hB, hy])
      · rw [hB, Finset.mem_singleton] at hz
        exact Finset.notMem_erase a _ (hz ▸ hk (by simp [hy]))
  obtain ⟨vS, vS', SA, SB, R, M, i', hR, hRs, hRt, hi', hp⟩ :=
    h.exists_replacement W hf hfaces hQ hold hnew W'' hsource htarget hg hgimg hA₄ rfl
      (Fin.strictMono_succAbove (π 1)) hrange
  refine ⟨π, _, _, _, _, vS, vS', SA, SB, _, R, M, g, i', hR, hga, hgb, hgc, hgd, hRs, hRt, hi',
    fun s => ?_, fun s => ⟨fun hs => hs.1, fun hs => ⟨hs, π 1, ?_, ?_⟩⟩, ?_, hp⟩
  · refine and_congr_right fun _ => ?_
    rw [Finset.image_id]
    obtain ⟨h₀, -, h₂, h₃⟩ := subset_places_iff π s
    simp only [h₀, h₂, h₃, Finset.mem_insert, Finset.mem_singleton, exists_eq_or_imp,
      exists_eq_left]
  · simp [π.injective.eq_iff]
  · simp
  · exact (and_iff_right injective_id).trans hsign

end IsBistellar

namespace IsFlip

variable {a b c d : Fin n} {φ : Fin n' → Fin n}

/-- **The replacement of a flip**: the tetrahedron between its two cuts, with `a b c` on the left
of the diagonal `a → b` and `d` across, carries the old complex to the new one. -/
theorem exists_replacement (h : IsFlip S S' a b c d φ) (W : RelativeComplex S₀ S L Q)
    {f : Fin m → Fin m''} (hf : StrictMono f)
    (hfaces : ∀ s, s ∈ L''.faces ↔ (∃ t ∈ L.faces, t.image f = s) ∨
      s.Nonempty ∧ s ⊆ ({a, b, c, d} : Finset (Fin n)).image (f ∘ W.target))
    (hQ : L''.IsOrientation Q'')
    (hold : ∀ u : Fin 4 → Fin m, Injective u → Finset.univ.image u ∈ L.faces →
      (f ∘ u ∈ Q'' ↔ u ∈ Q))
    (hcd : {W.target c, W.target d} ∉ L.faces)
    (W'' : RelativeComplex S₀ S' L'' Q'') (hsource : ∀ x, W''.source x = f (W.source x))
    (htarget : ∀ x, W''.target x = f (W.target (φ x))) {e : K.Dart} (he : e.1 = (a, b))
    {t : K.OrdTriangle} (hface : S.face e = Sum.inl t) (ht : triangleVertices t = {a, b, c}) :
    ∃ (π : Equiv.Perm (Fin 4)) (KS KS' : PreAbstractSimplicialComplex (Fin 4))
      (PS PS' : Set (Fin 3 → Fin 4)) (vS vS' : Unit → Fin 4) (SA : DiscClosure KS PS vS)
      (SB : DiscClosure KS' PS' vS') (QR : Set (Fin 4 → Fin 4))
      (R : RelativeComplex SA SB (⊤ : PreAbstractSimplicialComplex (Fin 4)) QR)
      (M : PreAbstractSimplicialComplex (Fin n)) (i : Fin 4 → Fin n) (i' : Fin 4 → Fin n')
      (hR : IsReplacement R S S' M i i' id φ i),
      i (π 1) = a ∧ i (π 3) = b ∧ i (π 2) = c ∧ i (π 0) = d ∧ (∀ x, φ (i' x) = i x) ∧
      IsFirstCut π KS ∧ IsSecondCut π KS' ∧
      (id ∈ QR ↔ Equiv.Perm.sign π = 1) ∧ ∃ p, IsPartialComposite W'' W hR f p := by
  classical
  obtain ⟨hab, hac, had, hbc, hbd, hcd'⟩ := h.ne
  have hU : ({c, d} ∪ {a, b} : Finset (Fin n)) = {a, b, c, d} := by ext; simp; tauto
  have hnew : ({c, d} : Finset (Fin n)).image W.target ∉ L.faces := by simpa using hcd
  obtain ⟨g, π, hg, hgimg, hga, hgb, hgc, hgd, hsign⟩ :=
    h.isBistellar.exists_places W hf (hU.symm ▸ hfaces) hQ hold hnew hU (by simp) he hface ht
  have hA₄ : ∀ i, i ∈ ({π 0, π 2} : Finset (Fin 4)) ↔ g i ∈ ({c, d} : Finset (Fin n)) := fun i => by
    simp only [Finset.mem_insert, Finset.mem_singleton, ← hgc, ← hgd, hg.injective.eq_iff]
    tauto
  obtain ⟨vS, vS', SA, SB, R, M, i', hR, -, -, hi', hp⟩ :=
    h.isBistellar.exists_replacement W hf (hU.symm ▸ hfaces) hQ hold hnew W'' hsource htarget hg
      hgimg hA₄ rfl strictMono_id (fun i => iff_of_true ⟨i, rfl⟩ (h.surjective (g i)))
  have hcompl : ({π 0, π 2} : Finset (Fin 4))ᶜ = {π 3, π 1} := Finset.ext fun x => by
    obtain ⟨y, rfl⟩ := π.surjective x
    simp only [Finset.mem_compl, Finset.mem_insert, Finset.mem_singleton, π.injective.eq_iff]
    revert y
    decide
  refine ⟨π, _, _, _, _, vS, vS', SA, SB, _, R, M, g, i', hR, hga, hgb, hgc, hgd, hi',
    fun s => and_congr_right fun _ => ?_, fun s => and_congr_right fun _ => ?_,
    (and_iff_right injective_id).trans hsign, hp⟩
  all_goals
    obtain ⟨h₀, h₁, h₂, h₃⟩ := subset_places_iff π s
    simp only [hcompl, h₀, h₁, h₂, h₃, Finset.image_id, Finset.mem_insert, Finset.mem_singleton,
      exists_eq_or_imp, exists_eq_left]

end IsFlip

end ShortProofs.TuraevViroExtended
