/-
The value of a surgery presentation does not depend on the drawing.
-/
import Canon.FurtherTheory.GraphHQFT.SurgeryTheory
import Canon.Lemmas.Supplements.GraphHQFT.Diagram.Exchange
import Canon.Lemmas.Supplements.GraphHQFT.Diagram.Tracks

/-!
# The value of a surgery presentation

The value of a surgery presentation for given colours of the link is read off a drawing.  Any two
drawings of a presentation have the same braid, the same boxes in the same slots and, for the same
tracks, the same labels.  They can differ in the order in which arcs are born and die on the page.
So the value does not depend on the drawing.

## Main results

* `Supplements.GraphHQFT.graphValue_eq`: two drawings have the same value for given colours.
* `Supplements.GraphHQFT.value_eq`: two drawings of a presentation have the same value.
-/

open Set CategoryTheory MonoidalCategory TensorCat DefectTQFT

universe w w' v' v u

noncomputable section

namespace Supplements.GraphHQFT

open FurtherTheory FurtherTheory.GraphHQFT

section Row

variable {k : Type w} [Field k] {G : Type w'} [Group G] {C : Type u} [Category.{v} C]
  [Preadditive C] [Linear k C] [MonoidalCategory C] {S : BraidedGCrossed k G C} {ι : Type}
  {V : ι → C}

/-- Equality of morphisms between rows is compatible with composition. -/
theorem RowEq.comp {a b c a' b' c' : List (G × ι)} {f : rowObj S V a ⟶ rowObj S V b}
    {g : rowObj S V b ⟶ rowObj S V c} {f' : rowObj S V a' ⟶ rowObj S V b'}
    {g' : rowObj S V b' ⟶ rowObj S V c'} : RowEq f f' → RowEq g g' → RowEq (f ≫ g) (f' ≫ g') := by
  rintro ⟨rfl, rfl, hf⟩ ⟨_, rfl, hg⟩
  exact ⟨rfl, rfl, by simp [hf, hg]⟩

/-- The identification of equal rows. -/
theorem rowEq_eqToHom {a a' b b' : List (G × ι)} (h : a = b) (h' : a' = b') (e : a = a') :
    RowEq (S := S) (V := V) (eqToHom (congrArg (rowObj S V) h))
      (eqToHom (congrArg (rowObj S V) h')) := by
  subst h h' e
  exact .refl _

variable {d : ι → G} (hV : ∀ c, S.grading.component (d c) (V c))

/-- The value of a braid word depends on the letters as numbers only. -/
theorem rowEq_wordHom {r r' : List (G × ι)} (hr : r = r') {n n' : ℕ} :
    ∀ {w : List (Fin (n - 1) × Bool)} {w' : List (Fin (n' - 1) × Bool)},
      (w.map fun a => ((a.1 : ℕ), a.2)) = w'.map (fun a => ((a.1 : ℕ), a.2)) →
        RowEq (wordHom S d V hV w r) (wordHom S d V hV w' r')
  | [], [], _ => by
    subst hr
    exact .refl _
  | a :: w, a' :: w', h => by
    obtain ⟨⟨h₀, h₁⟩, h⟩ : ((a.1 : ℕ) = a'.1 ∧ a.2 = a'.2) ∧ _ := by simpa using h
    have hc {i i' : ℕ} {e e' : Bool} {q q' : List (G × ι)} (hi : i = i') (he : e = e')
        (hq : q = q') : RowEq (crossHom S d V hV i e q) (crossHom S d V hV i' e' q') := by
      subst hi he hq
      exact .refl _
    exact (rowEq_wordHom hr h).comp (hc h₀ h₁ (hr ▸ wordRow_congr r h))

/-- **The value of a closed braid with coupons** depends on the page up to exchanges of coupons. -/
theorem leftTrace_congr [RightRigidCategory C] [PivotalCategoryB C] {κ : Type*}
    {inputs outputs : κ → List (G × ι)} (f : ∀ c, rowObj S V (inputs c) ⟶ rowObj S V (outputs c))
    {page page' : List (κ ⊕ (G × ι))} (hp : RowEq (pageHom f page) (pageHom f page')) {n n' : ℕ}
    {w : List (Fin (n - 1) × Bool)} {w' : List (Fin (n' - 1) × Bool)}
    (hw : (w.map fun a => ((a.1 : ℕ), a.2)) = w'.map fun a => ((a.1 : ℕ), a.2))
    {label : Fin n → G × ι} {label' : Fin n' → G × ι} (hl : List.ofFn label = List.ofFn label')
    (h h' k k') : PivotalCategoryB.leftTrace (couponBraidHom hV f w page label h k) =
      PivotalCategoryB.leftTrace (couponBraidHom hV f w' page' label' h' k') := by
  have key : RowEq (couponBraidHom hV f w page label h k)
      (couponBraidHom hV f w' page' label' h' k') := by
    obtain ⟨h₀, h₁, -⟩ := id hp
    exact (rowEq_eqToHom h.symm h'.symm hl).comp (hp.comp ((rowEq_wordHom hV h₁ hw).comp
      (rowEq_eqToHom k k' (k.trans (hl.trans k'.symm)))))
  have hT {r r' : List (G × ι)} {g : rowObj S V r ⟶ rowObj S V r}
      {g' : rowObj S V r' ⟶ rowObj S V r'} : RowEq g g' →
        PivotalCategoryB.leftTrace g = PivotalCategoryB.leftTrace g' := by
    rintro ⟨rfl, _, h⟩
    simp [h]
  exact hT key

end Row

/-- Pages on which every box stands once have the same boxes. -/
theorem perm_filter {κ α : Type*} {page page' : List (κ ⊕ α)}
    (h : (page.filterMap Sum.getLeft?).Nodup ∧ ∀ c, .inl c ∈ page)
    (h' : (page'.filterMap Sum.getLeft?).Nodup ∧ ∀ c, .inl c ∈ page') {p : κ ⊕ α → Bool}
    (hp : ∀ a, p (.inr a) = false) : (page.filter p).Perm (page'.filter p) := by
  have hn {page : List (κ ⊕ α)} (h : (page.filterMap Sum.getLeft?).Nodup) :
      (page.filter p).Nodup := by
    induction page with
    | nil => exact .nil
    | cons a l ih =>
      rcases a with c | a
      · rw [List.filterMap_cons, Sum.getLeft?_inl, List.nodup_cons] at h
        rw [List.filter_cons]
        split_ifs
        · refine List.nodup_cons.2 ⟨fun hc => h.1 ?_, ih h.2⟩
          exact List.mem_filterMap.2 ⟨_, (List.mem_filter.1 hc).1, rfl⟩
        · exact ih h.2
      · rw [List.filter_cons_of_neg (by simp [hp])]
        exact ih h
  refine (List.perm_ext_iff_of_nodup (hn h.1) (hn h'.1)).2 fun a => ?_
  rcases a with c | a
  · simp [h.2, h'.2]
  · simp [hp]

variable {X : Type v'} [TopologicalSpace X] {x : X} {G : Type w'} [Group G]
  {φ : FundamentalGroup.Concat X x ≃* G} {k : Type w} [Field k] {C : Type u} [Category.{v} C]
  [Preadditive C] [Linear k C] [MonoidalCategory C] [RightRigidCategory C] [PivotalCategoryB C]
  {S : BraidedGCrossed k G C}

/-- Two drawings with the same tracks have the same value. -/
theorem graphValue_eq_of_tracks {P : ColouredXGraph S φ} {Q : SurgeryPresentation P.toXGraph}
    {D D' : Q.Drawing φ} (ht : D.tracks = D'.tracks) (hl : D.linkTrack = D'.linkTrack)
    (V : Fin Q.components → C) (hS : S.IsGRibbon) (hV hV') :
    Q.graphValue D V hS hV = Q.graphValue D' V hS hV' := by
  obtain ⟨E, t, l, turn, label, page, hp, hr, hw, hm, h₁, h₂⟩ := D
  obtain ⟨E', t', l', turn', label', page', hp', hr', hw', hm', h₁', h₂'⟩ := D'
  obtain rfl : t = t' := ht
  obtain rfl : l = l' := hl
  have hd : (List.ofFn label).map (strandDegree (signedDegree (Q.degree φ t l))) =
      (List.ofFn label').map (strandDegree (signedDegree (Q.degree φ t l))) := by
    refine List.ext_getElem (by simp [DiagramPicture.slots_eq E E']) fun i hi hi' => ?_
    simp only [List.length_map, List.length_ofFn] at hi hi'
    obtain ⟨p, hp, h⟩ := hm ⟨i, hi⟩
    obtain ⟨p', hp', h'⟩ := hm' ⟨i, hi'⟩
    dsimp only at hp'
    rw [← DiagramPicture.slots_eq E E'] at hp'
    simp only [List.getElem_map, List.getElem_ofFn]
    rw [← h, ← h']
    exact congrArg (fun p => φ (FundamentalGroup.Concat.mk p)) (path_eq_of_liesAlong hp hp')
  obtain ⟨rfl, hrow, hup⟩ := labels_unique E E' hp hp' hr hr' hw hw' hd
  -- the entries that have slots on an edge of the page
  let wide (top : Bool) (a : P.Box Q.components ⊕ (G × (Fin P.graph.arcs ⊕ Fin Q.components) ×
      Bool)) : Bool := Sum.elim (boxWidth P.toXGraph top) (fun _ => 1) a != 0
  have hwide (top : Bool) (a) (ha : wide top a = false) :
      Sum.elim (GGraph.labels φ t turn top) (fun a => [a]) a = [] := by
    rcases a with c | a
    · exact List.length_eq_zero_iff.1
        ((length_labels_eq_width t turn top c).trans (by simpa [wide] using ha))
    · simp [wide] at ha
  have hedge (top : Bool) (h : pageLabels (GGraph.labels φ t turn top) page =
      pageLabels (GGraph.labels φ t turn top) page') :
      page.filter (wide top) = page'.filter (wide top) :=
    filter_eq_of_entryRow_eq (entryRow_eq E E' hp hp' h)
  refine leftTrace_congr _ _ (rowEq_pageHom _ (hwide false) (hwide true)
    (hedge false (hr.trans (hrow.trans hr'.symm))) (hedge true hup) ?_)
    (DiagramPicture.word_eq E E') hrow _ _ _ _
  exact perm_filter (nodup_and_mem hp E.existsUnique_boxes)
    (nodup_and_mem hp' E'.existsUnique_boxes) fun _ => rfl

section Value

variable {P : ColouredXGraph S φ} {Q : SurgeryPresentation P.toXGraph} (D D' : Q.Drawing φ)

/-- **The value for given colours of the link** does not depend on the drawing. -/
theorem graphValue_eq (V : Fin Q.components → C) (hS : S.IsGRibbon) (hV hV') :
    Q.graphValue D V hS hV = Q.graphValue D' V hS hV' :=
  (graphValue_eq_of_tracks (D := D) (D' := D'.changeTracks D.tracks (between_eq_one D D')) rfl
    (linkTrack_unique D D') V hS hV hV').trans (D'.graphValue_changeTracks _ _ V hS hV')

/-- The sum over the colours of the link does not depend on the drawing. -/
theorem colourSum_eq (hS : S.IsGRibbon) {n : G → ℕ} {J : ∀ a, Fin (n a) → C}
    (hJ : S.grading.IsRepresentativeSet k n J) : Q.colourSum D hS hJ = Q.colourSum D' hS hJ := by
  have hl := linkTrack_unique D D'
  have h := graphValue_eq D D'
  obtain ⟨_, _, l, _⟩ := D
  obtain ⟨_, _, l', _⟩ := D'
  obtain rfl : l = l' := hl
  exact Finset.sum_congr rfl fun l _ => congrArg (_ * endScalar k ·) (h _ hS _ _)

/-- **The value of a surgery presentation** does not depend on the drawing. -/
theorem value_eq (hS : IsAnomalyFree S) {n : G → ℕ} {J : ∀ a, Fin (n a) → C}
    (hJ : S.grading.IsRepresentativeSet k n J) : Q.value D hS hJ = Q.value D' hS hJ :=
  congrArg (_ * ·) (colourSum_eq D D' _ hJ)

end Value

end Supplements.GraphHQFT

end
