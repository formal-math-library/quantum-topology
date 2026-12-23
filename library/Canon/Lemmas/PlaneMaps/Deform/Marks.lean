/-
The marks of coloured graphs in the sphere and their deformations.
-/
import Canon.CategoryTheory.Monoidal.Spherical.GraphPicture
import Canon.Lemmas.PlaneMaps.Deform.Push
import Mathlib.Topology.Algebra.Affine

/-!
# Marks of coloured graphs in the sphere

A coloured graph in the sphere is seen in its marks: the colour of a strand at each of its points
with the germ of the part in front of it, and the vertices with the germs of their strands.

## Main definitions

* `GraphMarks.pathMarks`: the marks of a strand along a path.
* `GraphMarks.marks`: the marks of a drawing.
* `GraphMarks.Deforms`: a deformation of the sphere carries marks to marks.

## Main results

* `GraphMarks.isotopicDrawings_iff`: isotopy of drawings in terms of marks.
-/

open CategoryTheory MonoidalCategory StringDiagram Filter Set Topology

universe t v u

namespace CategoryTheory.PivotalCategoryB.GraphMarks

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [RightRigidCategory C] {L : Type t}

/-- The marks of a coloured graph in the sphere: the colour of a strand at one of its points with
the germ of the part in front of it, and the place of a vertex with its ends, its vector and the
germs of the strands at these ends. -/
abbrev Mark (obj : L → C) : Type max t v :=
  (L × Filter (OnePoint ℂ)) ⊕
    (OnePoint ℂ × (Σ a : List (L × Bool), (𝟙_ C ⟶ rowObj (endRow obj a))) ×
      List (Filter (OnePoint ℂ)))

variable {obj : L → C}

/-- A map of the sphere carries marks to marks. -/
def Mark.map (φ : OnePoint ℂ → OnePoint ℂ) : Mark obj → Mark obj :=
  Sum.map (Prod.map id (Filter.map φ)) (Prod.map φ (Prod.map id (List.map (Filter.map φ))))

theorem Mark.map_map (φ ψ : OnePoint ℂ → OnePoint ℂ) (m : Mark obj) :
    (m.map φ).map ψ = m.map (ψ ∘ φ) := by
  rcases m with ⟨c, F⟩ | ⟨z, v, l⟩ <;> simp [Mark.map, Filter.map_map, Function.comp_def]

theorem Mark.map_id (m : Mark obj) : m.map id = m := by
  have h : Filter.map (id : OnePoint ℂ → OnePoint ℂ) = id := funext fun _ => Filter.map_id
  rcases m with ⟨c, F⟩ | ⟨z, v, l⟩ <;> simp [Mark.map, h]

/-- A mark lies in a part of the sphere. -/
def Mark.In (S : Set (OnePoint ℂ)) : Mark obj → Prop :=
  Sum.elim (fun m => S ∈ m.2) fun m => m.1 ∈ S ∧ ∀ F ∈ m.2.2, S ∈ F

theorem Mark.In.map_congr {φ ψ : OnePoint ℂ → OnePoint ℂ} {S : Set (OnePoint ℂ)}
    (h : EqOn φ ψ S) {m : Mark obj} (hm : m.In S) : m.map φ = m.map ψ := by
  have h₁ : ∀ F : Filter (OnePoint ℂ), S ∈ F → F.map φ = F.map ψ := fun F hF =>
    Filter.map_congr (Filter.mem_of_superset hF h)
  rcases m with ⟨c, F⟩ | ⟨z, v, l⟩
  · exact congrArg (fun F => Sum.inl (c, F)) (h₁ F hm)
  · exact congrArg₂ (fun z l => Sum.inr (z, v, l)) (h hm.1)
      (List.map_congr_left fun F hF => h₁ F (hm.2 F hF))

/-- Two sets of marks are deformed to each other. -/
def Deforms (M M' : Set (Mark obj)) : Prop :=
  ∃ φ : OnePoint ℂ ≃ₜ OnePoint ℂ, (Homeomorph.refl _).IsotopicB φ ∧ Mark.map φ '' M = M'

theorem Deforms.trans {M M' M'' : Set (Mark obj)} (h : Deforms M M') (h' : Deforms M' M'') :
    Deforms M M'' := by
  obtain ⟨φ, hφ, rfl⟩ := h
  obtain ⟨ψ, hψ, rfl⟩ := h'
  refine ⟨φ.trans ψ, hφ.trans_homeomorph hψ, ?_⟩
  rw [image_image]
  exact image_congr fun m _ => (m.map_map φ ψ).symm

theorem Deforms.symm {M M' : Set (Mark obj)} (h : Deforms M M') : Deforms M' M := by
  obtain ⟨φ, hφ, rfl⟩ := h
  refine ⟨φ.symm, hφ.refl_symm, ?_⟩
  rw [image_image]
  refine (image_congr fun m _ => ?_).trans (image_id' M)
  rw [m.map_map, φ.symm_comp_self, m.map_id]

/-! ### Strands along paths -/

/-- The marks of a strand along the path `γ` from `γ a` to `γ b`, with the colour of `e`, in this
direction when `e` runs up. -/
def pathMarks (e : L × Bool) (γ : ℝ → OnePoint ℂ) (a b : ℝ) : Set (Mark obj) :=
  bif e.2 then (fun s => .inl (e.1, map γ (𝓝[>] s))) '' Ico a b
  else (fun s => .inl (e.1, map γ (𝓝[<] s))) '' Ioc a b

theorem image_pathMarks (φ : OnePoint ℂ → OnePoint ℂ) (e : L × Bool) (γ : ℝ → OnePoint ℂ)
    (a b : ℝ) : Mark.map φ '' pathMarks (obj := obj) e γ a b = pathMarks e (φ ∘ γ) a b := by
  rcases e with ⟨c, _ | _⟩ <;> simp [pathMarks, image_image, Mark.map, Filter.map_map]

theorem pathMarks_congr {γ γ' : ℝ → OnePoint ℂ} {a b : ℝ} (h : EqOn γ γ' (Icc a b))
    (e : L × Bool) : pathMarks (obj := obj) e γ a b = pathMarks e γ' a b := by
  rcases e with ⟨c, _ | _⟩
  · refine image_congr fun s hs => congrArg (fun F => Sum.inl (c, F)) (Filter.map_congr ?_)
    filter_upwards [Ioo_mem_nhdsLT hs.1] with r hr
    exact h ⟨hr.1.le, hr.2.le.trans hs.2⟩
  · refine image_congr fun s hs => congrArg (fun F => Sum.inl (c, F)) (Filter.map_congr ?_)
    filter_upwards [Ioo_mem_nhdsGT hs.2] with r hr
    exact h ⟨hs.1.trans hr.1.le, hr.2.le⟩

theorem pathMarks_union (e : L × Bool) (γ : ℝ → OnePoint ℂ) {a b c : ℝ} (hab : a ≤ b)
    (hbc : b ≤ c) : pathMarks (obj := obj) e γ a b ∪ pathMarks e γ b c = pathMarks e γ a c := by
  rcases e with ⟨x, _ | _⟩
  · exact (image_union _ _ _).symm.trans (congrArg _ (Ioc_union_Ioc_eq_Ioc hab hbc))
  · exact (image_union _ _ _).symm.trans (congrArg _ (Ico_union_Ico_eq_Ico hab hbc))

/-- An increasing change of the time carries what comes after a time to what comes after it. -/
theorem map_nhdsGT (g : ℝ ≃o ℝ) (s : ℝ) : map g (𝓝[>] s) = 𝓝[>] (g s) := by
  rw [← g.image_Ioi]
  exact g.toHomeomorph.isEmbedding.map_nhdsWithin_eq _ _

theorem pathMarks_comp (e : L × Bool) (γ : ℝ → OnePoint ℂ) (g : ℝ ≃o ℝ) (a b : ℝ) :
    pathMarks (obj := obj) e (γ ∘ g) a b = pathMarks e γ (g a) (g b) := by
  have h₂ : ∀ s, map g (𝓝[<] s) = 𝓝[<] (g s) := fun s => by
    rw [← g.image_Iio]
    exact g.toHomeomorph.isEmbedding.map_nhdsWithin_eq _ _
  rcases e with ⟨x, _ | _⟩
  · simp only [pathMarks, cond_false, ← g.image_Ioc, image_image, ← h₂, Filter.map_map]
  · simp only [pathMarks, cond_true, ← g.image_Ico, image_image, ← map_nhdsGT, Filter.map_map]

theorem in_of_mem_pathMarks {S : Set (OnePoint ℂ)} {e : L × Bool} {γ : ℝ → OnePoint ℂ} {a b : ℝ}
    (h : ∀ s ∈ Ioo a b, γ s ∈ S) {m : Mark obj} (hm : m ∈ pathMarks e γ a b) : m.In S := by
  rcases e with ⟨c, _ | _⟩
  · obtain ⟨s, hs, rfl⟩ := hm
    exact mem_map.2 (Filter.mem_of_superset (Ioo_mem_nhdsLT hs.1) fun r hr =>
      h r ⟨hr.1, hr.2.trans_le hs.2⟩)
  · obtain ⟨s, hs, rfl⟩ := hm
    exact mem_map.2 (Filter.mem_of_superset (Ioo_mem_nhdsGT hs.2) fun r hr =>
      h r ⟨hs.1.trans_lt hr.1, hr.2⟩)

/-! ### Rows of strands -/

/-- The marks of strands with the colours and directions of a row along paths. -/
def rowMarks (a : List (L × Bool)) (γ : ℕ → ℝ → OnePoint ℂ) (y y' : ℝ) : Set (Mark obj) :=
  {m | ∃ (i : ℕ) (e : L × Bool), a[i]? = some e ∧ m ∈ pathMarks e (γ i) y y'}

theorem rowMarks_nil (γ : ℕ → ℝ → OnePoint ℂ) (y y' : ℝ) :
    rowMarks (obj := obj) [] γ y y' = ∅ := by
  simp [rowMarks]

theorem rowMarks_singleton (e : L × Bool) (γ : ℕ → ℝ → OnePoint ℂ) (y y' : ℝ) :
    rowMarks (obj := obj) [e] γ y y' = pathMarks e (γ 0) y y' := by
  ext m
  constructor
  · rintro ⟨_ | i, e', he, hm⟩
    · obtain rfl : e = e' := by simpa using he
      exact hm
    · simp at he
  · exact fun hm => ⟨0, e, rfl, hm⟩

theorem rowMarks_append (a b : List (L × Bool)) (γ : ℕ → ℝ → OnePoint ℂ) (y y' : ℝ) :
    rowMarks (obj := obj) (a ++ b) γ y y' =
      rowMarks a γ y y' ∪ rowMarks b (fun i => γ (a.length + i)) y y' := by
  ext m
  constructor
  · rintro ⟨i, e, he, hm⟩
    rcases lt_or_ge i a.length with h | h
    · exact .inl ⟨i, e, by rwa [List.getElem?_append_left h] at he, hm⟩
    · refine .inr ⟨i - a.length, e, by rwa [List.getElem?_append_right h] at he, ?_⟩
      simpa only [Nat.add_sub_cancel' h] using hm
  · rintro (⟨i, e, he, hm⟩ | ⟨i, e, he, hm⟩)
    · exact ⟨i, e, (List.getElem?_append_left (List.getElem?_eq_some_iff.1 he).1).trans he, hm⟩
    · exact ⟨a.length + i, e, by simpa [List.getElem?_append_right] using he, hm⟩

theorem rowMarks_union (a : List (L × Bool)) (γ : ℕ → ℝ → OnePoint ℂ) {y y' y'' : ℝ} (h : y ≤ y')
    (h' : y' ≤ y'') :
    rowMarks (obj := obj) a γ y y' ∪ rowMarks a γ y' y'' = rowMarks a γ y y'' := by
  ext m
  simp only [rowMarks, ← pathMarks_union _ _ h h', mem_union, mem_ofPred_eq, ← exists_or,
    ← and_or_left]

/-- A map of the sphere that carries the strands of a row to strands carries their marks. -/
theorem image_rowMarks {φ : OnePoint ℂ → OnePoint ℂ} {a : List (L × Bool)}
    {γ γ' : ℕ → ℝ → OnePoint ℂ} {y y' : ℝ} (g : ℝ ≃o ℝ)
    (h : ∀ i < a.length, ∀ s ∈ Icc y y', φ (γ i s) = γ' i (g s)) :
    Mark.map φ '' rowMarks (obj := obj) a γ y y' = rowMarks a γ' (g y) (g y') := by
  have h₁ : ∀ i e, a[i]? = some e → Mark.map φ '' pathMarks (obj := obj) e (γ i) y y' =
      pathMarks e (γ' i) (g y) (g y') := fun i e he => by
    rw [image_pathMarks, ← pathMarks_comp]
    exact pathMarks_congr (h i (List.getElem?_eq_some_iff.1 he).1) e
  ext m
  constructor
  · rintro ⟨m, ⟨i, e, he, hm⟩, rfl⟩
    exact ⟨i, e, he, (h₁ i e he).subset (mem_image_of_mem _ hm)⟩
  · rintro ⟨i, e, he, hm⟩
    obtain ⟨m', hm', rfl⟩ := (h₁ i e he).superset hm
    exact ⟨m', ⟨i, e, he, hm'⟩, rfl⟩

theorem rowMarks_congr {a : List (L × Bool)} {γ γ' : ℕ → ℝ → OnePoint ℂ} {y y' : ℝ}
    (h : ∀ i < a.length, ∀ s ∈ Icc y y', γ i s = γ' i s) :
    rowMarks (obj := obj) a γ y y' = rowMarks a γ' y y' := by
  have h' := image_rowMarks (obj := obj) (φ := id) (OrderIso.refl ℝ) (a := a) h
  rwa [funext Mark.map_id, image_id'] at h'

/-! ### Straight strands -/

/-- The point with abscissa `u y` at the height `y`. -/
def graph (u : ℝ → ℝ) (y : ℝ) : OnePoint ℂ :=
  ((⟨u y, y⟩ : ℂ) : OnePoint ℂ)

/-- Where the `i`-th strand between a row and a layer is at the height `y`: the piece of the layer
has `p` strands on its left and takes `m` strands, at the height `1 / 2`. -/
noncomputable def layerLine (p m i : ℕ) (y : ℝ) : ℝ :=
  i + 2 * y * (midPlace p m i - i)

/-- Marks moved by a translation. -/
def shift (z : ℂ) (M : Set (Mark obj)) : Set (Mark obj) :=
  Mark.map (OnePoint.map (· + z)) '' M

theorem shift_union (z : ℂ) (M N : Set (Mark obj)) : shift z (M ∪ N) = shift z M ∪ shift z N :=
  image_union _ _ _

/-- The marks of straight strands. -/
def arrowMarks (A : Set (L × ℂ × ℂ)) : Set (Mark obj) :=
  {m | ∃ a ∈ A, ∃ u ∈ segment ℝ a.2.1 a.2.2, u ≠ a.2.2 ∧ m = .inl (a.1, segmentGerm u a.2.2)}

/-- The line from `A` to `B` on the sphere. -/
noncomputable def line (A B : ℂ) (s : ℝ) : OnePoint ℂ :=
  (AffineMap.lineMap A B s : ℂ)

theorem segmentGerm_lineMap {A B : ℂ} (h : A ≠ B) (s t : ℝ) :
    segmentGerm (AffineMap.lineMap A B s) (AffineMap.lineMap A B t) =
      map (line A B) (𝓝[openSegment ℝ s t] s) := by
  have he : IsEmbedding (AffineMap.lineMap A B : ℝ → ℂ) :=
    Function.LeftInverse.isEmbedding (f := fun z => ((z - A) / (B - A)).re)
      (fun s => by
        have h' : B - A ≠ 0 := sub_ne_zero.2 h.symm
        simp [AffineMap.lineMap_apply, Complex.real_smul, h'])
      (by fun_prop) AffineMap.lineMap_continuous
  rw [segmentGerm, ← image_openSegment, ← he.map_nhdsWithin_eq, Filter.map_map]
  rfl

theorem pathMarks_line {A B : ℂ} (h : A ≠ B) (e : L × Bool) :
    pathMarks (obj := obj) e (line A B) 0 1 =
      arrowMarks {(e.1, bif e.2 then (A, B) else (B, A))} := by
  have h₂ := AffineMap.lineMap_injective ℝ h
  have h₃ : ∀ s : ℝ, s < 1 → segmentGerm (AffineMap.lineMap A B s) B = map (line A B) (𝓝[>] s) :=
    fun s hs => by
      have := segmentGerm_lineMap h s 1
      rwa [AffineMap.lineMap_apply_one, openSegment_eq_Ioo hs, nhdsWithin_Ioo_eq_nhdsGT hs] at this
  have h₄ : ∀ s : ℝ, 0 < s → segmentGerm (AffineMap.lineMap A B s) A = map (line A B) (𝓝[<] s) :=
    fun s hs => by
      have := segmentGerm_lineMap h s 0
      rwa [AffineMap.lineMap_apply_zero, openSegment_symm, openSegment_eq_Ioo hs,
        nhdsWithin_Ioo_eq_nhdsLT hs] at this
  ext m
  rcases e with ⟨c, _ | _⟩
  · simp only [pathMarks, arrowMarks, cond_false, mem_image, mem_singleton_iff, exists_eq_left,
      mem_ofPred_eq]
    rw [segment_symm, segment_eq_image_lineMap]
    constructor
    · rintro ⟨s, hs, rfl⟩
      exact ⟨_, mem_image_of_mem _ (Ioc_subset_Icc_self hs),
        fun h => hs.1.ne' (h₂ (by simpa using h)), by rw [h₄ s hs.1]⟩
    · rintro ⟨_, ⟨s, hs, rfl⟩, hA, rfl⟩
      have hs' : 0 < s := hs.1.lt_of_ne' fun h => hA (by simp [h])
      exact ⟨s, ⟨hs', hs.2⟩, by rw [h₄ s hs']⟩
  · simp only [pathMarks, arrowMarks, cond_true, mem_image, mem_singleton_iff, exists_eq_left,
      mem_ofPred_eq]
    rw [segment_eq_image_lineMap]
    constructor
    · rintro ⟨s, hs, rfl⟩
      exact ⟨_, mem_image_of_mem _ (Ico_subset_Icc_self hs),
        fun h => hs.2.ne (h₂ (by simpa using h)), by rw [h₃ s hs.2]⟩
    · rintro ⟨_, ⟨s, hs, rfl⟩, hA, rfl⟩
      have hs' : s < 1 := hs.2.lt_of_ne fun h => hA (by simp [h])
      exact ⟨s, ⟨hs.1, hs'⟩, by rw [h₃ s hs']⟩

theorem rowMarks_line {a : List (L × Bool)} {f g : ℕ → ℂ} (h : ∀ i < a.length, f i ≠ g i) :
    rowMarks (obj := obj) a (fun i => line (f i) (g i)) 0 1 = arrowMarks (rowArrows a f g) := by
  ext m
  constructor
  · rintro ⟨i, e, he, hm⟩
    rw [pathMarks_line (h i (List.getElem?_eq_some_iff.1 he).1)] at hm
    obtain ⟨_, rfl, hm⟩ := hm
    exact ⟨_, ⟨i, e, he, rfl⟩, hm⟩
  · rintro ⟨_, ⟨i, e, he, rfl⟩, hm⟩
    refine ⟨i, e, he, ?_⟩
    rw [pathMarks_line (h i (List.getElem?_eq_some_iff.1 he).1)]
    exact ⟨_, rfl, hm⟩

theorem shift_rowMarks_lower (a : List (L × Bool)) (p m : ℕ) (h : ℝ) :
    shift ⟨0, h⟩ (rowMarks (obj := obj) a (fun i => graph (layerLine p m i)) 0 (1 / 2)) =
      arrowMarks (rowArrows a (fun i => ⟨i, h⟩) fun i => ⟨midPlace p m i, h + 1 / 2⟩) := by
  have hne : ∀ i : ℕ, (⟨i, h⟩ : ℂ) ≠ ⟨midPlace p m i, h + 1 / 2⟩ := fun i e => by
    simpa using congrArg Complex.im e
  rw [← rowMarks_line fun i _ => hne i]
  refine (image_rowMarks (OrderIso.mulLeft₀ 2 two_pos)
    (γ' := fun i => line ⟨i, h⟩ ⟨midPlace p m i, h + 1 / 2⟩) fun i _ s _ => ?_).trans ?_
  · refine congrArg ((↑) : ℂ → OnePoint ℂ) (Complex.ext ?_ ?_)
    · simp [layerLine, AffineMap.lineMap_apply]
      ring
    · simp [AffineMap.lineMap_apply]
      ring
  · simp

theorem shift_rowMarks_upper (a : List (L × Bool)) (p n : ℕ) (h : ℝ) :
    shift ⟨0, h⟩ (rowMarks (obj := obj) a (fun i => graph fun y => layerLine p n i (1 - y))
        (1 / 2) 1) =
      arrowMarks (rowArrows a (fun i => ⟨midPlace p n i, h + 1 / 2⟩) fun i => ⟨i, h + 1⟩) := by
  have hne : ∀ i : ℕ, (⟨midPlace p n i, h + 1 / 2⟩ : ℂ) ≠ ⟨i, h + 1⟩ := fun i e => by
    have := congrArg Complex.im e
    norm_num at this
  rw [← rowMarks_line fun i _ => hne i]
  refine (image_rowMarks ((OrderIso.mulLeft₀ 2 two_pos).trans (OrderIso.addRight (-1)))
    (γ' := fun i => line ⟨midPlace p n i, h + 1 / 2⟩ ⟨i, h + 1⟩) fun i _ s _ => ?_).trans ?_
  · refine congrArg ((↑) : ℂ → OnePoint ℂ) (Complex.ext ?_ ?_)
    · simp [layerLine, AffineMap.lineMap_apply]
      ring
    · simp [AffineMap.lineMap_apply]
      ring
  · norm_num

theorem arrowMarks_union (A B : Set (L × ℂ × ℂ)) :
    arrowMarks (obj := obj) (A ∪ B) = arrowMarks A ∪ arrowMarks B := by
  ext m
  simp only [arrowMarks, mem_union, or_and_right, exists_or, mem_ofPred_eq]

/-! ### Drawings -/

variable (K : Empty → SignedCoupon obj) [PivotalCategoryB C]

/-- The marks of a vertex with strands along paths that start at the time `s`. -/
def starMarks (z : OnePoint ℂ) (v : Σ a : List (L × Bool), (𝟙_ C ⟶ rowObj (endRow obj a)))
    (γ : ℕ → ℝ → OnePoint ℂ) (s : ℝ) : Set (Mark obj) :=
  range fun n : ℕ => .inr (z, (turnStar K)^[n] v,
    (v.1.mapIdx fun j _ => map (γ j) (𝓝[>] s)).rotate n)

/-- A map of the sphere that carries the germs of the strands at a vertex to germs of strands
carries its marks. -/
theorem image_starMarks_germs {φ : OnePoint ℂ → OnePoint ℂ}
    {v : Σ a : List (L × Bool), (𝟙_ C ⟶ rowObj (endRow obj a))} {z z' : OnePoint ℂ}
    {γ γ' : ℕ → ℝ → OnePoint ℂ} {s s' : ℝ} (hz : φ z = z')
    (h : ∀ j < v.1.length, map (φ ∘ γ j) (𝓝[>] s) = map (γ' j) (𝓝[>] s')) :
    Mark.map φ '' starMarks K z v γ s = starMarks K z' v γ' s' := by
  have hl : (v.1.mapIdx fun j _ => map (γ j) (𝓝[>] s)).map (Filter.map φ) =
      v.1.mapIdx fun j _ => map (γ' j) (𝓝[>] s') :=
    List.ext_getElem (by simp) fun j h₁ _ => by
      rw [List.getElem_map, List.getElem_mapIdx, List.getElem_mapIdx, Filter.map_map]
      exact h j (by simpa using h₁)
  rw [starMarks, starMarks, ← range_comp]
  congr 1
  ext1 n
  simp only [Function.comp_apply, Mark.map, Sum.map_inr, _root_.Prod.map, hz, id, List.map_rotate,
    hl]

/-- A map of the sphere that carries the strands at a vertex to strands carries its marks. -/
theorem image_starMarks {φ : OnePoint ℂ → OnePoint ℂ}
    {v : Σ a : List (L × Bool), (𝟙_ C ⟶ rowObj (endRow obj a))} {z z' : OnePoint ℂ}
    {γ γ' : ℕ → ℝ → OnePoint ℂ} {s s' : ℝ} (g : ℝ ≃o ℝ) (hz : φ z = z') (hs : s < s')
    (h : ∀ j < v.1.length, ∀ r ∈ Ioo s s', φ (γ j r) = γ' j (g r)) :
    Mark.map φ '' starMarks K z v γ s = starMarks K z' v γ' (g s) := by
  refine image_starMarks_germs K hz fun j hj => ?_
  rw [← map_nhdsGT, Filter.map_map]
  refine Filter.map_congr ?_
  filter_upwards [Ioo_mem_nhdsGT hs] with r hr
  exact h j hj r hr

/-- The marks of a piece with `p` strands on its left: none for a turning point. -/
noncomputable def pieceMarks (p : ℕ) : DrawingPiece obj Empty → Set (Mark obj) :=
  Sum.elim (fun v => starMarks K ((⟨p, 1 / 2⟩ : ℂ) : OnePoint ℂ) v
    (fun j => graph fun y => layerLine p v.1.length (p + j) (1 - y)) (1 / 2)) fun _ => ∅

/-- The marks of a layer. -/
noncomputable def layerMarks {a b : Rows (pieceDom K) (pieceCod K)} (l : a ⟶ b) : Set (Mark obj) :=
  rowMarks a (fun i => graph (layerLine l.1.1.length (pieceDom K l.1.2.1).length i)) 0 (1 / 2) ∪
    rowMarks b (fun i => graph fun y =>
      layerLine l.1.1.length (pieceCod K l.1.2.1).length i (1 - y)) (1 / 2) 1 ∪
    pieceMarks K l.1.1.length l.1.2.1

/-- The marks of a drawing. -/
noncomputable def marks {a : Drawings K} : ∀ {b : Drawings K}, (a ⟶ b) → Set (Mark obj)
  | _, .nil => ∅
  | _, .cons d l => marks d ∪ shift ⟨0, d.length⟩ (layerMarks K l)

/-- The marks of a vertex by straight strands. -/
theorem shift_vertexMarks (p : ℕ) (h : ℝ)
    (v : Σ a : List (L × Bool), (𝟙_ C ⟶ rowObj (endRow obj a))) :
    shift ⟨0, h⟩ (pieceMarks K p (.inl v)) =
      starMarks K ((⟨p, h + 1 / 2⟩ : ℂ) : OnePoint ℂ) v
        (fun j => line ⟨p, h + 1 / 2⟩ ⟨p + j, h + 1⟩) 0 := by
  refine (image_starMarks K ((OrderIso.mulLeft₀ 2 two_pos).trans (OrderIso.addRight (-1)))
    (z' := ((⟨p, h + 1 / 2⟩ : ℂ) : OnePoint ℂ)) (s' := 1)
    (γ' := fun j => line ⟨p, h + 1 / 2⟩ ⟨p + j, h + 1⟩) ?_ (by norm_num)
    fun j hj s _ => ?_).trans ?_
  · refine congrArg ((↑) : ℂ → OnePoint ℂ) (Complex.ext ?_ ?_)
    · simp
    · simp [add_comm]
  · have hp : midPlace p v.1.length (p + j) = p := by simp [midPlace, hj]
    refine congrArg ((↑) : ℂ → OnePoint ℂ) (Complex.ext ?_ ?_)
    · simp [layerLine, AffineMap.lineMap_apply, hp]
      ring
    · simp [AffineMap.lineMap_apply]
      ring
  · norm_num

theorem shift_starMarks (p : ℕ) (h : ℝ)
    (v : Σ a : List (L × Bool), (𝟙_ C ⟶ rowObj (endRow obj a))) :
    shift ⟨0, h⟩ (pieceMarks K p (.inl v)) =
      range fun n : ℕ => .inr (((⟨p, h + 1 / 2⟩ : ℂ) : OnePoint ℂ), (turnStar K)^[n] v,
        (v.1.mapIdx fun j _ => segmentGerm ⟨p, h + 1 / 2⟩ ⟨p + j, h + 1⟩).rotate n) := by
  have h₁ : ∀ j : ℕ, segmentGerm ⟨p, h + 1 / 2⟩ ⟨p + j, h + 1⟩ =
      map (line ⟨p, h + 1 / 2⟩ ⟨p + j, h + 1⟩) (𝓝[>] 0) := fun j => by
    have := segmentGerm_lineMap (A := ⟨p, h + 1 / 2⟩) (B := ⟨p + j, h + 1⟩) (fun e => by
      have := congrArg Complex.im e
      norm_num at this) 0 1
    rwa [AffineMap.lineMap_apply_one, AffineMap.lineMap_apply_zero, openSegment_eq_Ioo one_pos,
      nhdsWithin_Ioo_eq_nhdsGT one_pos] at this
  simp only [h₁, shift_vertexMarks, starMarks]

theorem marks_eq {a : Drawings K} : ∀ {b : Drawings K} (d : a ⟶ b), marks K d =
    arrowMarks (drawnArrows K d) ∪
      {m | ∃ t ∈ drawnStars K d, ∃ n : ℕ, m = .inr (t.1, (turnStar K)^[n] t.2.1, t.2.2.rotate n)}
  | _, .nil => by simp [marks, drawnArrows, drawnStars, arrowMarks]
  | _, .cons (b := b) (c := c) d l => by
    have h₁ : marks K (.cons d l) = marks K d ∪ shift ⟨0, d.length⟩ (layerMarks K l) := rfl
    have h₂ : drawnArrows K (.cons d l) = drawnArrows K d ∪
        rowArrows b (fun i => ⟨i, d.length⟩)
          (fun i => ⟨midPlace l.1.1.length (pieceDom K l.1.2.1).length i, d.length + 1 / 2⟩) ∪
        rowArrows c
          (fun i => ⟨midPlace l.1.1.length (pieceCod K l.1.2.1).length i, d.length + 1 / 2⟩)
          (fun i => ⟨i, d.length + 1⟩) := rfl
    have h₃ : {m : Mark obj | ∃ t ∈ drawnStars K (.cons d l), ∃ n : ℕ,
          m = .inr (t.1, (turnStar K)^[n] t.2.1, t.2.2.rotate n)} =
        {m | ∃ t ∈ drawnStars K d, ∃ n : ℕ,
          m = .inr (t.1, (turnStar K)^[n] t.2.1, t.2.2.rotate n)} ∪
            shift ⟨0, d.length⟩ (pieceMarks K l.1.1.length l.1.2.1) := by
      obtain ⟨⟨p, v | x, q⟩, h⟩ := l
      · simp only [shift_starMarks]
        ext m
        simp only [drawnStars, List.mem_append, List.mem_singleton, or_and_right, exists_or,
          exists_eq_left, mem_union, mem_range, mem_ofPred_eq, eq_comm (a := m)]
      · simp [drawnStars, pieceMarks, shift]
    have h₄ : shift ⟨0, d.length⟩ (layerMarks K l) = _ :=
      (shift_union _ _ _).trans (congrArg (· ∪ _) ((shift_union _ _ _).trans
        (congrArg₂ (· ∪ ·) (shift_rowMarks_lower b _ _ _) (shift_rowMarks_upper c _ _ _))))
    have h₅ : ∀ A B X Y Z : Set (Mark obj), A ∪ B ∪ (X ∪ Y ∪ Z) = A ∪ X ∪ Y ∪ (B ∪ Z) :=
      fun A B X Y Z => by
        ext m
        simp only [mem_union]
        tauto
    rw [h₁, h₂, h₃, h₄, marks_eq d, arrowMarks_union, arrowMarks_union]
    exact h₅ _ _ _ _ _

omit [PivotalCategoryB C] in
/-- The marks of the strands of a closed drawing. -/
theorem arrowMarks_drawnArrows (D : drawingRow K [] ⟶ drawingRow K []) :
    arrowMarks (obj := obj) (drawnArrows K D) = Sum.inl '' strandGerms K D := by
  ext m
  constructor
  · rintro ⟨a, ha, u, hu, hne, rfl⟩
    exact mem_image_of_mem _ ⟨a, ha, u, hu, hne, rfl⟩
  · rintro ⟨_, ⟨a, ha, u, hu, hne, rfl⟩, rfl⟩
    exact ⟨a, ha, u, hu, hne, rfl⟩

/-- The marks of a closed drawing are those of its strands and its vertices. -/
theorem marks_eq_union (D : drawingRow K [] ⟶ drawingRow K []) :
    marks K D = Sum.inl '' strandGerms K D ∪ Sum.inr '' vertexStars K D := by
  rw [marks_eq, arrowMarks_drawnArrows]
  congr 1
  ext m
  constructor
  · rintro ⟨t, ht, n, rfl⟩
    exact mem_image_of_mem _ ⟨t, ht, n, rfl⟩
  · rintro ⟨_, ⟨t, ht, n, rfl⟩, rfl⟩
    exact ⟨t, ht, n, rfl⟩

/-- A homeomorphism carries one drawing to another exactly when it carries the marks. -/
theorem carriesDrawing_iff {φ : OnePoint ℂ ≃ₜ OnePoint ℂ}
    {D D' : drawingRow K [] ⟶ drawingRow K []} :
    CarriesDrawing K φ D D' ↔ Mark.map φ '' marks K D = marks K D' := by
  rw [marks_eq_union, marks_eq_union, image_union, image_image, image_image, CarriesDrawing]
  change _ ↔ (fun m => Sum.inl (_root_.Prod.map id (Filter.map φ) m)) '' _ ∪
    (fun m => Sum.inr (_root_.Prod.map φ (_root_.Prod.map id (List.map (Filter.map φ))) m)) '' _ = _
  rw [← image_image Sum.inl, ← image_image Sum.inr, ← Prod.mk_inj]
  exact Set.sumEquiv.symm.injective.eq_iff.symm

/-- Isotopy of drawings as a deformation of their marks. -/
theorem isotopicDrawings_iff {D D' : drawingRow K [] ⟶ drawingRow K []} :
    IsotopicDrawings K D D' ↔ Deforms (marks K D) (marks K D') :=
  exists_congr fun _ => and_congr_right fun _ => carriesDrawing_iff K

end CategoryTheory.PivotalCategoryB.GraphMarks
