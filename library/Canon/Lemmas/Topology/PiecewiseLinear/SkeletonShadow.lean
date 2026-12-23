/-
The 2-skeleton of the 4-simplex drawn in a hyperplane of four-space, with one inner triangle.
-/
import Canon.Lemmas.Topology.PiecewiseLinear.GleamModels
import Canon.Lemmas.Topology.PiecewiseLinear.SingularPointCriterion
import Canon.Lemmas.Topology.PiecewiseLinear.SkeletonModel

/-!
# The skeleton of the 4-simplex as a shadow polyhedron

The weights on five labels are sent to `x 3 = 0`: three labels to the unit vectors, the fourth to
`(-1, -1, -1)`, the last to `0`.  The 2-skeleton goes injectively to a simple polyhedron without
boundary, and `sheet` carries the triangle onto its inner triangle on `e₀`, `e₁`, `0`.  At the
three sides the other two sheets go towards `up = e₂` and `down = (-1, -1, -1)`.

* `Geometry.SimplicialComplex.SkeletonShadow.isClosedPLSimplePolyhedron_polyhedron`: it is simple.
* `Geometry.SimplicialComplex.SkeletonShadow.regionAt_polyhedron`: the inner triangle is a region.
* `Geometry.SimplicialComplex.SkeletonShadow.push_mem_polyhedron`: at the sides the pushes
  towards `up` and `down` lie in the polyhedron, elsewhere
  `Geometry.SimplicialComplex.SkeletonShadow.push_notMem_polyhedron` outside it.
* `Geometry.SimplicialComplex.SkeletonShadow.eventually_isPreconnected_sides`: at the sides the
  polyhedron is connected near a point on either side of the triangle's plane.
-/

noncomputable section

namespace Geometry.SimplicialComplex.SkeletonShadow

open Set Topology Filter SpineModel GleamModel OctahedronShadow SimplexSkeleton

/-- The weights read as points of four-space. -/
def schlegel : (Fin 5 → ℝ) →ₗ[ℝ] (Fin 4 → ℝ) :=
  let p : Fin 5 → (Fin 5 → ℝ) →ₗ[ℝ] ℝ := fun l => LinearMap.proj l
  LinearMap.pi ![p 0 - p 3, p 1 - p 3, p 2 - p 3, 0]

theorem schlegel_apply (w : Fin 5 → ℝ) :
    schlegel w = ![w 0 - w 3, w 1 - w 3, w 2 - w 3, 0] := by
  ext l; fin_cases l <;> simp [schlegel]

/-- The polyhedron. -/
def polyhedron : Set (Fin 4 → ℝ) :=
  schlegel '' skeleton

/-- A weight vector of the skeleton vanishes at one of the four outer labels. -/
theorem exists_outer_eq_zero {w : Fin 5 → ℝ} (hw : w ∈ skeleton) :
    ∃ m : Fin 5, m ≠ 4 ∧ w m = 0 := by
  obtain ⟨-, -, a, b, c, habc⟩ := hw
  obtain ⟨m, h4, ha, hb, hc⟩ :=
    (by decide : ∀ a b c : Fin 5, ∃ m : Fin 5, m ≠ 4 ∧ m ≠ a ∧ m ≠ b ∧ m ≠ c) a b c
  exact ⟨m, h4, habc m ha hb hc⟩

theorem injOn_schlegel : InjOn schlegel skeleton := by
  intro v hv w hw h
  obtain ⟨m, hm4, hm⟩ := exists_outer_eq_zero hv
  obtain ⟨n, hn4, hn⟩ := exists_outer_eq_zero hw
  obtain ⟨v0, v1, -⟩ := hv
  obtain ⟨w0, w1, -⟩ := hw
  rw [schlegel_apply, schlegel_apply] at h
  have h0 : v 0 - v 3 = w 0 - w 3 := by simpa using congrFun h 0
  have h1 : v 1 - v 3 = w 1 - w 3 := by simpa using congrFun h 1
  have h2 : v 2 - v 3 = w 2 - w 3 := by simpa using congrFun h 2
  have key : ∀ l : Fin 5, l ≠ 4 → v l - w l = v 3 - w 3 := by
    intro l hl; fin_cases l <;> first | exact absurd rfl hl | simp <;> linarith
  have h3 : v 3 = w 3 := le_antisymm
    (by linarith [key m hm4, key n hn4, w0 m, v0 n, key n hn4, hm, hn])
    (by linarith [key m hm4, key n hn4, w0 m, v0 n, hm, hn])
  rw [Fin.sum_univ_five] at v1 w1
  ext l
  fin_cases l <;> simp <;> linarith

theorem isCompactPolyhedron_polyhedron : IsCompactPolyhedron polyhedron := by
  obtain ⟨T, hT, hsp⟩ := isCompactPolyhedron_skeleton
  refine ⟨T.imageOfInjOn schlegel (hsp ▸ injOn_schlegel), finite_faces_imageOfInjOn _ _ _ hT, ?_⟩
  rw [space_imageOfInjOn, hsp]
  rfl

/-- Kinds of points of the skeleton are kinds of their images. -/
theorem kind_image {m : Set (Fin 3 → ℝ)} (h0 : (0 : Fin 3 → ℝ) ∈ m) {w : Fin 5 → ℝ}
    (h : IsPLPointOfKind skeleton m w) : IsPLPointOfKind polyhedron m (schlegel w) := by
  have hc : IsCompact skeleton := by
    obtain ⟨T, hT, hsp⟩ := isCompactPolyhedron_skeleton
    exact hsp ▸ isCompact_space_of_finite_faces hT
  exact h.affine h0 schlegel.toAffineMap injOn_schlegel
    schlegel.continuous_of_finiteDimensional Subset.rfl hc self_mem_nhdsWithin

/-- The polyhedron is a simple polyhedron without boundary. -/
theorem isClosedPLSimplePolyhedron_polyhedron : IsClosedPLSimplePolyhedron polyhedron := by
  refine ⟨⟨_, mem_image_of_mem _ (show (Pi.single 0 1 : Fin 5 → ℝ) ∈ skeleton from
    ⟨fun m => by fin_cases m <;> simp, by simp, 0, 0, 0, fun m h _ _ => by simp [h]⟩)⟩,
    isCompactPolyhedron_polyhedron, ?_⟩
  rintro _ ⟨w, hw, rfl⟩
  have h3 : (0 : Fin 3 → ℝ) ∈ tripleLine := mem_tripleLine_iff.2 ⟨by simp, by simp⟩
  have h4 : (0 : Fin 3 → ℝ) ∈ vertexCone := by
    simp only [vertexCone, mem_iUnion]
    exact ⟨0, 1, by decide, subset_convexHull ℝ _ (mem_insert _ _)⟩
  exact (kind_skeleton hw).imp (kind_image (by simp [disc]))
    (Or.imp (kind_image h3) (kind_image h4))

theorem polyhedron_subset_slab : polyhedron ⊆ slab := by
  rintro _ ⟨w, ⟨w0, w1, -⟩, rfl⟩
  rw [Fin.sum_univ_five] at w1
  have := w0 0; have := w0 1; have := w0 2; have := w0 3; have := w0 4
  rw [schlegel_apply]
  refine ⟨by simp, mem_box.2 fun l => ?_⟩
  fin_cases l <;> simp <;> rw [abs_le] <;> constructor <;> linarith

/-- A corner towards which one of the other sheets goes. -/
def up : Fin 4 → ℝ :=
  ![0, 0, 1, 0]

/-- The corner on the other side. -/
def down : Fin 4 → ℝ :=
  ![-1, -1, -1, 0]

/-- The point of the sheet moved by the fraction `s` of the way towards `c`. -/
def push (c : Fin 4 → ℝ) (y : Fin 3 → ℝ) (s : ℝ) : Fin 4 → ℝ :=
  (1 - s) • sheet y + s • c

theorem push_up (y : Fin 3 → ℝ) (s : ℝ) :
    push up y s = ![(1 - s) * y 0, (1 - s) * y 1, s, 0] := by
  ext l; fin_cases l <;> simp [push, up, sheet_apply]

theorem push_down (y : Fin 3 → ℝ) (s : ℝ) :
    push down y s = ![(1 - s) * y 0 - s, (1 - s) * y 1 - s, -s, 0] := by
  ext l; fin_cases l <;> simp [push, down, sheet_apply] <;> ring

theorem mem_polyhedron {w : Fin 5 → ℝ} (h0 : ∀ m, 0 ≤ w m) (h1 : ∑ m, w m = 1) {i j : Fin 5}
    (hij : i ≠ j) (hi : w i = 0) (hj : w j = 0) : schlegel w ∈ polyhedron := by
  obtain ⟨a, b, c, habc⟩ := (by decide : ∀ i j : Fin 5, i ≠ j →
    ∃ a b c : Fin 5, ∀ m, m ≠ a → m ≠ b → m ≠ c → m = i ∨ m = j) i j hij
  exact mem_image_of_mem _ ⟨h0, h1, a, b, c, fun m ha hb hc => by
    rcases habc m ha hb hc with rfl | rfl <;> assumption⟩

/-- The sheet is in the polyhedron. -/
theorem sheet_mem_polyhedron {y : Fin 3 → ℝ} (hy : y ∈ triangle.space) :
    sheet y ∈ polyhedron := by
  obtain ⟨h0, h1⟩ := mem_triangle.1 hy
  rw [Fin.sum_univ_three] at h1
  convert mem_polyhedron (w := ![y 0, y 1, 0, 0, y 2]) (i := 2) (j := 3)
    (fun m => by fin_cases m <;> simp [h0]) (by simp [Fin.sum_univ_five]; linarith) (by decide)
    rfl rfl using 1
  rw [schlegel_apply, sheet_apply]
  simp

/-- On a side of the triangle the pushes towards the two corners stay in the polyhedron. -/
theorem push_mem_polyhedron {y : Fin 3 → ℝ} (hy : y ∈ triangle.space) {k : Fin 3} (hk : y k = 0)
    {s : ℝ} (hs : s ∈ Icc (0 : ℝ) 1) : push up y s ∈ polyhedron ∧ push down y s ∈ polyhedron := by
  obtain ⟨h0, h1⟩ := mem_triangle.1 hy
  rw [Fin.sum_univ_three] at h1
  have hs' : 0 ≤ 1 - s := sub_nonneg.2 hs.2
  obtain ⟨i, hi, hki⟩ : ∃ i : Fin 5, i ≠ 2 ∧ i ≠ 3 ∧
      (![y 0, y 1, 0, 0, y 2] : Fin 5 → ℝ) i = 0 := by
    fin_cases k
    · exact ⟨0, by decide, by decide, hk⟩
    · exact ⟨1, by decide, by decide, hk⟩
    · exact ⟨4, by decide, by decide, hk⟩
  constructor
  · convert mem_polyhedron (w := ![(1 - s) * y 0, (1 - s) * y 1, s, 0, (1 - s) * y 2]) (i := i)
      (j := 3) (fun m => by fin_cases m <;> simp [hs.1, mul_nonneg hs', h0])
      (by simp [Fin.sum_univ_five]; linear_combination (1 - s) * h1) hki.1 ?_ rfl using 1
    · rw [schlegel_apply, push_up]; simp
    · revert hki; fin_cases i <;> simp_all
  · convert mem_polyhedron (w := ![(1 - s) * y 0, (1 - s) * y 1, 0, s, (1 - s) * y 2]) (i := i)
      (j := 2) (fun m => by fin_cases m <;> simp [hs.1, mul_nonneg hs', h0])
      (by simp [Fin.sum_univ_five]; linear_combination (1 - s) * h1) hi ?_ rfl using 1
    · rw [schlegel_apply, push_down]; simp
    · revert hki; fin_cases i <;> simp_all

/-- Short pushes at points near `x` stay in the translated cube at `x`. -/
theorem push_sub_mem_cube {x y : Fin 3 → ℝ} (hy : y ∈ triangle.space) (hd : ∀ l, |y l - x l| ≤ 1 / 4)
    {s : ℝ} (hs : s ∈ Icc (0 : ℝ) (1 / 4)) :
    push up y s - sheet x ∈ Icc (-1 : Fin 4 → ℝ) 1 ∧
      push down y s - sheet x ∈ Icc (-1 : Fin 4 → ℝ) 1 := by
  have := abs_le.1 (abs_le_one hy 0); have := abs_le.1 (abs_le_one hy 1)
  have := abs_le.1 (hd 0); have := abs_le.1 (hd 1)
  constructor <;> rw [mem_Icc, Pi.le_def, Pi.le_def, ← forall_and] <;> intro l
  · rw [push_up, sheet_apply]
    fin_cases l <;> simp <;> constructor <;> nlinarith [hs.1, hs.2]
  · rw [push_down, sheet_apply]
    fin_cases l <;> simp <;> constructor <;> nlinarith [hs.1, hs.2]

/-- The pushes are continuous. -/
theorem continuous_push (c : Fin 4 → ℝ) :
    Continuous fun z : (Fin 3 → ℝ) × ℝ => push c z.1 z.2 := by
  have : Continuous fun y => sheet y := sheet.continuous_of_finiteDimensional
  unfold push
  fun_prop

/-- The boundary of the triangle consists of its points with a vanishing coordinate. -/
theorem mem_boundary {y : Fin 3 → ℝ} :
    y ∈ (triangle.boundary 2).space ↔ y ∈ triangle.space ∧ ∃ k, y k = 0 := by
  refine ⟨fun h => ⟨?_, exists_eq_zero_of_mem_boundary h⟩, fun ⟨hy, k, hk⟩ => ?_⟩
  · obtain ⟨t, ht, hyt⟩ := mem_space_iff.1 h
    exact triangle.convexHull_subset_space ht.1 hyt
  · let img : Finset (Fin 3) → Finset (Fin 3 → ℝ) :=
      fun a => (a.image fun l => Finsupp.single l (1 : ℝ)).image coords.toLinearMap
    have hmem : ∀ a : Finset (Fin 3), a.Nonempty → img a ∈ triangle.faces := fun a ha =>
      ⟨_, ⟨a, ha, rfl⟩, rfl⟩
    have hcard : ∀ a : Finset (Fin 3), (img a).card = a.card := fun a => by
      show Finset.card (Finset.image _ (Finset.image _ _)) = _
      rw [Finset.card_image_of_injective _
          (show Function.Injective ⇑coords.toLinearMap from coords.injective),
        Finset.card_image_of_injective _ (Finsupp.single_left_injective one_ne_zero)]
    have hmono : ∀ a b : Finset (Fin 3), a ⊆ b → img a ⊆ img b := fun a b h =>
      Finset.image_subset_image (Finset.image_subset_image h)
    obtain ⟨hne, hc⟩ := (by decide : ∀ k : Fin 3, ((Finset.univ.erase k).Nonempty ∧
      (Finset.univ.erase k).card = 2)) k
    refine mem_space_iff.2 ⟨img (Finset.univ.erase k), ⟨hmem _ hne, img (Finset.univ.erase k),
      hmem _ hne, Subset.rfl, by rw [hcard]; exact hc, img Finset.univ,
      ⟨hmem _ Finset.univ_nonempty, hmono _ _ (Finset.subset_univ _),
        by rw [hcard]; rfl⟩, ?_⟩, ?_⟩
    · rintro w ⟨⟨_, ⟨a, -, rfl⟩, rfl⟩, -, hw⟩
      have ha : a = Finset.univ := Finset.eq_univ_of_card a (by rw [← hcard]; exact hw)
      subst ha
      rfl
    · obtain ⟨h0, h1⟩ := mem_triangle.1 hy
      have hsum : ∑ l ∈ Finset.univ.erase k, y l = 1 := by
        rw [Finset.sum_erase _ hk, h1]
      have e : y = ∑ l ∈ Finset.univ.erase k, y l • (Pi.single l 1 : Fin 3 → ℝ) := by
        rw [Finset.sum_erase _ (by simp [hk])]
        ext m
        simp [Pi.single_apply]
      rw [e]
      refine (convex_convexHull ℝ _).sum_mem (fun l _ => h0 l) hsum fun l hl =>
        subset_convexHull ℝ _ ?_
      simp only [img, Finset.coe_image, mem_image]
      exact ⟨Finsupp.single l 1, ⟨l, hl, rfl⟩,
        by ext m; simp [coords, Finsupp.single_apply, Pi.single_apply, eq_comm]⟩

theorem mem_openSheet {z : Fin 4 → ℝ} :
    z ∈ openSheet ↔ 0 < z 0 ∧ 0 < z 1 ∧ z 0 + z 1 < 1 ∧ z 2 = 0 ∧ z 3 = 0 := by
  constructor
  · rintro ⟨y, ⟨hy, hb⟩, rfl⟩
    obtain ⟨h0, h1⟩ := mem_triangle.1 hy
    rw [Fin.sum_univ_three] at h1
    have hp : ∀ l, 0 < y l := fun l => (h0 l).lt_of_ne fun e => hb (mem_boundary.2 ⟨hy, l, e.symm⟩)
    simp [sheet_apply]
    exact ⟨hp 0, hp 1, by linarith [hp 2]⟩
  · rintro ⟨h0, h1, h2, h3, h4⟩
    refine ⟨![z 0, z 1, 1 - z 0 - z 1], ⟨mem_triangle.2 ⟨fun l => ?_, ?_⟩, fun hb => ?_⟩, ?_⟩
    · fin_cases l <;> simp <;> linarith
    · simp [Fin.sum_univ_three]
    · obtain ⟨k, hk⟩ := exists_eq_zero_of_mem_boundary hb
      fin_cases k <;> simp at hk <;> linarith
    · ext l; fin_cases l <;> simp [sheet_apply, h3, h4]

/-- The open set that meets the polyhedron in the inner triangle. -/
def around : Set (Fin 4 → ℝ) :=
  {z | 0 < z 0 ∧ 0 < z 1 ∧ z 0 + z 1 + z 2 < 1 ∧ z 0 + z 1 - 3 * z 2 < 1}

theorem isOpen_around : IsOpen around :=
  (isOpen_lt continuous_const (continuous_apply 0)).inter
    ((isOpen_lt continuous_const (continuous_apply 1)).inter
      ((isOpen_lt (f := fun z : Fin 4 → ℝ => z 0 + z 1 + z 2) (g := fun _ => 1) (by fun_prop)
        continuous_const).inter
        (isOpen_lt (f := fun z : Fin 4 → ℝ => z 0 + z 1 - 3 * z 2) (g := fun _ => 1)
          (by fun_prop) continuous_const)))

theorem polyhedron_inter_around : polyhedron ∩ around ⊆ openSheet := by
  rintro _ ⟨⟨w, ⟨w0, w1, a, b, c, habc⟩, rfl⟩, h⟩
  obtain ⟨i, j, hij, hi, hj⟩ : ∃ i j, i < j ∧ w i = 0 ∧ w j = 0 := by
    obtain ⟨i, j, hij, hi, hi', hi'', hj, hj', hj''⟩ := (by decide : ∀ a b c : Fin 5,
      ∃ i j : Fin 5, i < j ∧ i ≠ a ∧ i ≠ b ∧ i ≠ c ∧ j ≠ a ∧ j ≠ b ∧ j ≠ c) a b c
    exact ⟨i, j, hij, habc i hi hi' hi'', habc j hj hj' hj''⟩
  simp only [around, schlegel_apply, mem_ofPred_eq, Matrix.cons_val, Matrix.cons_val_zero,
    Matrix.cons_val_one] at h
  obtain ⟨h0, h1, h2, h3⟩ := h
  rw [Fin.sum_univ_five] at w1
  have := w0 0; have := w0 1; have := w0 2; have := w0 3; have := w0 4
  rw [schlegel_apply, mem_openSheet]
  simp only [Matrix.cons_val, Matrix.cons_val_zero, Matrix.cons_val_one]
  fin_cases i <;> fin_cases j <;> simp at hij hi hj <;>
    refine ⟨h0, h1, ?_, ?_, trivial⟩ <;> linarith

theorem openSheet_subset_around : openSheet ⊆ around := fun z hz => by
  obtain ⟨h0, h1, h2, h3, -⟩ := mem_openSheet.1 hz
  exact ⟨h0, h1, by linarith, by linarith⟩

theorem openSheet_subset_discPoints : openSheet ⊆ discPoints polyhedron := by
  intro z hz
  obtain ⟨h0, h1, h2, h3, h4⟩ := mem_openSheet.1 hz
  have e : schlegel ![z 0, z 1, 0, 0, 1 - z 0 - z 1] = z := by
    rw [schlegel_apply]; ext l; fin_cases l <;> simp [h3, h4]
  have hk := kind_image (by simp [disc]) (kind_triangle (z := ![z 0, z 1, 0, 0, 1 - z 0 - z 1])
    (i := 0) (j := 1) (k := 4) (by decide) (by decide) (by decide) h0 h1
    (show (0 : ℝ) < 1 - z 0 - z 1 by linarith) (by simp) fun m a b c => by
      fin_cases m <;> simp_all)
  rw [e] at hk
  obtain ⟨f, -, hf0, hfs, -⟩ := id hk
  exact ⟨hf0 ▸ hfs (mem_image_of_mem f (by simp [disc])), hk⟩

/-- The sides of the inner triangle are singular. -/
theorem notMem_discPoints_side {y : Fin 3 → ℝ} (hy : y ∈ (triangle.boundary 2).space) :
    sheet y ∉ discPoints polyhedron := by
  obtain ⟨hys, k, hk⟩ := mem_boundary.1 hy
  obtain ⟨h0, h1⟩ := mem_triangle.1 hys
  refine notMem_discPoints_of_branching fun V hV => ?_
  -- a point `p` inside the side, near `y`
  let m : Fin 3 → ℝ := fun l => if l = k then 0 else 1 / 2
  let d : Fin 3 → ℝ := fun l => if l = k then 0 else if l = k + 1 then 1 else -1
  let q : ℝ → Fin 3 → ℝ := fun t => (1 - t) • y + t • m
  have hqc : Continuous q := by fun_prop
  obtain ⟨t, ⟨ht0, ht1⟩, htV⟩ : ∃ t ∈ Ioc (0 : ℝ) 1, sheet (q t) ∈ V := by
    have hc : Continuous fun t => sheet (q t) := sheet.continuous_of_finiteDimensional.comp hqc
    have := hc.continuousAt.preimage_mem_nhds (x := (0 : ℝ))
      (show V ∈ 𝓝 (sheet (q 0)) by simpa [q] using hV)
    obtain ⟨t, ht, ht'⟩ :=
      Filter.nonempty_of_mem (inter_mem (mem_nhdsWithin_of_mem_nhds this) (Ioc_mem_nhdsGT one_pos))
    exact ⟨t, ht', ht⟩
  set p := q t with hp
  have hm : ∀ l, 0 ≤ m l := fun l => by simp only [m]; split_ifs <;> norm_num
  have hm1 : ∑ l, m l = 1 := by
    fin_cases k <;> simp [m, Fin.sum_univ_three] <;> norm_num
  have hd1 : ∑ l, d l = 0 := by fin_cases k <;> simp [d, Fin.sum_univ_three]
  have hp1 : ∑ l, p l = 1 := by
    simp [hp, q, Finset.sum_add_distrib, ← Finset.mul_sum, h1, hm1]
  have hpk : p k = 0 := by simp [hp, q, hk, m]
  have hpl : ∀ l, l ≠ k → t / 2 ≤ p l := fun l hl => by
    simp [hp, q, m, hl]
    nlinarith [h0 l]
  let side : ℝ → Fin 3 → ℝ := fun a => p + (t / 4 * a) • d
  have hside : ∀ a ∈ Icc (-1 : ℝ) 1, side a ∈ triangle.space ∧ side a k = 0 := fun a ha => by
    refine ⟨mem_triangle.2 ⟨fun l => ?_, ?_⟩, by simp [side, hpk, d]⟩
    · by_cases hl : l = k
      · simp [side, hl, hpk, d]
      · have := hpl l hl
        simp only [side, d, Pi.add_apply, Pi.smul_apply, if_neg hl, smul_eq_mul]
        split_ifs <;> nlinarith [ha.1, ha.2]
    · simp [side, Finset.sum_add_distrib, ← Finset.mul_sum, hp1, hd1]
  let φ : (Fin 2 → ℝ) → Fin 4 → ℝ := fun u =>
    (1 - |u 1| / 2) • sheet (side (u 0)) + (max (u 1) 0 / 2) • up + (max (-u 1) 0 / 2) • down
  have hsheet : Continuous fun z => sheet z := sheet.continuous_of_finiteDimensional
  have hφc : Continuous φ := by
    have hs : Continuous fun u : Fin 2 → ℝ => sheet (side (u 0)) :=
      hsheet.comp (show Continuous fun u : Fin 2 → ℝ => side (u 0) by fun_prop)
    fun_prop
  have hφpos : ∀ u : Fin 2 → ℝ, 0 ≤ u 1 → φ u = push up (side (u 0)) (u 1 / 2) := fun u hu => by
    simp [φ, push, abs_of_nonneg hu, hu]
  have hφneg : ∀ u : Fin 2 → ℝ, u 1 ≤ 0 → φ u = push down (side (u 0)) (-u 1 / 2) :=
    fun u hu => by simp [φ, push, abs_of_nonpos hu, hu]
  have hφ2 : ∀ u : Fin 2 → ℝ, φ u 2 = u 1 / 2 := fun u => by
    rcases le_total 0 (u 1) with h | h
    · rw [hφpos u h, push_up]; simp
    · rw [hφneg u h, push_down]; simp; ring
  have hI : ∀ u ∈ Icc (-1 : Fin 2 → ℝ) 1, u 0 ∈ Icc (-1 : ℝ) 1 ∧ u 1 ∈ Icc (-1 : ℝ) 1 :=
    fun u hu => ⟨⟨hu.1 0, hu.2 0⟩, hu.1 1, hu.2 1⟩
  refine ⟨φ, hφc.continuousOn, fun u hu v hv e => ?_, fun u hu => ?_, ?_, ?_⟩
  · have e1 : u 1 = v 1 := by
      have := congrFun e 2
      rw [hφ2, hφ2] at this
      linarith
    have hne : 1 - |u 1| / 2 ≠ 0 := by
      have := abs_le.2 ⟨(hI u hu).2.1, (hI u hu).2.2⟩; linarith
    have e0 : sheet (side (u 0)) = sheet (side (v 0)) :=
      smul_right_injective _ hne (by simpa [φ, e1] using e)
    have e0' := congrFun (injOn_sheet (hside _ (hI u hu).1).1 (hside _ (hI v hv).1).1 e0) (k + 1)
    have hk1 : k + 1 ≠ k := by fin_cases k <;> decide
    have e00 : u 0 = v 0 := by simpa [side, d, hk1, ht0.ne'] using e0'
    ext l
    fin_cases l
    · exact e00
    · exact e1
  · obtain ⟨h0', h1'⟩ := hI u hu
    rcases le_total 0 (u 1) with h | h
    · rw [hφpos u h]
      exact (push_mem_polyhedron (hside _ h0').1 (hside _ h0').2
        ⟨by linarith, by linarith [h1'.2]⟩).1
    · rw [hφneg u h]
      exact (push_mem_polyhedron (hside _ h0').1 (hside _ h0').2
        ⟨by linarith, by linarith [h1'.1]⟩).2
  · simpa [φ, side] using htV
  · have hz : φ 0 = sheet p := by simp [φ, side]
    rw [hz]
    refine mem_closure_of_tendsto (f := fun r : ℝ => sheet ((1 - r) • p + r • centre))
      (b := 𝓝[>] (0 : ℝ)) ?_ ?_
    · have hc : Continuous fun r : ℝ => sheet ((1 - r) • p + r • centre) :=
        hsheet.comp (by fun_prop)
      simpa using (hc.tendsto 0).mono_left nhdsWithin_le_nhds
    · filter_upwards [Ioo_mem_nhdsGT one_pos] with r hr
      have hps : p ∈ triangle.space := by simpa [side] using (hside 0 ⟨by simp, by simp⟩).1
      have hmem : (1 - r) • p + r • centre ∈ triangle.space := mem_triangle.2
        ⟨fun l => by
          simp [centre]
          nlinarith [(mem_triangle.1 hps).1 l, hr.1, hr.2],
        by simp [centre, Finset.sum_add_distrib, ← Finset.mul_sum, hp1]; ring⟩
      refine ⟨sheet_mem_polyhedron hmem, fun ⟨u, hu, hue⟩ => ?_⟩
      have h2 := congrFun hue 2
      rw [hφ2, sheet_apply] at h2
      simp at h2
      have hu1 : u 1 = 0 := by linarith
      rw [hφpos u hu1.ge, push, hu1] at hue
      simp [-map_add, -map_smul] at hue
      have h' := congrFun (injOn_sheet (hside _ (hI u hu).1).1 hmem hue) k
      rw [(hside _ (hI u hu).1).2] at h'
      simp [hpk, centre] at h'
      linarith [hr.1]

/-- The inner triangle is the region at each of its points. -/
theorem regionAt_polyhedron {x : Fin 4 → ℝ} (hx : x ∈ openSheet) :
    regionAt polyhedron x = openSheet := by
  have hconv : Convex ℝ openSheet := by
    intro a ha b hb p q hp hq hpq
    obtain ⟨a0, a1, a2, a3, a4⟩ := mem_openSheet.1 ha
    obtain ⟨b0, b1, b2, b3, b4⟩ := mem_openSheet.1 hb
    refine mem_openSheet.2 ⟨?_, ?_, ?_, by simp [a3, b3], by simp [a4, b4]⟩ <;>
      simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul] <;>
      rcases hp.eq_or_lt with rfl | hp <;> nlinarith [hpq]
  refine regionAt_eq hconv.isPreconnected hx openSheet_subset_discPoints isOpen_around
    (F := sheet '' triangle.space) ?_ openSheet_subset_around (image_mono sdiff_subset)
    (fun z hz => polyhedron_inter_around ⟨hz.1.1, hz.2⟩) ?_
  · exact ((isCompact_space_of_finite_faces isCombinatorialManifoldWithBoundary_triangle.1).image
      sheet.continuous_of_finiteDimensional).isClosed
  · rintro _ ⟨hd, y, hy, rfl⟩
    exact ⟨y, ⟨hy, fun hb => notMem_discPoints_side hb hd⟩, rfl⟩

/-- Away from the sides the short pushes leave the polyhedron. -/
theorem push_notMem_polyhedron {y : Fin 3 → ℝ} (hy : y ∈ triangle.space)
    (hb : y ∉ (triangle.boundary 2).space) {s : ℝ} (hs : s ∈ Ioo (0 : ℝ) 1) :
    push up y s ∉ polyhedron ∧ push down y s ∉ polyhedron := by
  obtain ⟨h0, h1⟩ := mem_triangle.1 hy
  rw [Fin.sum_univ_three] at h1
  have hp : ∀ l, 0 < (1 - s) * y l := fun l => mul_pos (by linarith [hs.2])
    ((h0 l).lt_of_ne fun e => hb (mem_boundary.2 ⟨hy, l, e.symm⟩))
  have p0 := hp 0; have p1 := hp 1; have p2 := hp 2
  have es : (1 - s) * (y 0 + y 1 + y 2) = 1 - s := by rw [h1, mul_one]
  constructor
  all_goals
    rintro ⟨w, ⟨w0, w1, a, b, c, habc⟩, hw⟩
    obtain ⟨i, j, hij, hi, hj⟩ : ∃ i j, i < j ∧ w i = 0 ∧ w j = 0 := by
      obtain ⟨i, j, hij, hi, hi', hi'', hj, hj', hj''⟩ := (by decide : ∀ a b c : Fin 5,
        ∃ i j : Fin 5, i < j ∧ i ≠ a ∧ i ≠ b ∧ i ≠ c ∧ j ≠ a ∧ j ≠ b ∧ j ≠ c) a b c
      exact ⟨i, j, hij, habc i hi hi' hi'', habc j hj hj' hj''⟩
    first | rw [schlegel_apply, push_up] at hw | rw [schlegel_apply, push_down] at hw
    have e0 := congrFun hw 0
    have e1 := congrFun hw 1
    have e2 := congrFun hw 2
    simp at e0 e1 e2
    rw [Fin.sum_univ_five] at w1
    have := w0 0; have := w0 1; have := w0 2; have := w0 3; have := w0 4
    fin_cases i <;> fin_cases j <;> simp at hij hi hj <;> linarith [hs.1]

/-- A weight vector near a point of the triangle is positive wherever that point is. -/
theorem weight_eq_zero_of_near {x : Fin 3 → ℝ} (hxs : x ∈ triangle.space) {δ : ℝ} (hδ : 0 < δ)
    (hδx : ∀ l, x l = 0 ∨ 16 * δ < x l) {w : Fin 5 → ℝ} (hw' : w ∈ skeleton) {q : Fin 4 → ℝ}
    (hq : ‖q‖ ≤ δ) (hw : schlegel w = sheet x + q) {m : Fin 5} (hm : w m = 0) :
    (![x 0, x 1, 0, 0, x 2] : Fin 5 → ℝ) m = 0 := by
  obtain ⟨x0, x1⟩ := mem_triangle.1 hxs
  rw [Fin.sum_univ_three] at x1
  obtain ⟨w0, w1, a, b, c, habc⟩ := hw'
  have hδx0 := hδx 0; have hδx1 := hδx 1; have hδx2 := hδx 2
  rw [schlegel_apply, sheet_apply] at hw
  have hb : ∀ l, -δ ≤ q l ∧ q l ≤ δ := fun l => abs_le.1 ((norm_le_pi_norm q l).trans hq)
  have e0 : w 0 - w 3 = x 0 + q 0 := by simpa using congrFun hw 0
  have e1 : w 1 - w 3 = x 1 + q 1 := by simpa using congrFun hw 1
  have e2 : w 2 - w 3 = q 2 := by simpa using congrFun hw 2
  have := hb 0; have := hb 1; have := hb 2; have := x0 0; have := x0 1
  have := w0 0; have := w0 1; have := w0 2; have := w0 3; have := w0 4
  have h3 : w 3 ≤ 2 * δ ∧ w 2 ≤ 3 * δ := by
    suffices w 3 ≤ 2 * δ from ⟨this, by linarith⟩
    by_contra h
    obtain ⟨i, hi4, hia, hib, hic⟩ :=
      (by decide : ∀ a b c : Fin 5, ∃ i : Fin 5, i ≠ 4 ∧ i ≠ a ∧ i ≠ b ∧ i ≠ c) a b c
    have := habc i hia hib hic
    fin_cases i <;> first | exact absurd rfl hi4 | (simp at this; linarith)
  rw [Fin.sum_univ_five] at w1
  fin_cases m <;> simp at hm ⊢
  · exact hδx0.resolve_right (by linarith)
  · exact hδx1.resolve_right (by linarith)
  · exact hδx2.resolve_right (by linarith)

/-- Near a point of the triangle one side of the plane is a star from any of its weight vectors
supported on the support of the point and the corner of that side. -/
theorem isPreconnected_side {x : Fin 3 → ℝ} (hxs : x ∈ triangle.space) {δ : ℝ} (hδ : 0 < δ)
    (hδx : ∀ l, x l = 0 ∨ 16 * δ < x l) (σ : ℝ) {v : Fin 5 → ℝ} {c : Fin 4 → ℝ}
    (hv : v ∈ skeleton) (hvc : schlegel v = sheet x + c) (hc : ‖c‖ ≤ δ) (hc2 : 0 < σ * c 2)
    (hsupp : ∀ m, v m ≠ 0 → (![x 0, x 1, 0, 0, x 2] : Fin 5 → ℝ) m ≠ 0 ∨
      (m = 2 ∧ 0 < σ) ∨ (m = 3 ∧ σ < 0)) :
    IsPreconnected {q | ‖q‖ ≤ δ ∧ sheet x + q ∈ polyhedron ∧ 0 < σ * q 2} := by
  have hcS : c ∈ {q | ‖q‖ ≤ δ ∧ sheet x + q ∈ polyhedron ∧ 0 < σ * q 2} :=
    ⟨hc, ⟨v, hv, hvc⟩, hc2⟩
  refine isPreconnected_of_forall c fun q hq => ⟨segment ℝ c q, ?_, left_mem_segment ℝ c q,
    right_mem_segment ℝ c q, (convex_segment c q).isPreconnected⟩
  obtain ⟨hqn, ⟨w, hw, hwq⟩, hq2⟩ := hq
  have hw2 : w 2 - w 3 = q 2 := by
    rw [schlegel_apply, sheet_apply] at hwq
    simpa using congrFun hwq 2
  -- where `w` vanishes so does `v`
  have hvw : ∀ m, w m = 0 → v m = 0 := fun m hm => by
    by_contra hne
    rcases hsupp m hne with h | ⟨rfl, hσ⟩ | ⟨rfl, hσ⟩
    · exact h (weight_eq_zero_of_near hxs hδ hδx hw hqn hwq hm)
    · have := hw.1 3; nlinarith
    · have := hw.1 2; nlinarith
  rintro _ ⟨a, b, ha, hb, hab, rfl⟩
  refine ⟨?_, ⟨a • v + b • w, ⟨fun m => ?_, ?_, ?_⟩, ?_⟩, ?_⟩
  · refine (norm_add_le _ _).trans ?_
    rw [norm_smul, norm_smul, Real.norm_of_nonneg ha, Real.norm_of_nonneg hb]
    nlinarith
  · simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
    exact add_nonneg (mul_nonneg ha (hv.1 m)) (mul_nonneg hb (hw.1 m))
  · simp [Finset.sum_add_distrib, ← Finset.mul_sum, hv.2.1, hw.2.1, hab]
  · obtain ⟨i, j, l, hijl⟩ := hw.2.2
    exact ⟨i, j, l, fun m h h' h'' => by simp [hijl m h h' h'', hvw m (hijl m h h' h'')]⟩
  · rw [map_add, map_smul, map_smul, hvc, hwq]
    have e : sheet x = a • sheet x + b • sheet x := by rw [← add_smul, hab, one_smul]
    conv_rhs => rw [e]
    simp only [smul_add]
    abel
  · simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
    rcases ha.eq_or_lt with rfl | ha
    · obtain rfl : b = 1 := by linarith
      simpa using hq2
    · nlinarith [mul_pos ha hc2, mul_nonneg hb hq2.le]

/-- At a side the polyhedron is, near a point, connected on either side of the triangle's plane:
it is a star from the push towards `up`, and from that towards `down`. -/
theorem eventually_isPreconnected_sides {x : Fin 3 → ℝ} (hx : x ∈ (triangle.boundary 2).space) :
    ∀ᶠ δ in 𝓝[>] (0 : ℝ),
      IsPreconnected {q | ‖q‖ ≤ δ ∧ sheet x + q ∈ polyhedron ∧ 0 < q 2} ∧
        IsPreconnected {q | ‖q‖ ≤ δ ∧ sheet x + q ∈ polyhedron ∧ q 2 < 0} := by
  obtain ⟨hxs, k, hk⟩ := mem_boundary.1 hx
  obtain ⟨x0, x1⟩ := mem_triangle.1 hxs
  rw [Fin.sum_univ_three] at x1
  have hsmall : ∀ l, ∀ᶠ δ in 𝓝[>] (0 : ℝ), x l = 0 ∨ 16 * δ < x l := fun l => by
    rcases (x0 l).eq_or_lt with h | h
    · exact Eventually.of_forall fun _ => Or.inl h.symm
    · filter_upwards [Ioo_mem_nhdsGT (show (0 : ℝ) < x l / 16 by linarith)] with δ hδ
      exact Or.inr (by linarith [hδ.2])
  filter_upwards [Ioo_mem_nhdsGT (show (0 : ℝ) < 1 by norm_num), hsmall 0, hsmall 1, hsmall 2]
    with δ ⟨hδ, hδ1⟩ hδx0 hδx1 hδx2
  have hδx : ∀ l, x l = 0 ∨ 16 * δ < x l := Fin.forall_fin_succ.2
    ⟨hδx0, Fin.forall_fin_two.2 ⟨hδx1, hδx2⟩⟩
  have hx01 := abs_le.1 (abs_le_one hxs 0); have hx11 := abs_le.1 (abs_le_one hxs 1)
  constructor
  · have h := isPreconnected_side hxs hδ hδx 1 (v := ![(1 - δ / 4) * x 0, (1 - δ / 4) * x 1, δ / 4, 0, (1 - δ / 4) * x 2])
      (c := push up x (δ / 4) - sheet x) ?_ (by rw [schlegel_apply, push_up]; simp) ?_
      (by simp [push_up, sheet_apply]; linarith) ?_
    · simpa using h
    · refine ⟨fun m => ?_, by simp [Fin.sum_univ_five]; linear_combination (1 - δ / 4) * x1, ?_⟩
      · fin_cases m <;> simp <;> nlinarith [x0 0, x0 1, x0 2]
      · fin_cases k
        · exact ⟨1, 2, 4, fun m a b c => by fin_cases m <;> simp_all⟩
        · exact ⟨0, 2, 4, fun m a b c => by fin_cases m <;> simp_all⟩
        · exact ⟨0, 1, 2, fun m a b c => by fin_cases m <;> simp_all⟩
    · refine (pi_norm_le_iff_of_nonneg hδ.le).2 fun l => ?_
      rw [push_up, sheet_apply, Real.norm_eq_abs, abs_le]
      fin_cases l <;> simp <;> (try constructor) <;> nlinarith [x0 0, x0 1]
    · intro m hm
      fin_cases m <;> simp at hm ⊢
      · exact hm.2
      · exact hm.2
      · exact hm.2
  · have h := isPreconnected_side hxs hδ hδx (-1) (v := ![(1 - δ / 4) * x 0, (1 - δ / 4) * x 1, 0, δ / 4, (1 - δ / 4) * x 2])
      (c := push down x (δ / 4) - sheet x) ?_ (by rw [schlegel_apply, push_down]; simp) ?_
      (by simp [push_down, sheet_apply]; linarith) ?_
    · simpa using h
    · refine ⟨fun m => ?_, by simp [Fin.sum_univ_five]; linear_combination (1 - δ / 4) * x1, ?_⟩
      · fin_cases m <;> simp <;> nlinarith [x0 0, x0 1, x0 2]
      · fin_cases k
        · exact ⟨1, 3, 4, fun m a b c => by fin_cases m <;> simp_all⟩
        · exact ⟨0, 3, 4, fun m a b c => by fin_cases m <;> simp_all⟩
        · exact ⟨0, 1, 3, fun m a b c => by fin_cases m <;> simp_all⟩
    · refine (pi_norm_le_iff_of_nonneg hδ.le).2 fun l => ?_
      rw [push_down, sheet_apply, Real.norm_eq_abs, abs_le]
      fin_cases l <;> simp <;> (try constructor) <;> nlinarith [x0 0, x0 1]
    · intro m hm
      fin_cases m <;> simp at hm ⊢
      · exact hm.2
      · exact hm.2
      · exact hm.2

end Geometry.SimplicialComplex.SkeletonShadow
