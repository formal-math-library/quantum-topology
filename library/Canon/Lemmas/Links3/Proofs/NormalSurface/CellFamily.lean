import Canon.Lemmas.NormalSurfaces.Haken.Retriangulate.CellFamily
import Canon.Published3.Convex.BarycentricSubdivision

/-!
# Families of cells and polytopal complexes

A family of cells is a family of polytopes in one space, with marked points as their corners, that
meet in common faces.  Its polytopes form an official polytopal complex, the weights on nested faces
are the official weights on chains of cells, and the homeomorphism onto the union is the official
barycentric subdivision when the marked points are the vertices.
-/

open Set Function NormalSurfaces NormalSurfaces.Retriangulate

namespace Published3.Links.CellFamily

section Model

variable {I J V : Type*} [AddCommGroup V] [Module ℝ V] [TopologicalSpace V]
  {T : J → Finset I} {H : I → V → ℝ} {W : Set V} {v : J → V}

omit [AddCommGroup V] [Module ℝ V] [TopologicalSpace V] in
/-- A point of a polytope can be moved away from a point at which the same forms vanish. -/
theorem exists_beyond [Finite I] {b y : V} (hb : ∀ i, 0 ≤ H i b) (hy : ∀ i, H i b = 0 → H i y = 0) :
    ∃ r : ℝ, 0 < r ∧ ∀ i, 0 ≤ (1 + r) * H i b - r * H i y := by
  have hev : ∀ i, ∀ᶠ r in nhdsWithin (0 : ℝ) (Ioi 0), 0 ≤ (1 + r) * H i b - r * H i y := by
    intro i
    rcases (hb i).eq_or_lt with h0 | h0
    · exact .of_forall fun r => by rw [hy i h0.symm, ← h0]; simp
    · have hc : Continuous fun r : ℝ => (1 + r) * H i b - r * H i y := by fun_prop
      exact ((hc.tendsto' 0 _ (by simp)).eventually (lt_mem_nhds h0)).filter_mono
        nhdsWithin_le_nhds |>.mono fun r hr => hr.le
  exact ((eventually_mem_nhdsWithin (a := (0 : ℝ))).and (Filter.eventually_all.2 hev)).exists

variable [Fintype I] [DecidableEq I] [Fintype J] [IsTopologicalAddGroup V] [ContinuousSMul ℝ V]
  [T2Space V] (h : IsCornerModel T H W v)
include h

/-- The points of a face are the means of its corners. -/
theorem face_eq_convexHull (S : Finset I) :
    {y | (y ∈ W ∧ ∀ i, 0 ≤ H i y) ∧ ∀ i ∈ S, H i y = 0} =
      convexHull ℝ (v '' (faceCorners T S : Set J)) := by
  refine Subset.antisymm ?_ (convexHull_min ?_ ?_)
  · rintro y ⟨⟨hy, hy0⟩, hS⟩
    obtain ⟨l, hl, rfl⟩ := h.exists_flag hy hy0
    rw [flagPoint, ← Finset.sum_filter_of_ne (p := fun S => l S ≠ 0) fun S _ hS hz =>
      hS (by rw [hz, zero_smul])]
    refine (convex_convexHull ℝ _).sum_mem (fun S' _ => hl.1 S')
      ((Finset.sum_filter_ne_zero _).trans hl.2.1) fun S' hS' => ?_
    have hne := (Finset.mem_filter.1 hS').2
    obtain ⟨j, hj⟩ := hl.2.2.1 S' hne
    have hc := Finset.card_pos.2 (IsCornerModel.faceCorners_nonempty (T := T) hj)
    refine (convex_convexHull ℝ _).sum_mem (fun _ _ => by positivity)
      (by rw [Finset.sum_const, nsmul_eq_mul, mul_inv_cancel₀ (Nat.cast_ne_zero.2 hc.ne')])
      fun k hk => subset_convexHull ℝ _ ⟨k, ?_, rfl⟩
    simp only [faceCorners, Finset.coe_filter, Finset.mem_univ, true_and, mem_ofPred_eq,
      Finset.mem_filter] at hk ⊢
    exact fun i hi => hk ((h.form_flagPoint_eq_zero hl).1 (hS i hi) S' hne)
  · rintro _ ⟨j, hj, rfl⟩
    have hj' : S ⊆ T j := by simpa [faceCorners] using hj
    exact ⟨⟨h.corner_mem j, h.form_corner_nonneg j⟩, fun i hi => h.corner_zero j i (hj' hi)⟩
  · rintro y ⟨⟨hy, hy0⟩, hyS⟩ z ⟨⟨hz, hz0⟩, hzS⟩ a b ha hb hab
    obtain rfl : a = 1 - b := by linarith
    refine ⟨⟨h.line_mem y hy z hz b, fun i => ?_⟩, fun i hi => ?_⟩
    · rw [h.affine i]
      exact add_nonneg (mul_nonneg ha (hy0 i)) (mul_nonneg hb (hz0 i))
    · rw [h.affine i, hyS i hi, hzS i hi, mul_zero, mul_zero, add_zero]

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {e : V →ₗ[ℝ] E}

/-- The image of a face is the convex hull of the images of its corners. -/
theorem image_face_eq_convexHull [DecidableEq E] (e : V →ₗ[ℝ] E) (S : Finset I) :
    e '' {y | (y ∈ W ∧ ∀ i, 0 ≤ H i y) ∧ ∀ i ∈ S, H i y = 0} =
      convexHull ℝ ((faceCorners T S).image fun j => e (v j) : Set E) := by
  rw [face_eq_convexHull h, e.image_convexHull, ← image_comp, Finset.coe_image]
  rfl

/-- The image of the polytope is the convex hull of the images of its corners. -/
theorem image_eq_convexHull [DecidableEq E] (e : V →ₗ[ℝ] E) :
    e '' {y | y ∈ W ∧ ∀ i, 0 ≤ H i y} =
      convexHull ℝ ((Finset.univ : Finset J).image fun j => e (v j) : Set E) := by
  have := image_face_eq_convexHull h e ∅
  simpa [faceCorners] using this

omit [Fintype I] [DecidableEq I] [Fintype J] [IsTopologicalAddGroup V] [ContinuousSMul ℝ V]
  [T2Space V] in
/-- The points at which some forms vanish make up a face. -/
theorem isExposed_face [FiniteDimensional ℝ E] (he : Injective e) (S : Finset I) :
    IsExposed ℝ (e '' {y | y ∈ W ∧ ∀ i, 0 ≤ H i y})
      (e '' {y | (y ∈ W ∧ ∀ i, 0 ≤ H i y) ∧ ∀ i ∈ S, H i y = 0}) := by
  rintro ⟨_, y₀, ⟨hy₀, h₀⟩, rfl⟩
  obtain ⟨r, hr⟩ := e.exists_leftInverse_of_injective (LinearMap.ker_eq_bot.2 he)
  let l : StrongDual ℝ E :=
    LinearMap.toContinuousLinearMap (-(∑ i ∈ S, (h.affine i).linearPart) ∘ₗ r)
  have hl (y : V) : l (e y) = ∑ i ∈ S, H i 0 - ∑ i ∈ S, H i y := by
    have : r (e y) = y := LinearMap.congr_fun hr y
    simp [l, this, IsAffineForm.linearPart]
  refine ⟨l, Subset.antisymm ?_ ?_⟩
  · rintro _ ⟨y, ⟨hy, hyS⟩, rfl⟩
    refine ⟨⟨y, hy, rfl⟩, ?_⟩
    rintro _ ⟨z, hz, rfl⟩
    rw [hl, hl, Finset.sum_eq_zero hyS]
    linarith [Finset.sum_nonneg fun i (_ : i ∈ S) => hz.2 i]
  · rintro _ ⟨⟨y, hy, rfl⟩, hmax⟩
    have := hmax _ ⟨y₀, hy₀, rfl⟩
    rw [hl, hl, Finset.sum_eq_zero h₀] at this
    refine ⟨y, ⟨hy, (Finset.sum_eq_zero_iff_of_nonneg fun i _ => hy.2 i).1 ?_⟩, rfl⟩
    exact le_antisymm (by linarith) (Finset.sum_nonneg fun i _ => hy.2 i)

/-- Every face is the set of the points at which some forms vanish that belong to a corner. -/
theorem exists_face_eq {F : Set E} (hF : IsExposed ℝ (e '' {y | y ∈ W ∧ ∀ i, 0 ≤ H i y}) F)
    (hne : F.Nonempty) : ∃ S, (∃ j, S ⊆ T j) ∧
      F = e '' {y | (y ∈ W ∧ ∀ i, 0 ≤ H i y) ∧ ∀ i ∈ S, H i y = 0} := by
  classical
  have hFc : F = convexHull ℝ (((Finset.univ : Finset J).image fun j => e (v j) : Set E) ∩ F) :=
    Polytope.eq_convexHull_inter (image_eq_convexHull h e ▸ hF)
  let D : Finset J := Finset.univ.filter fun j => e (v j) ∈ F
  obtain ⟨j₀, hj₀⟩ : D.Nonempty := by
    obtain ⟨x, hx, hxF⟩ := convexHull_nonempty_iff.1 (hFc ▸ hne)
    obtain ⟨j, -, rfl⟩ := Finset.mem_image.1 hx
    exact ⟨j, by simpa [D] using hxF⟩
  let S : Finset I := Finset.univ.filter fun i => ∀ j ∈ D, i ∈ T j
  have hST (j : J) (hj : j ∈ D) : S ⊆ T j := fun i hi => (Finset.mem_filter.1 hi).2 j hj
  refine ⟨S, ⟨j₀, hST j₀ hj₀⟩, Subset.antisymm ?_ ?_⟩
  · rw [image_face_eq_convexHull h e S]
    conv_lhs => rw [hFc]
    refine convexHull_mono ?_
    rintro _ ⟨hx, hxF⟩
    obtain ⟨j, -, rfl⟩ := Finset.mem_image.1 hx
    exact Finset.mem_image_of_mem _ (by simpa [faceCorners] using hST j (by simpa [D] using hxF))
  · rintro _ ⟨y, ⟨⟨hy, hy0⟩, hyS⟩, rfl⟩
    have hcard : (D.card : ℝ) ≠ 0 := Nat.cast_ne_zero.2 (Finset.card_ne_zero_of_mem hj₀)
    have hsum : ∑ _j ∈ D, (D.card : ℝ)⁻¹ = 1 := by
      rw [Finset.sum_const, nsmul_eq_mul, mul_inv_cancel₀ hcard]
    have hnn₀ : 0 ≤ (D.card : ℝ)⁻¹ := inv_nonneg.2 (Nat.cast_nonneg _)
    have hnn (i : I) (j : J) (_ : j ∈ D) : 0 ≤ (D.card : ℝ)⁻¹ * H i (v j) :=
      mul_nonneg hnn₀ (h.form_corner_nonneg j i)
    set b := ∑ j ∈ D, (D.card : ℝ)⁻¹ • v j with hb
    have hbW : b ∈ W := h.convex.sum_mem (fun _ _ => hnn₀) hsum fun j _ => h.corner_mem j
    have hbH (i : I) : H i b = ∑ j ∈ D, (D.card : ℝ)⁻¹ * H i (v j) := (h.affine i).map_sum _ hsum _
    have hbF : e b ∈ F := by
      rw [hb, map_sum]
      simp only [map_smul]
      exact (hF.convex (image_eq_convexHull h e ▸ convex_convexHull ℝ _)).sum_mem
        (fun _ _ => hnn₀) hsum fun j hj => (Finset.mem_filter.1 hj).2
    obtain ⟨r, hr, hrp⟩ := exists_beyond (H := H) (b := b) (y := y)
      (fun i => hbH i ▸ Finset.sum_nonneg (hnn i)) fun i hi => hyS i (by
        rw [hbH, Finset.sum_eq_zero_iff_of_nonneg (hnn i)] at hi
        refine Finset.mem_filter.2 ⟨Finset.mem_univ i, fun j hj => by_contra fun hij => ?_⟩
        exact (h.corner_pos j i hij).ne'
          ((mul_eq_zero.1 (hi j hj)).resolve_left (inv_ne_zero hcard)))
    have h1r : (1 : ℝ) + r ≠ 0 := by positivity
    refine hF.isExtreme.left_mem_of_mem_openSegment ⟨y, ⟨hy, hy0⟩, rfl⟩
      ⟨(1 - -r) • b + (-r) • y, ⟨h.line_mem b hbW y hy (-r), fun i => ?_⟩, rfl⟩ hbF
      ⟨r / (1 + r), 1 / (1 + r), by positivity, by positivity, by field_simp; ring, ?_⟩
    · rw [h.affine i]
      linarith [hrp i]
    · rw [map_add, map_smul, map_smul]
      match_scalars <;> field_simp <;> ring

end Model

variable {P V E : Type*} [AddCommGroup V] [Module ℝ V] [TopologicalSpace V]
  [IsTopologicalAddGroup V] [ContinuousSMul ℝ V] [T2Space V] [NormedAddCommGroup E]
  [NormedSpace ℝ E] [FiniteDimensional ℝ E] {I J : P → Type*} [∀ p, Fintype (I p)]
  [∀ p, Fintype (J p)] [∀ p, DecidableEq (I p)] {T : ∀ p, J p → Finset (I p)}
  {H : ∀ p, I p → V → ℝ} {W : P → Set V} {v : ∀ p, J p → V} {e : P → V →ₗ[ℝ] E} {K : Set E}

/-- **Families of cells.** Polytopes with marked corners are a family of cells exactly when they
make up an official polytopal complex. -/
theorem isCellFamily_iff [∀ p, Nonempty (J p)] : IsCellFamily T H W v e K ↔
    ((∀ p, IsCornerModel (T p) (H p) (W p) (v p)) ∧ (∀ p, Injective (v p)) ∧
      (∀ p, Injective (e p)) ∧ ∀ p, range (e p ∘ v p) = K ∩ cell H W e p) ∧
      IsPolytopalComplex (cell H W e) := by
  classical
  constructor
  · intro h
    refine ⟨⟨h.model, h.corner_injective, h.map_injective, h.corners⟩, fun p => ⟨_, ?_,
      image_eq_convexHull (h.model p) (e p)⟩, fun p q => ?_⟩
    · exact Finset.univ_nonempty.image _
    · intro hne
      obtain ⟨S, hS⟩ := h.meet p q hne
      exact (hS ▸ isExposed_face (h.model p) (h.map_injective p) S :
        IsExposed ℝ (cell H W e p) (cell H W e p ∩ cell H W e q)) hne
  · rintro ⟨⟨h1, h2, h3, h4⟩, hP⟩
    refine ⟨h1, h2, h3, h4, fun p q hne => ?_⟩
    obtain ⟨S, -, hS⟩ := exists_face_eq (h1 p) (hP.isExposed_inter p q) hne
    exact ⟨S, hS⟩

variable [DecidableEq E] (h : IsCellFamily T H W v e K)
include h

omit [IsTopologicalAddGroup V] [ContinuousSMul ℝ V] [T2Space V] [FiniteDimensional ℝ E]
  [∀ p, Fintype (I p)] in
/-- The corners of a face are the marked points in it. -/
theorem coe_faceSet (p : P) (S : Finset (I p)) : (faceSet T v e p S : Set E) =
    K ∩ e p '' {y | (y ∈ W p ∧ ∀ i, 0 ≤ H p i y) ∧ ∀ i ∈ S, H p i y = 0} := by
  ext w
  constructor
  · intro hw
    obtain ⟨hwK, -⟩ := h.mem_of_mem_faceSet hw
    obtain ⟨j, hj, rfl⟩ := Finset.mem_image.1 hw
    have hj' : S ⊆ T p j := by simpa [faceCorners] using hj
    exact ⟨hwK, v p j, ⟨⟨(h.model p).corner_mem j, (h.model p).form_corner_nonneg j⟩,
      fun i hi => (h.model p).corner_zero j i (hj' hi)⟩, rfl⟩
  · rintro ⟨hwK, y, ⟨hy, hyS⟩, rfl⟩
    obtain ⟨j, hj⟩ : e p y ∈ range (e p ∘ v p) := h.corners p ▸ ⟨hwK, y, hy, rfl⟩
    obtain rfl : v p j = y := h.map_injective p hj
    refine Finset.mem_image.2 ⟨j, ?_, rfl⟩
    simp only [faceCorners, Finset.mem_filter, Finset.mem_univ, true_and]
    exact fun i hi => by_contra fun hij => ((h.model p).corner_pos j i hij).ne' (hyS i hi)

/-- The sets that name a face are the sets of the marked points in the faces. -/
theorem isFaceOf_iff {p : P} {C : Finset E} : IsFaceOf T v e p C ↔
    ∃ F : Set E, F.Nonempty ∧ IsExposed ℝ (cell H W e p) F ∧ (C : Set E) = K ∩ F := by
  constructor
  · rintro ⟨S, ⟨j, hj⟩, rfl⟩
    refine ⟨_, ?_, isExposed_face (h.model p) (h.map_injective p) S, coe_faceSet h p S⟩
    exact ⟨_, v p j, ⟨⟨(h.model p).corner_mem j, (h.model p).form_corner_nonneg j⟩,
      fun i hi => (h.model p).corner_zero j i (hj hi)⟩, rfl⟩
  · rintro ⟨F, hne, hF, hC⟩
    obtain ⟨S, hS, rfl⟩ := exists_face_eq (h.model p) hF hne
    exact ⟨S, hS, Finset.coe_injective ((coe_faceSet h p S).trans hC.symm)⟩

omit [FiniteDimensional ℝ E] in
/-- A cell is the convex hull of the marked points in it. -/
theorem eq_convexHull {F : Set E} (hF : F ∈ polytopeCells (cell H W e)) :
    F = convexHull ℝ (K ∩ F) := by
  obtain ⟨hne, p, hp⟩ := hF
  obtain ⟨S, -, rfl⟩ := exists_face_eq (h.model p) hp hne
  rw [← coe_faceSet h p S]
  exact image_face_eq_convexHull (h.model p) (e p) S

variable {A : Type*} {f : A → Finset E}

omit [FiniteDimensional ℝ E] in
/-- Every cell has a label, the set of the marked points in it. -/
theorem exists_label (hfull : ∀ p C, IsFaceOf T v e p C → ∃ a, f a = C) :
    ∃ g : polytopeCells (cell H W e) → A, ∀ F, (f (g F) : Set E) = K ∩ F := by
  have key (F : polytopeCells (cell H W e)) : ∃ a, (f a : Set E) = K ∩ F := by
    obtain ⟨F, hne, p, hp⟩ := F
    obtain ⟨S, hS, hF⟩ := exists_face_eq (h.model p) hp hne
    obtain ⟨a, ha⟩ := hfull p _ ⟨S, hS, rfl⟩
    exact ⟨a, by rw [ha, coe_faceSet h p S, ← hF]⟩
  exact ⟨fun F => (key F).choose, fun F => (key F).choose_spec⟩

variable {g : polytopeCells (cell H W e) → A} (hg : ∀ F, (f (g F) : Set E) = K ∩ F)
include hg

omit [FiniteDimensional ℝ E] in
/-- Different cells have different labels. -/
theorem injective_label : Injective g := fun F G hFG => Subtype.ext <| by
  rw [eq_convexHull h F.2, eq_convexHull h G.2, ← hg, ← hg, hFG]

variable [Fintype A]

/-- **Weights on nested faces.** They are the official weights on chains of the cells of the
complex, when the cells are labelled by the sets of the marked points in them. -/
theorem mem_chainSpace_iff (hf : Injective f) {x : A → ℝ} : x ∈ chainSpace T v e f ↔
    (∀ a ∉ range g, x a = 0) ∧ x ∘ g ∈ chainWeights (polytopeCells (cell H W e)) := by
  have hgi := injective_label h hg
  have := Finite.of_injective g hgi
  have := Fintype.ofFinite (polytopeCells (cell H W e))
  have hsub (F G : polytopeCells (cell H W e)) : f (g F) ⊆ f (g G) ↔ F ≤ G := by
    rw [← Finset.coe_subset, hg, hg]
    refine ⟨fun hFG => ?_, fun hFG => inter_subset_inter_right _ hFG⟩
    show (F : Set E) ⊆ G
    rw [eq_convexHull h F.2, eq_convexHull h G.2]
    exact convexHull_mono hFG
  rw [mem_chainWeights_iff]
  constructor
  · intro hx
    have h0 (a : A) (ha : a ∉ range g) : x a = 0 := by
      by_contra hne
      obtain ⟨p, hp⟩ := hx.2.1 a hne
      obtain ⟨F, hF, hFe, hFK⟩ := (isFaceOf_iff h).1 hp
      exact ha ⟨⟨F, hF, p, hFe⟩, hf (Finset.coe_injective ((hg _).trans hFK.symm))⟩
    exact ⟨h0, fun F => hx.1.1 _, fun F G hF hG => (hx.2.2 _ _ hF hG).imp (hsub F G).1 (hsub G F).1,
      (Fintype.sum_of_injective g hgi _ _ h0 fun _ => rfl).trans hx.1.2⟩
  · rintro ⟨h0, hw, hch, h1⟩
    have hrange (a : A) (ha : x a ≠ 0) : ∃ F, g F = a := by_contra fun hn => ha (h0 a hn)
    refine ⟨⟨fun a => ?_, (Fintype.sum_of_injective g hgi _ _ h0 fun _ => rfl).symm.trans h1⟩,
      fun a ha => ?_, fun a b ha hb => ?_⟩
    · by_cases ha : a ∈ range g
      · obtain ⟨F, rfl⟩ := ha
        exact hw F
      · exact (h0 a ha).ge
    · obtain ⟨F, rfl⟩ := hrange a ha
      obtain ⟨hne, p, hp⟩ := F.2
      exact ⟨p, (isFaceOf_iff h).2 ⟨F, hne, hp, hg F⟩⟩
    · obtain ⟨F, rfl⟩ := hrange a ha
      obtain ⟨G, rfl⟩ := hrange b hb
      exact (hch F G ha hb).imp (hsub F G).2 (hsub G F).2

/-- **The barycentric subdivision.** When the marked points are the vertices of the polytopes, the
homeomorphism from the weights on nested faces to the union of the polytopes is the official
barycentric subdivision of the complex. -/
theorem homeomorph_apply [Finite P] (hf : Injective f)
    (hfull : ∀ p C, IsFaceOf T v e p C → ∃ a, f a = C)
    (hK : ∀ p, K ∩ cell H W e p ⊆ (cell H W e p).extremePoints ℝ)
    (hP : IsPolytopalComplex (cell H W e)) (x : chainSpace T v e f)
    (hx : x.1 ∘ g ∈ chainWeights (polytopeCells (cell H W e))) :
    (h.homeomorph hf hfull x : E) = barycentricSubdivision hP ⟨x.1 ∘ g, hx⟩ := by
  have hgi := injective_label h hg
  have := Finite.of_injective g hgi
  have := Fintype.ofFinite (polytopeCells (cell H W e))
  have hext (F : polytopeCells (cell H W e)) : (F : Set E).extremePoints ℝ = f (g F) := by
    obtain ⟨F, hne, p, hp⟩ := F
    rw [hg, hp.isExtreme.extremePoints_eq]
    refine Subset.antisymm (fun w hw => ⟨?_, hw.1⟩) fun w hw => ⟨hw.2, hK p ⟨hw.1, hp.subset hw.2⟩⟩
    have hw' := hw.2
    rw [cell, image_eq_convexHull (h.model p) (e p)] at hw'
    obtain ⟨j, -, rfl⟩ := Finset.mem_image.1 (extremePoints_convexHull_subset hw')
    exact (h.corners p ▸ mem_range_self (f := e p ∘ v p) j : _ ∈ K ∩ cell H W e p).1
  have hcentre (F : polytopeCells (cell H W e)) :
      polytopeCentre (F : Set E) = centreOf (f (g F)) := by
    rw [polytopeCentre, hext, ncard_coe_finset, finsum_mem_coe_finset, centreOf, Finset.smul_sum]
  refine Eq.trans ?_ (finsum_eq_sum_of_fintype _).symm
  refine (Fintype.sum_of_injective g hgi _ _ (fun a ha => ?_) fun F => ?_).symm
  · rw [((mem_chainSpace_iff h hg hf).1 x.2).1 a ha, zero_smul]
  · rw [hcentre]
    rfl

end Published3.Links.CellFamily
