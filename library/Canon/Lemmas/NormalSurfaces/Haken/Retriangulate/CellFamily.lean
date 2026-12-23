/-
Polytopes that meet in common faces, and the complex of their chains of faces.
-/
import Canon.Lemmas.NormalSurfaces.Crushing.FlagMap
import Canon.Triangulation.Basic

/-!
# Families of cells

Finitely many polytopes are placed in one space by linear maps, with their corners among given
marked points, and any two of them meet in a face of each.  Name the faces of all of them by their
sets of corners.  Then the weights on nested names are the coordinates of the points of the union:
the simplicial complex of nested faces triangulates it.

## Main definitions and results

* `NormalSurfaces.Retriangulate.IsCellFamily`: the polytopes meet in faces.
* `NormalSurfaces.Retriangulate.IsCellFamily.homeomorph`: the chains of faces triangulate the
  union.

This file contains lemmas and auxiliary definitions only.
-/

open Set Function

namespace NormalSurfaces.Retriangulate

variable {P V E : Type*} [AddCommGroup V] [Module ℝ V] [TopologicalSpace V] [AddCommGroup E]
  [Module ℝ E] {I J : P → Type*} [∀ p, Fintype (J p)] [∀ p, DecidableEq (I p)] [DecidableEq E]
  (T : ∀ p, J p → Finset (I p)) (H : ∀ p, I p → V → ℝ) (W : P → Set V) (v : ∀ p, J p → V)
  (e : P → V →ₗ[ℝ] E)

/-- A polytope in the space. -/
def cell (p : P) : Set E := e p '' {y | y ∈ W p ∧ ∀ i, 0 ≤ H p i y}

/-- The corners of a face, in the space. -/
def faceSet (p : P) (S : Finset (I p)) : Finset E :=
  (faceCorners (T p) S).image fun j => e p (v p j)

/-- The centre of finitely many points. -/
noncomputable def centreOf (C : Finset E) : E := ∑ w ∈ C, (C.card : ℝ)⁻¹ • w

/-- The set names a face of the polytope. -/
def IsFaceOf (p : P) (C : Finset E) : Prop :=
  ∃ S, (∃ j, S ⊆ T p j) ∧ faceSet T v e p S = C

/-- Polytopes with corners among the points of `K` that meet in faces. -/
structure IsCellFamily (K : Set E) : Prop where
  /-- Each is a polytope with known corners. -/
  model : ∀ p, IsCornerModel (T p) (H p) (W p) (v p)
  /-- Different corners are different points. -/
  corner_injective : ∀ p, Injective (v p)
  /-- The maps are injective. -/
  map_injective : ∀ p, Injective (e p)
  /-- The corners are the marked points of a polytope. -/
  corners : ∀ p, range (e p ∘ v p) = K ∩ cell H W e p
  /-- Two polytopes meet in a face. -/
  meet : ∀ p q, (cell H W e p ∩ cell H W e q).Nonempty → ∃ S : Finset (I p),
    cell H W e p ∩ cell H W e q =
      e p '' {y | (y ∈ W p ∧ ∀ i, 0 ≤ H p i y) ∧ ∀ i ∈ S, H p i y = 0}

variable {T H W v e} {K : Set E}

omit [TopologicalSpace V] in
/-- A face has a corner. -/
theorem IsFaceOf.nonempty {p : P} {C : Finset E}
    (hC : IsFaceOf T v e p C) : C.Nonempty := by
  obtain ⟨S, ⟨j, hj⟩, rfl⟩ := hC
  exact (IsCornerModel.faceCorners_nonempty hj).image _

namespace IsCellFamily

omit [AddCommGroup V] [Module ℝ V] [TopologicalSpace V] [∀ p, DecidableEq (I p)] in
/-- A point of a polytope can be moved a little away from the centre of a face on whose forms
it vanishes. -/
private theorem exists_beyond [∀ p, Fintype (I p)] {p : P} {b c : V} (hb0 : ∀ i, 0 ≤ H p i b)
    (hc : ∀ i, H p i b = 0 → H p i c = 0) :
    ∃ r : ℝ, 0 < r ∧ ∀ i, 0 ≤ (1 + r) * H p i b - r * H p i c := by
  have hev : ∀ i, ∀ᶠ r in nhdsWithin (0 : ℝ) (Ioi 0), 0 ≤ (1 + r) * H p i b - r * H p i c := by
    intro i
    rcases (hb0 i).eq_or_lt with h0 | h0
    · exact Filter.Eventually.of_forall fun r => by
        rw [hc i h0.symm, ← h0]; simp
    · have hcont : Continuous fun r : ℝ => (1 + r) * H p i b - r * H p i c := by fun_prop
      exact ((hcont.tendsto' 0 _ (by simp)).eventually (lt_mem_nhds h0)).filter_mono
        nhdsWithin_le_nhds |>.mono fun r hr => hr.le
  obtain ⟨r, hr, hr'⟩ := ((eventually_mem_nhdsWithin (a := (0 : ℝ))).and
    (Filter.eventually_all.2 hev)).exists
  exact ⟨r, hr, hr'⟩

variable (h : IsCellFamily T H W v e K)
include h

/-- The centre of a face is the centre of its corners. -/
theorem map_faceCentre (p : P) (S : Finset (I p)) :
    e p (faceCentre (T p) (v p) S) = centreOf (faceSet T v e p S) := by
  have hinj : InjOn (fun j => e p (v p j)) (faceCorners (T p) S : Set (J p)) :=
    ((h.map_injective p).comp (h.corner_injective p)).injOn
  rw [faceCentre, map_sum, centreOf, faceSet, Finset.card_image_of_injOn hinj,
    Finset.sum_image hinj]
  simp only [map_smul]

/-- A corner of a face lies in the polytope and among the marked points. -/
theorem mem_of_mem_faceSet {p : P} {S : Finset (I p)} {w : E} (hw : w ∈ faceSet T v e p S) :
    w ∈ K ∩ cell H W e p := by
  obtain ⟨j, -, rfl⟩ := Finset.mem_image.1 hw
  exact h.corners p ▸ mem_range_self (f := e p ∘ v p) j

omit [DecidableEq E] in
/-- The forms of a face are those that vanish at all its corners. -/
theorem mem_iff_forall_corner {p : P} {S : Finset (I p)} (hS : ∃ j, S ⊆ T p j) {i : I p} :
    i ∈ S ↔ ∀ j ∈ faceCorners (T p) S, H p i (v p j) = 0 := by
  refine ⟨fun hi j hj => (h.model p).corner_zero j i ?_, fun hall => by_contra fun hi => ?_⟩
  · simp only [faceCorners, Finset.mem_filter, Finset.mem_univ, true_and] at hj
    exact hj hi
  · obtain ⟨j, hj⟩ := hS
    obtain ⟨j', hj', hij'⟩ := (h.model p).pattern j S hj i hi
    exact ((h.model p).corner_pos j' i hij').ne' (hall j' (by simpa [faceCorners] using hj'))

/-- Faces with the same corners have the same forms. -/
theorem eq_of_faceSet_eq {p : P} {S S' : Finset (I p)} (hS : ∃ j, S ⊆ T p j)
    (hS' : ∃ j, S' ⊆ T p j) (he : faceSet T v e p S = faceSet T v e p S') : S = S' := by
  have : faceCorners (T p) S = faceCorners (T p) S' :=
    Finset.image_injective ((h.map_injective p).comp (h.corner_injective p)) he
  ext
  rw [h.mem_iff_forall_corner hS, h.mem_iff_forall_corner hS', this]

/-- The forms grow as the corners shrink. -/
theorem subset_of_faceSet_subset {p : P} {S S' : Finset (I p)} (hS : ∃ j, S ⊆ T p j)
    (hS' : ∃ j, S' ⊆ T p j) (he : faceSet T v e p S ⊆ faceSet T v e p S') : S' ⊆ S := fun _ hi =>
  (h.mem_iff_forall_corner hS).2 fun j hj => (h.mem_iff_forall_corner hS').1 hi j
    ((Finset.image_subset_image_iff ((h.map_injective p).comp (h.corner_injective p))).1 he hj)

omit [DecidableEq E] in
/-- A form that vanishes at the centre of a face of another polytope vanishes at every corner of
that face. -/
private theorem form_eq_zero_of_faceCentre {p q : P} {Z : Finset (I p)} {c' : V} {i : I q}
    (hc' : e q c' = e p (faceCentre (T p) (v p) Z)) (hzero : H q i c' = 0)
    (hpre : ∀ j ∈ faceCorners (T p) Z, ∃ y, (∀ i, 0 ≤ H q i y) ∧ e q y = e p (v p j)) {j : J p}
    (hj : j ∈ faceCorners (T p) Z) {y : V} (hy : e q y = e p (v p j)) : H q i y = 0 := by
  classical
  choose! f hf0 hfe using hpre
  have hcard : ((faceCorners (T p) Z).card : ℝ) ≠ 0 :=
    Nat.cast_ne_zero.2 (Finset.card_ne_zero_of_mem hj)
  have hmean : c' = ∑ j ∈ faceCorners (T p) Z, ((faceCorners (T p) Z).card : ℝ)⁻¹ • f j := by
    refine h.map_injective q ?_
    rw [hc', faceCentre, map_sum, map_sum]
    exact Finset.sum_congr rfl fun j' hj' => by rw [map_smul, map_smul, hfe j' hj']
  rw [hmean, ((h.model q).affine i).map_sum _
    (by rw [Finset.sum_const, nsmul_eq_mul]; field_simp)] at hzero
  have := (Finset.sum_eq_zero_iff_of_nonneg fun j' hj' =>
    mul_nonneg (by positivity) (hf0 j' hj' i)).1 hzero j hj
  rw [show y = f j from h.map_injective q (hy.trans (hfe j hj).symm)]
  exact (mul_eq_zero.1 this).resolve_left (by positivity)

omit [DecidableEq E] [∀ p, Fintype (J p)] [∀ p, DecidableEq (I p)] in
/-- The mean of some corners lies in the polytope, on the forms that vanish at all of them. -/
private theorem mean_spec {p : P} {D : Finset (J p)} (hD : D.Nonempty) :
    let b := ∑ j ∈ D, (D.card : ℝ)⁻¹ • v p j
    b ∈ W p ∧ (∀ i, 0 ≤ H p i b) ∧ ∀ i, H p i b = 0 ↔ ∀ j ∈ D, H p i (v p j) = 0 := by
  intro b
  have hp := h.model p
  have hcard : (D.card : ℝ) ≠ 0 := Nat.cast_ne_zero.2 hD.card_pos.ne'
  have hsum : ∑ _j ∈ D, (D.card : ℝ)⁻¹ = 1 := by
    rw [Finset.sum_const, nsmul_eq_mul, mul_inv_cancel₀ hcard]
  have hform : ∀ i, H p i b = ∑ j ∈ D, (D.card : ℝ)⁻¹ * H p i (v p j) := fun i =>
    (hp.affine i).map_sum _ hsum _
  have hnn : ∀ i, ∀ j ∈ D, 0 ≤ (D.card : ℝ)⁻¹ * H p i (v p j) := fun i j _ =>
    mul_nonneg (by positivity) (hp.form_corner_nonneg j i)
  refine ⟨hp.convex.sum_mem (fun _ _ => by positivity) hsum fun j _ => hp.corner_mem j,
    fun i => (hform i).symm ▸ Finset.sum_nonneg (hnn i), fun i => ?_⟩
  rw [hform, Finset.sum_eq_zero_iff_of_nonneg (hnn i)]
  simp [inv_eq_zero, hcard]

omit [DecidableEq E] [∀ p, Fintype (J p)] [∀ p, DecidableEq (I p)] in
/-- A form that vanishes between two points of a polytope vanishes at the nearer one. -/
private theorem form_eq_zero_of_segment {q : P} {a d c : V} {i : I q} {r : ℝ} (hr : 0 < r)
    (ha : a = (1 - r / (1 + r)) • d + (r / (1 + r)) • c) (ha0 : H q i a = 0)
    (hd : 0 ≤ H q i d) (hc : 0 ≤ H q i c) : H q i c = 0 := by
  rw [ha, (h.model q).affine i d c (r / (1 + r))] at ha0
  have hw1 : 0 < r / (1 + r) := by positivity
  have hw2 : 0 ≤ 1 - r / (1 + r) := by
    rw [sub_nonneg, div_le_one (by positivity)]; linarith
  nlinarith [mul_nonneg hw2 hd, mul_nonneg hw1.le hc]

/-- **A face in another polytope is a face of it.** -/
theorem isFaceOf_of_subset [∀ p, Fintype (I p)] {p q : P} {C : Finset E}
    (hC : IsFaceOf T v e q C) (hsub : ∀ w ∈ C, w ∈ cell H W e p) : IsFaceOf T v e p C := by
  classical
  obtain ⟨S, hS, rfl⟩ := hC
  have hp := h.model p
  have hq := h.model q
  set C := faceSet T v e q S with hCdef
  -- preimages of the corners in `p`
  have hpre : ∀ w ∈ C, ∃ j, e p (v p j) = w := fun w hw => by
    have hm : w ∈ K ∩ cell H W e p := ⟨(h.mem_of_mem_faceSet hw).1, hsub w hw⟩
    rw [← h.corners p] at hm
    exact hm
  set D := (Finset.univ.filter fun j => e p (v p j) ∈ C) with hD
  have himg : D.image (fun j => e p (v p j)) = C := by
    ext w
    simp only [hD, Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and]
    exact ⟨fun ⟨j, hj, e'⟩ => e' ▸ hj,
      fun hw => (hpre w hw).imp fun j (hj : e p (v p j) = w) => ⟨hj.symm ▸ hw, hj⟩⟩
  set Z := Finset.univ.filter fun i => ∀ j ∈ D, H p i (v p j) = 0 with hZ
  have hDne : D.Nonempty :=
    Finset.image_nonempty.1 (himg.symm ▸ (IsFaceOf.nonempty ⟨S, hS, rfl⟩ : C.Nonempty))
  obtain ⟨j₀, hj₀⟩ := hDne
  have hZj : ∀ j ∈ D, Z ⊆ T p j := fun j hj i hi => by_contra fun hn => by
    simp only [hZ, Finset.mem_filter, Finset.mem_univ, true_and] at hi
    exact (hp.corner_pos j i hn).ne' (hi j hj)
  refine ⟨Z, ⟨j₀, hZj j₀ hj₀⟩, Finset.Subset.antisymm (fun w hw => ?_) fun w hw => ?_⟩
  swap
  · rw [← himg] at hw
    obtain ⟨j, hj, rfl⟩ := Finset.mem_image.1 hw
    exact Finset.mem_image_of_mem _ (by simpa [faceCorners] using hZj j hj)
  -- the centre of the corners and the centre of their face in `p`
  set a := faceCentre (T q) (v q) S with ha
  set b := ∑ j ∈ D, (D.card : ℝ)⁻¹ • v p j with hb
  have hab : e p b = e q a := by
    have hinj : InjOn (fun j => e p (v p j)) (D : Set (J p)) :=
      ((h.map_injective p).comp (h.corner_injective p)).injOn
    rw [ha, h.map_faceCentre q S, ← hCdef, centreOf, ← himg, hb, map_sum,
      Finset.sum_image hinj, Finset.card_image_of_injOn hinj]
    simp only [map_smul]
  obtain ⟨hbW, hb0, hbD⟩ := h.mean_spec (p := p) ⟨j₀, hj₀⟩
  have hbZ : ∀ i, H p i b = 0 ↔ i ∈ Z := fun i => by rw [hbD]; simp [hZ]
  set c := faceCentre (T p) (v p) Z with hc
  have hcW : c ∈ W p := hp.faceCentre_mem ⟨j₀, hZj j₀ hj₀⟩
  have hcpos : ∀ i, 0 ≤ H p i c := hp.form_faceCentre_nonneg ⟨j₀, hZj j₀ hj₀⟩
  have hcZ : ∀ i ∈ Z, H p i c = 0 := fun i hi =>
    (hp.form_faceCentre_eq_zero ⟨j₀, hZj j₀ hj₀⟩).2 hi
  obtain ⟨S₁, hS₁⟩ := h.meet p q ⟨e p b, ⟨b, ⟨hbW, hb0⟩, rfl⟩,
    ⟨a, ⟨hq.faceCentre_mem hS, hq.form_faceCentre_nonneg hS⟩, hab.symm⟩⟩
  have hmem : ∀ y, y ∈ W p → (∀ i, 0 ≤ H p i y) → (∀ i ∈ S₁, H p i y = 0) →
      ∃ y' ∈ W q, (∀ i, 0 ≤ H q i y') ∧ e q y' = e p y := fun y h1 h2 h3 => by
    obtain ⟨y', ⟨h4, h5⟩, h6⟩ :=
      (hS₁ ▸ mem_image_of_mem (e p) (⟨⟨h1, h2⟩, h3⟩ :
        y ∈ {y | (y ∈ W p ∧ ∀ i, 0 ≤ H p i y) ∧ ∀ i ∈ S₁, H p i y = 0}) :
          e p y ∈ cell H W e p ∩ cell H W e q).2
    exact ⟨y', h4, h5, h6⟩
  have hS₁Z : S₁ ⊆ Z := fun i hi => by
    have hmb : e p b ∈ cell H W e p ∩ cell H W e q := ⟨⟨b, ⟨hbW, hb0⟩, rfl⟩,
      ⟨a, ⟨hq.faceCentre_mem hS, hq.form_faceCentre_nonneg hS⟩, hab.symm⟩⟩
    rw [hS₁] at hmb
    obtain ⟨y, hy, hye⟩ := hmb
    rw [← hbZ, ← h.map_injective p hye]
    exact hy.2 i hi
  -- a point beyond the centre of the corners, seen from the centre of the face
  obtain ⟨r, hr, hrpos⟩ :=
    exists_beyond (p := p) hb0 fun i h0 => hcZ i ((hbZ i).1 h0)
  set d := (1 - (-r)) • b + (-r) • c with hd
  have hdform : ∀ i, H p i d = (1 + r) * H p i b - r * H p i c := fun i => by
    rw [hd, hp.affine i b c (-r)]; ring
  obtain ⟨d', hd'W, hd'0, hd'e⟩ := hmem d (hp.line_mem b hbW c hcW (-r))
    (fun i => (hdform i).symm ▸ hrpos i) fun i hi => by
      rw [hdform, hcZ i (hS₁Z hi), (hbZ i).2 (hS₁Z hi)]; ring
  obtain ⟨c', hc'W, hc'0, hc'e⟩ := hmem c hcW hcpos fun i hi => hcZ i (hS₁Z hi)
  obtain ⟨j, hj, rfl⟩ := Finset.mem_image.1 hw
  simp only [faceCorners, Finset.mem_filter, Finset.mem_univ, true_and] at hj
  obtain ⟨w', hw'W, hw'0, hw'e⟩ := hmem (v p j) (hp.corner_mem j) (hp.form_corner_nonneg j)
    fun i hi => hp.corner_zero j i (hj (hS₁Z hi))
  have hK : e q w' ∈ K ∩ cell H W e q :=
    ⟨hw'e ▸ (h.corners p ▸ mem_range_self (f := e p ∘ v p) j : _ ∈ K ∩ cell H W e p).1,
      ⟨w', ⟨hw'W, hw'0⟩, rfl⟩⟩
  rw [← h.corners q] at hK
  obtain ⟨k, hk⟩ := hK
  have hk' : v q k = w' := h.map_injective q hk
  refine hCdef ▸ Finset.mem_image.2 ⟨k, ?_, by rw [hk', hw'e]⟩
  simp only [faceCorners, Finset.mem_filter, Finset.mem_univ, true_and]
  -- a form of `S` vanishes at the centre of the face in `p`, so at all its corners
  intro i hi
  have ha0 : H q i a = 0 := (hq.form_faceCentre_eq_zero hS).2 hi
  have hsplit : a = (1 - r / (1 + r)) • d' + (r / (1 + r)) • c' := by
    refine h.map_injective q ?_
    have h1r : (1 : ℝ) + r ≠ 0 := by positivity
    rw [map_add, map_smul, map_smul, hd'e, hc'e, hd, map_add, map_smul, map_smul, hab]
    match_scalars <;> field_simp <;> ring
  have hc'zero : H q i c' = 0 :=
    h.form_eq_zero_of_segment hr hsplit ha0 (hd'0 i) (hc'0 i)
  refine of_not_not fun hne => (hq.corner_pos k i hne).ne' ?_
  rw [hk']
  refine h.form_eq_zero_of_faceCentre hc'e hc'zero (fun j' hj' => ?_)
    (show j ∈ faceCorners (T p) Z by simpa [faceCorners] using hj) hw'e
  simp only [faceCorners, Finset.mem_filter, Finset.mem_univ, true_and] at hj'
  obtain ⟨y, -, hy0, hy⟩ := hmem (v p j') (hp.corner_mem j') (hp.form_corner_nonneg j')
    fun i hi => hp.corner_zero j' i (hj' (hS₁Z hi))
  exact ⟨y, hy0, hy⟩

end IsCellFamily

variable (T v e) in
/-- The weights on nested faces, named by labels. -/
def chainSpace {A : Type*} [Fintype A] (f : A → Finset E) : Set (A → ℝ) :=
  {x | x ∈ stdSimplex ℝ A ∧ (∀ a, x a ≠ 0 → ∃ p, IsFaceOf T v e p (f a)) ∧
    ∀ a b, x a ≠ 0 → x b ≠ 0 → f a ⊆ f b ∨ f b ⊆ f a}

/-- The point with given weights on named faces. -/
noncomputable def chainPoint {A : Type*} [Fintype A] (f : A → Finset E) (x : A → ℝ) : E :=
  ∑ a, x a • centreOf (f a)

section Chains

variable [∀ p, Fintype (I p)] {A : Type*} [Fintype A] {f : A → Finset E}
  (h : IsCellFamily T H W v e K)
include h

/-- A point of nested faces lies in a polytope that has them all. -/
theorem IsCellFamily.exists_cell_of_mem_chainSpace {x : A → ℝ} (hx : x ∈ chainSpace T v e f) :
    ∃ p, ∀ a, x a ≠ 0 → IsFaceOf T v e p (f a) := by
  classical
  obtain ⟨a₀, -, ha₀⟩ := Finset.exists_ne_zero_of_sum_ne_zero (hx.1.2.trans_ne one_ne_zero)
  obtain ⟨a, ha, hmax⟩ := Finset.exists_max_image (Finset.univ.filter fun a => x a ≠ 0)
    (fun a => (f a).card) ⟨a₀, by simp [ha₀]⟩
  simp only [Finset.mem_filter, Finset.mem_univ, true_and] at ha hmax
  obtain ⟨p, S, hS, hSa⟩ := hx.2.1 a ha
  refine ⟨p, fun b hb => ?_⟩
  obtain ⟨q, hq⟩ := hx.2.1 b hb
  refine h.isFaceOf_of_subset hq fun w hw => (h.mem_of_mem_faceSet (S := S) ?_).2
  rw [hSa]
  rcases hx.2.2 b a hb ha with hsub | hsub
  · exact hsub hw
  · rwa [Finset.eq_of_subset_of_card_le hsub (hmax b hb)]

/-- The weights as weights on the faces of a polytope. -/
noncomputable def IsCellFamily.cellWeights (_ : IsCellFamily T H W v e K) (f : A → Finset E)
    (p : P) (x : A → ℝ) (S : Finset (I p)) : ℝ :=
  ∑ a with (∃ j, S ⊆ T p j) ∧ f a = faceSet T v e p S, x a

open scoped Classical in
/-- The weights in a polytope are a flag with the same point. -/
theorem IsCellFamily.cellWeights_spec {x : A → ℝ} (hx : x ∈ chainSpace T v e f) {p : P}
    (hp : ∀ a, x a ≠ 0 → IsFaceOf T v e p (f a)) :
    h.cellWeights f p x ∈ flags (T p) ∧
      e p (flagPoint (T p) (v p) (h.cellWeights f p x)) = chainPoint f x := by
  choose S hS hSf using hp
  let F : A → Option (Finset (I p)) := fun a => if ha : x a = 0 then none else some (S a ha)
  have hfib : ∀ S' : Finset (I p), h.cellWeights f p x S' = ∑ a with F a = some S', x a := by
    intro S'
    rw [IsCellFamily.cellWeights]
    simp only [Finset.sum_filter]
    refine Finset.sum_congr rfl fun a _ => ?_
    by_cases ha : x a = 0
    · simp [ha]
    · congr 1
      simp only [F, dif_neg ha, Option.some.injEq, eq_iff_iff]
      exact ⟨fun e' => h.eq_of_faceSet_eq (hS a ha) e'.1 ((hSf a ha).trans e'.2),
        fun e' => e' ▸ ⟨hS a ha, (hSf a ha).symm⟩⟩
  have hsum : ∀ m : Finset (I p) → E,
      ∑ S', h.cellWeights f p x S' • m S' =
        ∑ a, if ha : x a = 0 then 0 else x a • m (S a ha) := by
    intro m
    simp only [hfib, Finset.sum_smul, Finset.sum_filter]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun a _ => ?_
    by_cases ha : x a = 0
    · simp [ha]
    · simp only [F, dif_neg ha, Option.some.injEq, ite_smul, zero_smul, Finset.sum_ite_eq,
        Finset.mem_univ, if_true]
  have hsupp : ∀ S', h.cellWeights f p x S' ≠ 0 → ∃ a ha, S a ha = S' := fun S' hS' => by
    rw [hfib] at hS'
    obtain ⟨a, ha, hne⟩ := Finset.exists_ne_zero_of_sum_ne_zero hS'
    simp only [Finset.mem_filter, F, dif_neg hne, Option.some.injEq] at ha
    exact ⟨a, hne, ha.2⟩
  refine ⟨⟨fun S' => ?_, ?_, fun S' hS' => ?_, fun S₁ S₂ h₁ h₂ => ?_⟩, ?_⟩
  · exact Finset.sum_nonneg fun a _ => hx.1.1 a
  · simp only [hfib, Finset.sum_filter]
    rw [Finset.sum_comm, ← hx.1.2]
    refine Finset.sum_congr rfl fun a _ => ?_
    by_cases ha : x a = 0 <;> simp [F, ha]
  · obtain ⟨a, ha, rfl⟩ := hsupp S' hS'
    exact hS a ha
  · obtain ⟨a, ha, rfl⟩ := hsupp S₁ h₁
    obtain ⟨b, hb, rfl⟩ := hsupp S₂ h₂
    refine (hx.2.2 a b ha hb).symm.imp (fun hsub => ?_) fun hsub => ?_ <;>
      refine h.subset_of_faceSet_subset (hS _ _) (hS _ _) ?_ <;> rwa [hSf, hSf]
  · rw [flagPoint, map_sum]
    simp only [map_smul]
    rw [hsum, chainPoint]
    refine Finset.sum_congr rfl fun a _ => ?_
    split_ifs with ha
    · simp [ha]
    · rw [h.map_faceCentre, hSf]

/-- Nested faces give a point of the union once. -/
theorem IsCellFamily.injOn_chainPoint (hf : Injective f) :
    InjOn (chainPoint f) (chainSpace T v e f) := by
  intro x hx y hy hxy
  obtain ⟨p, hp⟩ := h.exists_cell_of_mem_chainSpace hx
  obtain ⟨q, hq⟩ := h.exists_cell_of_mem_chainSpace hy
  obtain ⟨hl, hle⟩ := h.cellWeights_spec hx hp
  obtain ⟨hm, hme⟩ := h.cellWeights_spec hy hq
  have hmp := h.model p
  have hmq := h.model q
  have hzp : chainPoint f x ∈ cell H W e p :=
    ⟨_, ⟨hmp.flagPoint_mem hl, hmp.form_flagPoint_nonneg hl⟩, hle⟩
  have hzq : chainPoint f x ∈ cell H W e q :=
    ⟨_, ⟨hmq.flagPoint_mem hm, hmq.form_flagPoint_nonneg hm⟩, hme.trans hxy.symm⟩
  obtain ⟨S₁, hS₁⟩ := h.meet p q ⟨_, hzp, hzq⟩
  -- all faces of the first point lie in the second polytope
  have hpq : ∀ a, x a ≠ 0 → IsFaceOf T v e q (f a) := by
    intro a ha
    have hz : chainPoint f x ∈ cell H W e p ∩ cell H W e q := ⟨hzp, hzq⟩
    rw [hS₁] at hz
    obtain ⟨y', hy', hye⟩ := hz
    obtain rfl : y' = flagPoint (T p) (v p) (h.cellWeights f p x) :=
      h.map_injective p (hye.trans hle.symm)
    obtain ⟨S, hS, hSa⟩ := hp a ha
    refine h.isFaceOf_of_subset (hp a ha) fun w hw => ?_
    have hwS : h.cellWeights f p x S ≠ 0 := by
      refine (lt_of_lt_of_le ((hx.1.1 a).lt_of_ne' ha) ?_).ne'
      exact Finset.single_le_sum (f := x) (fun b _ => hx.1.1 b)
        (Finset.mem_filter.2 ⟨Finset.mem_univ a, hS, hSa.symm⟩)
    rw [← hSa] at hw
    obtain ⟨j, hj, rfl⟩ := Finset.mem_image.1 hw
    simp only [faceCorners, Finset.mem_filter, Finset.mem_univ, true_and] at hj
    have : e p (v p j) ∈ cell H W e p ∩ cell H W e q := by
      rw [hS₁]
      exact ⟨v p j, ⟨⟨hmp.corner_mem j, hmp.form_corner_nonneg j⟩, fun i hi =>
        hmp.corner_zero j i (hj ((hmp.form_flagPoint_eq_zero hl).1 (hy'.2 i hi) S hwS))⟩, rfl⟩
    exact this.2
  obtain ⟨hl', hle'⟩ := h.cellWeights_spec hx hpq
  have heq := hmq.injOn_flagPoint hl' hm (h.map_injective q (hle'.trans (hxy.trans hme.symm)))
  have hval : ∀ (z : A → ℝ) a (S : Finset (I q)), (∃ j, S ⊆ T q j) → faceSet T v e q S = f a →
      h.cellWeights f q z S = z a := fun z a S hS hSa => by
    rw [IsCellFamily.cellWeights, Finset.sum_eq_single a]
    · exact fun b hb hba => absurd (hf ((Finset.mem_filter.1 hb).2.2.trans hSa)) hba
    · exact fun hn => absurd (Finset.mem_filter.2 ⟨Finset.mem_univ a, hS, hSa.symm⟩) hn
  funext a
  by_cases ha : IsFaceOf T v e q (f a)
  · obtain ⟨S, hS, hSa⟩ := ha
    rw [← hval x a S hS hSa, ← hval y a S hS hSa, heq]
  · rw [not_not.1 fun hne => ha (hpq a hne), not_not.1 fun hne => ha (hq a hne)]

/-- Nested faces give every point of the union. -/
theorem IsCellFamily.image_chainPoint [IsTopologicalAddGroup V] [ContinuousSMul ℝ V] [T2Space V]
    (hfull : ∀ p C, IsFaceOf T v e p C → ∃ a, f a = C) :
    chainPoint f '' chainSpace T v e f = ⋃ p, cell H W e p := by
  classical
  refine Subset.antisymm ?_ fun z hz => ?_
  · rintro _ ⟨x, hx, rfl⟩
    obtain ⟨p, hp⟩ := h.exists_cell_of_mem_chainSpace hx
    obtain ⟨hl, hle⟩ := h.cellWeights_spec hx hp
    exact mem_iUnion.2 ⟨p, _, ⟨(h.model p).flagPoint_mem hl, (h.model p).form_flagPoint_nonneg hl⟩,
      hle⟩
  · obtain ⟨p, y, ⟨hy, hy0⟩, rfl⟩ := mem_iUnion.1 hz
    obtain ⟨l, hl, hly⟩ := (h.model p).exists_flag hy hy0
    let lab : Finset (I p) → Option A := fun S =>
      if hS : ∃ j, S ⊆ T p j then some (hfull p _ ⟨S, hS, rfl⟩).choose else none
    have hlab : ∀ S a, lab S = some a → f a = faceSet T v e p S ∧ ∃ j, S ⊆ T p j := fun S a => by
      simp only [lab]
      split_ifs with hS
      · rw [Option.some.injEq]
        rintro rfl
        exact ⟨(hfull p _ ⟨S, hS, rfl⟩).choose_spec, hS⟩
      · simp
    have hsome : ∀ S, l S ≠ 0 → ∃ a, lab S = some a := fun S hS => by
      simp [lab, hl.2.2.1 S hS]
    let x : A → ℝ := fun a => ∑ S with lab S = some a, l S
    have hsum : ∀ m : A → E, ∑ a, x a • m a = ∑ S, l S • (lab S).elim 0 m := by
      intro m
      simp only [x, Finset.sum_smul, Finset.sum_filter]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun S _ => ?_
      rcases hls : lab S with _ | a <;> simp
    have hmem : ∀ a, x a ≠ 0 → ∃ S, lab S = some a ∧ l S ≠ 0 := fun a ha => by
      obtain ⟨S, hS, hne⟩ := Finset.exists_ne_zero_of_sum_ne_zero ha
      exact ⟨S, (Finset.mem_filter.1 hS).2, hne⟩
    refine ⟨x, ⟨⟨fun a => Finset.sum_nonneg fun S _ => hl.1 S, ?_⟩, fun a ha => ?_,
      fun a b ha hb => ?_⟩, ?_⟩
    · simp only [x, Finset.sum_filter]
      rw [Finset.sum_comm, ← hl.2.1]
      refine Finset.sum_congr rfl fun S _ => ?_
      by_cases hS : l S = 0
      · simp [hS]
      · obtain ⟨a, ha⟩ := hsome S hS
        simp [ha]
    · obtain ⟨S, hS, -⟩ := hmem a ha
      exact ⟨p, S, (hlab S a hS).2, (hlab S a hS).1.symm⟩
    · obtain ⟨S₁, h₁, hne₁⟩ := hmem a ha
      obtain ⟨S₂, h₂, hne₂⟩ := hmem b hb
      rw [(hlab _ _ h₁).1, (hlab _ _ h₂).1]
      refine (hl.2.2.2 S₁ S₂ hne₁ hne₂).symm.imp ?_ ?_ <;>
        exact fun hsub => Finset.image_subset_image fun j hj => by
          simp only [faceCorners, Finset.mem_filter, Finset.mem_univ, true_and] at hj ⊢
          exact hsub.trans hj
    · rw [chainPoint, hsum, ← hly, flagPoint, map_sum]
      refine Finset.sum_congr rfl fun S _ => ?_
      rw [map_smul]
      by_cases hS : l S = 0
      · simp [hS]
      · obtain ⟨a, ha⟩ := hsome S hS
        rw [ha, h.map_faceCentre, Option.elim_some, (hlab S a ha).1]

end Chains

/-- The labels name faces of the polytopes, one inside the other. -/
def IsNestedFaces {A : Type*} (f : A → Finset E) (s : Finset A) : Prop :=
  (∀ a ∈ s, ∃ p, IsFaceOf T v e p (f a)) ∧ ∀ a ∈ s, ∀ b ∈ s, f a ⊆ f b ∨ f b ⊆ f a

omit [TopologicalSpace V] in
/-- The weights on nested faces fill the closed simplices on nested labels. -/
theorem chainSpace_eq {A : Type*} [Fintype A] (f : A → Finset E) :
    chainSpace T v e f = ⋃ (s : Finset A) (_ : IsNestedFaces (T := T) (v := v) (e := e) f s),
      AbstractSimplicialComplex.closedFace s := by
  classical
  ext x
  simp only [mem_iUnion]
  constructor
  · refine fun hx => ⟨Finset.univ.filter fun a => x a ≠ 0,
      ⟨fun a ha => hx.2.1 a (Finset.mem_filter.1 ha).2, fun a ha b hb =>
        hx.2.2 a b (Finset.mem_filter.1 ha).2 (Finset.mem_filter.1 hb).2⟩, hx.1, fun a ha => ?_⟩
    simpa using ha
  · rintro ⟨s, hs, hx, hzero⟩
    have hmem : ∀ a, x a ≠ 0 → a ∈ s := fun a ha => by_contra fun h => ha (hzero a h)
    exact ⟨hx, fun a ha => hs.1 a (hmem a ha), fun a b ha hb => hs.2 a (hmem a ha) b (hmem b hb)⟩

omit [TopologicalSpace V] in
/-- The weights on nested faces form a compact set. -/
theorem isCompact_chainSpace {A : Type*} [Fintype A] (f : A → Finset E) :
    IsCompact (chainSpace T v e f) := by
  classical
  rw [chainSpace_eq]
  refine isCompact_iUnion fun s => isCompact_iUnion fun _ => ?_
  refine (isCompact_stdSimplex ℝ A).of_isClosed_subset ?_ fun x hx => hx.1
  simp only [AbstractSimplicialComplex.closedFace, ofPred_and, ofPred_forall]
  exact (isClosed_stdSimplex ℝ A).inter (isClosed_iInter fun a => isClosed_iInter fun _ =>
    isClosed_eq (continuous_apply a) continuous_const)

section Homeomorph

variable [∀ p, Fintype (I p)] [TopologicalSpace E] [ContinuousAdd E] [ContinuousSMul ℝ E]
  [T2Space E] [IsTopologicalAddGroup V] [ContinuousSMul ℝ V] [T2Space V] {A : Type*} [Fintype A]
  {f : A → Finset E}

/-- **The chains of faces triangulate the union of the polytopes.** -/
noncomputable def IsCellFamily.homeomorph (h : IsCellFamily T H W v e K) (hf : Injective f)
    (hfull : ∀ p C, IsFaceOf T v e p C → ∃ a, f a = C) :
    chainSpace T v e f ≃ₜ ↥(⋃ p, cell H W e p) :=
  haveI : CompactSpace (chainSpace T v e f) := isCompact_iff_compactSpace.1 (isCompact_chainSpace f)
  have hbij : BijOn (chainPoint f) (chainSpace T v e f) (⋃ p, cell H W e p) :=
    h.image_chainPoint hfull ▸ (h.injOn_chainPoint hf).bijOn_image
  have hc : Continuous fun x : A → ℝ => chainPoint f x :=
    continuous_finsetSum _ fun a _ => (continuous_apply a).smul continuous_const
  ((hc.comp continuous_subtype_val).subtype_mk fun x => hbij.mapsTo x.2).homeoOfEquivCompactToT2
    (f := hbij.equiv (chainPoint f))

end Homeomorph

end NormalSurfaces.Retriangulate
