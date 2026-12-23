/-
Classes of degree one on the part of a complex off a polyhedron.
-/
import Canon.Lemmas.HandleCalculus.Collapse.Stellar
import Canon.Lemmas.Topology.PiecewiseLinear.Cochain.Approximation
import Canon.Lemmas.Topology.PiecewiseLinear.Cochain.Invariance

/-!
# Degree one on complements

A function of two points is closed on the faces with vertices in a set if it adds up on each of
them, and exact if it is the difference of a function of one point.  When `S` and `X` meet a
complex in full subcomplexes, subdividing edges changes neither the classes on the faces in
`S \ X` nor their being joined.

## Main definitions and results

* `SimplicialCochain.IsClosedOn`, `SimplicialCochain.IsExactOn`, `SimplicialCochain.IsJoinedOn`.
* `SimplicialCochain.IsClosedOn.exact_sub_comp`: contiguous maps agree on classes.
* `SimplicialCochain.IsOffSubdivision.splitEdge`, `SimplicialCochain.exists_map_splitEdge`:
  subdivided edges keep the classes, with one map for all polyhedra.
-/

noncomputable section

open Finset Geometry Geometry.SimplicialComplex HandleCalculus

namespace SimplicialCochain

variable {E F : Type*} [AddCommGroup E] [Module ℝ E] [AddCommGroup F] [Module ℝ F]

/-- `χ` adds up on the faces with vertices in `V`. -/
def IsClosedOn (K : SimplicialComplex ℝ E) (V : Set E) (χ : E → E → ℝ) : Prop :=
  ∀ s ∈ K.faces, ↑s ⊆ V → ∀ x ∈ s, ∀ y ∈ s, ∀ z ∈ s, χ x y + χ y z = χ x z

/-- On the faces with vertices in `V` the function `χ` is a difference. -/
def IsExactOn (K : SimplicialComplex ℝ E) (V : Set E) (χ : E → E → ℝ) : Prop :=
  ∃ P : E → ℝ, ∀ s ∈ K.faces, ↑s ⊆ V → ∀ x ∈ s, ∀ y ∈ s, χ x y = P y - P x

/-- A function constant on each face with vertices in `V` is constant on these vertices. -/
def IsJoinedOn (K : SimplicialComplex ℝ E) (V : Set E) : Prop :=
  ∀ P : E → ℝ, (∀ s ∈ K.faces, ↑s ⊆ V → ∀ x ∈ s, ∀ y ∈ s, P x = P y) →
    ∀ x ∈ K.vertices, x ∈ V → ∀ y ∈ K.vertices, y ∈ V → P x = P y

variable {K : SimplicialComplex ℝ E} {V : Set E} {χ ψ : E → E → ℝ}

theorem IsClosedOn.self (h : IsClosedOn K V χ) {s : Finset E} (hs : s ∈ K.faces) (hV : ↑s ⊆ V)
    {x : E} (hx : x ∈ s) : χ x x = 0 := by
  simpa using h s hs hV x hx x hx x hx

theorem IsClosedOn.symm (h : IsClosedOn K V χ) {s : Finset E} (hs : s ∈ K.faces) (hV : ↑s ⊆ V)
    {x y : E} (hx : x ∈ s) (hy : y ∈ s) : χ y x = -χ x y := by
  have := h s hs hV x hx y hy x hx
  rw [h.self hs hV hx] at this
  linarith

theorem IsClosedOn.comp [DecidableEq F] {K' : SimplicialComplex ℝ F} {V' : Set F}
    {ψ : F → F → ℝ} (h : IsClosedOn K' V' ψ) {g : E → F}
    (hg : ∀ s ∈ K.faces, ↑s ⊆ V → ∃ t ∈ K'.faces, ↑t ⊆ V' ∧ s.image g ⊆ t) :
    IsClosedOn K V fun x y => ψ (g x) (g y) := fun s hs hV x hx y hy z hz => by
  obtain ⟨t, ht, htV, hgt⟩ := hg s hs hV
  exact h t ht htV _ (hgt (mem_image_of_mem g hx)) _ (hgt (mem_image_of_mem g hy)) _
    (hgt (mem_image_of_mem g hz))

theorem IsExactOn.add (h : IsExactOn K V χ) (h' : IsExactOn K V ψ) :
    IsExactOn K V fun x y => χ x y + ψ x y := by
  obtain ⟨P, hP⟩ := h
  obtain ⟨Q, hQ⟩ := h'
  exact ⟨P + Q, fun s hs hV x hx y hy => by
    simp only [hP s hs hV x hx y hy, hQ s hs hV x hx y hy, Pi.add_apply]; ring⟩

theorem IsExactOn.sub (h : IsExactOn K V χ) (h' : IsExactOn K V ψ) :
    IsExactOn K V fun x y => χ x y - ψ x y := by
  obtain ⟨P, hP⟩ := h
  obtain ⟨Q, hQ⟩ := h'
  exact ⟨P - Q, fun s hs hV x hx y hy => by
    simp only [hP s hs hV x hx y hy, hQ s hs hV x hx y hy, Pi.sub_apply]; ring⟩

theorem IsExactOn.congr (h : IsExactOn K V χ)
    (he : ∀ s ∈ K.faces, ↑s ⊆ V → ∀ x ∈ s, ∀ y ∈ s, ψ x y = χ x y) : IsExactOn K V ψ :=
  h.imp fun _ hP s hs hV x hx y hy => (he s hs hV x hx y hy).trans (hP s hs hV x hx y hy)

theorem IsExactOn.comp [DecidableEq F] {K' : SimplicialComplex ℝ F} {V' : Set F}
    {ψ : F → F → ℝ} (h : IsExactOn K' V' ψ) {g : E → F}
    (hg : ∀ s ∈ K.faces, ↑s ⊆ V → ∃ t ∈ K'.faces, ↑t ⊆ V' ∧ s.image g ⊆ t) :
    IsExactOn K V fun x y => ψ (g x) (g y) := by
  obtain ⟨P, hP⟩ := h
  refine ⟨P ∘ g, fun s hs hV x hx y hy => ?_⟩
  obtain ⟨t, ht, htV, hgt⟩ := hg s hs hV
  exact hP t ht htV _ (hgt (mem_image_of_mem g hx)) _ (hgt (mem_image_of_mem g hy))

/-- Contiguous maps agree on classes. -/
theorem IsClosedOn.exact_sub_comp [DecidableEq F] {K' : SimplicialComplex ℝ F} {V' : Set F}
    {ψ : F → F → ℝ} (h : IsClosedOn K' V' ψ) {g g' : E → F}
    (hg : ∀ s ∈ K.faces, ↑s ⊆ V → ∃ t ∈ K'.faces, ↑t ⊆ V' ∧ s.image g ∪ s.image g' ⊆ t) :
    IsExactOn K V fun x y => ψ (g x) (g y) - ψ (g' x) (g' y) := by
  refine ⟨fun x => ψ (g' x) (g x), fun s hs hV x hx y hy => ?_⟩
  obtain ⟨t, ht, htV, hgt⟩ := hg s hs hV
  rw [union_subset_iff] at hgt
  have m : ∀ z ∈ s, g z ∈ t ∧ g' z ∈ t := fun z hz =>
    ⟨hgt.1 (mem_image_of_mem g hz), hgt.2 (mem_image_of_mem g' hz)⟩
  have h₁ := h t ht htV _ (m x hx).2 _ (m x hx).1 _ (m y hy).1
  have h₂ := h t ht htV _ (m x hx).2 _ (m y hy).2 _ (m y hy).1
  linarith

variable [DecidableEq E]

/-- `S` meets the complex in a full subcomplex. -/
def IsFullIn (K : SimplicialComplex ℝ E) (S : Set E) : Prop :=
  ∀ s ∈ K.faces, ∀ x, IsInnerPoint s x → (x ∈ S ↔ ↑s ⊆ S)

variable {a b : E} {θ : ℝ} {S X : Set E}

omit [DecidableEq E] in
/-- The new point is an inner point of the edge. -/
theorem isInnerPoint_lineMap (hab : a ≠ b) (h0 : 0 < θ) (h1 : θ < 1) [DecidableEq E] :
    IsInnerPoint ({a, b} : Finset E) (AffineMap.lineMap a b θ) :=
  ⟨fun z => if z = a then 1 - θ else θ, fun z hz => by dsimp only; split_ifs <;> linarith,
    by simp [sum_pair hab, hab.symm],
    by simp [sum_pair hab, hab.symm, AffineMap.lineMap_apply_module]⟩

/-- The new point is in a full subcomplex with the two ends. -/
theorem lineMap_mem_iff (hS : IsFullIn K S) (hab : a ≠ b) (h0 : 0 < θ) (h1 : θ < 1)
    (he : ({a, b} : Finset E) ∈ K.faces) : AffineMap.lineMap a b θ ∈ S ↔ a ∈ S ∧ b ∈ S := by
  rw [hS _ he _ (isInnerPoint_lineMap hab h0 h1)]
  simp [Set.insert_subset_iff]

/-- Fullness survives subdivision of an edge. -/
theorem IsFullIn.splitEdge (hS : IsFullIn K S) (hab : a ≠ b) (h0 : 0 < θ) (h1 : θ < 1)
    (he : ({a, b} : Finset E) ∈ K.faces) : IsFullIn (K.splitEdge hab h0 h1) S := by
  intro s hs x hx
  rcases (mem_faces_splitEdge_iff hab h0 h1).1 hs with ⟨hsK, -⟩ | ⟨r, -, hr, rfl⟩
  · exact hS s hsK x hx
  obtain ⟨w, hw, hw1, hwx⟩ := hx
  have hp : AffineMap.lineMap a b θ ∉ r := fun h =>
    lineMap_notMem_of_edge_mem hab h0 h1 he hr (mem_union_left _ h)
  rw [sum_insert hp] at hw1 hwx
  set wp := w (AffineMap.lineMap a b θ)
  have hwp : 0 < wp := hw _ (mem_insert_self _ _)
  let W : E → ℝ := fun u => (if u ∈ r then w u else 0) +
    wp * (if u = a then 1 - θ else if u = b then θ else 0)
  have hsum : ∀ f : E → E, ∑ u ∈ r ∪ {a, b}, W u • f u =
      ∑ u ∈ r, w u • f u + wp • ((1 - θ) • f a + θ • f b) := fun f => by
    simp only [W, add_smul, sum_add_distrib]
    congr 1
    · rw [← sum_subset (subset_union_left (s₁ := r) (s₂ := ({a, b} : Finset E)))
        fun u _ hu => by simp [hu]]
      exact sum_congr rfl fun u hu => by simp [hu]
    · rw [← sum_subset (subset_union_right (s₁ := r) (s₂ := ({a, b} : Finset E)))
        fun u _ hu => by simp only [mem_insert, mem_singleton, not_or] at hu; simp [hu],
        sum_pair hab]
      simp [hab.symm, mul_smul, smul_add]
  have hin : IsInnerPoint (r ∪ {a, b}) x := by
    refine ⟨W, fun u hu => ?_, ?_, ?_⟩
    · rcases mem_union.1 hu with hu | hu
      · have := hw u (mem_insert_of_mem hu)
        simp only [W, if_pos hu]
        split_ifs <;> nlinarith
      · simp only [mem_insert, mem_singleton] at hu
        have h₁ : 0 ≤ if u ∈ r then w u else 0 := by
          split_ifs with h <;> [exact (hw u (mem_insert_of_mem h)).le; exact le_rfl]
        rcases hu with rfl | rfl
        · simp only [W, reduceIte]; nlinarith
        · simp only [W, if_neg hab.symm, reduceIte]; nlinarith
    · rw [← hw1]
      simp only [W, sum_add_distrib, ← mul_sum]
      rw [← sum_subset (subset_union_left (s₁ := r) (s₂ := ({a, b} : Finset E)))
        fun u _ hu => by simp [hu],
        ← sum_subset (subset_union_right (s₁ := r) (s₂ := ({a, b} : Finset E)))
        fun u _ hu => by simp only [mem_insert, mem_singleton, not_or] at hu; simp [hu],
        sum_pair hab, sum_congr rfl fun u (hu : u ∈ r) => if_pos hu]
      simp [hab.symm]
      ring
    · rw [← hwx, hsum fun u => u, AffineMap.lineMap_apply_module, add_comm]
  rw [hS _ hr x hin, coe_insert, Set.insert_subset_iff, lineMap_mem_iff hS hab h0 h1 he,
    coe_union, Set.union_subset_iff]
  simp [Set.insert_subset_iff]
  tauto

/-- The map `r` sends each face of the subdivision `K` of `K₀` into a face containing it and
carries the classes on `S \ X`. -/
def IsOffSubdivision (K₀ K : SimplicialComplex ℝ E) (r : E → E) (S X : Set E) : Prop :=
  IsFullIn K S ∧ IsFullIn K X ∧
    (∀ s ∈ K.faces, ↑s ⊆ S \ X → s.image r ∈ K₀.faces ∧ ↑(s.image r) ⊆ S \ X) ∧
    (∀ s ∈ K.faces, ∃ t ∈ K₀.faces, convexHull ℝ (s : Set E) ⊆ convexHull ℝ (t : Set E) ∧
      s.image r ⊆ t) ∧
    (∀ χ, IsClosedOn K (S \ X) χ → ∃ ψ, IsClosedOn K₀ (S \ X) ψ ∧
      IsExactOn K (S \ X) fun x y => χ x y - ψ (r x) (r y)) ∧
    (∀ ψ, IsClosedOn K₀ (S \ X) ψ → IsExactOn K (S \ X) (fun x y => ψ (r x) (r y)) →
      IsExactOn K₀ (S \ X) ψ) ∧
    (IsJoinedOn K₀ (S \ X) → IsJoinedOn K (S \ X))

theorem isOffSubdivision_self (hS : IsFullIn K S) (hX : IsFullIn K X) :
    IsOffSubdivision K K id S X :=
  ⟨hS, hX, fun s hs hV => by simpa using ⟨hs, hV⟩,
    fun s hs => ⟨s, hs, subset_rfl, by simp⟩,
    fun χ hχ => ⟨χ, hχ, 0, fun _ _ _ _ _ _ _ => by simp⟩, fun _ _ h => h, id⟩

section Unsplit

variable (hab : a ≠ b) (h0 : 0 < θ) (h1 : θ < 1) (he : ({a, b} : Finset E) ∈ K.faces)
  (hpV : a ∈ V → b ∈ V → AffineMap.lineMap a b θ ∈ V) {q : E} (hq : q = a ∨ q = b)
  (hqV : AffineMap.lineMap a b θ ∈ V → q ∈ V)
include he hq hqV

omit he hq hqV in
/-- A point of an old face spans an edge with the new point. -/
theorem pair_mem_splitEdge {x : E} (hx : insert x ({a, b} : Finset E) ∈ K.faces) :
    ({AffineMap.lineMap a b θ, x} : Finset E) ∈ (K.splitEdge hab h0 h1).faces := by
  refine (mem_faces_splitEdge_iff hab h0 h1).2 (Or.inr ⟨{x}, fun h => ?_, ?_, rfl⟩)
  · exact hab ((mem_singleton.1 (h (mem_insert_self _ _))).trans
      (mem_singleton.1 (h (mem_insert_of_mem (mem_singleton_self _)))).symm)
  · rwa [← insert_eq]

include hpV

/-- **Closed functions on a subdivided edge come from the old complex.** -/
theorem IsClosedOn.exists_unsplit (hχ : IsClosedOn (K.splitEdge hab h0 h1) V χ) :
    ∃ ψ, IsClosedOn K V ψ ∧ IsExactOn (K.splitEdge hab h0 h1) V fun x y =>
      χ x y - ψ (if x = AffineMap.lineMap a b θ then q else x)
        (if y = AffineMap.lineMap a b θ then q else y) := by
  classical
  set p := AffineMap.lineMap a b θ
  have hmem := fun {s : Finset E} => mem_faces_splitEdge_iff (K := K) hab h0 h1 (v := s)
  have hpv : ∀ {s : Finset E}, s ∈ K.faces → ∀ x ∈ s, x ≠ p :=
    fun hs x hx e => lineMap_notMem_of_edge_mem hab h0 h1 he hs (e ▸ hx : p ∈ _)
  let ψ : E → E → ℝ := fun x y =>
    if x = a ∧ y = b ∨ x = b ∧ y = a then χ x p + χ p y else χ x y
  have hpair : ∀ x, insert x ({a, b} : Finset E) ∈ K.faces → x ∈ V → p ∈ V →
      χ p x = -χ x p ∧ χ p p = 0 := fun x hx hxV hp => by
    have hf : ({p, x} : Finset E) ∈ _ := pair_mem_splitEdge hab h0 h1 hx
    have hfV : ↑({p, x} : Finset E) ⊆ V := by simp [Set.insert_subset_iff, hp, hxV]
    exact ⟨hχ.symm hf hfV (by simp) (by simp), hχ.self hf hfV (by simp)⟩
  -- the value through the new point
  have hthrough : ∀ x y, p ∈ V → x ∈ V → y ∈ V → ({x, y} : Finset E) ∪ {a, b} ∈ K.faces →
      ψ x y = χ x p + χ p y := fun x y hp hx hy hf => by
    simp only [ψ]
    split_ifs with h
    · rfl
    rcases eq_or_ne x y with rfl | hxy
    · have hx' : insert x ({a, b} : Finset E) ∈ K.faces :=
        K.down_closed hf (by simp [insert_subset_iff]) (insert_nonempty _ _)
      rw [(hpair x hx' hx hp).1, add_neg_cancel]
      exact hχ.self (pair_mem_splitEdge hab h0 h1 hx')
        (show ↑({p, x} : Finset E) ⊆ V by simp [Set.insert_subset_iff, hp, hx]) (by simp)
    have hn : ¬{a, b} ⊆ ({x, y} : Finset E) := fun hh => h (by
      have ha := hh (mem_insert_self a {b})
      have hb := hh (mem_insert_of_mem (mem_singleton_self b))
      simp only [mem_insert, mem_singleton] at ha hb
      grind)
    exact (hχ _ (hmem.2 (Or.inr ⟨_, hn, hf, rfl⟩))
      (show ↑(insert p ({x, y} : Finset E)) ⊆ V by simp [Set.insert_subset_iff, hp, hx, hy])
      x (by simp) p (mem_insert_self _ _) y (by simp)).symm
  have hplain : ∀ {s : Finset E}, ¬{a, b} ⊆ s → ∀ x ∈ s, ∀ y ∈ s, ψ x y = χ x y :=
    fun hn x hx y hy => if_neg fun h => hn (by
      rcases h with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> simp [insert_subset_iff, hx, hy])
  refine ⟨ψ, fun s hs hsV x hx y hy z hz => ?_, fun x => if x = p then χ q p else 0,
    fun s hs hsV x hx y hy => ?_⟩
  · by_cases hsub : {a, b} ⊆ s
    · have hp : p ∈ V := hpV (hsV (hsub (mem_insert_self _ _)))
        (hsV (hsub (mem_insert_of_mem (mem_singleton_self _))))
      have hf : ∀ u ∈ s, ∀ v ∈ s, ({u, v} : Finset E) ∪ {a, b} ∈ K.faces := fun u hu v hv =>
        K.down_closed hs (union_subset (by simp [insert_subset_iff, hu, hv]) hsub)
          ((insert_nonempty u _).mono subset_union_left)
      have hy' : insert y ({a, b} : Finset E) ∈ K.faces :=
        K.down_closed hs (insert_subset hy hsub) (insert_nonempty _ _)
      rw [hthrough x y hp (hsV hx) (hsV hy) (hf x hx y hy),
        hthrough y z hp (hsV hy) (hsV hz) (hf y hy z hz),
        hthrough x z hp (hsV hx) (hsV hz) (hf x hx z hz), (hpair y hy' (hsV hy) hp).1]
      ring
    · rw [hplain hsub x hx y hy, hplain hsub y hy z hz, hplain hsub x hx z hz]
      exact hχ s (hmem.2 (Or.inl ⟨hs, hsub⟩)) hsV x hx y hy z hz
  · beta_reduce
    rcases hmem.1 hs with ⟨hsK, hn⟩ | ⟨t, -, ht, rfl⟩
    · simp only [if_neg (hpv hsK x hx), if_neg (hpv hsK y hy), hplain hn x hx y hy, sub_self]
    rw [coe_insert, Set.insert_subset_iff] at hsV
    have hqab : q ∈ t ∪ {a, b} := mem_union_right _ (by simpa using hq)
    have hpp : χ p p = 0 := (hpair q (K.down_closed ht
      (insert_subset hqab subset_union_right) (insert_nonempty _ _)) (hqV hsV.1) hsV.1).2
    -- the moved points
    have hmove : ∀ u ∈ insert p t, let u' := if u = p then q else u
        u' ∈ V ∧ u' ∈ t ∪ {a, b} ∧ χ u' p = χ u p + if u = p then χ q p else 0 := by
      intro u hu
      by_cases e : u = p
      · subst e
        simp only [reduceIte]
        exact ⟨hqV hsV.1, hqab, by rw [hpp, zero_add]⟩
      · have hut : u ∈ t := (mem_insert.1 hu).resolve_left e
        simp only [if_neg e]
        exact ⟨hsV.2 hut, mem_union_left _ hut, (add_zero _).symm⟩
    obtain ⟨hxV, hx', ex⟩ := hmove x hx
    obtain ⟨hyV, hy', ey⟩ := hmove y hy
    rw [hthrough _ _ hsV.1 hxV hyV (K.down_closed ht (union_subset
        (insert_subset hx' (singleton_subset_iff.2 hy')) subset_union_right)
        ((insert_nonempty _ _).mono subset_union_left)), ex,
      (hpair _ (K.down_closed ht (insert_subset hy' subset_union_right) (insert_nonempty _ _))
        hyV hsV.1).1, ey]
    have hsV' : ↑(insert p t) ⊆ V := by simpa [Set.insert_subset_iff] using hsV
    have h₁ := hχ _ hs hsV' x hx p (mem_insert_self _ _) y hy
    have h₂ := hχ.symm hs hsV' hy (mem_insert_self p t)
    linarith

omit hqV in
/-- **Functions exact on a subdivided edge are exact on the old complex.** -/
theorem IsClosedOn.exact_of_split (hψ : IsClosedOn K V ψ)
    (hex : IsExactOn (K.splitEdge hab h0 h1) V fun x y =>
      ψ (if x = AffineMap.lineMap a b θ then q else x)
        (if y = AffineMap.lineMap a b θ then q else y)) : IsExactOn K V ψ := by
  obtain ⟨P, hP⟩ := hex
  have hpv : ∀ {s : Finset E}, s ∈ K.faces → ∀ x ∈ s, x ≠ AffineMap.lineMap a b θ :=
    fun hs x hx e => lineMap_notMem_of_edge_mem hab h0 h1 he hs (e ▸ hx)
  refine ⟨P, fun s hs hsV x hx y hy => ?_⟩
  by_cases hsub : {a, b} ⊆ s
  · have hp := hpV (hsV (hsub (mem_insert_self _ _)))
      (hsV (hsub (mem_insert_of_mem (mem_singleton_self _))))
    have hh : ∀ u ∈ s, ({AffineMap.lineMap a b θ, u} : Finset E) ∈
        (K.splitEdge hab h0 h1).faces ∧ ↑({AffineMap.lineMap a b θ, u} : Finset E) ⊆ V :=
      fun u hu => ⟨pair_mem_splitEdge hab h0 h1
        (K.down_closed hs (insert_subset hu hsub) (insert_nonempty _ _)),
        by simp [Set.insert_subset_iff, hp, hsV hu]⟩
    have hx' := hP _ (hh x hx).1 (hh x hx).2 x (by simp) (AffineMap.lineMap a b θ) (by simp)
    have hy' := hP _ (hh y hy).1 (hh y hy).2 (AffineMap.lineMap a b θ) (by simp) y (by simp)
    simp only [reduceIte, if_neg (hpv hs x hx), if_neg (hpv hs y hy)] at hx' hy'
    have := hψ s hs hsV x hx q (hsub (by simpa using hq)) y hy
    linarith
  · have := hP s ((mem_faces_splitEdge_iff hab h0 h1).2 (Or.inl ⟨hs, hsub⟩)) hsV x hx y hy
    simpa only [if_neg (hpv hs x hx), if_neg (hpv hs y hy)] using this

/-- **Joined complexes stay joined.** -/
theorem IsJoinedOn.splitEdge (h : IsJoinedOn K V) : IsJoinedOn (K.splitEdge hab h0 h1) V := by
  intro P hP x hx hxV y hy hyV
  set p := AffineMap.lineMap a b θ
  have hKP : ∀ s ∈ K.faces, ↑s ⊆ V → ∀ x ∈ s, ∀ y ∈ s, P x = P y := fun s hs hsV x hx y hy => by
    by_cases hsub : {a, b} ⊆ s
    · have hp := hpV (hsV (hsub (mem_insert_self _ _)))
        (hsV (hsub (mem_insert_of_mem (mem_singleton_self _))))
      have hh : ∀ u ∈ s, P p = P u := fun u hu =>
        hP _ (pair_mem_splitEdge hab h0 h1 (K.down_closed hs (insert_subset hu hsub)
          (insert_nonempty _ _))) (show ↑({p, u} : Finset E) ⊆ V by
            simp [Set.insert_subset_iff, hp, hsV hu]) p (mem_insert_self _ _) u (by simp)
      exact (hh x hx).symm.trans (hh y hy)
    · exact hP s ((mem_faces_splitEdge_iff hab h0 h1).2 (Or.inl ⟨hs, hsub⟩)) hsV x hx y hy
  have hto : ∀ z ∈ (K.splitEdge hab h0 h1).vertices, z ∈ V →
      ∃ z' ∈ K.vertices, z' ∈ V ∧ P z' = P z := fun z hz hzV => by
    rcases (mem_faces_splitEdge_iff hab h0 h1).1 hz with ⟨h, -⟩ | ⟨t, -, -, e⟩
    · exact ⟨z, h, hzV, rfl⟩
    obtain rfl : p = z := mem_singleton.1 (e ▸ mem_insert_self p t)
    have hqab : q ∈ ({a, b} : Finset E) := by simpa using hq
    refine ⟨q, K.down_closed he (singleton_subset_iff.2 hqab) (singleton_nonempty _),
      hqV hzV, ?_⟩
    exact hP _ (pair_mem_splitEdge hab h0 h1 (by rwa [insert_eq_of_mem hqab]))
      (show ↑({p, q} : Finset E) ⊆ V by simp [Set.insert_subset_iff, hzV, hqV hzV]) q (by simp)
      p (mem_insert_self _ _)
  obtain ⟨x', hx₁, hxV₁, ex⟩ := hto x hx hxV
  obtain ⟨y', hy₁, hyV₁, ey⟩ := hto y hy hyV
  rw [← ex, ← ey]
  exact h P hKP x' hx₁ hxV₁ y' hy₁ hyV₁

end Unsplit

open Classical in
/-- The map that sends the new point of a subdivided edge to one of its ends off `X`, if there is
one. -/
def endOff (X : Set E) (a b : E) (θ : ℝ) (x : E) : E :=
  if x = AffineMap.lineMap a b θ then if a ∈ X then b else a else x

/-- **Subdividing an edge keeps the classes off the polyhedron.** -/
theorem IsOffSubdivision.splitEdge {K₀ : SimplicialComplex ℝ E} {r : E → E}
    (h : IsOffSubdivision K₀ K r S X) (a b : E) (θ : ℝ) (hab : a ≠ b) (h0 : 0 < θ) (h1 : θ < 1)
    (he : ({a, b} : Finset E) ∈ K.faces) :
    IsOffSubdivision K₀ (K.splitEdge hab h0 h1) (r ∘ endOff X a b θ) S X := by
  classical
  obtain ⟨hS, hX, hrf, hrt, hup, hdown, hjoin⟩ := h
  set p := AffineMap.lineMap a b θ
  have hVp : p ∈ S \ X ↔ (a ∈ S ∧ b ∈ S) ∧ ¬(a ∈ X ∧ b ∈ X) := by
    rw [Set.mem_sdiff, lineMap_mem_iff hS hab h0 h1 he, lineMap_mem_iff hX hab h0 h1 he]
  have hpV : a ∈ S \ X → b ∈ S \ X → p ∈ S \ X := fun ha hb =>
    hVp.2 ⟨⟨ha.1, hb.1⟩, fun h => ha.2 h.1⟩
  refine ⟨hS.splitEdge hab h0 h1 he, hX.splitEdge hab h0 h1 he, ?_⟩
  set q := if a ∈ X then b else a with hqdef
  have hq : q = a ∨ q = b := by by_cases haX : a ∈ X <;> simp [q, haX]
  have hqV : p ∈ S \ X → q ∈ S \ X := fun hp => by
    obtain ⟨⟨haS, hbS⟩, hn⟩ := hVp.1 hp
    by_cases haX : a ∈ X
    · rw [hqdef, if_pos haX]; exact ⟨hbS, fun hbX => hn ⟨haX, hbX⟩⟩
    · rw [hqdef, if_neg haX]; exact ⟨haS, haX⟩
  rw [show endOff X a b θ = fun x => if x = p then q else x from funext fun x => by
    unfold endOff; split_ifs <;> simp_all [q]]
  set r₁ : E → E := fun x => if x = p then q else x
  have hnew : ∀ s ∈ (K.splitEdge hab h0 h1).faces, ∃ t ∈ K.faces, s.image r₁ ⊆ t ∧
      convexHull ℝ (s : Set E) ⊆ convexHull ℝ (t : Set E) ∧
      (↑s ⊆ S \ X → ↑(s.image r₁) ⊆ S \ X) := by
    intro s hs
    rcases (mem_faces_splitEdge_iff hab h0 h1).1 hs with ⟨hsK, -⟩ | ⟨t, -, ht, rfl⟩
    · have e : s.image r₁ = s := (image_congr fun x hx => if_neg fun e : x = p =>
        lineMap_notMem_of_edge_mem hab h0 h1 he hsK (e ▸ hx : p ∈ _)).trans image_id
      exact ⟨s, hsK, e.subset, subset_rfl, fun h => e.symm ▸ h⟩
    · have e : (insert p t).image r₁ = insert q t := by
        have et : t.image r₁ = t := (image_congr fun x hx => if_neg fun e : x = p =>
          lineMap_notMem_of_edge_mem hab h0 h1 he ht
            (mem_union_left _ (e ▸ hx : p ∈ t))).trans image_id
        rw [image_insert, show r₁ p = q from if_pos rfl, et]
      refine ⟨t ∪ {a, b}, ht, ?_, convexHull_min ?_ (convex_convexHull ℝ _), fun h => ?_⟩
      · rw [e]
        exact insert_subset (mem_union_right _ (by simpa using hq)) subset_union_left
      · rw [coe_insert, Set.insert_subset_iff]
        refine ⟨convexHull_mono (by simp [Set.insert_subset_iff]) (isInnerPoint_lineMap hab h0
          h1).mem_convexHull, fun x hx => subset_convexHull ℝ _ ?_⟩
        simp [Finset.mem_coe.1 hx]
      · rw [coe_insert, Set.insert_subset_iff] at h
        rw [e, coe_insert, Set.insert_subset_iff]
        exact ⟨hqV h.1, h.2⟩
  have hK' : ∀ s ∈ (K.splitEdge hab h0 h1).faces, ↑s ⊆ S \ X →
      s.image r₁ ∈ K.faces ∧ ↑(s.image r₁) ⊆ S \ X := fun s hs hsV => by
    obtain ⟨t, ht, hst, -, hV'⟩ := hnew s hs
    exact ⟨K.down_closed ht hst
      (((K.splitEdge hab h0 h1).nonempty_of_mem_faces hs).image _), hV' hsV⟩
  refine ⟨fun s hs hsV => ?_, fun s hs => ?_, fun χ hχ => ?_, fun ψ hψ hex => ?_,
    fun hj => IsJoinedOn.splitEdge hab h0 h1 he hpV hq hqV (hjoin hj)⟩
  · rw [← image_image]
    exact hrf _ (hK' s hs hsV).1 (hK' s hs hsV).2
  · obtain ⟨t, ht, hst, hconv, -⟩ := hnew s hs
    obtain ⟨t₀, ht₀, hconv₀, htt₀⟩ := hrt t ht
    exact ⟨t₀, ht₀, hconv.trans hconv₀,
      by rw [← image_image]; exact (image_subset_image hst).trans htt₀⟩
  · obtain ⟨ψ₁, hψ₁, h₁⟩ := hχ.exists_unsplit hab h0 h1 he hpV hq hqV
    obtain ⟨ψ, hψ, hψe⟩ := hup ψ₁ hψ₁
    refine ⟨ψ, hψ, (h₁.add (hψe.comp (g := r₁) fun s hs hsV =>
      ⟨_, (hK' s hs hsV).1, (hK' s hs hsV).2, subset_rfl⟩)).congr fun _ _ _ x _ y _ => ?_⟩
    simp only [Function.comp_apply, r₁, p]
    ring
  · refine hdown ψ hψ ?_
    exact IsClosedOn.exact_of_split hab h0 h1 he hpV hq
      (hψ.comp (g := r) fun u hu huV => ⟨_, (hrf u hu huV).1, (hrf u hu huV).2, subset_rfl⟩) hex

/-- **One map for all the polyhedra after a subdivision.** -/
theorem exists_map_splitEdge (K₀ K : SimplicialComplex ℝ E) (r : E → E) (X : Set E) (a b : E)
    (θ : ℝ) (hab : a ≠ b) (h0 : 0 < θ) (h1 : θ < 1) :
    ∃ r', ∀ S, IsOffSubdivision K₀ K r S X →
      IsOffSubdivision K₀ (K.splitEdge hab h0 h1) r' S X := by
  by_cases he : ({a, b} : Finset E) ∈ K.faces
  · exact ⟨_, fun S h => h.splitEdge a b θ hab h0 h1 he⟩
  have hno : ∀ {s : Finset E}, s ∈ K.faces → ¬{a, b} ⊆ s := fun hs hsub' =>
    he (K.down_closed hs hsub' (insert_nonempty _ _))
  refine ⟨r, fun S h => ?_⟩
  rwa [show K.splitEdge hab h0 h1 = K from SimplicialComplex.ext (Set.ext fun s =>
    (mem_faces_splitEdge_iff hab h0 h1).trans ⟨fun h => h.elim And.left
      fun ⟨t, _, ht, _⟩ => absurd subset_union_right (hno ht), fun hs => Or.inl ⟨hs, hno hs⟩⟩)]

end SimplicialCochain
