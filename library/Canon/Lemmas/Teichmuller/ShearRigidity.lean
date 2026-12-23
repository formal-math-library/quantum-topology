/-
Uniqueness of the developed ideal triangles of a hyperbolic structure with given shear
parameters, up to an isometry of the hyperbolic plane.
-/
import Canon.Lemmas.Teichmuller.FaceLifts
import Canon.Lemmas.Teichmuller.KleinFace

/-!
# The developed triangles are determined by the shear parameters

Let a surface with an ideal triangulation carry two developing maps, on the same connected
covering space, that send the lifted faces onto ideal triangles of the hyperbolic plane, two
lifted faces that meet along an edge going to two ideal triangles in the relative position
given by a positive number attached to the edge, the same number for the two maps.  Then one
Möbius transformation with matrix in `SL(2, ℝ)` carries the triangle developed from every lifted
face by the first map onto the triangle developed by the second: the family of the developed
triangles is unique up to an orientation-preserving isometry of the hyperbolic plane.

The proof has an algebraic step and a topological step.  A Möbius transformation that exchanges
the ideal triangles with vertices `-1, 0, ∞` and `0, x, ∞` is `z ↦ -x / z`; hence, if a
transformation carries the first developed triangle of a lifted face to the second, corner to
corner, the same transformation does so for every lifted face that meets this one along an edge.
In a connected covering space any two lifted faces are joined by a chain of lifted faces that
meet along edges: every point has a neighbourhood covered by the one or two lifted faces through
it, so the points all of whose lifted faces have a given property, passed on across the edges,
form an open and closed set.

## Main statements

* `Teichmuller.smul_eq_shearInversion_smul`: the transformation that exchanges the two
  triangles.
* `Teichmuller.IsFaceLift.eq_along_side`, `Teichmuller.IsFaceLift.eq_or_adjacent`: two lifted
  faces through a common point.
* `Teichmuller.exists_nhds_forall_isFaceLift`: the neighbourhoods covered by the lifted faces
  through a point.
* `Teichmuller.forall_isFaceLift_of_adjacent`: the lifted faces of a connected covering space
  are connected through the edges.
* `Teichmuller.exists_smul_smul_eq_of_developedFaces`: the developed triangles are unique up to a
  Möbius transformation.
-/

open UpperHalfPlane Topology Surface
open scoped MatrixGroups

namespace Teichmuller

/-! ### The transformation between two adjacent triangles -/

/-- A Möbius transformation that carries the standard ideal triangle into the ideal triangle with
vertices `0`, `x`, `∞`, and this triangle into the standard one, is `z ↦ -x / z`. -/
theorem smul_eq_shearInversion_smul {m : SL(2, ℝ)} {x : ℝ} (hx : 0 < x)
    (h1 : ∀ z ∈ standardTriangle, m • z ∈ shearedTriangle x)
    (h2 : ∀ z ∈ shearedTriangle x, m • z ∈ standardTriangle) (z : ℍ) :
    m • z = shearInversion x • z := by
  have hdet := sl2_det m
  -- the real part and the modulus of the image of the point `u + i v`
  have hre : ∀ (u v : ℝ) (hv : 0 < v), (m • (⟨⟨u, v⟩, hv⟩ : ℍ)).re *
      (m 1 0 ^ 2 * (u ^ 2 + v ^ 2) + 2 * m 1 0 * m 1 1 * u + m 1 1 ^ 2) =
      m 0 0 * m 1 0 * (u ^ 2 + v ^ 2) + (m 0 0 * m 1 1 + m 0 1 * m 1 0) * u + m 0 1 * m 1 1 := by
    intro u v hv
    have h := sl2_smul_re_mul m (⟨⟨u, v⟩, hv⟩ : ℍ)
    have e : Complex.normSq ((⟨⟨u, v⟩, hv⟩ : ℍ) : ℂ) = u ^ 2 + v ^ 2 := by
      rw [Complex.normSq_apply]
      show u * u + v * v = _
      ring
    rw [e] at h
    exact h
  have hns : ∀ (u v : ℝ) (hv : 0 < v), Complex.normSq ((m • (⟨⟨u, v⟩, hv⟩ : ℍ) : ℍ) : ℂ) *
      (m 1 0 ^ 2 * (u ^ 2 + v ^ 2) + 2 * m 1 0 * m 1 1 * u + m 1 1 ^ 2) =
      m 0 0 ^ 2 * (u ^ 2 + v ^ 2) + 2 * m 0 0 * m 0 1 * u + m 0 1 ^ 2 := by
    intro u v hv
    have h := sl2_smul_normSq_mul m (⟨⟨u, v⟩, hv⟩ : ℍ)
    have e : Complex.normSq ((⟨⟨u, v⟩, hv⟩ : ℍ) : ℂ) = u ^ 2 + v ^ 2 := by
      rw [Complex.normSq_apply]
      show u * u + v * v = _
      ring
    rw [e] at h
    exact h
  have hstd : ∀ (u v : ℝ) (hv : 0 < v), -1 ≤ u → u ≤ 0 → 0 ≤ u ^ 2 + v ^ 2 + u →
      (⟨⟨u, v⟩, hv⟩ : ℍ) ∈ standardTriangle := by
    intro u v hv a b c
    refine mem_standardTriangle_iff.2 ⟨a, b, ?_⟩
    rw [Complex.normSq_apply]
    show 0 ≤ u * u + v * v + u
    nlinarith
  -- the imaginary axis goes to itself
  have haxis : ∀ t : ℝ, 0 < t → m 0 0 * m 1 0 * t ^ 2 + m 0 1 * m 1 1 = 0 := by
    intro t ht
    have hs : (⟨⟨0, t⟩, ht⟩ : ℍ) ∈ standardTriangle :=
      hstd 0 t ht (by norm_num) le_rfl (by positivity)
    have hs' : (⟨⟨0, t⟩, ht⟩ : ℍ) ∈ shearedTriangle x := by
      refine (mem_shearedTriangle_iff hx).2 ⟨le_rfl, hx.le, ?_⟩
      show x * 0 ≤ _
      rw [mul_zero]
      exact Complex.normSq_nonneg _
    have a := ((mem_shearedTriangle_iff hx).1 (h1 _ hs)).1
    have b := (mem_standardTriangle_iff.1 (h2 _ hs')).2.1
    have h0 : (m • (⟨⟨0, t⟩, ht⟩ : ℍ)).re = 0 := le_antisymm b a
    have h := hre 0 t ht
    rw [h0] at h
    linarith
  have e1 := haxis 1 one_pos
  have e2 := haxis 2 two_pos
  have hac : m 0 0 * m 1 0 = 0 := by linarith
  have hbd : m 0 1 * m 1 1 = 0 := by linarith
  have hc : m 1 0 ≠ 0 := by
    intro hc
    rw [hc, mul_zero, sub_zero] at hdet
    have hd : m 1 1 ≠ 0 := fun h => by rw [h, mul_zero] at hdet; exact zero_ne_one hdet
    have hb : m 0 1 = 0 := (mul_eq_zero.1 hbd).resolve_right hd
    have hs : (⟨⟨-1 / 2, 1⟩, one_pos⟩ : ℍ) ∈ standardTriangle :=
      hstd _ _ _ (by norm_num) (by norm_num) (by norm_num)
    have a := ((mem_shearedTriangle_iff hx).1 (h1 _ hs)).1
    have h := hre (-1 / 2) 1 one_pos
    rw [hc, hb, hdet] at h
    have hd2 : 0 < m 1 1 ^ 2 := by positivity
    nlinarith
  have ha : m 0 0 = 0 := (mul_eq_zero.1 hac).resolve_right hc
  rw [ha, zero_mul, zero_sub] at hdet
  have hb : m 0 1 ≠ 0 := fun h => by rw [h, zero_mul, neg_zero] at hdet; exact zero_ne_one hdet
  have hd : m 1 1 = 0 := (mul_eq_zero.1 hbd).resolve_left hb
  have hb2 : 0 < m 0 1 ^ 2 := by positivity
  have hc2 : 0 < m 1 0 ^ 2 := by positivity
  have hbc2 : m 0 1 ^ 2 * m 1 0 ^ 2 = 1 := by nlinarith
  -- the image of the standard triangle is the triangle with vertices `0`, `(m 0 1) ^ 2`, `∞`
  have hle : x ≤ m 0 1 ^ 2 := by
    have hs : (⟨⟨-1, 1⟩, one_pos⟩ : ℍ) ∈ standardTriangle :=
      hstd _ _ _ le_rfl (by norm_num) (by norm_num)
    have a := ((mem_shearedTriangle_iff hx).1 (h1 _ hs)).2.2
    have h := hre (-1) 1 one_pos
    have h' := hns (-1) 1 one_pos
    rw [ha, hd] at h h'
    norm_num at h h'
    have hD : (0 : ℝ) ≤ m 1 0 ^ 2 * 2 := by positivity
    nlinarith [mul_le_mul_of_nonneg_right a hD]
  have hge : m 0 1 ^ 2 ≤ x := by
    by_contra hlt
    push Not at hlt
    have hs0 : 0 < (m 0 1 ^ 2 - x) / m 0 1 ^ 2 := div_pos (by linarith) hb2
    have hsc : (m 0 1 ^ 2 - x) / m 0 1 ^ 2 * m 0 1 ^ 2 = m 0 1 ^ 2 - x :=
      div_mul_cancel₀ _ hb2.ne'
    have hs1 : (m 0 1 ^ 2 - x) / m 0 1 ^ 2 < 1 := by
      rw [div_lt_one hb2]
      linarith
    generalize (m 0 1 ^ 2 - x) / m 0 1 ^ 2 = s at hs0 hsc hs1
    have hs : (⟨⟨-1, s⟩, hs0⟩ : ℍ) ∈ standardTriangle :=
      hstd _ _ _ le_rfl (by norm_num) (by nlinarith)
    have b := ((mem_shearedTriangle_iff hx).1 (h1 _ hs)).2.1
    have h := hre (-1) s hs0
    rw [ha, hd] at h
    norm_num at h
    have h4 : 1 ≤ x * (m 1 0 ^ 2 * (1 + s ^ 2)) := by
      have := mul_le_mul_of_nonneg_right b (by positivity : (0 : ℝ) ≤ m 1 0 ^ 2 * (1 + s ^ 2))
      linarith
    have h5 : m 0 1 ^ 2 ≤ x * (1 + s ^ 2) := by nlinarith
    nlinarith
  apply UpperHalfPlane.ext
  rw [sl2_smul_coe_of_antidiag m ha hd, shearInversion_smul_coe hx, le_antisymm hge hle]

/-! ### Normal forms at the three corners -/

/-- The rotation of the standard ideal triangle, repeated `j` times, turns a normal form at the
corner `k` into a normal form at the corner `k + j`. -/
theorem IsStandardFace.rotate_pow {c : idealTriangle → ℍ} {k : Fin 3} (h : IsStandardFace c k)
    (j : Fin 3) : IsStandardFace (fun y => standardRotation ^ (j : ℕ) • c y) (k + j) := by
  fin_cases j
  · simpa using h
  · simpa using h.rotate
  · have h2 := h.rotate.rotate
    have e : k + 1 + 1 = k + 2 := by
      rw [add_assoc]
      rfl
    rw [e] at h2
    simpa [pow_two, mul_smul] using h2

/-- If `g` carries the normal form of a face `d` at one corner to the normal form of a face `d'`
at the same corner, it does so at every corner. -/
theorem smul_smul_eq_of_isStandardFace {d d' : idealTriangle → ℍ} {g h₀ h₀' h h' : SL(2, ℝ)}
    {k₀ k : Fin 3} (a₀ : IsStandardFace (fun y => h₀ • d y) k₀)
    (a₀' : IsStandardFace (fun y => h₀' • d' y) k₀) (e : ∀ z : ℍ, h₀' • g • z = h₀ • z)
    (a : IsStandardFace (fun y => h • d y) k) (a' : IsStandardFace (fun y => h' • d' y) k)
    (z : ℍ) : h' • g • z = h • z := by
  obtain ⟨j, hj⟩ : ∃ j : Fin 3, k₀ + j = k := ⟨k - k₀, by abel⟩
  have b := a₀.rotate_pow j
  have b' := a₀'.rotate_pow j
  rw [hj] at b b'
  have e1 : ∀ w : ℍ, (standardRotation ^ (j : ℕ) * h₀) • w = h • w :=
    IsStandardFace.smul_eq_smul (d := d) (by simpa [mul_smul] using b) a
  have e2 : ∀ w : ℍ, (standardRotation ^ (j : ℕ) * h₀') • w = h' • w :=
    IsStandardFace.smul_eq_smul (d := d') (by simpa [mul_smul] using b') a'
  rw [← e2, ← e1, mul_smul, mul_smul, e]

/-- Let two faces `c₁`, `c₂` be developed on the two sides of a common geodesic with the shear
parameter `t`, read from either side: `h` puts `c₁` in normal form and `c₂` on the ideal
triangle with vertices `0`, `t`, `∞`, and `n` does the same with the two faces exchanged.  Then
`n` is `h` followed by `z ↦ -t / z`. -/
theorem smul_eq_shearInversion_smul_smul {c₁ c₂ : idealTriangle → ℍ} {t : ℝ} (ht : 0 < t)
    {k k' : Fin 3} {h n : SL(2, ℝ)} (a : IsStandardFace (fun y => h • c₁ y) k)
    (b : Set.range (fun y => h • c₂ y) = shearedTriangle t)
    (c : IsStandardFace (fun y => n • c₂ y) k')
    (d : Set.range (fun y => n • c₁ y) = shearedTriangle t) (z : ℍ) :
    n • z = shearInversion t • h • z := by
  have key : ∀ w : ℍ, (n * h⁻¹) • w = shearInversion t • w := by
    refine smul_eq_shearInversion_smul ht (fun w hw => ?_) (fun w hw => ?_)
    · rw [← a.2.1] at hw
      obtain ⟨y, rfl⟩ := hw
      rw [← d]
      exact ⟨y, by simp [mul_smul]⟩
    · rw [← b] at hw
      obtain ⟨y, rfl⟩ := hw
      rw [← c.2.1]
      exact ⟨y, by simp [mul_smul]⟩
  rw [← key, mul_smul, inv_smul_smul]

/-! ### Lifted faces through a common point -/

variable {S X F E : Type*} [TopologicalSpace S] [TopologicalSpace X]

/-- Two glued points of two sides are the points of these sides at parameters `t` and
`1 - t`. -/
theorem exists_sidePoint_eq (T : IdealTriangulation S F E) {f f' : F} {k k' : Fin 3}
    (hne : (f, k) ≠ (f', k')) (hs : T.side f k = T.side f' k') {y y' : idealTriangle}
    (hy : (y : Fin 3 → ℝ) (k + 2) = 0) (hy' : (y' : Fin 3 → ℝ) (k' + 2) = 0)
    (hyy : T.faceMap f y = T.faceMap f' y') :
    ∃ t : Set.Ioo (0 : ℝ) 1, y = sidePoint k t ∧ y' = sidePoint k' (flipParam t) := by
  have hp : T.IsSidePoint f k ((y : Fin 3 → ℝ) (k + 1)) (T.faceMap f y) := ⟨y, hy, rfl, rfl⟩
  have hp' : T.IsSidePoint f' k' ((y' : Fin 3 → ℝ) (k' + 1)) (T.faceMap f y) :=
    ⟨y', hy', rfl, hyy.symm⟩
  have ht := hp.pos_lt_one
  have hpar : (y' : Fin 3 → ℝ) (k' + 1) = 1 - (y : Fin 3 → ℝ) (k + 1) :=
    hp'.param_eq (hp.opposite hne hs)
  refine ⟨⟨_, ht.1, ht.2⟩, Subtype.ext (eq_sideAt y.2 hy), Subtype.ext ?_⟩
  rw [eq_sideAt y'.2 hy', hpar]
  rfl

/-- Two lifts of the faces next to an edge that agree at one point of the edge agree at all the
pairs of glued points of the two sides. -/
theorem IsFaceLift.eq_along_side {T : IdealTriangulation S F E} {π : X → S}
    (hπ : IsCoveringMap π) {f f' : F} {k k' : Fin 3} (hne : (f, k) ≠ (f', k'))
    (hs : T.side f k = T.side f' k') {J J' : idealTriangle → X} (hJ : IsFaceLift T π f J)
    (hJ' : IsFaceLift T π f' J') {y₀ y₀' : idealTriangle}
    (h0 : (y₀ : Fin 3 → ℝ) (k + 2) = 0) (h0' : (y₀' : Fin 3 → ℝ) (k' + 2) = 0)
    (h00 : J y₀ = J' y₀') (y y' : idealTriangle) (hy : (y : Fin 3 → ℝ) (k + 2) = 0)
    (hy' : (y' : Fin 3 → ℝ) (k' + 2) = 0) (hyy : T.faceMap f y = T.faceMap f' y') :
    J y = J' y' := by
  have hglue : ∀ t : Set.Ioo (0 : ℝ) 1,
      T.faceMap f (sidePoint k t) = T.faceMap f' (sidePoint k' (flipParam t)) := fun t =>
    ((T.isSidePoint_faceMap_sideAt f k t.2.1 t.2.2).opposite hne hs).eq
      (T.isSidePoint_faceMap_sideAt f' k' (flipParam t).2.1 (flipParam t).2.2)
  have h00' : T.faceMap f y₀ = T.faceMap f' y₀' := by rw [← hJ.2, ← hJ'.2, h00]
  obtain ⟨t₀, rfl, rfl⟩ := exists_sidePoint_eq T hne hs h0 h0' h00'
  obtain ⟨t, rfl, rfl⟩ := exists_sidePoint_eq T hne hs hy hy' hyy
  have : PreconnectedSpace (Set.Ioo (0 : ℝ) 1) := Subtype.preconnectedSpace isPreconnected_Ioo
  have hAB : (fun t => J (sidePoint k t)) = fun t => J' (sidePoint k' (flipParam t)) :=
    hπ.eq_of_comp_eq (hJ.1.comp (continuous_sidePoint k))
      (hJ'.1.comp ((continuous_sidePoint k').comp continuous_flipParam))
      (funext fun t => by simp [hJ.2, hJ'.2, hglue]) t₀ h00
  exact congrFun hAB t

/-- Two lifted faces through a common point are the same lifted face, or lifts of the two faces
next to an edge that agree along this edge. -/
theorem IsFaceLift.eq_or_adjacent {T : IdealTriangulation S F E} {π : X → S}
    (hπ : IsCoveringMap π) {f₁ f₂ : F} {J₁ J₂ : idealTriangle → X} (h₁ : IsFaceLift T π f₁ J₁)
    (h₂ : IsFaceLift T π f₂ J₂) {y₁ y₂ : idealTriangle} (h : J₁ y₁ = J₂ y₂) :
    J₁ = J₂ ∨ ∃ k k' : Fin 3, (f₁, k) ≠ (f₂, k') ∧ T.side f₁ k = T.side f₂ k' ∧
      ∀ y y' : idealTriangle, (y : Fin 3 → ℝ) (k + 2) = 0 → (y' : Fin 3 → ℝ) (k' + 2) = 0 →
        T.faceMap f₁ y = T.faceMap f₂ y' → J₁ y = J₂ y' := by
  have hface : T.faceMap f₁ y₁ = T.faceMap f₂ y₂ := by rw [← h₁.2, ← h₂.2, h]
  rcases T.faceMap_eq_faceMap_iff.1 hface with ⟨rfl, rfl⟩ | ⟨k, l, hne, hs, hy, hy', -, -⟩
  · exact Or.inl (hπ.eq_of_comp_eq h₁.1 h₂.1 (funext fun y => by simp [h₁.2, h₂.2]) y₁ h)
  · exact Or.inr ⟨k, l, hne, hs, IsFaceLift.eq_along_side hπ hne hs h₁ h₂ hy hy' h⟩

/-! ### Neighbourhoods in the covering space -/

/-- Let `C₁` and `C₂` be open subsets of the triangle, and `J₁`, `J₂` two lifted faces, such that
a point of the surface below `J₁ '' C₁` or `J₂ '' C₂` is the image of the points of `C₁` and
`C₂` only, and the two lifts agree at such points.  Then `J₁ '' C₁ ∪ J₂ '' C₂` is open in the
covering space. -/
theorem isOpen_image_union {T : IdealTriangulation S F E} {π : X → S} (hπ : IsCoveringMap π)
    {f₁ f₂ : F} {J₁ J₂ : idealTriangle → X} (hJ₁ : IsFaceLift T π f₁ J₁)
    (hJ₂ : IsFaceLift T π f₂ J₂) {C₁ C₂ : Set idealTriangle} (hC₁ : IsOpen C₁) (hC₂ : IsOpen C₂)
    (sat₁ : ∀ z ∈ C₁, ∀ (g : F) (x : idealTriangle), T.faceMap f₁ z = T.faceMap g x →
      (g = f₁ ∧ x ∈ C₁ ∧ J₁ x = J₁ z) ∨ (g = f₂ ∧ x ∈ C₂ ∧ J₂ x = J₁ z))
    (sat₂ : ∀ z ∈ C₂, ∀ (g : F) (x : idealTriangle), T.faceMap f₂ z = T.faceMap g x →
      (g = f₁ ∧ x ∈ C₁ ∧ J₁ x = J₂ z) ∨ (g = f₂ ∧ x ∈ C₂ ∧ J₂ x = J₂ z)) :
    IsOpen (J₁ '' C₁ ∪ J₂ '' C₂) := by
  rw [isOpen_iff_mem_nhds]
  intro q hq
  obtain ⟨e, hqe, rfl⟩ := hπ.isLocalHomeomorph q
  -- the part of the surface below the points of the two images that lie in the sheet of `q`
  set V : Set S := {s | (∃ z ∈ C₁, J₁ z ∈ e.source ∧ T.faceMap f₁ z = s) ∨
    ∃ z ∈ C₂, J₂ z ∈ e.source ∧ T.faceMap f₂ z = s} with hV
  have hVopen : IsOpen V := by
    rw [T.isOpen_iff_faceMap]
    intro g
    have e1 : {x : idealTriangle | T.faceMap g x ∈ V} =
        {x | g = f₁ ∧ x ∈ C₁ ∧ J₁ x ∈ e.source} ∪ {x | g = f₂ ∧ x ∈ C₂ ∧ J₂ x ∈ e.source} := by
      ext x
      constructor
      · rintro (⟨z, hz, hze, hzx⟩ | ⟨z, hz, hze, hzx⟩)
        · rcases sat₁ z hz g x hzx with ⟨rfl, hx, hJ⟩ | ⟨rfl, hx, hJ⟩
          · exact Or.inl ⟨rfl, hx, hJ ▸ hze⟩
          · exact Or.inr ⟨rfl, hx, hJ ▸ hze⟩
        · rcases sat₂ z hz g x hzx with ⟨rfl, hx, hJ⟩ | ⟨rfl, hx, hJ⟩
          · exact Or.inl ⟨rfl, hx, hJ ▸ hze⟩
          · exact Or.inr ⟨rfl, hx, hJ ▸ hze⟩
      · rintro (⟨rfl, hx, hxe⟩ | ⟨rfl, hx, hxe⟩)
        · exact Or.inl ⟨x, hx, hxe, rfl⟩
        · exact Or.inr ⟨x, hx, hxe, rfl⟩
    rw [e1]
    exact (isOpen_const.inter (hC₁.inter (e.open_source.preimage hJ₁.1))).union
      (isOpen_const.inter (hC₂.inter (e.open_source.preimage hJ₂.1)))
  have hO : IsOpen (e.source ∩ e ⁻¹' V) := e.open_source.inter (hVopen.preimage hπ.continuous)
  have hqO : q ∈ e.source ∩ e ⁻¹' V := by
    refine ⟨hqe, ?_⟩
    rcases hq with ⟨z, hz, rfl⟩ | ⟨z, hz, rfl⟩
    · exact Or.inl ⟨z, hz, hqe, (hJ₁.2 z).symm⟩
    · exact Or.inr ⟨z, hz, hqe, (hJ₂.2 z).symm⟩
  refine Filter.mem_of_superset (hO.mem_nhds hqO) ?_
  rintro w ⟨hwe, ⟨z, hz, hze, hzw⟩ | ⟨z, hz, hze, hzw⟩⟩
  · exact Or.inl ⟨z, hz, e.injOn hze hwe ((hJ₁.2 z).trans hzw)⟩
  · exact Or.inr ⟨z, hz, e.injOn hze hwe ((hJ₂.2 z).trans hzw)⟩

/-- Every point of the covering space has a neighbourhood all of whose points lie on lifted
faces through this point: the interior of a lifted face, or the points near a lifted side in
the one or two lifted faces that contain it. -/
theorem exists_nhds_forall_isFaceLift (T : IdealTriangulation S F E) {π : X → S}
    (hπ : IsCoveringMap π) (p : X) :
    ∃ N ∈ 𝓝 p, ∀ q ∈ N, ∃ (f : F) (J : idealTriangle → X) (y z : idealTriangle),
      IsFaceLift T π f J ∧ J y = p ∧ J z = q := by
  obtain ⟨f, y, hy⟩ := T.exists_faceMap_eq (π p)
  obtain ⟨J, hJ, hJy⟩ := exists_isFaceLift T hπ f y hy.symm
  by_cases hpos : ∀ i, 0 < (y : Fin 3 → ℝ) i
  · -- a point of the interior of a face
    have hC : IsOpen {x : idealTriangle | ∀ i, 0 < (x : Fin 3 → ℝ) i} := by
      simp only [Set.ofPred_forall]
      exact isOpen_iInter_of_finite fun i =>
        isOpen_lt continuous_const ((continuous_apply i).comp continuous_subtype_val)
    have sat : ∀ z ∈ {x : idealTriangle | ∀ i, 0 < (x : Fin 3 → ℝ) i}, ∀ (g : F)
        (x : idealTriangle), T.faceMap f z = T.faceMap g x →
        (g = f ∧ x ∈ {x : idealTriangle | ∀ i, 0 < (x : Fin 3 → ℝ) i} ∧ J x = J z) ∨
          (g = f ∧ x ∈ {x : idealTriangle | ∀ i, 0 < (x : Fin 3 → ℝ) i} ∧ J x = J z) := by
      intro z hz g x h
      obtain ⟨rfl, rfl⟩ := T.eq_of_faceMap_eq_of_pos hz h
      exact Or.inl ⟨rfl, hz, rfl⟩
    refine ⟨_, (isOpen_image_union hπ hJ hJ hC hC sat sat).mem_nhds
      (Or.inl ⟨y, hpos, hJy⟩), ?_⟩
    rintro q (⟨z, -, rfl⟩ | ⟨z, -, rfl⟩) <;> exact ⟨f, J, y, z, hJ, hJy, rfl⟩
  · push Not at hpos
    obtain ⟨i, hi⟩ := hpos
    have hi0 : (y : Fin 3 → ℝ) i = 0 := le_antisymm hi (idealTriangle_nonneg y.2 i)
    obtain ⟨k, hk⟩ := exists_side_of_eq_zero hi0
    by_cases hb : ∃ (f' : F) (k' : Fin 3), (f, k) ≠ (f', k') ∧ T.side f k = T.side f' k'
    · -- a point of an interior edge
      obtain ⟨f', k', hne, hs⟩ := hb
      have hp : T.IsSidePoint f k ((y : Fin 3 → ℝ) (k + 1)) (T.faceMap f y) := ⟨y, hk, rfl, rfl⟩
      obtain ⟨y', hk', -, hyy'⟩ := hp.opposite hne hs
      obtain ⟨J', hJ', hJy'⟩ := exists_isFaceLift T hπ f' y' (e := p) (by rw [hyy', hy])
      have hagree := IsFaceLift.eq_along_side hπ hne hs hJ hJ' hk hk' (hJy.trans hJy'.symm)
      have sat₁ : ∀ z ∈ {x : idealTriangle | NearSide x k}, ∀ (g : F) (x : idealTriangle),
          T.faceMap f z = T.faceMap g x →
          (g = f ∧ x ∈ {x : idealTriangle | NearSide x k} ∧ J x = J z) ∨
            (g = f' ∧ x ∈ {x : idealTriangle | NearSide x k'} ∧ J' x = J z) := by
        intro z hz g x h
        rcases T.faceMap_eq_faceMap_iff.1 h with ⟨rfl, rfl⟩ | ⟨j, l, hne', hs', hzj, hxl, -, -⟩
        · exact Or.inl ⟨rfl, hz, rfl⟩
        · obtain rfl : j = k := (nearSide_of_side z.2 hzj).unique hz
          rcases T.side_le_two (g, l) (f, j) (f', k') hs'.symm hs with h1 | h1 | h1
          · exact absurd h1.symm hne'
          · exact absurd h1 hne
          · obtain ⟨rfl, rfl⟩ := Prod.mk.injEq .. ▸ h1
            exact Or.inr ⟨rfl, nearSide_of_side x.2 hxl, (hagree z x hzj hxl h).symm⟩
      have sat₂ : ∀ z ∈ {x : idealTriangle | NearSide x k'}, ∀ (g : F) (x : idealTriangle),
          T.faceMap f' z = T.faceMap g x →
          (g = f ∧ x ∈ {x : idealTriangle | NearSide x k} ∧ J x = J' z) ∨
            (g = f' ∧ x ∈ {x : idealTriangle | NearSide x k'} ∧ J' x = J' z) := by
        intro z hz g x h
        rcases T.faceMap_eq_faceMap_iff.1 h with ⟨rfl, rfl⟩ | ⟨j, l, hne', hs', hzj, hxl, -, -⟩
        · exact Or.inr ⟨rfl, hz, rfl⟩
        · obtain rfl : j = k' := (nearSide_of_side z.2 hzj).unique hz
          rcases T.side_le_two (g, l) (f', j) (f, k) hs'.symm hs.symm with h1 | h1 | h1
          · exact absurd h1.symm hne'
          · exact absurd h1.symm hne
          · obtain ⟨rfl, rfl⟩ := Prod.mk.injEq .. ▸ h1
            exact Or.inl ⟨rfl, nearSide_of_side x.2 hxl, hagree x z hxl hzj h.symm⟩
      refine ⟨_, (isOpen_image_union hπ hJ hJ' (IdealRealization.isOpen_nearSide k)
        (IdealRealization.isOpen_nearSide k') sat₁ sat₂).mem_nhds
          (Or.inl ⟨y, nearSide_of_side y.2 hk, hJy⟩), ?_⟩
      rintro q (⟨z, -, rfl⟩ | ⟨z, -, rfl⟩)
      · exact ⟨f, J, y, z, hJ, hJy, rfl⟩
      · exact ⟨f', J', y', z, hJ', hJy', rfl⟩
    · -- a point of a boundary edge
      push Not at hb
      have sat : ∀ z ∈ {x : idealTriangle | NearSide x k}, ∀ (g : F) (x : idealTriangle),
          T.faceMap f z = T.faceMap g x →
          (g = f ∧ x ∈ {x : idealTriangle | NearSide x k} ∧ J x = J z) ∨
            (g = f ∧ x ∈ {x : idealTriangle | NearSide x k} ∧ J x = J z) := by
        intro z hz g x h
        rcases T.faceMap_eq_faceMap_iff.1 h with ⟨rfl, rfl⟩ | ⟨j, l, hne', hs', hzj, -, -, -⟩
        · exact Or.inl ⟨rfl, hz, rfl⟩
        · obtain rfl : j = k := (nearSide_of_side z.2 hzj).unique hz
          exact absurd hs' (hb g l hne')
      refine ⟨_, (isOpen_image_union hπ hJ hJ (IdealRealization.isOpen_nearSide k)
        (IdealRealization.isOpen_nearSide k) sat sat).mem_nhds
          (Or.inl ⟨y, nearSide_of_side y.2 hk, hJy⟩), ?_⟩
      rintro q (⟨z, -, rfl⟩ | ⟨z, -, rfl⟩) <;> exact ⟨f, J, y, z, hJ, hJy, rfl⟩

/-! ### The lifted faces of a connected covering space -/

/-- **The lifted faces of a connected covering space are connected through the edges.**  A
property of the lifted faces that passes from a lifted face to the lifted faces that meet it
along an edge, and holds for one lifted face, holds for all of them. -/
theorem forall_isFaceLift_of_adjacent [PreconnectedSpace X] (T : IdealTriangulation S F E)
    {π : X → S} (hπ : IsCoveringMap π) {P : (idealTriangle → X) → Prop}
    (hP : ∀ (f f' : F) (k k' : Fin 3), (f, k) ≠ (f', k') → T.side f k = T.side f' k' →
      ∀ J J' : idealTriangle → X, IsFaceLift T π f J → IsFaceLift T π f' J' →
        (∀ y y' : idealTriangle, (y : Fin 3 → ℝ) (k + 2) = 0 → (y' : Fin 3 → ℝ) (k' + 2) = 0 →
          T.faceMap f y = T.faceMap f' y' → J y = J' y') → P J → P J')
    {f₀ : F} {J₀ : idealTriangle → X} (h₀ : IsFaceLift T π f₀ J₀) (hP₀ : P J₀) {f : F}
    {J : idealTriangle → X} (hJ : IsFaceLift T π f J) : P J := by
  -- the property passes between two lifted faces through a common point
  have step : ∀ {f₁ f₂ : F} {J₁ J₂ : idealTriangle → X}, IsFaceLift T π f₁ J₁ →
      IsFaceLift T π f₂ J₂ → (∃ y₁ y₂, J₁ y₁ = J₂ y₂) → P J₁ → P J₂ := by
    rintro f₁ f₂ J₁ J₂ h₁ h₂ ⟨y₁, y₂, h⟩ hP₁
    rcases IsFaceLift.eq_or_adjacent hπ h₁ h₂ h with rfl | ⟨k, k', hne, hs, hag⟩
    · exact hP₁
    · exact hP f₁ f₂ k k' hne hs J₁ J₂ h₁ h₂ hag hP₁
  -- the points all of whose lifted faces have the property form an open and closed set
  set A : Set X := {p | ∀ (f : F) (J : idealTriangle → X), IsFaceLift T π f J →
    p ∈ Set.range J → P J} with hA
  have hloc : ∀ p : X, ∃ N ∈ 𝓝 p, ∀ q ∈ N, (p ∈ A ↔ q ∈ A) := by
    intro p
    obtain ⟨N, hN, h⟩ := exists_nhds_forall_isFaceLift T hπ p
    refine ⟨N, hN, fun q hq => ?_⟩
    obtain ⟨f₁, J₁, y, z, hJ₁, rfl, rfl⟩ := h q hq
    constructor
    · rintro hp f₂ J₂ hJ₂ ⟨y₂, hy₂⟩
      exact step hJ₁ hJ₂ ⟨z, y₂, hy₂.symm⟩ (hp f₁ J₁ hJ₁ ⟨y, rfl⟩)
    · rintro hq' f₂ J₂ hJ₂ ⟨y₂, hy₂⟩
      exact step hJ₁ hJ₂ ⟨y, y₂, hy₂.symm⟩ (hq' f₁ J₁ hJ₁ ⟨z, rfl⟩)
  have hclopen : IsClopen A := by
    constructor
    · rw [← isOpen_compl_iff, isOpen_iff_mem_nhds]
      intro p hp
      obtain ⟨N, hN, h⟩ := hloc p
      exact Filter.mem_of_superset hN fun q hq hqA => hp ((h q hq).2 hqA)
    · rw [isOpen_iff_mem_nhds]
      intro p hp
      obtain ⟨N, hN, h⟩ := hloc p
      exact Filter.mem_of_superset hN fun q hq => (h q hq).1 hp
  obtain ⟨y₀, hy₀⟩ := isConnected_idealTriangle.nonempty
  have hne : A.Nonempty := ⟨J₀ ⟨y₀, hy₀⟩, fun f₁ J₁ hJ₁ ⟨y₁, hy₁⟩ =>
    step h₀ hJ₁ ⟨⟨y₀, hy₀⟩, y₁, hy₁.symm⟩ hP₀⟩
  have hmem : J ⟨y₀, hy₀⟩ ∈ A := by
    rw [hclopen.eq_univ hne]
    exact Set.mem_univ _
  exact hmem f J hJ ⟨_, rfl⟩

/-! ### Uniqueness of the developed triangles -/

/-- **The developed triangles are unique up to an isometry of the hyperbolic plane.**  Let two
developing maps on a connected covering space of a surface satisfy the two conditions on the
lifted faces that define the shear parameters, with the same positive numbers `x`.  Then there
is a Möbius transformation `g` with matrix in `SL(2, ℝ)` that carries the triangle developed
from every lifted face by the first map to the triangle developed from it by the second map,
corner to corner: `g` followed by a transformation that puts the second triangle in normal form
is the transformation that puts the first triangle in the same normal form. -/
theorem exists_smul_smul_eq_of_developedFaces [PreconnectedSpace X]
    {T : IdealTriangulation S F E} {π : X → S} (hπ : IsCoveringMap π) {dev dev' : X → ℍ}
    {x : E → ℝ} (hx : ∀ e, 0 < x e)
    (h1 : ∀ (f : F) (J : idealTriangle → X), IsFaceLift T π f J →
      ∃ g : SL(2, ℝ), IsStandardFace (fun y => g • dev (J y)) 0)
    (h2 : ∀ (f f' : F) (k k' : Fin 3), (f, k) ≠ (f', k') → T.side f k = T.side f' k' →
      ∀ J J' : idealTriangle → X, IsFaceLift T π f J → IsFaceLift T π f' J' →
        (∀ y y' : idealTriangle, (y : Fin 3 → ℝ) (k + 2) = 0 → (y' : Fin 3 → ℝ) (k' + 2) = 0 →
          T.faceMap f y = T.faceMap f' y' → J y = J' y') →
        ∃ g : SL(2, ℝ), IsStandardFace (fun y => g • dev (J y)) k ∧
          Set.range (fun y => g • dev (J' y)) = shearedTriangle (x (T.side f k)))
    (h1' : ∀ (f : F) (J : idealTriangle → X), IsFaceLift T π f J →
      ∃ g : SL(2, ℝ), IsStandardFace (fun y => g • dev' (J y)) 0)
    (h2' : ∀ (f f' : F) (k k' : Fin 3), (f, k) ≠ (f', k') → T.side f k = T.side f' k' →
      ∀ J J' : idealTriangle → X, IsFaceLift T π f J → IsFaceLift T π f' J' →
        (∀ y y' : idealTriangle, (y : Fin 3 → ℝ) (k + 2) = 0 → (y' : Fin 3 → ℝ) (k' + 2) = 0 →
          T.faceMap f y = T.faceMap f' y' → J y = J' y') →
        ∃ g : SL(2, ℝ), IsStandardFace (fun y => g • dev' (J y)) k ∧
          Set.range (fun y => g • dev' (J' y)) = shearedTriangle (x (T.side f k))) :
    ∃ g : SL(2, ℝ), ∀ (f : F) (J : idealTriangle → X), IsFaceLift T π f J →
      ∀ (k : Fin 3) (h h' : SL(2, ℝ)), IsStandardFace (fun y => h • dev (J y)) k →
        IsStandardFace (fun y => h' • dev' (J y)) k → ∀ z : ℍ, h' • g • z = h • z := by
  by_cases hF : ∃ (f₀ : F) (J₀ : idealTriangle → X), IsFaceLift T π f₀ J₀
  · obtain ⟨f₀, J₀, hJ₀⟩ := hF
    obtain ⟨h₀, a₀⟩ := h1 f₀ J₀ hJ₀
    obtain ⟨h₀', a₀'⟩ := h1' f₀ J₀ hJ₀
    refine ⟨h₀'⁻¹ * h₀, ?_⟩
    have hadj : ∀ (f f' : F) (k k' : Fin 3), (f, k) ≠ (f', k') → T.side f k = T.side f' k' →
        ∀ J J' : idealTriangle → X, IsFaceLift T π f J → IsFaceLift T π f' J' →
        (∀ y y' : idealTriangle, (y : Fin 3 → ℝ) (k + 2) = 0 → (y' : Fin 3 → ℝ) (k' + 2) = 0 →
          T.faceMap f y = T.faceMap f' y' → J y = J' y') →
        (∃ (k : Fin 3) (h h' : SL(2, ℝ)), IsStandardFace (fun y => h • dev (J y)) k ∧
          IsStandardFace (fun y => h' • dev' (J y)) k ∧
          ∀ z : ℍ, h' • (h₀'⁻¹ * h₀) • z = h • z) →
        ∃ (k : Fin 3) (h h' : SL(2, ℝ)), IsStandardFace (fun y => h • dev (J' y)) k ∧
          IsStandardFace (fun y => h' • dev' (J' y)) k ∧
          ∀ z : ℍ, h' • (h₀'⁻¹ * h₀) • z = h • z := by
      rintro f f' k k' hne hs J J' hJ hJ' hag ⟨k₁, m, m', b, b', e⟩
      obtain ⟨h, a, r⟩ := h2 f f' k k' hne hs J J' hJ hJ' hag
      obtain ⟨h', a', r'⟩ := h2' f f' k k' hne hs J J' hJ hJ' hag
      have hag' : ∀ y y' : idealTriangle, (y : Fin 3 → ℝ) (k' + 2) = 0 →
          (y' : Fin 3 → ℝ) (k + 2) = 0 → T.faceMap f' y = T.faceMap f y' → J' y = J y' :=
        fun y y' hy hy' hyy => (hag y' y hy' hy hyy.symm).symm
      obtain ⟨n, c, d⟩ := h2 f' f k' k (Ne.symm hne) hs.symm J' J hJ' hJ hag'
      obtain ⟨n', c', d'⟩ := h2' f' f k' k (Ne.symm hne) hs.symm J' J hJ' hJ hag'
      rw [← hs] at d d'
      have e' : ∀ z : ℍ, h' • (h₀'⁻¹ * h₀) • z = h • z :=
        smul_smul_eq_of_isStandardFace b b' e a a'
      refine ⟨k', n, n', c, c', fun z => ?_⟩
      rw [smul_eq_shearInversion_smul_smul (hx _) a' r' c' d',
        smul_eq_shearInversion_smul_smul (hx _) a r c d, e']
    intro f J hJ k h h' a a' z
    obtain ⟨k₁, m, m', b, b', e⟩ := forall_isFaceLift_of_adjacent T hπ hadj hJ₀
      ⟨0, h₀, h₀', a₀, a₀', fun z => by rw [mul_smul, smul_inv_smul]⟩ hJ
    exact smul_smul_eq_of_isStandardFace b b' e a a' z
  · exact ⟨1, fun f J hJ => absurd ⟨f, J, hJ⟩ hF⟩

end Teichmuller
