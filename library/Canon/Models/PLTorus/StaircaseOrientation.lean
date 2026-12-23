import Canon.Models.PLTorus.Header

open Geometry Geometry.SimplicialComplex

noncomputable section

namespace PLTorusModel

/-- The sign of the listing `(0, p, q)`: `1` if `q` follows `p` on the counterclockwise hexagon
around `0`, `-1` if `p` follows `q`, `0` otherwise. -/
def hexSign (p q : Vtx) : ℤ :=
  if ∃ k, hexagon 0 k = p ∧ hexagon 0 (k + 1) = q then 1
  else if ∃ k, hexagon 0 k = q ∧ hexagon 0 (k + 1) = p then -1 else 0

/-- The sign of a listing `g` of three vertices: `hexSign (g 1 - g 0) (g 2 - g 0)`. -/
def vSign (g : Fin 3 → Vtx) : ℤ := hexSign (g 1 - g 0) (g 2 - g 0)

/-- The sign is nonzero exactly on the listings of triangles of the table. -/
theorem vSign_ne_zero_iff : ∀ g : Fin 3 → Vtx,
    vSign g ≠ 0 ↔ Function.Injective g ∧ Finset.univ.image g ∈ faceTable := by
  decide +kernel

/-- The sign takes the values `0`, `1`, `-1`. -/
theorem vSign_trichotomy : ∀ g : Fin 3 → Vtx, vSign g = 0 ∨ vSign g = 1 ∨ vSign g = -1 := by
  decide +kernel

/-- A transposition of the listing changes the sign. -/
theorem vSign_swap : ∀ x y : Fin 3, x ≠ y → ∀ g : Fin 3 → Vtx,
    vSign (g ∘ Equiv.swap x y) = -vSign g := by
  decide +kernel

/-- Two triangles `a * τ`, `b * τ` on the same ordered edge `τ` have opposite signs. -/
theorem vSign_opposite : ∀ (a b : Vtx) (h : Fin 2 → Vtx), a ≠ b →
    vSign (Fin.cons a h : Fin 3 → Vtx) ≠ 0 → vSign (Fin.cons b h : Fin 3 → Vtx) ≠ 0 →
    vSign (Fin.cons a h : Fin 3 → Vtx) = -vSign (Fin.cons b h : Fin 3 → Vtx) := by
  decide +kernel

/-- The lower triangles `(v, v + (1, 0), v + (1, 1))` and the upper triangles
`(v, v + (1, 1), v + (0, 1))` are positive. -/
theorem vSign_staircase : ∀ v : Vtx, vSign ![v, (v.1 + 1, v.2), (v.1 + 1, v.2 + 1)] = 1 ∧
    vSign ![v, (v.1 + 1, v.2 + 1), (v.1, v.2 + 1)] = 1 := by
  decide +kernel

/-- The sign is alternating: `vSign (g ∘ σ) = sign σ * vSign g`. -/
theorem vSign_comp_perm (σ : Equiv.Perm (Fin 3)) (g : Fin 3 → Vtx) :
    vSign (g ∘ σ) = (Equiv.Perm.sign σ : ℤ) * vSign g := by
  induction σ using Equiv.Perm.swap_induction_on generalizing g with
  | one => rw [Equiv.Perm.sign_one, Units.val_one, one_mul]; rfl
  | swap_mul σ x y hxy ih =>
    rw [Equiv.Perm.sign_mul, Equiv.Perm.sign_swap hxy, Units.val_mul, Units.val_neg,
      Units.val_one, neg_one_mul, neg_mul_comm, ← vSign_swap x y hxy g, ← ih]
    rfl

/-- The vertices `vtx v` are distinct basis vectors (by orthonormality; named apart from the
complex file's `vtx_injective`, so that the two files can be imported together). -/
theorem vtx_injective_orthonormal : Function.Injective vtx :=
  (EuclideanSpace.orthonormal_single (𝕜 := ℝ) (ι := Fin 9)).linearIndependent.injective.comp
    finProdFinEquiv.injective

open scoped Classical in
/-- The sign of a listing `f` in `ℝ⁹`: the sign of the table listing `g` with `f = vtx ∘ g`, and
`0` if there is none. -/
def orientSign (f : Fin 3 → E9) : ℤ :=
  if h : ∃ g : Fin 3 → Vtx, vtx ∘ g = f then vSign h.choose else 0

/-- On a listing of table vertices the sign is the table's sign. -/
theorem orientSign_vtx (g : Fin 3 → Vtx) : orientSign (vtx ∘ g) = vSign g := by
  have h : ∃ g' : Fin 3 → Vtx, vtx ∘ g' = vtx ∘ g := ⟨g, rfl⟩
  rw [orientSign, dif_pos h, vtx_injective_orthonormal.comp_left h.choose_spec]

/-- Off the listings of table vertices the sign is `0`. -/
theorem orientSign_eq_zero {f : Fin 3 → E9} (h : ¬ ∃ g : Fin 3 → Vtx, vtx ∘ g = f) :
    orientSign f = 0 := by
  rw [orientSign, dif_neg h]

open scoped Classical in
/-- In a staircase complex, the ordered triangles are the images of the table's ordered
triangles. -/
theorem isOrderedFace_iff {K : SimplicialComplex ℝ E9} (hK : K.faces = staircaseFaces)
    (f : Fin 3 → E9) : K.IsOrderedFace f ↔
      ∃ g : Fin 3 → Vtx, vtx ∘ g = f ∧ Function.Injective g ∧
        Finset.univ.image g ∈ faceTable := by
  constructor
  · rintro ⟨hf, hface⟩
    rw [hK] at hface
    obtain ⟨u, hu, hue⟩ := hface
    have hue' : u.image vtx = Finset.univ.image f := hue
    have hmem : ∀ i, ∃ w, vtx w = f i := fun i => by
      have hi : f i ∈ u.image vtx := by
        rw [hue']
        exact Finset.mem_image_of_mem f (Finset.mem_univ i)
      obtain ⟨w, -, hw⟩ := Finset.mem_image.1 hi
      exact ⟨w, hw⟩
    choose g hg using hmem
    have hgf : vtx ∘ g = f := funext hg
    refine ⟨g, hgf, Function.Injective.of_comp (f := vtx) (by rw [hgf]; exact hf), ?_⟩
    have himg : (Finset.univ.image g).image vtx = u.image vtx := by
      rw [Finset.image_image, hgf, hue']
    rw [Finset.image_injective vtx_injective_orthonormal himg]
    exact hu
  · rintro ⟨g, rfl, hg, hface⟩
    refine ⟨vtx_injective_orthonormal.comp hg, ?_⟩
    rw [hK, ← Finset.image_image]
    exact ⟨_, hface, rfl⟩

open scoped Classical in
/-- The product orientation of a staircase complex: `toFun = orientSign`. -/
def staircaseOrientation (K : SimplicialComplex ℝ E9) (hK : K.faces = staircaseFaces) :
    K.Orientation 2 where
  toFun := orientSign
  toFun_eq_zero f hf := by
    by_cases h : ∃ g : Fin 3 → Vtx, vtx ∘ g = f
    · obtain ⟨g, rfl⟩ := h
      rw [orientSign_vtx]
      by_contra hne
      exact hf ((isOrderedFace_iff hK _).2 ⟨g, rfl, (vSign_ne_zero_iff g).1 hne⟩)
    · exact orientSign_eq_zero h
  toFun_eq_one_or f hf := by
    obtain ⟨g, rfl, hg⟩ := (isOrderedFace_iff hK f).1 hf
    rw [orientSign_vtx]
    rcases vSign_trichotomy g with h | h
    · exact absurd h ((vSign_ne_zero_iff g).2 hg)
    · exact h
  toFun_comp_perm f σ := by
    by_cases h : ∃ g : Fin 3 → Vtx, vtx ∘ g = f
    · obtain ⟨g, rfl⟩ := h
      rw [Function.comp_assoc, orientSign_vtx, orientSign_vtx, vSign_comp_perm]
    · have h' : ¬ ∃ g : Fin 3 → Vtx, vtx ∘ g = f ∘ σ := by
        rintro ⟨g, hg⟩
        refine h ⟨g ∘ σ.symm, ?_⟩
        rw [← Function.comp_assoc, hg, Function.comp_assoc, σ.self_comp_symm,
          Function.comp_id]
      rw [orientSign_eq_zero h', orientSign_eq_zero h, mul_zero]
  opposite a b g hab _ ha hb := by
    obtain ⟨G, hG, hGi, hGf⟩ := (isOrderedFace_iff hK _).1 ha
    obtain ⟨H, hH, hHi, hHf⟩ := (isOrderedFace_iff hK _).1 hb
    have htail : Fin.tail G = Fin.tail H := funext fun i => vtx_injective_orthonormal <| by
      have h1 := congrFun hG i.succ
      have h2 := congrFun hH i.succ
      rw [Function.comp_apply, Fin.cons_succ] at h1 h2
      rw [Fin.tail, Fin.tail, h1, h2]
    have h0 : G 0 ≠ H 0 := fun h => hab <| by
      have h1 := congrFun hG 0
      have h2 := congrFun hH 0
      rw [Function.comp_apply, Fin.cons_zero] at h1 h2
      rw [← h1, ← h2, h]
    have hG' : G = Fin.cons (G 0) (Fin.tail H) := by rw [← htail, Fin.cons_self_tail]
    have hH' : H = Fin.cons (H 0) (Fin.tail H) := (Fin.cons_self_tail H).symm
    have hGn := (vSign_ne_zero_iff G).2 ⟨hGi, hGf⟩
    have hHn := (vSign_ne_zero_iff H).2 ⟨hHi, hHf⟩
    rw [hG'] at hGn
    rw [hH'] at hHn
    change orientSign _ = -orientSign _
    rw [← hG, ← hH, orientSign_vtx, orientSign_vtx, hG', hH']
    exact vSign_opposite _ _ _ h0 hGn hHn

/-- The product orientation makes the lower and the upper triangles positive. -/
theorem isStaircaseOrientation (K : SimplicialComplex ℝ E9) (hK : K.faces = staircaseFaces) :
    IsStaircaseOrientation (staircaseOrientation K hK) := by
  have e : ∀ a b c : Vtx, ![vtx a, vtx b, vtx c] = vtx ∘ ![a, b, c] := fun a b c => by
    funext i
    fin_cases i <;> rfl
  intro v
  refine ⟨?_, ?_⟩
  · change orientSign _ = 1
    rw [e, orientSign_vtx]
    exact (vSign_staircase v).1
  · change orientSign _ = 1
    rw [e, orientSign_vtx]
    exact (vSign_staircase v).2

/-- Every staircase complex carries the product orientation. -/
theorem staircaseOrientationGoal : StaircaseOrientationGoal :=
  fun K hK => ⟨staircaseOrientation K hK, isStaircaseOrientation K hK⟩

end PLTorusModel
