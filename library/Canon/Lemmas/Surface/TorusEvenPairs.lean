/-
Pairs of parallel curves of the torus that form even diagrams.
-/
import Canon.Surface.Even
import Canon.Lemmas.Surface.Curve
import Canon.Lemmas.Surface.Intersection
import Canon.Lemmas.Surface.TorusEvenMeridians

/-!
# Pairs of parallel curves of the torus that form even diagrams

A homeomorphism maps even diagrams to even diagrams (`Surface.IsEvenDiagram.image_homeomorph`).
The two parallel meridians `Circle × {1}`, `Circle × {-1}` of the torus `Circle × Circle` form an
even diagram (`Surface.TorusEven.isEvenDiagram_torus_two_meridians`); their images under the
swap of the two factors and under the two shears `(x, y) ↦ (x, x * y)`, `(x, y) ↦ (x, x⁻¹ * y)`
are therefore even diagrams as well:

* `Surface.TorusEven.isEvenDiagram_torus_two_longitudes`: the two longitudes `{1} × Circle` and
  `{-1} × Circle`;
* `Surface.TorusEven.isEvenDiagram_torus_two_diagonals`: the two diagonals `y = x`, `y = -x`;
* `Surface.TorusEven.isEvenDiagram_torus_two_antidiagonals`: the two antidiagonals `y = x⁻¹`,
  `y = -x⁻¹`.
-/

open Set

namespace Surface

variable {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y]

/-- A homeomorphism maps even diagrams to even diagrams. -/
theorem IsEvenDiagram.image_homeomorph (e : X ≃ₜ Y) {α : Set X} (h : IsEvenDiagram α) :
    IsEvenDiagram (e '' α) := by
  refine ⟨h.1.image_homeomorph e, fun β hβ => ?_⟩
  have hβ' : IsSimpleClosedCurve (e.symm '' β) :=
    (isSimpleClosedCurve_image_homeomorph e.symm β).2 hβ
  have e1 : e '' (e.symm '' β) = β := by
    rw [← image_comp]
    simp
  obtain ⟨n, hn, h'⟩ := h.2 _ hβ'
  refine ⟨n, hn, ?_⟩
  rw [← h', ← geometricIntersection_image e α (e.symm '' β), e1]

namespace TorusEven

/-! ### Images of curves of the torus under the swap and the shear -/

/-- The swap of the two factors of the torus maps the two parallel meridians `Circle × {1}`,
`Circle × {-1}` onto the two parallel longitudes `{1} × Circle`, `{-1} × Circle`. -/
theorem prodComm_image_two_meridians :
    Homeomorph.prodComm Circle Circle '' {p : Circle × Circle | p.2 = 1 ∨ p.2 = -1} =
      {p : Circle × Circle | p.1 = 1 ∨ p.1 = -1} := by
  ext ⟨x, y⟩
  constructor
  · rintro ⟨⟨a, b⟩, hb, hab⟩
    have h1 : b = x := congrArg Prod.fst hab
    exact h1 ▸ hb
  · intro hx
    exact ⟨(y, x), hx, rfl⟩

/-- The swap of the two factors of the torus maps the longitude `{1} × Circle` onto the
meridian `Circle × {1}`. -/
theorem prodComm_image_longitude :
    Homeomorph.prodComm Circle Circle '' {p : Circle × Circle | p.1 = 1} =
      {p : Circle × Circle | p.2 = 1} := by
  ext ⟨x, y⟩
  constructor
  · rintro ⟨⟨a, b⟩, ha, hab⟩
    have h1 : a = y := congrArg Prod.snd hab
    exact h1 ▸ ha
  · intro hy
    exact ⟨(y, x), hy, rfl⟩

/-- The shear `(x, y) ↦ (x, x * y)` of the torus maps the two parallel meridians `y = 1`,
`y = -1` onto the two parallel diagonals `y = x`, `y = -x`. -/
theorem shearMulRight_image_two_meridians :
    Homeomorph.shearMulRight Circle '' {p : Circle × Circle | p.2 = 1 ∨ p.2 = -1} =
      {p : Circle × Circle | p.2 = p.1 ∨ p.2 = -p.1} := by
  ext ⟨x, y⟩
  constructor
  · rintro ⟨⟨a, b⟩, hb, hab⟩
    have hb' : b = 1 ∨ b = -1 := hb
    have h1 : a = x := congrArg Prod.fst hab
    have h2 : a * b = y := congrArg Prod.snd hab
    subst h1 h2
    show a * b = a ∨ a * b = -a
    rcases hb' with hb' | hb'
    · exact Or.inl (by rw [hb', mul_one])
    · exact Or.inr (by rw [hb', mul_neg, mul_one])
  · intro hy
    have hy' : y = x ∨ y = -x := hy
    refine ⟨(x, x⁻¹ * y), ?_, Prod.ext rfl (mul_inv_cancel_left x y)⟩
    show x⁻¹ * y = 1 ∨ x⁻¹ * y = -1
    rcases hy' with hy' | hy'
    · exact Or.inl (by rw [hy', inv_mul_cancel])
    · exact Or.inr (by rw [hy', mul_neg, inv_mul_cancel])

/-- The shear `(x, y) ↦ (x, x * y)` of the torus maps the two parallel antidiagonals `y = x⁻¹`,
`y = -x⁻¹` onto the two parallel meridians `y = 1`, `y = -1`. -/
theorem shearMulRight_image_two_antidiagonals :
    Homeomorph.shearMulRight Circle '' {p : Circle × Circle | p.2 = p.1⁻¹ ∨ p.2 = -p.1⁻¹} =
      {p : Circle × Circle | p.2 = 1 ∨ p.2 = -1} := by
  ext ⟨x, y⟩
  constructor
  · rintro ⟨⟨a, b⟩, hb, hab⟩
    have hb' : b = a⁻¹ ∨ b = -a⁻¹ := hb
    have h1 : a = x := congrArg Prod.fst hab
    have h2 : a * b = y := congrArg Prod.snd hab
    subst h1 h2
    show a * b = 1 ∨ a * b = -1
    rcases hb' with hb' | hb'
    · exact Or.inl (by rw [hb', mul_inv_cancel])
    · exact Or.inr (by rw [hb', mul_neg, mul_inv_cancel])
  · intro hy
    have hy' : y = 1 ∨ y = -1 := hy
    refine ⟨(x, x⁻¹ * y), ?_, Prod.ext rfl (mul_inv_cancel_left x y)⟩
    show x⁻¹ * y = x⁻¹ ∨ x⁻¹ * y = -x⁻¹
    rcases hy' with hy' | hy'
    · exact Or.inl (by rw [hy', mul_one])
    · exact Or.inr (by rw [hy', mul_neg, mul_one])

/-- The shear `(x, y) ↦ (x, x * y)` of the torus maps the longitude `{1} × Circle` onto
itself. -/
theorem shearMulRight_image_longitude :
    Homeomorph.shearMulRight Circle '' {p : Circle × Circle | p.1 = 1} =
      {p : Circle × Circle | p.1 = 1} := by
  ext ⟨x, y⟩
  constructor
  · rintro ⟨⟨a, b⟩, ha, hab⟩
    have h1 : a = x := congrArg Prod.fst hab
    exact h1 ▸ ha
  · intro hx
    exact ⟨(x, x⁻¹ * y), hx, Prod.ext rfl (mul_inv_cancel_left x y)⟩

/-! ### The even diagrams -/

/-- The two parallel longitudes `{1} × Circle` and `{-1} × Circle` of the torus form an even
diagram: they are the image of the two parallel meridians under the swap of the factors. -/
theorem isEvenDiagram_torus_two_longitudes :
    IsEvenDiagram {p : Circle × Circle | p.1 = 1 ∨ p.1 = -1} := by
  rw [← prodComm_image_two_meridians]
  exact isEvenDiagram_torus_two_meridians.image_homeomorph _

/-- The two parallel diagonals `y = x` and `y = -x` of the torus form an even diagram: they are
the image of the two parallel meridians under the shear `(x, y) ↦ (x, x * y)`. -/
theorem isEvenDiagram_torus_two_diagonals :
    IsEvenDiagram {p : Circle × Circle | p.2 = p.1 ∨ p.2 = -p.1} := by
  rw [← shearMulRight_image_two_meridians]
  exact isEvenDiagram_torus_two_meridians.image_homeomorph _

/-- The two parallel antidiagonals `y = x⁻¹` and `y = -x⁻¹` of the torus form an even diagram:
the shear `(x, y) ↦ (x, x * y)` maps them onto the two parallel meridians. -/
theorem isEvenDiagram_torus_two_antidiagonals :
    IsEvenDiagram {p : Circle × Circle | p.2 = p.1⁻¹ ∨ p.2 = -p.1⁻¹} := by
  have h := isEvenDiagram_torus_two_meridians.image_homeomorph
    (Homeomorph.shearMulRight Circle).symm
  rwa [← shearMulRight_image_two_antidiagonals, Homeomorph.image_symm,
    Homeomorph.preimage_image] at h

end TorusEven

end Surface
