/-
A transport on a lattice with two hyperbolic planes comes from a function on primitive vectors.
-/
import Canon.Lemmas.StableMappingClass.Torelli.Unimodular.Centre
import Canon.Lemmas.StableMappingClass.Torelli.Unimodular.Square

/-!
# The unimodular graph has no further cycles

Every transport is `τ x y = (f x)⁻¹ f y`.  As common neighbours agree, `f` is defined by paths of
two steps at the vectors that form a saturated pair with a fixed `e`; every other primitive vector
has such a neighbour, and two choices of it are compared from a centre saturated with the six
vertices of the resulting hexagon.

## Main results

* `StableMappingClass.Unimodular.IsTransport.exists_potential_of_planePair`
* `StableMappingClass.Unimodular.exists_middle`: a good common neighbour for each edge.
-/

namespace StableMappingClass.Unimodular

variable {V G : Type*} [AddCommGroup V] [Group G] {ω : LinearMap.BilinForm ℤ V} {τ : V → V → G}

/-- The component orthogonal to an adjacent pair. -/
def residue (ω : LinearMap.BilinForm ℤ V) (x y v : V) : V :=
  v - (ω x y * ω v y) • x - (ω x y * ω x v) • y

/-- The residue is orthogonal to the pair. -/
theorem residue_orthogonal (h : IsLattice ω) {x y : V} (hxy : Adj ω x y) (v : V) :
    ω x (residue ω x y v) = 0 ∧ ω y (residue ω x y v) = 0 := by
  constructor <;> simp [residue, h.alt, h.swap x y, h.swap v y]
  · linear_combination (-ω x v) * hxy.mul_self
  · linear_combination (ω v y) * hxy.mul_self

/-- A product with a vector orthogonal to the pair only sees the residue. -/
theorem product_residue (h : IsLattice ω) {x y u : V} (hxu : ω x u = 0) (hyu : ω y u = 0)
    (v : V) : ω u (residue ω x y v) = ω u v := by
  simp [residue, h.swap x u, h.swap y u, hxu, hyu]

/-- A hyperbolic pair orthogonal to any adjacent pair. -/
theorem exists_orthogonal_pair (h : IsLattice ω) {a₁ b₁ a₂ b₂ : V}
    (hpl : IsPlanePair ω a₁ b₁ a₂ b₂) {x y : V} (hxy : Adj ω x y) :
    ∃ u w, ω x u = 0 ∧ ω y u = 0 ∧ ω x w = 0 ∧ ω y w = 0 ∧ ω u w = 1 := by
  obtain ⟨v, hv⟩ : ∃ v, residue ω x y v ≠ 0 := by
    by_contra hall
    push Not at hall
    have co : ∀ v, ∃ A B : ℤ, v = A • x + B • y := fun v => by
      refine ⟨ω x y * ω v y, ω x y * ω x v, ?_⟩
      have := hall v
      rw [residue, sub_sub, sub_eq_zero] at this
      exact this
    obtain ⟨A₁, B₁, e₁⟩ := co a₁
    obtain ⟨A₂, B₂, e₂⟩ := co b₁
    obtain ⟨A₃, B₃, e₃⟩ := co a₂
    have f₁ := hpl.first
    have f₂ := hpl.aa
    have f₃ := hpl.ba
    rw [e₁, e₂] at f₁
    rw [e₁, e₃] at f₂
    rw [e₂, e₃] at f₃
    simp [h.alt, h.swap x y] at f₁ f₂ f₃
    have hA : A₃ = 0 := by linear_combination (-A₃) * f₁ - A₁ * f₃ + A₂ * f₂
    have hB : B₃ = 0 := by linear_combination (-B₃) * f₁ - B₁ * f₃ + B₂ * f₂
    have := hpl.second
    rw [e₃, hA, hB] at this
    simp at this
  obtain ⟨d, u, hd, hdu, w, hw⟩ := h.divides _ hv
  obtain ⟨h₁, h₂⟩ := residue_orthogonal h hxy v
  rw [hdu, map_zsmul, smul_eq_mul] at h₁ h₂
  have hxu := (mul_eq_zero.1 h₁).resolve_left (ne_of_gt hd)
  have hyu := (mul_eq_zero.1 h₂).resolve_left (ne_of_gt hd)
  exact ⟨u, residue ω x y w, hxu, hyu, (residue_orthogonal h hxy w).1,
    (residue_orthogonal h hxy w).2, (product_residue h hxu hyu w).trans hw⟩

/-- Every edge has a common neighbour saturated with `e`, with products adjustable by a vector
orthogonal to the edge and to `e`. -/
theorem exists_middle (h : IsLattice ω) {a₁ b₁ a₂ b₂ : V} (hpl : IsPlanePair ω a₁ b₁ a₂ b₂)
    {x y e : V} (hxy : Adj ω x y) (he : IsPrimitive ω e) :
    ∃ z u, Adj ω x z ∧ Adj ω z y ∧ IsSaturated ω e z ∧
      ω x u = 0 ∧ ω y u = 0 ∧ ω e u = 0 ∧ ω z u = 1 := by
  obtain ⟨u, w, hxu, hyu, hxw, hyw, huw, d, hd⟩ : ∃ u w, ω x u = 0 ∧ ω y u = 0 ∧ ω x w = 0 ∧
      ω y w = 0 ∧ ω u w = 1 ∧ ∃ d : ℤ, residue ω x y e = d • u := by
    by_cases hr : residue ω x y e = 0
    · obtain ⟨u, w, h₁, h₂, h₃, h₄, h₅⟩ := exists_orthogonal_pair h hpl hxy
      exact ⟨u, w, h₁, h₂, h₃, h₄, h₅, 0, by rw [hr, zero_smul]⟩
    obtain ⟨d, u, hd, hdu, w, hw⟩ := h.divides _ hr
    obtain ⟨h₁, h₂⟩ := residue_orthogonal h hxy e
    rw [hdu, map_zsmul, smul_eq_mul] at h₁ h₂
    have hxu := (mul_eq_zero.1 h₁).resolve_left (ne_of_gt hd)
    have hyu := (mul_eq_zero.1 h₂).resolve_left (ne_of_gt hd)
    exact ⟨u, residue ω x y w, hxu, hyu, (residue_orthogonal h hxy w).1,
      (residue_orthogonal h hxy w).2, (product_residue h hxu hyu w).trans hw, d, hdu⟩
  have heu : ω e u = 0 := by
    have hu := product_residue h hxu hyu e
    rw [hd, map_zsmul, h.alt, smul_zero] at hu
    rw [h.swap u e, ← hu, neg_zero]
  set z := x + y - w with hz
  have hzu : ω z u = 1 := by simp [hz, hxu, hyu, h.swap u w, huw]
  refine ⟨z, u, ?_, ?_, ⟨?_, u, heu, hzu⟩, hxu, hyu, heu, hzu⟩
  · simpa [hz, Adj, h.alt, hxw] using hxy
  · simpa [hz, Adj, h.alt, h.swap y w, hyw] using hxy
  · obtain ⟨c, hc⟩ := he
    exact ⟨c - ω z c • u, by simp [hc, heu], by simp [hzu]⟩

/-- A saturated pair has a common neighbour. -/
theorem IsSaturated.exists_common {e x : V} (hs : IsSaturated ω e x) :
    ∃ c, IsCommon ω e x c := by
  obtain ⟨⟨c, h₁, h₂⟩, c', h₁', h₂'⟩ := hs
  exact ⟨c + c', Or.inl (by simp [h₁, h₁']), Or.inl (by simp [h₂, h₂'])⟩

open Classical in
/-- The value of a path of two steps from `q`. -/
noncomputable def twoStep (ω : LinearMap.BilinForm ℤ V) (τ : V → V → G) (q x : V) : G :=
  if hc : ∃ c, IsCommon ω q x c then τ q hc.choose * τ hc.choose x else 1

namespace IsTransport

variable (hτ : IsTransport ω τ) (h : IsLattice ω)
include hτ h

/-- The value of a path of two steps does not depend on its middle. -/
theorem twoStep_eq {q x c : V} (hc : IsCommon ω q x c) :
    twoStep ω τ q x = τ q c * τ c x := by
  have hex : ∃ c, IsCommon ω q x c := ⟨c, hc⟩
  rw [twoStep, dif_pos hex]
  exact hτ.agree h hex.choose_spec hc

/-- The values of paths of two steps from a centre integrate the transport on an edge. -/
theorem eq_of_saturated {a₁ b₁ a₂ b₂ : V} (hpl : IsPlanePair ω a₁ b₁ a₂ b₂) {q x y : V}
    (hxy : Adj ω x y) (hx : IsSaturated ω q x) (hy : IsSaturated ω q y) :
    τ x y = (twoStep ω τ q x)⁻¹ * twoStep ω τ q y := by
  have hx' := hx
  obtain ⟨⟨c₀, hq, -⟩, -⟩ := hx'
  obtain ⟨z, u, hxz, hzy, -, hxu, hyu, hqu, hzu⟩ := exists_middle h hpl hxy ⟨c₀, hq⟩
  have key : ∀ v, ω v u = 0 → IsSaturated ω q v → Adj ω v z →
      τ v z = (twoStep ω τ q v)⁻¹ * twoStep ω τ q z := by
    intro v hvu hv hvz
    obtain ⟨c, hcq, hcv⟩ := hv.exists_common
    set c' := c + (1 - ω z c) • u with hc'
    have hqc : Adj ω q c' := by simpa [Adj, hc', hqu] using hcq
    have hvc : Adj ω v c' := by simpa [Adj, hc', hvu] using hcv
    have hzc : Adj ω z c' := Or.inl (by simp [hc', hzu])
    rw [hτ.twoStep_eq h ⟨hqc, hvc⟩, hτ.twoStep_eq h ⟨hqc, hzc⟩,
      ← hτ.triangle h hvc (h.adj_symm hzc) hvz, hτ.inv v c' hvc]
    group
  have h₁ := key x hxu hx hxz
  have h₂ := key y hyu hy (h.adj_symm hzy)
  rw [hτ.inv z y hzy] at h₂
  rw [← hτ.triangle h hxz hzy hxy, h₁, inv_eq_iff_eq_inv.1 h₂]
  group

/-- **No further cycles.**  With two orthogonal hyperbolic planes every transport is the
coboundary of a function. -/
theorem exists_potential_of_planePair {a₁ b₁ a₂ b₂ : V}
    (hpl : IsPlanePair ω a₁ b₁ a₂ b₂) :
    ∃ f : V → G, ∀ x y, Adj ω x y → τ x y = (f x)⁻¹ * f y := by
  classical
  have he : IsPrimitive ω a₁ := ⟨b₁, hpl.first⟩
  set f : V → G := fun x =>
    if hz : ∃ z, Adj ω z x ∧ IsSaturated ω a₁ z then
      twoStep ω τ a₁ hz.choose * τ hz.choose x
    else 1 with hf
  have f_eq : ∀ {z x : V}, Adj ω z x → IsSaturated ω a₁ z →
      f x = twoStep ω τ a₁ z * τ z x := by
    intro z x hzx hz
    have hex : ∃ z, Adj ω z x ∧ IsSaturated ω a₁ z := ⟨z, hzx, hz⟩
    simp only [hf, dif_pos hex]
    obtain ⟨hz'x, hz'⟩ := hex.choose_spec
    generalize hex.choose = z' at hz'x hz'
    obtain ⟨c, hc⟩ := hz.exists_common
    obtain ⟨c', hc'⟩ := hz'.exists_common
    obtain ⟨q, hq⟩ := exists_centre h hpl ![a₁, c, z, x, c', z'] fun i => by
      fin_cases i
      · exact he
      · exact (h.adj_symm hc.1).isPrimitive
      · exact hzx.isPrimitive
      · exact (h.adj_symm hzx).isPrimitive
      · exact (h.adj_symm hc'.1).isPrimitive
      · exact hz'x.isPrimitive
    rw [hτ.twoStep_eq h hc, hτ.twoStep_eq h hc',
      hτ.eq_of_saturated h hpl hc.1 (hq 0) (hq 1),
      hτ.eq_of_saturated h hpl (h.adj_symm hc.2) (hq 1) (hq 2),
      hτ.eq_of_saturated h hpl hzx (hq 2) (hq 3),
      hτ.eq_of_saturated h hpl hc'.1 (hq 0) (hq 4),
      hτ.eq_of_saturated h hpl (h.adj_symm hc'.2) (hq 4) (hq 5),
      hτ.eq_of_saturated h hpl hz'x (hq 5) (hq 3)]
    group
  refine ⟨f, fun x y hxy => ?_⟩
  obtain ⟨z, u, hxz, hzy, hz, -⟩ := exists_middle h hpl hxy he
  rw [f_eq (h.adj_symm hxz) hz, f_eq hzy hz, hτ.inv x z hxz, ← hτ.triangle h hxz hzy hxy]
  group

end IsTransport

end StableMappingClass.Unimodular
