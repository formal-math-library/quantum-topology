/-
Algebras with a leading basis are Frobenius algebras over a central lattice.
-/
import Canon.Lemmas.RingTheory.LeadingExponent.Central
import Canon.Lemmas.RingTheory.DualForm

/-!
# Frobenius forms over a central lattice

Let an algebra have a basis whose products have leading terms, and a central lattice.  If the
classes modulo the lattice have complements to one of them, the coordinate of that class is a
Frobenius form over the lattice: its matrix is triangular.

## Main results

* `LeadingExponent.IsCentralLattice.coord_eq_zero`: the support of a coordinate over the lattice.
* `LeadingExponent.IsCentralLattice.exists_dual`: dual bases for the form.
-/

open Module

namespace LeadingExponent

variable {k A P G Γ : Type*} [Field k] [Ring A] [Algebra k A] [AddCommMonoid P] [AddCommGroup G]
  [Fintype G] [DecidableEq G] [AddCommGroup Γ] [LinearOrder Γ] [IsOrderedAddMonoid Γ]
  {b : Basis P k A} {l : ℕ} {cl : P →+ G} {ρ : G → P} {div : P → P}

omit [Fintype G] [DecidableEq G] in
/-- The coordinate of a class over the lattice vanishes on the basis vectors of other classes. -/
theorem IsCentralLattice.coord_eq_zero (h : IsCentralLattice b l cl ρ div) {Z : Type*} [CommRing Z]
    [Algebra Z A] (hZ : ∀ x, x ∈ (algebraMap Z A).range ↔ x ∈ h.latticeHom.range)
    {e : Basis G Z A} (he : ⇑e = fun g => b (ρ g)) {g₀ : G} {S : Set P} (hS : ∀ p ∈ S, cl p ≠ g₀)
    {x : A} (hx : x ∈ Submodule.span k (b '' S)) : e.coord g₀ x = 0 := by
  induction hx using Submodule.span_induction with
  | mem x hx =>
    obtain ⟨p, hp, rfl⟩ := hx
    obtain ⟨z, hz⟩ := (hZ (b (l • div p))).2 ⟨.single (div p) 1, by
      simp [h.latticeHom_single]⟩
    have h1 : b p = z • e (cl p) := by
      rw [Algebra.smul_def, hz, he, h.nsmul_mul, h.nsmul_div_add]
    rw [h1, map_smul, Basis.coord_apply, e.repr_self, Finsupp.single_eq_of_ne (hS p hp).symm,
      smul_zero]
  | zero => exact map_zero _
  | add x y _ _ hx hy => rw [map_add, hx, hy, add_zero]
  | smul a x _ hx =>
    obtain ⟨z, hz⟩ := (hZ (algebraMap k A a)).2 (Subalgebra.algebraMap_mem _ a)
    rw [Algebra.smul_def, ← hz, ← Algebra.smul_def, map_smul, hx, smul_zero]

/-- **Frobenius forms over a central lattice.**  The products of basis vectors have leading terms
for an order that is not negative, and `κ g` is a complement of the class `g` to the class `g₀`:
then there are dual bases for the coordinate of `g₀`. -/
theorem IsCentralLattice.exists_dual (h : IsCentralLattice b l cl ρ div) {Z : Type*} [CommRing Z]
    [Algebra Z A] (hZ : Function.Injective (algebraMap Z A))
    (hZ' : ∀ x, x ∈ (algebraMap Z A).range ↔ x ∈ h.latticeHom.range) {ord : P →+ Γ}
    (hord : ∀ p, 0 ≤ ord p) {c : P → P → k} (hc : ∀ p q, c p q ≠ 0)
    (hmul : ∀ p q, b p * b q - c p q • b (p + q) ∈
      Submodule.span k (b '' {r | ord r < ord (p + q)})) {g₀ : G} {κ : G → P}
    (hκ : ∀ g, ρ g + κ g = ρ g₀) :
    ∃ (e : Basis G Z A) (y : G → A), (⇑e = fun g => b (ρ g)) ∧
      ∀ g g', e.coord g₀ (e g * y g') = if g = g' then 1 else 0 := by
  obtain ⟨e₁, he₁⟩ := h.exists_basis_range _ rfl
  let f : Z ≃+* h.latticeHom.range := RingEquiv.ofBijective
    ((algebraMap Z A).codRestrict h.latticeHom.range fun z => (hZ' _).1 ⟨z, rfl⟩)
    ⟨fun z z' hz => hZ (congrArg Subtype.val hz), fun x =>
      ((hZ' x).2 x.2).imp fun z hz => Subtype.ext hz⟩
  let e : Basis G Z A := e₁.mapCoeffs f.symm fun x a => by
    obtain ⟨z, rfl⟩ := f.surjective x
    rw [f.symm_apply_apply, Algebra.smul_def]
    rfl
  have he : ⇑e = fun g => b (ρ g) := by
    rw [Basis.coe_mapCoeffs, he₁]
  have hk (a : k) : ∃ z : Z, algebraMap Z A z = algebraMap k A a :=
    (hZ' _).2 (Subalgebra.algebraMap_mem _ a)
  let τ : A →ₗ[Z] Z := e.coord g₀
  -- the product of two basis vectors, up to an element on which the coordinate is zero or large
  have hr {p : P} {r : P} (hr : ord r < ord p) (hrg : cl r = g₀) : ord (ρ g₀) < ord p := by
    refine lt_of_le_of_lt ?_ hr
    rw [← h.nsmul_div_add r, hrg, map_add]
    exact le_add_of_nonneg_left (hord _)
  have hκ' (g : G) : g + cl (κ g) = g₀ := by
    rw [← h.cl_rep g₀, ← hκ g, map_add, h.cl_rep]
  have hdiag (g : G) : IsUnit (τ (b (ρ g) * b (κ g))) := by
    have h1 : τ (b (ρ g) * b (κ g)) = τ (c (ρ g) (κ g) • b (ρ g₀)) := by
      rw [← sub_eq_zero, ← map_sub]
      refine h.coord_eq_zero hZ' he (S := {r | ord r < ord (ρ g + κ g)}) (fun r hr' hrg => ?_) ?_
      · exact (hr hr' hrg).ne (by rw [hκ])
      · rw [← hκ g]
        exact hmul _ _
    obtain ⟨z, hz⟩ := hk (c (ρ g) (κ g))
    obtain ⟨z', hz'⟩ := hk (c (ρ g) (κ g))⁻¹
    have h2 : τ (b (ρ g₀)) = 1 := by
      have h3 := e.coord_apply g₀ (e g₀)
      rwa [e.repr_self, Finsupp.single_eq_same, congrFun he g₀] at h3
    rw [h1, Algebra.smul_def, ← hz, ← Algebra.smul_def, map_smul, h2, smul_eq_mul, mul_one]
    refine IsUnit.of_mul_eq_one z' (hZ ?_)
    rw [map_mul, hz, hz', ← map_mul, mul_inv_cancel₀ (hc _ _), map_one, map_one]
  have hoff (g g' : G) (hg : g ≠ g') (h0 : τ (b (ρ g) * b (κ g')) ≠ 0) :
      ord (ρ g') < ord (ρ g) := by
    by_contra hle
    refine h0 ?_
    have h1 : τ (b (ρ g) * b (κ g')) = τ (c (ρ g) (κ g') • b (ρ g + κ g')) := by
      rw [← sub_eq_zero, ← map_sub]
      refine h.coord_eq_zero hZ' he (S := {r | ord r < ord (ρ g + κ g')})
        (fun r hr' hrg => hle ?_) (hmul _ _)
      have h2 := hr hr' hrg
      rw [← hκ g', map_add, map_add] at h2
      exact lt_of_add_lt_add_right h2
    have h2 : cl (ρ g + κ g') ≠ g₀ := by
      rw [map_add, h.cl_rep, ← hκ' g']
      exact fun h3 => hg (add_right_cancel h3)
    refine h1.trans (h.coord_eq_zero hZ' he (S := {ρ g + κ g'}) (fun _ h3 => h3 ▸ h2) ?_)
    exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨_, rfl, rfl⟩)
  obtain ⟨y, hy⟩ := Algebra.exists_dual_of_triangular τ (fun g => b (ρ g)) (fun g => b (κ g))
    (fun g => ord (ρ g)) hdiag hoff
  exact ⟨e, y, he, fun g g' => by rw [he]; exact hy g g'⟩

end LeadingExponent
