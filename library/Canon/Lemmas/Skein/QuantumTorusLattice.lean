import Canon.Lemmas.Skein.QuantumTorus
import Canon.Lemmas.Skein.WeylOrdering
import Mathlib.LinearAlgebra.Finsupp.Supported
import Mathlib.Algebra.Algebra.Subalgebra.Lattice

/-!
# Subalgebras of a quantum torus spanned by a sublattice

For an additive submonoid `L` of the lattice `Λ`, the generators `e a`, `a ∈ L`, of the quantum
torus span a subalgebra, `Skein.QuantumTorus.latticeSubalgebra q ω L`. An element of the quantum
torus lies in it exactly when its coefficients in the basis `e` vanish outside `L`.

## Main definitions and results

* `Skein.QuantumTorus.latticeSubalgebra`: the subalgebra spanned by the `e a`, `a ∈ L`.
* `Skein.QuantumTorus.mem_latticeSubalgebra_iff_coeff`: membership through coefficients.
* `Skein.QuantumTorus.e_mem_latticeSubalgebra_iff`: `e a` lies in it if and only if `a ∈ L`.
* `Skein.QuantumTorus.map_injective`, `Skein.QuantumTorus.range_map`: the map of quantum tori
  induced by an injective map of lattices is injective, with image the subalgebra spanned by the
  image lattice.
* `Skein.QuantumTorus.latticeEquiv`: for an additive subgroup `L`, the quantum torus of `L` with
  the restricted form is `latticeSubalgebra q ω L`.
* `Skein.QuantumTorus.e_sum_eq_weylOrdering`: the generator of a sum of lattice vectors is the
  Weyl quantum ordering of the product of their generators.
-/

namespace Skein

namespace QuantumTorus

variable {R : Type*} [CommRing R] {q : Rˣ} {Λ : Type*} [AddCommGroup Λ] {ω : Λ →+ Λ →+ ℤ}

/-- The unit lies in the span of the generators `e a` with `a` in an additive submonoid. -/
theorem one_mem_span_e_image (L : AddSubmonoid Λ) :
    (1 : QuantumTorus R q ω) ∈ Submodule.span R (e q ω '' (L : Set Λ)) := by
  rw [← e_zero (q := q) (ω := ω)]
  exact Submodule.subset_span ⟨0, L.zero_mem, rfl⟩

/-- The span of the generators `e a` with `a` in an additive submonoid is closed under
multiplication. -/
theorem mul_mem_span_e_image (L : AddSubmonoid Λ) {x y : QuantumTorus R q ω}
    (hx : x ∈ Submodule.span R (e q ω '' (L : Set Λ)))
    (hy : y ∈ Submodule.span R (e q ω '' (L : Set Λ))) :
    x * y ∈ Submodule.span R (e q ω '' (L : Set Λ)) := by
  refine Submodule.span_induction ?_ ?_ ?_ ?_ hx
  · rintro _ ⟨a, ha, rfl⟩
    refine Submodule.span_induction ?_ ?_ ?_ ?_ hy
    · rintro _ ⟨b, hb, rfl⟩
      rw [e_mul_e]
      exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨a + b, L.add_mem ha hb, rfl⟩)
    · rw [mul_zero]; exact Submodule.zero_mem _
    · intro u v _ _ hu hv; rw [mul_add]; exact Submodule.add_mem _ hu hv
    · intro r u _ hu; rw [mul_smul_comm]; exact Submodule.smul_mem _ _ hu
  · rw [zero_mul]; exact Submodule.zero_mem _
  · intro u v _ _ hu hv; rw [add_mul]; exact Submodule.add_mem _ hu hv
  · intro r u _ hu; rw [smul_mul_assoc]; exact Submodule.smul_mem _ _ hu

/-- The subalgebra of the quantum torus spanned by the generators `e a` with `a` in an additive
submonoid `L` of the lattice. -/
noncomputable def latticeSubalgebra (q : Rˣ) (ω : Λ →+ Λ →+ ℤ) (L : AddSubmonoid Λ) :
    Subalgebra R (QuantumTorus R q ω) :=
  (Submodule.span R (e q ω '' (L : Set Λ))).toSubalgebra (one_mem_span_e_image L)
    fun _ _ => mul_mem_span_e_image L

/-- Membership in `latticeSubalgebra`: lying in the span of the `e a`, `a ∈ L`. -/
theorem mem_latticeSubalgebra {L : AddSubmonoid Λ} {x : QuantumTorus R q ω} :
    x ∈ latticeSubalgebra q ω L ↔ x ∈ Submodule.span R (e q ω '' (L : Set Λ)) :=
  Iff.rfl

/-- The generator `e a` lies in `latticeSubalgebra q ω L` when `a ∈ L`. -/
theorem e_mem_latticeSubalgebra {L : AddSubmonoid Λ} {a : Λ} (ha : a ∈ L) :
    e q ω a ∈ latticeSubalgebra q ω L :=
  Submodule.subset_span ⟨a, ha, rfl⟩

/-- The coefficient map is the coordinate map of the basis `e`. -/
theorem coeff_eq_repr (x : QuantumTorus R q ω) : (basis q ω).repr x = coeff q ω x := by
  have h : ((basis q ω).repr : QuantumTorus R q ω →ₗ[R] (Λ →₀ R)) = coeff q ω := by
    apply linearMap_ext
    intro a
    rw [coeff_e, ← basis_apply]
    exact (basis q ω).repr_self a
  exact LinearMap.congr_fun h x

/-- An element lies in `latticeSubalgebra q ω L` exactly when its coefficients vanish outside
`L`. -/
theorem mem_latticeSubalgebra_iff_coeff {L : AddSubmonoid Λ} {x : QuantumTorus R q ω} :
    x ∈ latticeSubalgebra q ω L ↔ coeff q ω x ∈ Finsupp.supported R R (L : Set Λ) := by
  constructor
  · intro hx
    refine Submodule.span_induction ?_ ?_ ?_ ?_ hx
    · rintro _ ⟨a, ha, rfl⟩
      rw [coeff_e]
      exact Finsupp.single_mem_supported R 1 ha
    · rw [map_zero]; exact Submodule.zero_mem _
    · intro u v _ _ hu hv; rw [map_add]; exact Submodule.add_mem _ hu hv
    · intro r u _ hu; rw [map_smul]; exact Submodule.smul_mem _ _ hu
  · intro hx
    have hrepr : x = (coeff q ω x).sum fun a r => r • e q ω a := by
      rw [← coeff_eq_repr]
      conv_lhs => rw [← (basis q ω).linearCombination_repr x]
      rw [Finsupp.linearCombination_apply]
      simp only [basis_apply]
    rw [hrepr]
    refine Submodule.sum_mem _ fun a ha => Submodule.smul_mem _ _ ?_
    exact e_mem_latticeSubalgebra (hx (Finset.mem_coe.mpr ha))

/-- Over a nontrivial ring, the generator `e a` lies in `latticeSubalgebra q ω L` only if
`a ∈ L`. -/
theorem e_mem_latticeSubalgebra_iff [Nontrivial R] {L : AddSubmonoid Λ} {a : Λ} :
    e q ω a ∈ latticeSubalgebra q ω L ↔ a ∈ L := by
  rw [mem_latticeSubalgebra_iff_coeff, coeff_e]
  constructor
  · intro h
    refine h ?_
    rw [Finset.mem_coe, Finsupp.mem_support_iff, Finsupp.single_eq_same]
    exact one_ne_zero
  · intro h
    exact Finsupp.single_mem_supported R 1 h

/-- The generators with doubled exponents multiply like the generators of the quantum torus with
parameter `q ^ 4`. -/
theorem e_two_nsmul_mul_e_two_nsmul (a b : Λ) :
    e q ω (2 • a) * e q ω (2 • b) = (((q ^ 4) ^ ω a b : Rˣ) : R) • e q ω (2 • (a + b)) := by
  have h : ω (2 • a) (2 • b) = 4 * ω a b := by
    rw [map_nsmul, map_nsmul, AddMonoidHom.nsmul_apply, smul_smul]
    simp
  rw [e_mul_e, h, smul_add, ← zpow_natCast q 4, ← zpow_mul]
  rfl

/-- The coefficient map is injective. -/
theorem coeff_injective : Function.Injective (coeff q ω : QuantumTorus R q ω → Λ →₀ R) := by
  intro x y hxy
  rw [← coeff_eq_repr, ← coeff_eq_repr] at hxy
  exact (basis q ω).repr.injective hxy

/-- A generator has no scalar torsion: `r ↦ r • e a` is injective. -/
theorem smul_e_injective (a : Λ) : Function.Injective fun r : R => r • e q ω a := by
  intro r s h
  have h' := congrArg (coeff q ω) h
  simp only [map_smul, coeff_e, Finsupp.smul_single, smul_eq_mul, mul_one] at h'
  exact Finsupp.single_injective a h'

/-- The scalars embed in the quantum torus. -/
theorem algebraMap_injective : Function.Injective (algebraMap R (QuantumTorus R q ω)) := by
  intro r s h
  have h' := congrArg (coeff q ω) h
  rw [Algebra.algebraMap_eq_smul_one, Algebra.algebraMap_eq_smul_one, ← e_zero (q := q) (ω := ω),
    map_smul, map_smul, coeff_e, Finsupp.smul_single, Finsupp.smul_single, smul_eq_mul,
    smul_eq_mul, mul_one, mul_one] at h'
  exact Finsupp.single_injective 0 h'

variable {q' : Rˣ} {Λ' : Type*} [AddCommGroup Λ'] {ω' : Λ' →+ Λ' →+ ℤ}

/-- A linear map of quantum tori sending every generator `e a` to the generator `e (φ a)` pushes
the coefficients forward along `φ`. -/
theorem coeff_apply_of_forall_e (f : QuantumTorus R q ω →ₗ[R] QuantumTorus R q' ω') (φ : Λ → Λ')
    (h : ∀ a, f (e q ω a) = e q' ω' (φ a)) (x : QuantumTorus R q ω) :
    coeff q' ω' (f x) = Finsupp.mapDomain φ (coeff q ω x) := by
  have hlin : (coeff q' ω').comp f = (Finsupp.lmapDomain R R φ).comp (coeff q ω) := by
    apply linearMap_ext
    intro a
    simp [h, coeff_e]
  exact LinearMap.congr_fun hlin x

/-- A linear map of quantum tori sending every generator `e a` to the generator `e (φ a)`, for
an injective `φ`, is injective. -/
theorem injective_of_forall_e (f : QuantumTorus R q ω →ₗ[R] QuantumTorus R q' ω') (φ : Λ → Λ')
    (hφ : Function.Injective φ) (h : ∀ a, f (e q ω a) = e q' ω' (φ a)) :
    Function.Injective f := by
  intro x y hxy
  apply coeff_injective
  apply Finsupp.mapDomain_injective hφ
  rw [← coeff_apply_of_forall_e f φ h, ← coeff_apply_of_forall_e f φ h, hxy]

/-- The image of an algebra map of quantum tori sending every generator `e a` to the generator
`e (φ a)`, for an additive `φ`, is the subalgebra spanned by the generators of the image
lattice. -/
theorem range_of_forall_e (f : QuantumTorus R q ω →ₐ[R] QuantumTorus R q' ω') (φ : Λ →+ Λ')
    (h : ∀ a, f (e q ω a) = e q' ω' (φ a)) :
    f.range = latticeSubalgebra q' ω' (AddMonoidHom.mrange φ) := by
  apply le_antisymm
  · rintro _ ⟨x, rfl⟩
    change f x ∈ _
    have hx : x ∈ Submodule.span R (Set.range (e q ω)) := by rw [span_e]; trivial
    refine Submodule.span_induction ?_ ?_ ?_ ?_ hx
    · rintro _ ⟨a, rfl⟩
      rw [h]
      exact e_mem_latticeSubalgebra ⟨a, rfl⟩
    · rw [map_zero]; exact Subalgebra.zero_mem _
    · intro u v _ _ hu hv; rw [map_add]; exact Subalgebra.add_mem _ hu hv
    · intro r u _ hu; rw [map_smul]; exact Subalgebra.smul_mem _ hu r
  · intro x hx
    rw [mem_latticeSubalgebra] at hx
    refine Submodule.span_induction ?_ ?_ ?_ ?_ hx
    · rintro _ ⟨_, ⟨a, rfl⟩, rfl⟩
      exact ⟨e q ω a, h a⟩
    · exact Subalgebra.zero_mem _
    · intro u v _ _ hu hv; exact Subalgebra.add_mem _ hu hv
    · intro r u _ hu; exact Subalgebra.smul_mem _ hu r

/-- The coefficients of the image under `map φ` are the coefficients pushed forward along `φ`. -/
theorem coeff_map (φ : Λ →+ Λ') (h : ∀ a b, ω' (φ a) (φ b) = ω a b) (x : QuantumTorus R q ω) :
    coeff q ω' (map (q := q) φ h x) = Finsupp.mapDomain φ (coeff q ω x) :=
  coeff_apply_of_forall_e (map (q := q) φ h).toLinearMap φ (map_e φ h) x

/-- The map of quantum tori induced by an injective map of lattices is injective. -/
theorem map_injective (φ : Λ →+ Λ') (h : ∀ a b, ω' (φ a) (φ b) = ω a b)
    (hφ : Function.Injective φ) : Function.Injective (map (q := q) (R := R) φ h) :=
  injective_of_forall_e (map (q := q) φ h).toLinearMap φ hφ (map_e φ h)

/-- The image of `map φ` is the subalgebra spanned by the generators of the image lattice. -/
theorem range_map (φ : Λ →+ Λ') (h : ∀ a b, ω' (φ a) (φ b) = ω a b) :
    (map (q := q) (R := R) φ h).range = latticeSubalgebra q ω' (AddMonoidHom.mrange φ) :=
  range_of_forall_e (map (q := q) φ h) φ (map_e φ h)

/-- The inclusion of an additive subgroup `L` carries the restricted form to the form. -/
theorem restrict_apply (ω : Λ →+ Λ →+ ℤ) (L : AddSubgroup Λ) (a b : L) :
    ω (L.subtype a) (L.subtype b) = ((ω.compl₂ L.subtype).comp L.subtype) a b := by
  rw [AddMonoidHom.comp_apply, AddMonoidHom.compl₂_apply]

/-- The image of the map induced by the inclusion of an additive subgroup `L` is the subalgebra
spanned by the generators `e a`, `a ∈ L`. -/
theorem range_map_subtype (L : AddSubgroup Λ) :
    (map (q := q) (R := R) L.subtype (restrict_apply ω L)).range =
      latticeSubalgebra q ω L.toAddSubmonoid := by
  rw [range_map]
  congr 1
  ext a
  constructor
  · rintro ⟨b, rfl⟩; exact b.2
  · intro ha; exact ⟨⟨a, ha⟩, rfl⟩

/-- The quantum torus of an additive subgroup `L` of the lattice, with the restricted form, is
the subalgebra of the quantum torus spanned by the generators `e a`, `a ∈ L`. -/
noncomputable def latticeEquiv (q : Rˣ) (ω : Λ →+ Λ →+ ℤ) (L : AddSubgroup Λ) :
    QuantumTorus R q ((ω.compl₂ L.subtype).comp L.subtype) ≃ₐ[R]
      latticeSubalgebra q ω L.toAddSubmonoid :=
  AlgEquiv.ofBijective
    ((map (q := q) (R := R) L.subtype (restrict_apply ω L)).codRestrict
      (latticeSubalgebra q ω L.toAddSubmonoid) fun x => by
        rw [← range_map_subtype]
        exact ⟨x, rfl⟩)
    ⟨by
      intro x y hxy
      exact map_injective L.subtype (restrict_apply ω L) L.subtype_injective
        (congrArg Subtype.val hxy), by
      rintro ⟨y, hy⟩
      rw [← range_map_subtype] at hy
      obtain ⟨x, rfl⟩ := hy
      exact ⟨x, rfl⟩⟩

/-- `latticeEquiv` sends the generator of `a : L` to the generator of the underlying element. -/
theorem coe_latticeEquiv_e (L : AddSubgroup Λ) (a : L) :
    (latticeEquiv (R := R) q ω L (e q ((ω.compl₂ L.subtype).comp L.subtype) a) :
      QuantumTorus R q ω) = e q ω (a : Λ) :=
  map_e L.subtype (restrict_apply ω L) a

/-- The generator of the sum of a list of lattice vectors is the Weyl quantum ordering of the
product of their generators, for the commutation exponents `ω (v i) (v j)`. -/
theorem e_list_sum_eq_weylWord {ι : Type*} (v : ι → Λ) (L : List ι) :
    e q ω (L.map v).sum =
      weylWord q (fun i j => ω (v i) (v j)) (fun i => e (R := R) q ω (v i)) L := by
  induction L with
  | nil => rw [List.map_nil, List.sum_nil, e_zero, weylWord_nil]
  | cons x L ih =>
    rw [weylWord_cons, ← ih, e_mul_e, smul_smul, ← Units.val_mul, ← zpow_add, List.map_cons,
      List.sum_cons, map_list_sum, List.map_map]
    have h : (List.map (fun j => ω (v x) (v j)) L).sum = (List.map (⇑(ω (v x)) ∘ v) L).sum := rfl
    rw [h, neg_add_cancel, zpow_zero, Units.val_one, one_smul]

/-- The generator of a finite sum of lattice vectors is the Weyl quantum ordering of the product
of their generators, for the commutation exponents `ω (v i) (v j)`. -/
theorem e_sum_eq_weylOrdering {l : ℕ} (v : Fin l → Λ) :
    e q ω (∑ u, v u) =
      weylOrdering q (fun u w => ω (v u) (v w)) (fun u => e (R := R) q ω (v u)) := by
  rw [weylOrdering_eq_weylWord, ← e_list_sum_eq_weylWord, Fin.sum_univ_def]

end QuantumTorus

end Skein
