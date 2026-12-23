/-
Products of matrices in the algebra of local observables of a quantum spin system.
-/
import Canon.Lemmas.Links3.SpinSystem.LocalObservables
import Canon.Lemmas.Links3.SpinSystem.PartialTrace

/-!
# Elementary tensors in the algebra of local observables

The products `⊗ u x` over finite sets of sites span the algebra of local observables, so that a
linear map is determined by its values on them.

* `Published3.LocalObservables.elementary X u`: the product of the matrices `u x` over the sites of
  `X`.
* `Published3.LocalObservables.ext_elementary`: linear maps that agree on them are equal.
* `Published3.LocalObservables.normalizedTrace_elementary`: the trace of a product.
* `Published3.LocalObservables.siteHom x`: the tensor factor at the site `x`.
-/

open Quantum.Lattice Published3.SpinSystem

namespace Published3.LocalObservables

variable {V : Type*} [DecidableEq V] {d : V → ℕ} {X Y : Finset V}

/-- The product `⊗ u x` over the sites of `X`, with the identity at the other sites. -/
noncomputable def elementary (X : Finset V) (u : ∀ x : V, Matrix (Fin (d x)) (Fin (d x)) ℂ) :
    LocalObservables d :=
  of X (productOp fun x : X => u x)

variable (u v : ∀ x : V, Matrix (Fin (d x)) (Fin (d x)) ℂ)

/-- A product over `X` lies in the algebra of `X`. -/
theorem elementary_mem (X : Finset V) : elementary X u ∈ supportedOn X := ⟨_, rfl⟩

variable {u v} in
/-- A product depends only on the factors at its sites. -/
theorem elementary_congr (h : ∀ x ∈ X, u x = v x) : elementary X u = elementary X v :=
  congrArg (fun w => of X (productOp w)) (funext fun x => h x x.2)

/-- Products multiply site by site. -/
theorem elementary_mul (X : Finset V) :
    elementary X u * elementary X v = elementary X fun x => u x * v x := by
  rw [elementary, elementary, ← map_mul, productOp_mul]
  rfl

/-- The star of a product. -/
theorem star_elementary (X : Finset V) :
    star (elementary X u) = elementary X fun x => star (u x) := by
  rw [elementary, ← map_star, star_productOp]
  rfl

/-- A product of identities is the identity. -/
theorem elementary_one (X : Finset V) : elementary (d := d) X (fun _ => 1) = 1 := by
  rw [elementary, productOp_one, map_one]

/-- A product over a set of sites is one over each larger set. -/
theorem elementary_of_subset (h : X ⊆ Y) :
    elementary X u = elementary Y fun x => if x ∈ X then u x else 1 := by
  rw [elementary, ← of_includeOp h, includeOp_productOp]
  rfl

/-- Scalars come out of a product. -/
theorem elementary_smul (X : Finset V) (c : V → ℂ) :
    elementary X (fun x => c x • u x) = (∏ x ∈ X, c x) • elementary X u := by
  rw [elementary, productOp_smul, map_smul, Finset.prod_coe_sort X c]
  rfl

/-- Linear maps that agree on the products over `X` agree on the algebra of `X`. -/
theorem ext_supportedOn {M : Type*} [AddCommMonoid M] [Module ℂ M]
    {f g : LocalObservables d →ₗ[ℂ] M} (h : ∀ u, f (elementary X u) = g (elementary X u))
    {a : LocalObservables d} (ha : a ∈ supportedOn X) : f a = g a := by
  obtain ⟨b, rfl⟩ := ha
  have key : f ∘ₗ (of X).toAlgHom.toLinearMap = g ∘ₗ (of X).toAlgHom.toLinearMap := by
    refine ext_productOp fun u => ?_
    let w : ∀ x : V, Matrix (Fin (d x)) (Fin (d x)) ℂ := fun x =>
      if hx : x ∈ X then u ⟨x, hx⟩ else 1
    have hu : u = fun x : X => w x := funext fun x => by simp only [w, dif_pos x.2]
    rw [hu]
    exact h w
  exact LinearMap.congr_fun key b

/-- Linear maps that agree on the products over the sets of sites containing `X` are equal. -/
theorem ext_elementary (X : Finset V) {M : Type*} [AddCommMonoid M] [Module ℂ M]
    {f g : LocalObservables d →ₗ[ℂ] M}
    (h : ∀ Y u, X ⊆ Y → f (elementary Y u) = g (elementary Y u)) : f = g := by
  refine LinearMap.ext fun a => ?_
  obtain ⟨Y, b, hY, rfl⟩ := exists_of_superset a X
  exact ext_supportedOn (fun u => h Y u hY) ⟨b, rfl⟩

/-- The trace of a product is the product of the normalised traces. -/
theorem normalizedTrace_elementary [∀ x, NeZero (d x)] (X : Finset V) :
    normalizedTrace (elementary X u) = ∏ x ∈ X, (d x : ℂ)⁻¹ * (u x).trace := by
  rw [elementary, normalizedTrace_of]
  simp only [opMatrix_productOp]
  rw [Finset.prod_mul_distrib, ← Finset.prod_coe_sort X fun x => (u x).trace,
    ← Finset.prod_coe_sort X fun x => (d x : ℂ)⁻¹]
  simp only [Matrix.trace, Matrix.diag_apply]
  rw [Fintype.prod_sum fun (x : X) j => u x j j]
  simp [div_eq_inv_mul]

/-- The family of matrices with `M` at the site `x` and the identity at the others. -/
def atSite (x : V) (M : Matrix (Fin (d x)) (Fin (d x)) ℂ) :
    ∀ y : V, Matrix (Fin (d y)) (Fin (d y)) ℂ := Function.update (fun _ => 1) x M

variable {x y : V}

/-- The member at the site. -/
@[simp]
theorem atSite_self (M : Matrix (Fin (d x)) (Fin (d x)) ℂ) : atSite x M x = M := by
  rw [atSite, Function.update_self]

/-- The other members. -/
@[simp]
theorem atSite_of_ne (M : Matrix (Fin (d x)) (Fin (d x)) ℂ) (h : y ≠ x) : atSite x M y = 1 := by
  rw [atSite, Function.update_of_ne h]

/-- The product over one site. -/
theorem elementary_singleton : elementary {x} u = elementary {x} (atSite x (u x)) :=
  elementary_congr fun y hy => by
    obtain rfl := Finset.mem_singleton.1 hy
    rw [atSite_self]

/-- A product over one site is additive. -/
theorem elementary_singleton_add (M N : Matrix (Fin (d x)) (Fin (d x)) ℂ) :
    elementary {x} (atSite x (M + N)) =
      elementary {x} (atSite x M) + elementary {x} (atSite x N) := by
  rw [elementary, elementary, elementary, ← map_add]
  refine congrArg _ (opMatrix_injective (Matrix.ext fun u v => ?_))
  have h : opMatrix (productOp (d := d) (fun y : ({x} : Finset V) => atSite x M y) +
      productOp fun y : ({x} : Finset V) => atSite x N y) =
      opMatrix (productOp (d := d) fun y : ({x} : Finset V) => atSite x M y) +
        opMatrix (productOp (d := d) fun y : ({x} : Finset V) => atSite x N y) := map_add _ _ _
  rw [h, Matrix.add_apply, opMatrix_productOp, opMatrix_productOp, opMatrix_productOp]
  simp

/-- A product over one site is homogeneous. -/
theorem elementary_singleton_smul (c : ℂ) (M : Matrix (Fin (d x)) (Fin (d x)) ℂ) :
    elementary {x} (atSite x (c • M)) = c • elementary {x} (atSite x M) := by
  have h := elementary_smul (atSite x M) {x} fun _ => c
  rwa [Finset.prod_singleton, elementary_singleton, atSite_self] at h

/-- The tensor factor at the site `x`: a matrix goes to this matrix at the site `x`, with the
identity at the other sites. -/
noncomputable def siteHom (x : V) : Matrix (Fin (d x)) (Fin (d x)) ℂ →⋆ₐ[ℂ] LocalObservables d where
  toFun M := elementary {x} (atSite x M)
  map_one' := by
    have h := elementary_one (d := d) {x}
    rwa [elementary_singleton] at h
  map_mul' M N := by
    have h := elementary_mul (atSite x M) (atSite x N) {x}
    rw [elementary_singleton fun y => atSite x M y * atSite x N y, atSite_self, atSite_self] at h
    exact h.symm
  map_zero' := by
    have h := elementary_singleton_smul 0 (0 : Matrix (Fin (d x)) (Fin (d x)) ℂ)
    rwa [zero_smul, zero_smul] at h
  map_add' := elementary_singleton_add
  commutes' c := by
    have h := elementary_singleton_smul c (1 : Matrix (Fin (d x)) (Fin (d x)) ℂ)
    have h1 := elementary_one (d := d) {x}
    rw [elementary_singleton] at h1
    rwa [h1, ← Algebra.algebraMap_eq_smul_one, ← Algebra.algebraMap_eq_smul_one] at h
  map_star' M := by
    have h := star_elementary (atSite x M) {x}
    rw [elementary_singleton fun y => star (atSite x M y), atSite_self] at h
    exact h.symm

/-- The tensor factor at a site in terms of products. -/
theorem siteHom_apply (M : Matrix (Fin (d x)) (Fin (d x)) ℂ) :
    siteHom x M = elementary {x} (atSite x M) := rfl

/-- The tensor factor at a site outside `X` commutes with the products over `X`. -/
theorem commute_siteHom_elementary (h : x ∉ X) (M : Matrix (Fin (d x)) (Fin (d x)) ℂ) :
    Commute (siteHom x M) (elementary X u) := by
  rw [commute_iff_eq, siteHom_apply, elementary_of_subset (X := {x}) (Y := insert x X) _ (by simp),
    elementary_of_subset u (Finset.subset_insert x X), elementary_mul, elementary_mul]
  refine elementary_congr fun y _ => ?_
  by_cases hy : y = x
  · subst hy
    simp [h]
  · simp [hy]

/-- The tensor factors at different sites commute. -/
theorem commute_siteHom (h : x ≠ y) (M : Matrix (Fin (d x)) (Fin (d x)) ℂ)
    (N : Matrix (Fin (d y)) (Fin (d y)) ℂ) : Commute (siteHom x M) (siteHom y N) :=
  commute_siteHom_elementary (atSite y N) (by simpa using h) M

/-- A product over `X` and a site outside it. -/
theorem elementary_insert (h : x ∉ X) :
    elementary (insert x X) u = siteHom x (u x) * elementary X u := by
  rw [siteHom_apply, elementary_of_subset (X := {x}) (Y := insert x X) _ (by simp),
    elementary_of_subset u (Finset.subset_insert x X), elementary_mul]
  refine elementary_congr fun y hy => ?_
  by_cases hyx : y = x
  · subst hyx
    simp [h]
  · simp [hyx, (Finset.mem_insert.1 hy).resolve_left hyx]

end Published3.LocalObservables
