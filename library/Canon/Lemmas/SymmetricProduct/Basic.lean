/-
First properties of the symmetric product of a space and of its polynomial coordinates.
-/
import Canon.Geometry.Manifold.SymmetricProduct.Coordinates

/-!
# First properties of the symmetric product

The points of an unordered tuple, the quotient map from the product, and the algebra of the
coordinates given by the coefficients of polynomials.

## Main results

* `SymmetricProductSpace.isQuotientMap_mk`, `SymmetricProductSpace.mk_eq_mk_iff`: the map from
  the product is a quotient map whose fibres are the orbits of the permutations of the entries.
* `SymmetricProductSpace.monicPolynomial_coefficients`: the monic polynomial with the coordinates
  of an unordered tuple `s` as lower coefficients is the product of the factors `X - f x` over
  the points `x` of `s`.
* `SymmetricProductSpace.ofCoefficients_coefficients`,
  `SymmetricProductSpace.coefficients_ofCoefficients`: the coordinates and the unordered tuple of
  the roots are inverse to each other.
-/

open Polynomial Topology

namespace SymmetricProductSpace

universe u

variable {S : Type u} [TopologicalSpace S] {d : ℕ}

/-! ### Points -/

/-- An unordered `d`-tuple has `d` points, counted with multiplicity. -/
theorem card_points (s : SymmetricProductSpace S d) : Multiset.card (points s) = d :=
  Subtype.property (show Sym S d from s)

/-- Two unordered tuples with the same points are equal. -/
theorem ext {s t : SymmetricProductSpace S d} (h : points s = points t) : s = t :=
  Subtype.ext h

/-- The points of the image of an unordered tuple under a map are the images of its points. -/
theorem points_map {T : Type*} [TopologicalSpace T] (f : S → T) (s : SymmetricProductSpace S d) :
    points (map f s) = (points s).map f :=
  rfl

/-- The points of the unordered tuple given by coordinates are the images of the roots of the
monic polynomial with these lower coefficients. -/
theorem points_ofCoefficients (g : ℂ → S) (e : Fin d → ℂ) :
    points (ofCoefficients g e) = (monicPolynomial e).roots.map g :=
  rfl

/-- Mapping an unordered tuple by the identity does not change it. -/
theorem map_id' (s : SymmetricProductSpace S d) : map (fun x => x) s = s :=
  ext (by rw [points_map, Multiset.map_id'])

/-- Two maps that agree on the points of an unordered tuple have the same value on it. -/
theorem map_congr {T : Type*} [TopologicalSpace T] {f g : S → T} {s : SymmetricProductSpace S d}
    (h : ∀ x ∈ points s, f x = g x) : map f s = map g s :=
  ext (by rw [points_map, points_map]; exact Multiset.map_congr rfl h)

/-- Mapping an unordered tuple by two maps in turn is mapping it by their composite. -/
theorem map_map {T U : Type*} [TopologicalSpace T] [TopologicalSpace U] (g : T → U) (f : S → T)
    (s : SymmetricProductSpace S d) :
    map g (map f s) = map (g ∘ f) s :=
  ext (by rw [points_map, points_map, points_map, Multiset.map_map])

/-! ### The quotient map -/

section Quotient

/-- The points of the image of a tuple in the symmetric product are its entries. -/
theorem points_mk (p : Fin d → S) : points (mk p) = (List.ofFn p : Multiset S) := by
  change ((List.Vector.ofFn p).toList : Multiset S) = _
  rw [List.Vector.toList_ofFn]

/-- A point lies in the image of a tuple in the symmetric product exactly when it is one of the
entries of the tuple. -/
theorem mem_points_mk {p : Fin d → S} {x : S} : x ∈ points (mk p) ↔ ∃ k, p k = x := by
  rw [points_mk, Multiset.mem_coe, List.mem_ofFn]

/-- Every unordered tuple is the image of an ordered one. -/
theorem mk_surjective : Function.Surjective (mk : (Fin d → S) → SymmetricProductSpace S d) := by
  rintro ⟨m, hm⟩
  obtain ⟨l, rfl⟩ := Quot.exists_rep m
  have hl : l.length = d := by simpa using hm
  subst hl
  exact ⟨l.get, ext (by rw [points_mk, List.ofFn_get]; rfl)⟩

/-- The map from the product onto the symmetric product is a quotient map. -/
theorem isQuotientMap_mk : IsQuotientMap (mk : (Fin d → S) → SymmetricProductSpace S d) :=
  ⟨⟨rfl⟩, mk_surjective⟩

/-- Two tuples have the same image in the symmetric product exactly when they differ by a
permutation of their entries. -/
theorem mk_eq_mk_iff (p p' : Fin d → S) :
    (mk p : SymmetricProductSpace S d) = mk p' ↔ ∃ σ : Equiv.Perm (Fin d), p' = p ∘ σ := by
  classical
  have count : ∀ (v : Fin d → S) (x : S),
      Multiset.count x (List.ofFn v : Multiset S) = Fintype.card {i // v i = x} := fun v x => by
    rw [← Fin.univ_val_map, Multiset.count_map, Fintype.card_subtype, Finset.card_def,
      Finset.filter_val]
    simp only [@eq_comm _ x]
  have key : (mk p : SymmetricProductSpace S d) = mk p' ↔
      (List.ofFn p : Multiset S) = List.ofFn p' := by
    rw [← points_mk, ← points_mk]
    exact ⟨fun h => congrArg points h, ext⟩
  rw [key]
  constructor
  · intro h
    have hc : ∀ x, Fintype.card {i // p' i = x} = Fintype.card {i // p i = x} := fun x => by
      rw [← count p', ← count p, h]
    let e : ∀ x, {i // p' i = x} ≃ {i // p i = x} := fun x => Fintype.equivOfCardEq (hc x)
    exact ⟨Equiv.ofFiberEquiv e, funext fun i => (Equiv.ofFiberEquiv_map e i).symm⟩
  · rintro ⟨σ, rfl⟩
    exact Multiset.coe_eq_coe.2 (σ.ofFn_comp_perm p).symm

/-- The image of a tuple under a map, in the symmetric product, is the image of the tuple of
the values of the map. -/
theorem map_mk {T : Type*} [TopologicalSpace T] (f : S → T) (p : Fin d → S) :
    map f (mk p) = mk (f ∘ p) :=
  ext (by rw [points_map, points_mk, points_mk, Multiset.map_coe, List.map_ofFn])

end Quotient

/-! ### Polynomial coordinates -/

/-- The polynomial with the lower coefficients `e` is monic. -/
theorem monic_monicPolynomial (e : Fin d → ℂ) : (monicPolynomial e).Monic :=
  monic_X_pow_add_sum_fin e

/-- The polynomial with the lower coefficients `e` has degree `d`. -/
theorem natDegree_monicPolynomial (e : Fin d → ℂ) : (monicPolynomial e).natDegree = d :=
  natDegree_X_pow_add_sum_fin e

/-- The polynomial with the lower coefficients `e` has `d` roots, counted with multiplicity. -/
theorem card_roots_monicPolynomial (e : Fin d → ℂ) :
    Multiset.card (monicPolynomial e).roots = d :=
  card_roots_X_pow_add_sum_fin e

/-- The lower coefficients of the monic polynomial with the lower coefficients `e` are `e`. -/
theorem coeff_monicPolynomial (e : Fin d → ℂ) (i : Fin d) :
    (monicPolynomial e).coeff i = e i := by
  unfold monicPolynomial
  rw [coeff_add, coeff_X_pow, if_neg (ne_of_lt i.2), zero_add, finsetSum_coeff]
  simp only [coeff_C_mul, coeff_X_pow]
  rw [Finset.sum_eq_single i]
  · simp
  · intro j _ hj
    rw [if_neg (fun h => hj (Fin.ext h.symm)), mul_zero]
  · simp

/-- A monic polynomial of degree `d` is determined by its lower coefficients. -/
theorem monicPolynomial_injective : Function.Injective (monicPolynomial (d := d)) := by
  intro e e' h
  funext i
  rw [← coeff_monicPolynomial e i, h, coeff_monicPolynomial]

/-- A monic polynomial of degree `d` is the monic polynomial of its lower coefficients. -/
theorem monicPolynomial_coeff {P : ℂ[X]} (hP : P.Monic) (hd : P.natDegree = d) :
    monicPolynomial (fun i : Fin d => P.coeff i) = P := by
  unfold monicPolynomial
  conv_rhs => rw [hP.as_sum, hd]
  rw [Finset.sum_range]

/-- The product of the factors `X - f x` over the points `x` of an unordered `d`-tuple is the
monic polynomial whose lower coefficients are the coordinates of the tuple. -/
theorem monicPolynomial_coefficients (f : S → ℂ) (s : SymmetricProductSpace S d) :
    monicPolynomial (coefficients f s) = ((points s).map fun x => X - C (f x)).prod := by
  have hm : ((points s).map fun x => X - C (f x)).prod.Monic :=
    monic_multiset_prod_of_monic _ _ fun x _ => monic_X_sub_C (f x)
  have hd : ((points s).map fun x => X - C (f x)).prod.natDegree = d := by
    rw [natDegree_multiset_prod_of_monic]
    · simp [card_points]
    · intro p hp
      obtain ⟨x, _, rfl⟩ := Multiset.mem_map.1 hp
      exact monic_X_sub_C (f x)
  exact monicPolynomial_coeff hm hd

/-- The roots of the monic polynomial given by the coordinates of an unordered tuple `s` are
the values of `f` at the points of `s`. -/
theorem roots_monicPolynomial_coefficients (f : S → ℂ) (s : SymmetricProductSpace S d) :
    (monicPolynomial (coefficients f s)).roots = (points s).map f := by
  rw [monicPolynomial_coefficients]
  have : ((points s).map fun x => X - C (f x)) = ((points s).map f).map fun a => X - C a := by
    rw [Multiset.map_map]; rfl
  rw [this, roots_multiset_prod_X_sub_C]

/-- The monic polynomial with the lower coefficients `e` is the product of the factors `X - z`
over its roots `z`. -/
theorem prod_roots_monicPolynomial (e : Fin d → ℂ) :
    ((monicPolynomial e).roots.map fun z => X - C z).prod = monicPolynomial e :=
  ((IsAlgClosed.splits _).eq_prod_roots_of_monic (monic_monicPolynomial e)).symm

/-- The unordered tuple given by the coordinates of `s` for `f`, read through `g`, is the image
of `s` under `g ∘ f`. -/
theorem ofCoefficients_coefficients (g : ℂ → S) (f : S → ℂ) (s : SymmetricProductSpace S d) :
    ofCoefficients g (coefficients f s) = map (g ∘ f) s := by
  apply ext
  rw [points_ofCoefficients, roots_monicPolynomial_coefficients, Multiset.map_map, points_map]

/-- The coordinates for `f` of the unordered tuple of the images under `g` of the roots of the
monic polynomial with the lower coefficients `e` are `e`, when `f ∘ g` fixes these roots. -/
theorem coefficients_ofCoefficients (f : S → ℂ) (g : ℂ → S) (e : Fin d → ℂ)
    (h : ∀ z ∈ (monicPolynomial e).roots, f (g z) = z) :
    coefficients f (ofCoefficients g e) = e := by
  apply monicPolynomial_injective
  rw [monicPolynomial_coefficients, points_ofCoefficients, Multiset.map_map]
  refine Eq.trans ?_ (prod_roots_monicPolynomial e)
  congr 1
  exact Multiset.map_congr rfl fun z hz => by simp [h z hz]

/-- The coordinates for `f` of the image under `g` of an unordered tuple are its coordinates
for `f ∘ g`. -/
theorem coefficients_map {T : Type*} [TopologicalSpace T] (f : T → ℂ) (g : S → T)
    (s : SymmetricProductSpace S d) :
    coefficients f (map g s) = coefficients (f ∘ g) s := by
  funext i
  unfold coefficients
  rw [points_map, Multiset.map_map]
  rfl

end SymmetricProductSpace
