import Canon.Lemmas.MainEquivalence.Chart.RootSubgroups
import Canon.Lemmas.MainEquivalence.VacuumCharacter.RootCoordinate

/-!
# The coordinate of a simple root at products of root elements

The coordinate of a simple root `α` is additive on the unipotent radical, so at a product of root
elements, in any order and with repetitions, it is the sum of its values at the factors.  It is zero
at the elements of the positive roots other than `α` and a non-zero multiple of the parameter at
those of `α`.

## Main results

* `LanglandsStatement.IsSimpleRootCoordinate.exists_pointHom_ofFn`: the value at a product.
-/

noncomputable section

universe u

open HopfAlgebra PositiveGradedBialgebra Polynomial
open Multiplicative (ofAdd)
open scoped TensorProduct

namespace LanglandsStatement.IsSimpleRootCoordinate

variable {k H Λ : Type u} [Field k] [IsAlgClosed k] [CharZero k] [CommRing H] [HopfAlgebra k H]
  [Algebra.FiniteType k H] [ConnectedSpace (PrimeSpectrum H)] [AddCommGroup Λ] [Module.Free ℤ Λ]
  [Module.Finite ℤ Λ] {P : Pinning k H Λ} {α : Λ} {ξ a : H ⧸ P.borel}
  (h : IsSimpleRootCoordinate P α ξ a) (hG : IsReductive k H)

include h hG

/-- The coordinate is additive on the radical. -/
theorem pointHom_radical_mul {R : Type*} [CommRing R] [Algebra k R]
    (n n' : Points k (H ⧸ P.radical) R) : pointHom (n * n') (P.radicalRestriction a) =
      pointHom n (P.radicalRestriction a) + pointHom n' (P.radicalRestriction a) := by
  have e₁ : pointHom n (P.radicalRestriction ξ) = 1 := by
    rw [h.radicalRestriction_eq_one hG, map_one]
  have e₂ : pointHom n' (P.radicalRestriction 1) = 1 := by rw [map_one, map_one]
  rw [PositiveGradedBialgebra.pointHom_mul, ← CoalgHomClass.map_comp_comul_apply,
    h.comul_coordinate, map_add, map_add, add_comm]
  exact congrArg₂ (· + ·) ((congrArg (_ * ·) e₂).trans (mul_one _))
    ((congrArg (· * _) e₁).trans (one_mul _))

variable {ι Y : Type u} [AddCommGroup Y] {D : CellDatum k H ι Λ Y} (hD : D.torus = P.torus)

include hD

section Root

variable {j : ι} (hj : D.P.root j ∈ P.positiveRoots) {b : H} (hb : Ideal.Quotient.mk P.borel b = a)

include hj hb

/-- The coordinate is linear on a positive root subgroup. -/
theorem root_apply_eq : D.root j b = (D.root j b).coeff 1 • X := by
  have hx (s : k) : ∃ n : Points k (H ⧸ P.radical) k, subgroupPoints P.radical n = D.x j s :=
    exists_subgroupPoints_eq P.radical fun c hc ↦
      (congrArg (aeval s) (D.root_eq_zero_of_mem_radical hG hD hj hc)).trans (map_zero _)
  have hv {n : Points k (H ⧸ P.radical) k} {s : k} (hn : subgroupPoints P.radical n = D.x j s) :
      pointHom n (P.radicalRestriction a) = (D.root j b).eval s := by
    rw [← hb]
    exact congrArg (fun q : Points k H k ↦ pointHom q b) hn
  refine Polynomial.eq_smul_X_of_eval_add fun s t ↦ ?_
  obtain ⟨n, hn⟩ := hx s
  obtain ⟨n', hn'⟩ := hx t
  rw [← hv hn, ← hv hn', ← h.pointHom_radical_mul hG, hv]
  rw [map_mul, hn, hn']
  exact ((D.isRootHom j).rootPoint_add s t).symm

/-- The coordinate is not zero on the root subgroup of its root, and only there. -/
theorem coeff_root_ne_zero_iff : (D.root j b).coeff 1 ≠ 0 ↔ D.P.root j = α := by
  refine ⟨fun hc ↦ ?_, fun hα ↦ ?_⟩
  · let t : Multiplicative Λ →* AddMonoidAlgebra k Λ := AddMonoidAlgebra.of k Λ
    have ht : D.tor t = Points.ofAlgHom k H P.torus := by
      have hid : AddMonoidAlgebra.lift k (AddMonoidAlgebra k Λ) Λ t = AlgHom.id k _ :=
        algHom_ext_single fun x ↦ by simp [t]
      rw [CellDatum.tor, torusPoint, hid, AlgHom.id_comp, hD]
    have hx (s : AddMonoidAlgebra k Λ) : ∃ g : Points k (H ⧸ P.borel) (AddMonoidAlgebra k Λ),
        subgroupPoints P.borel g = D.x j s :=
      exists_subgroupPoints_eq P.borel fun c hc ↦
        (congrArg (aeval s) (D.root_eq_zero_of_mem_radical hG hD hj
          (P.isUnipotentRadical.1.1 hc))).trans (map_zero _)
    have hv {s : AddMonoidAlgebra k Λ} {g : Points k (H ⧸ P.borel) (AddMonoidAlgebra k Λ)}
        (hg : subgroupPoints P.borel g = D.x j s) : pointHom g a = (D.root j b).coeff 1 • s := by
      have : pointHom g a = aeval s (D.root j b) := by
        rw [← hb]
        exact congrArg (fun q : Points k H _ ↦ pointHom q b) hg
      rw [this, h.root_apply_eq hG hD hj hb]
      simp
    obtain ⟨g, hg⟩ := hx 1
    obtain ⟨g', hg'⟩ := hx (t (ofAdd (D.P.root j)))
    let T : Points k (H ⧸ P.borel) (AddMonoidAlgebra k Λ) := Points.ofAlgHom k _
      (Ideal.Quotient.liftₐ P.borel (P.torus : H →ₐ[k] AddMonoidAlgebra k Λ) P.borel_le_ker_torus)
    have hT : subgroupPoints P.borel T = D.tor t := ht.symm
    have e : T * g = g' * T := subgroupPoints_injective P.borel (by
      have := D.tor_x t j 1
      rw [mul_one] at this
      rw [map_mul, map_mul, hT, hg, hg', ← this, inv_mul_cancel_right])
    have e' := congrArg (pointHom · a) e
    simp only [h.pointHom_mul, hv hg, hv hg'] at e'
    have h₁ : pointHom T ξ = AddMonoidAlgebra.single α 1 := h.character_torus
    have h₂ : pointHom T a = 0 := h.coordinate_torus
    rw [h₁, h₂, mul_zero, zero_add, add_zero, mul_smul_comm, mul_one] at e'
    exact (AddMonoidAlgebra.of_injective (R := k) (M := Λ)
      (smul_right_injective _ hc e')).symm
  · obtain ⟨κ, _, Q, -, _, ⟨F⟩⟩ := hG.exists_rootDecomposition P.torus_surjective fun _ hξ =>
      IsReductive.mem_range_torusLieHom_of_forall_lie_eq_zero P.torus_surjective P.isMaximalTorus
        hG hξ
    let η : PointDerivation k H :=
      PointDerivation.mk (Polynomial.lcoeff k 1 ∘ₗ (D.root j).toLinearMap) fun a b => by
        simp [Polynomial.mul_coeff_one, (D.isRootHom j).coeff_zero]
    have hη (f : H) : PointDerivation.toForm k H η f = (D.root j f).coeff 1 := rfl
    have h₀ : α ≠ 0 := hα ▸ D.P.ne_zero j
    have hv := h.coordinate_rootVector b hb
    have hη₀ : η ≠ 0 := fun h ↦ by
      obtain ⟨f, hf⟩ := (D.isRootHom j).1 X
      have := hη f
      rw [h, hf, coeff_X_one, map_zero] at this
      exact zero_ne_one this
    obtain ⟨j, hj, hvj⟩ := (F.eigen_cases (fun h ↦ by simp [h] at hv)
      (P.toBorelTorus.mem_weightSpace_iff_forall_lie.1 (P.rootVector_mem α))).resolve_left
        fun h ↦ h₀ h.1
    obtain ⟨j', hj', hηj⟩ := (F.eigen_cases (x := α) hη₀ fun l ↦ by
      rw [← hα, ← hD]
      exact (D.isRootHom _).lie_torusLie hη l).resolve_left fun h ↦ h₀ h.1
    obtain rfl := Q.root.injective (hj.trans hj'.symm)
    obtain ⟨c, hc⟩ := Submodule.mem_span_singleton.1 hvj
    obtain ⟨c', hc'⟩ := Submodule.mem_span_singleton.1 hηj
    rw [← hc, map_smul, LinearMap.smul_apply] at hv
    rw [← hη, ← hc', map_smul, LinearMap.smul_apply, smul_ne_zero_iff]
    exact ⟨fun h ↦ hη₀ (by rw [← hc', h, zero_smul]), fun h ↦ by simp [h] at hv⟩

end Root

/-- **The coordinate at a product of root elements.** -/
theorem exists_pointHom_ofFn : ∃ c : ι → k,
    (∀ j, D.P.root j ∈ P.positiveRoots → (c j ≠ 0 ↔ D.P.root j = α)) ∧
      ∀ {R : Type u} [CommRing R] [Algebra k R] {n : ℕ} {i : Fin n → ι} {x : Fin n → R}
        {g : Points k (H ⧸ P.radical) R}, (∀ t, D.P.root (i t) ∈ P.positiveRoots) →
          subgroupPoints P.radical g = (List.ofFn fun t ↦ D.x (i t) (x t)).prod →
            pointHom g (P.radicalRestriction a) = ∑ t, c (i t) • x t := by
  obtain ⟨b, hb⟩ := Ideal.Quotient.mk_surjective a
  refine ⟨fun j ↦ (D.root j b).coeff 1, fun j hj ↦ h.coeff_root_ne_zero_iff hG hD hj hb, ?_⟩
  intro R _ _ n
  induction n with
  | zero =>
    intro i x g _ hg
    obtain rfl : g = 1 := subgroupPoints_injective P.radical (by rw [hg, map_one]; rfl)
    have := h.pointHom_radical_mul hG (1 : Points k (H ⧸ P.radical) R) 1
    rw [one_mul, left_eq_add] at this
    rw [this, Fin.sum_univ_zero]
  | succ n ih =>
    intro i x g hi hg
    obtain ⟨g₀, h₀⟩ := exists_subgroupPoints_eq P.radical (g := D.x (i 0) (x 0)) fun c hc ↦
      (congrArg (aeval _) (D.root_eq_zero_of_mem_radical hG hD (hi 0) hc)).trans (map_zero _)
    have e : pointHom g₀ (P.radicalRestriction a) = (D.root (i 0) b).coeff 1 • x 0 := by
      have : pointHom g₀ (P.radicalRestriction a) = aeval (x 0) (D.root (i 0) b) := by
        rw [← hb]
        exact congrArg (fun q : Points k H R ↦ pointHom q b) h₀
      rw [this, h.root_apply_eq hG hD (hi 0) hb]
      simp
    rw [List.ofFn_succ, List.prod_cons] at hg
    rw [← mul_inv_cancel_left g₀ g, h.pointHom_radical_mul hG, e, Fin.sum_univ_succ,
      ih (fun t ↦ hi t.succ) (by rw [map_mul, map_inv, h₀, hg, inv_mul_cancel_left])]

end LanglandsStatement.IsSimpleRootCoordinate
