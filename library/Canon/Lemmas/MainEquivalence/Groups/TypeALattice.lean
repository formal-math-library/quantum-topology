import Canon.Lemmas.MainEquivalence.Groups.FiniteIndex
import Canon.Lemmas.MainEquivalence.Groups.Isogeny
import Canon.MainEquivalence.TypeA

/-!
# The root lattice of type `A`

The characters of the torus of an adjoint group of type `A` are the vectors with sum zero, and the
simple roots are the differences of neighbouring coordinates.

## Main results

* `MainEquivalence.IsTypeA.exists_coordinates`: the characters of an adjoint group.
* `MainEquivalence.IsTypeA.finrank_eq`: the rank of a simply connected group.
* `MainEquivalence.IsTypeA.exists_isIsogeny`: the simply connected group covers the adjoint one.
-/

noncomputable section

open HopfAlgebra Module

universe u

namespace MainEquivalence

/-- A lattice with a basis numbered by a path is the lattice of the vectors with sum zero, and the
basis consists of the differences of neighbours. -/
theorem exists_coordinates_of_basis {m : ℕ} {X : Type*} [AddCommGroup X] (b : Basis (Fin m) ℤ X) :
    ∃ x : X →ₗ[ℤ] Fin (m + 1) → ℤ, Function.Injective x ∧
      (∀ i, x (b i) = Pi.single i.castSucc 1 - Pi.single i.succ 1) ∧
        ∀ v, v ∈ LinearMap.range x ↔ ∑ i, v i = 0 := by
  let x : X →ₗ[ℤ] Fin (m + 1) → ℤ :=
    b.constr ℤ fun i ↦ Pi.single i.castSucc 1 - Pi.single i.succ 1
  have hx (i) : x (b i) = Pi.single i.castSucc 1 - Pi.single i.succ 1 := b.constr_basis ℤ _ i
  -- the partial sums are the coefficients
  let p : (Fin (m + 1) → ℤ) →ₗ[ℤ] Fin m → ℤ :=
    LinearMap.pi fun s ↦ ∑ i ∈ Finset.Iic s.castSucc, LinearMap.proj i
  have hp : p ∘ₗ x = b.equivFun := b.ext fun i ↦ funext fun s ↦ by
    obtain h | rfl | h := lt_trichotomy i s
    · simp [p, hx, Finset.sum_pi_single', h, h.le, h.ne]
    · simp [p, hx, Finset.sum_pi_single']
    · simp [p, hx, Finset.sum_pi_single', h.not_ge, h.not_gt, h.ne']
  refine ⟨x, Function.Injective.of_comp (f := p) (by
    rw [← LinearMap.coe_comp, hp]; exact b.equivFun.injective), hx, fun v ↦ ⟨?_, fun hv ↦ ?_⟩⟩
  · rintro ⟨y, rfl⟩
    have h : (∑ i, LinearMap.proj i : (Fin (m + 1) → ℤ) →ₗ[ℤ] ℤ) ∘ₗ x = 0 :=
      b.ext fun i ↦ by simp [hx]
    simpa using LinearMap.congr_fun h y
  · have h (i : Fin (m + 1)) :
        Pi.single i 1 - Pi.single (Fin.last m) 1 ∈ LinearMap.range x := by
      induction i using Fin.reverseInduction with
      | last => rw [sub_self]; exact zero_mem _
      | cast i ih =>
        rw [← sub_add_sub_cancel _ (Pi.single i.succ 1)]
        exact add_mem ⟨b i, hx i⟩ ih
    have hv' : v = ∑ i, v i • (Pi.single i 1 - Pi.single (Fin.last m) 1 : Fin (m + 1) → ℤ) := by
      simp only [smul_sub, Finset.sum_sub_distrib, ← Finset.sum_smul, hv, zero_smul, sub_zero]
      exact funext fun j ↦ by simp [Finset.sum_apply, Pi.single_apply]
    rw [hv']
    exact sum_mem fun i _ ↦ Submodule.smul_mem _ _ (h i)

variable {k : Type u} [Field k] [IsAlgClosed k] [CharZero k] {H X : Type u} [CommRing H]
  [HopfAlgebra k H] [ConnectedSpace (PrimeSpectrum H)] [AddCommGroup X] [Module.Free ℤ X]
  [Module.Finite ℤ X] {P : Pinning k H X} {m : ℕ} {α : Fin m → X}

namespace IsTypeA

omit [ConnectedSpace (PrimeSpectrum H)] in
/-- The numbering of the simple roots of a based root datum. -/
theorem exists_equiv (hα : IsTypeA P α) {ι Y : Type u} [AddCommGroup Y] {R : RootDatum ι X Y}
    {b : R.Base} (hb : P.HasBasedRootDatum R b) :
    ∃ σ : Fin m ≃ b.support, ∀ i, R.root (σ i) = α i := by
  have h : Set.range α = R.root '' b.support := hα.range_eq.trans hb.image_support.symm
  choose σ hσ hσα using fun i ↦ h ▸ Set.mem_range_self (f := α) i
  refine ⟨.ofBijective (fun i ↦ ⟨σ i, hσ i⟩) ⟨fun i j hij ↦ hα.injective <| by
    rw [← hσα, ← hσα, Subtype.mk.inj hij], fun j ↦ ?_⟩, hσα⟩
  obtain ⟨i, hi⟩ := h ▸ Set.mem_image_of_mem R.root j.2
  exact ⟨i, Subtype.ext (R.root.injective ((hσα i).trans hi))⟩

/-- The simple roots are linearly independent. -/
theorem linearIndependent (hα : IsTypeA P α) (h : IsReductive k H) : LinearIndependent ℤ α := by
  obtain ⟨ι, _, R, b, -, hb, -⟩ := exists_triangularFrame h P
  obtain ⟨σ, hσ⟩ := hα.exists_equiv hb
  exact funext hσ ▸ b.linearIndepOn_root.linearIndependent.comp σ σ.injective

/-- **The rank** of a simply connected group of type `A`. -/
theorem finrank_eq (hα : IsTypeA P α) (h : IsReductive k H)
    (hsc : AddSubgroup.closure P.positiveCoroots = ⊤) : finrank ℤ X = m := by
  have : Algebra.Smooth k H := h.1
  obtain ⟨ι, _, R, b, -, hb, -⟩ := exists_triangularFrame h P
  obtain ⟨σ, hσ⟩ := hα.exists_equiv hb
  refine le_antisymm ?_ (by simpa using (hα.linearIndependent h).fintype_card_le_finrank)
  have hi : Function.Injective
      (LinearMap.pi fun i ↦ R.toLinearMap.flip (R.coroot (σ i)) : X →ₗ[ℤ] Fin m → ℤ) := by
    refine (injective_iff_map_eq_zero _).2 fun x hx ↦ ?_
    have hx' : Submodule.span ℤ (R.coroot '' b.support) ≤ LinearMap.ker (R.toLinearMap x) := by
      rw [Submodule.span_le]
      rintro _ ⟨i, hi, rfl⟩
      have := congrFun hx (σ.symm ⟨i, hi⟩)
      simpa using this
    refine (forall_dual_apply_eq_zero_iff ℤ x).1 fun l ↦ ?_
    have hl : l.toAddMonoidHom ∈ AddSubgroup.closure P.positiveCoroots := hsc ▸ trivial
    refine (AddSubgroup.closure_le (K := (AddMonoidHom.eval x).ker)).2 ?_ hl
    rintro c ⟨β, hβ, hc⟩
    obtain ⟨i, rfl⟩ := hb.range_root.superset (P.positiveRoots_subset hβ)
    rw [hc.unique _ (hb.isCoroot i)]
    exact hx' (b.coroot_mem_span_int i)
  simpa using LinearMap.finrank_le_finrank_of_injective hi

/-- The simple roots of an adjoint group are a basis of its characters. -/
theorem exists_basis (hα : IsTypeA P α) (h : IsReductive k H)
    (had : AddSubgroup.closure (Set.range α) = ⊤) : ∃ b : Basis (Fin m) ℤ X, ⇑b = α :=
  ⟨Basis.mk (hα.linearIndependent h) (by
    rw [← Submodule.toAddSubgroup_le, Submodule.top_toAddSubgroup, ← had]
    exact (AddSubgroup.closure_le _).2 Submodule.subset_span), Basis.coe_mk _ _⟩

/-- **The characters of an adjoint group of type `A`** are the vectors with sum zero. -/
theorem exists_coordinates (hα : IsTypeA P α) (h : IsReductive k H)
    (had : AddSubgroup.closure (Set.range α) = ⊤) :
    ∃ x : X →ₗ[ℤ] Fin (m + 1) → ℤ, Function.Injective x ∧
      (∀ i, x (α i) = Pi.single i.castSucc 1 - Pi.single i.succ 1) ∧
      (∀ v, v ∈ LinearMap.range x ↔ ∑ i, v i = 0) ∧
        ∀ i c, P.IsCoroot (α i) c → ∀ y, c y = x y i.castSucc - x y i.succ := by
  obtain ⟨b, rfl⟩ := hα.exists_basis h had
  obtain ⟨x, hx, hxb, hr⟩ := exists_coordinates_of_basis b
  refine ⟨x, hx, hxb, hr, fun i c hc y ↦ ?_⟩
  have key : c.toIntLinearMap = (LinearMap.proj i.castSucc : (Fin (m + 1) → ℤ) →ₗ[ℤ] ℤ) ∘ₗ x -
      (LinearMap.proj i.succ : (Fin (m + 1) → ℤ) →ₗ[ℤ] ℤ) ∘ₗ x := b.ext fun j ↦ by
    simp only [AddMonoidHom.coe_toIntLinearMap, hα.coroot_apply _ _ _ hc, LinearMap.sub_apply,
      LinearMap.comp_apply, LinearMap.proj_apply, hxb, CartanMatrix.A, Matrix.of_apply,
      Pi.sub_apply, Pi.single_apply, Fin.ext_iff, Fin.val_castSucc, Fin.val_succ]
    split_ifs <;> omega
  exact LinearMap.congr_fun key y

/-- **The simply connected group of type `A` covers the adjoint one.** -/
theorem exists_isIsogeny {H' X' : Type u} [CommRing H'] [HopfAlgebra k H']
    [ConnectedSpace (PrimeSpectrum H')] [AddCommGroup X'] [Module.Free ℤ X'] [Module.Finite ℤ X']
    {P' : Pinning k H' X'} {α' : Fin m → X'} (hα : IsTypeA P α) (h : IsReductive k H)
    (hsc : AddSubgroup.closure P.positiveCoroots = ⊤) (hα' : IsTypeA P' α')
    (h' : IsReductive k H') (had : AddSubgroup.closure (Set.range α') = ⊤) :
    ∃ φ f, IsIsogeny P P' φ f ∧ ∀ i, f (α' i) = α i := by
  obtain ⟨b, rfl⟩ := hα'.exists_basis h' had
  let f := (b.constr ℤ α).toAddMonoidHom
  have hf (i) : f (b i) = α i := b.constr_basis ℤ _ i
  have hfi : Function.Injective f :=
    b.injective_constr_of_linearIndependent (R₂ := ℤ) (hα.linearIndependent h)
  obtain ⟨φ, hφ⟩ := MainEquivalence.exists_isIsogeny h h' hfi
    ((finite_quotient_range_iff hfi).2 (by
      rw [hα.finrank_eq h hsc, finrank_eq_card_basis b, Fintype.card_fin]))
    (by rw [← hα.range_eq, ← hα'.range_eq, ← Set.range_comp]; exact congrArg Set.range (funext hf))
    (by
      obtain ⟨ι, _, R, b', -, hb, -⟩ := exists_triangularFrame h' P'
      obtain ⟨σ, hσ⟩ := hα'.exists_equiv hb
      rw [← hα'.range_eq]
      rintro _ ⟨i, rfl⟩ c hc
      have hc' := hσ i ▸ hb.isCoroot (σ i)
      convert hc' using 1
      refine congrArg LinearMap.toAddMonoidHom (a₁ := c.toIntLinearMap ∘ₗ f.toIntLinearMap)
        (b.ext fun j ↦ ?_)
      exact (congrArg c (hf j)).trans ((hα.coroot_apply j i c (hf i ▸ hc)).trans
        (hα'.coroot_apply j i _ hc').symm))
  exact ⟨φ, f, hφ, hf⟩

end IsTypeA

end MainEquivalence

end
