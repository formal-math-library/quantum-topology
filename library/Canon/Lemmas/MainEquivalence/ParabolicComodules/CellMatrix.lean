import Canon.Lemmas.Comodule.RForm
import Canon.Lemmas.MainEquivalence.Parabolic.ExtremalLoops

/-!
# Matrices of irreducible representations that see the open cell

Let `l` be a cocharacter of a maximal torus `T` of a reductive group that no root kills, and `B` the
attractor of `-l`.  The first row of the matrix of an irreducible representation, in a basis that
begins with the highest weight vector for `l`, is a character on `B`.  If the highest weight is
regular, the matrix tells which points are products of integral points of the opposite unipotent
groups and a point of `T`.

## Main definitions

* `MainEquivalence.IsCellMatrix`: such matrices.

## Main results

* `MainEquivalence.exists_isCellMatrix`: each regular dominant weight has one.
-/

universe u

open CategoryTheory HopfAlgebra PositiveGradedBialgebra SatakeTheory.Parabolic

namespace MainEquivalence

/-- A matrix of coefficients whose first row is the character `μ` on the attractor of `-l`, and
which tells the points of the open cell that come from a smaller ring. -/
structure IsCellMatrix {k H X : Type u} [Field k] [CommRing H] [HopfAlgebra k H] [AddCommGroup X]
    (φ : H →ₐc[k] AddMonoidAlgebra k X) (l : X →+ ℤ) (μ : X) {d : ℕ}
    (C : Fin (d + 1) → Fin (d + 1) → H) : Prop where
  isComatrix : FDComod.IsComatrix (k := k) C
  mem_attractorIdeal {q : Fin (d + 1)} (hq : q ≠ 0) : C 0 q ∈ attractorIdeal (innerAction φ) (-l)
  apply_zero : φ (C 0 0) = .single μ 1
  exists_notMem {M : Type u} [AddCommGroup M] [Module k M] {W : Submodule k M}
    {a : Fin (d + 1) → M} {q : Fin (d + 1)} (h : a q ∉ W) :
    ∃ γ : H →ₐ[k] k, ∑ q, γ (C q 0) • a q ∉ W
  exists_mul_mul_eq {A K : Type u} [CommRing A] [Algebra k A] [CommRing K] [Algebra k K]
    {j : A →ₐ[k] K} (hj : Function.Injective j) {g : Points k H K} {c : K}
    (hg : ∀ p q, ∃ a, c * pointHom g (C p q) = j a)
    (hu : ∃ a, IsUnit a ∧ c * pointHom g (C 0 0) = j a) :
    ∃ (u : Points k H A) (m : Points k H K) (n : Points k H A),
      (∀ a ∈ attractorIdeal (innerAction φ) (-l), pointHom u a = 0) ∧
        (∀ a ∈ fixedIdeal (innerAction φ) l, pointHom m a = 0) ∧
          pointsMap k H j u * m * pointsMap k H j n = g

/-- A basis that begins with a given vector and a given coordinate. -/
theorem exists_basis_zero_eq {k V : Type*} [Field k] [AddCommGroup V] [Module k V]
    [FiniteDimensional k V] {v : V} {ξ : V →ₗ[k] k} (h : ξ v = 1) :
    ∃ (d : ℕ) (e : Module.Basis (Fin (d + 1)) k V), e 0 = v ∧ e.coord 0 = ξ := by
  let e := Module.Basis.mkFinCons v (Module.finBasis k (LinearMap.ker ξ))
    (fun c x hx hc => by simpa [h, LinearMap.mem_ker.1 hx] using congrArg ξ hc)
    fun z => ⟨-ξ z, by simp [h]⟩
  have he : ⇑e = Fin.cons v ((↑) ∘ Module.finBasis k (LinearMap.ker ξ)) :=
    Module.Basis.coe_mkFinCons _ _ _ _
  refine ⟨_, e, by rw [he, Fin.cons_zero], e.ext fun i => ?_⟩
  rw [e.coord_apply, e.repr_self]
  refine Fin.cases ?_ (fun i => ?_) i
  · rw [he, Fin.cons_zero, h, Finsupp.single_eq_same]
  · rw [he, Fin.cons_succ, Finsupp.single_eq_of_ne (Fin.succ_ne_zero i).symm]
    exact (LinearMap.mem_ker.1 (Module.finBasis k (LinearMap.ker ξ) i).2).symm

/-- The restrictions to the torus of matrix coefficients are combinations of the weights. -/
theorem apply_coeffMap_mem_span {k H X : Type u} [Field k] [CommRing H] [HopfAlgebra k H]
    [AddCommGroup X] (φ : H →ₐc[k] AddMonoidAlgebra k X) {V : FDComod k H} (η : V →ₗ[k] k) (w : V) :
    φ (FDComod.coeffMap V η w) ∈ Submodule.span k
      ((AddMonoidAlgebra.single · 1) '' {x | FDComod.weightSpace φ V x ≠ ⊥}) := by
  obtain ⟨f, hf, rfl⟩ := FDComod.exists_finsupp_weight φ V w
  rw [Finsupp.sum, map_sum, map_sum]
  refine sum_mem fun x hx => ?_
  have h := FDComod.pointHom_mul_torusPoint V (hf x) η 1 (AddMonoidAlgebra.of k X)
  rw [one_mul, pointHom_one, FDComod.counit_coeffMap, ← Algebra.smul_def] at h
  have h₁ : φ (FDComod.coeffMap V η (f x)) = η (f x) • AddMonoidAlgebra.single x 1 :=
    (DFunLike.congr_fun (AddMonoidAlgebra.lift_unique'
      (AlgHom.id k (AddMonoidAlgebra k X))) _).trans h
  rw [h₁]
  exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨x, (Submodule.ne_bot_iff _).2
    ⟨f x, hf x, Finsupp.mem_support_iff.1 hx⟩, rfl⟩)

variable {k : Type u} [Field k] [CharZero k] [IsAlgClosed k] {H : Type u} [CommRing H]
  [HopfAlgebra k H] [Algebra.FiniteType k H] [ConnectedSpace (PrimeSpectrum H)] {X : Type u}
  [AddCommGroup X] [Module.Free ℤ X] [Module.Finite ℤ X] (hH : IsReductive k H)
  (B : BorelTorus k H X) {l : X →+ ℤ} {μ : X}

include hH

/-- Dominant cocharacters have their largest value at the highest weight. -/
theorem apply_le_of_isHighestWeight (hl : B.IsDominant l) {V : FDComod k H} [Simple V]
    (hV : B.IsHighestWeight V μ) {x : X} (hx : FDComod.weightSpace B.torus V x ≠ ⊥) :
    l x ≤ l μ := by
  obtain ⟨ι, _, R, -, _, ⟨D⟩⟩ := hH.exists_rootDecomposition B.torus_surjective fun _ =>
    IsReductive.mem_range_torusLieHom_of_forall_lie_eq_zero B.torus_surjective B.isMaximalTorus hH
  obtain ⟨b, T, -, hpos, hT⟩ := D.exists_triangularFrame_borelLie
  obtain ⟨v, hv, h0⟩ := (BorelTorus.isHighestWeight_iff hT).1 hV
  have h : AddSubmonoid.closure (R.root '' b.support) ≤ (AddSubmonoid.nonneg ℤ).comap l :=
    AddSubmonoid.closure_le.2 (by
      rintro _ ⟨i, hi, rfl⟩
      exact hl _ (hpos ▸ ⟨i, b.isPos_of_mem_support hi, rfl⟩))
  have h₁ : 0 ≤ l (μ - x) :=
    h ((TriangularFrame.simple_iff_isSimple (F := T).1 ‹Simple V›).sub_mem_closure hv h0 hx)
  rwa [map_sub, sub_nonneg] at h₁

/-- **Each regular dominant weight has a cell matrix.** -/
theorem exists_isCellMatrix (hl : B.IsDominant l) (h₀ : ∀ α ∈ B.positiveRoots, l α ≠ 0)
    (hμ : ∀ c ∈ B.positiveCoroots, 0 < c μ) :
    ∃ (d : ℕ) (C : Fin (d + 1) → Fin (d + 1) → H), IsCellMatrix B.torus l μ C ∧
      ∀ m, B.IsDominant m → ∀ p q, B.torus (C p q) ∈ Submodule.span k
        ((AddMonoidAlgebra.single · 1) '' {x | m x ≤ m μ}) := by
  have hχ (α) (hα : α ∈ B.positiveRoots) (c) (hc : B.IsCoroot α c) : l α = 0 ↔ c μ = 0 :=
    iff_of_false (h₀ α hα) (hμ c ⟨α, hα, hc⟩).ne'
  obtain ⟨ι, _, R, -, _, ⟨D⟩⟩ := hH.exists_rootDecomposition B.torus_surjective fun _ =>
    IsReductive.mem_range_torusLieHom_of_forall_lie_eq_zero B.torus_surjective B.isMaximalTorus hH
  obtain ⟨V, _, hV⟩ := BorelTorus.exists_simple_isHighestWeight D fun c hc => (hμ c hc).le
  obtain ⟨v, ξ, hv, hξv, hξ, hlt⟩ := exists_highestCoordinate hH B hl hχ hV
  obtain ⟨d, e, he, heξ⟩ := exists_basis_zero_eq hξv
  have hC (p q) : FDComod.coeff V e p q = FDComod.coeffMap V (e.coord p) (e q) := rfl
  refine ⟨d, FDComod.coeff V e, ⟨FDComod.isComatrix_coeff V e, fun {q} hq => ?_, ?_,
    fun {M _ _ W a q} h => ?_, fun {A K _ _ _ _ j} hj {g c} hg hu => ?_⟩, fun m hm p q => ?_⟩
  · let I := attractorIdeal (innerAction B.torus) (-l)
    obtain ⟨m, u, hm, hu, h⟩ := exists_levi_mul_unipotent (innerAction B.torus) (-l)
      (p := subgroupPoints I (universalPoint k (H ⧸ I))) fun _ => subgroupPoints_vanish I _
    have hl' : fixedIdeal (innerAction B.torus) (-l) = fixedIdeal (innerAction B.torus) l := by
      simp [fixedIdeal]
    refine Ideal.Quotient.eq_zero_iff_mem.1 ?_
    change pointHom (subgroupPoints I (universalPoint k (H ⧸ I))) (FDComod.coeff V e 0 q) = 0
    rw [hC, heξ, ← h, pointHom_levi_mul_coeffMap hv hξv hξ hlt (hl' ▸ hm), ← mul_one u,
      pointHom_opposite_mul_coeffMap B hξ hlt hu, pointHom_one, FDComod.counit_coeffMap, ← heξ,
      e.coord_apply, e.repr_self, Finsupp.single_eq_of_ne hq.symm, map_zero, mul_zero]
  · rw [hC, heξ, he, FDComod.apply_coeffMap_of_forall V hξ, hξv, one_smul]
  · obtain ⟨F, hF, hle⟩ := Submodule.exists_le_ker_of_lt_top (W.comap (e.constr k a))
      (lt_top_iff_ne_top.2 fun h' => h (e.constr_basis k a q ▸
        (h' ▸ Submodule.mem_top : e q ∈ W.comap (e.constr k a))))
    obtain ⟨x, hx⟩ := DFunLike.ne_iff.1 hF
    obtain ⟨γ, hγ⟩ := exists_point_apply_act_ne_zero (c := F) (v₀ := (F x)⁻¹ • x)
      (by rw [map_smul, smul_eq_mul, inv_mul_cancel₀ hx]) (e.ne_zero 0)
    refine ⟨γ, fun h' => hγ (hle ?_)⟩
    rw [Submodule.mem_comap, FDComod.act_basis, map_sum]
    simpa only [map_smul, e.constr_basis, AlgHom.toLinearMap_apply] using h'
  · let L : H →ₗ[k] K := LinearMap.mulLeft k c ∘ₗ (pointHom g).toLinearMap
    have hL : FDComod.coeffSpan V ≤ (LinearMap.range j.toLinearMap).comap L := by
      rw [FDComod.coeffSpan_eq_span_of_basis V e _ (FDComod.coact_basis V e)]
      refine Submodule.span_le.2 ?_
      rintro _ ⟨⟨p, q⟩, rfl⟩
      exact (hg p q).imp fun _ => Eq.symm
    obtain ⟨u, m, n, hu, hm, -, h⟩ := exists_opposite_mul_levi_mul_integral hH B hl hχ hv hξv hξ hlt
      hV hj (g := g) (c := c)
        (fun η w => (hL (FDComod.coeffMap_mem_coeffSpan V η w)).imp fun _ => Eq.symm)
        (by rwa [hC, heξ, he] at hu)
    exact ⟨u, m, n, fun a ha => hu a (attractorIdeal_le_unipotentIdeal _ _ ha), hm, h⟩
  · rw [hC]
    exact Submodule.span_mono (Set.image_mono fun x hx => apply_le_of_isHighestWeight hH B hm hV hx)
      (apply_coeffMap_mem_span _ _ _)

end MainEquivalence
