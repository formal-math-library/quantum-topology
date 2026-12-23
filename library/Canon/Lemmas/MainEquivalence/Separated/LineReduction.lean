import Canon.Lemmas.AffineGroup.Torsor.HomInjective
import Canon.Lemmas.LanglandsSpectral.LS.NilpotentReduction
import Canon.Lemmas.MainEquivalence.Separated.HorizontalParabolic
import Canon.Lemmas.MainEquivalence.Separated.PointReduction
import Canon.Lemmas.FurtherProofs.SemistableCriterion.AdjointRows

/-!
# Parabolic subgroups of horizontal lines

Let `T` be the algebra of a torsor of a semisimple group over `S`, with a derivation over a
derivation of `S` that keeps no ideal. A section of the coadjoint bundle that spans a horizontal
line, with constant invariants, determines a proper parabolic subgroup and an ideal of `T`, kept by
the derivation. Sections of the adjoint bundle are sections of the coadjoint bundle by an invariant
form.

## Main definitions

* `HopfAlgebra.coadjointOfRow`: the section of the coadjoint bundle of one of the adjoint bundle.

## Main results

* `HopfAlgebra.IsReductive.exists_parabolic_ideal_of_lift_eq_zero`: nilpotent lines.
* `HopfAlgebra.IsReductive.exists_parabolic_ideal_of_line`: all horizontal lines.
-/

noncomputable section

universe u

open TensorProduct WithConv LanglandsSpectral MainEquivalence

attribute [local instance 100] LieRing.ofAssociativeRing
attribute [local instance] FDComod.lieActionLieRingModule FDComod.lieActionLieModule

namespace HopfAlgebra

section

variable {k H T : Type u} [Field k] [CommRing H] [HopfAlgebra k H] [CommRing T] [Algebra k T]
  {c : PointDerivation k H →ₗ[k] T}

/-- Polynomials of degree `n` on a horizontal line. -/
theorem derivation_lift_eq_mul {δ : Derivation k T T} {a : T} (h : ∀ ξ, δ (c ξ) = a * c ξ) {n : ℕ}
    {p : SymmetricAlgebra k (PointDerivation k H)}
    (hp : p ∈ LinearMap.range (SymmetricAlgebra.ι k (PointDerivation k H)) ^ n) :
    δ (SymmetricAlgebra.lift c p) = n * a * SymmetricAlgebra.lift c p := by
  induction hp using Submodule.pow_induction_on_left' with
  | algebraMap r => simp
  | add x y i hx hy hx' hy' => rw [map_add, map_add, hx', hy', mul_add]
  | mem_mul m hm i x hx hx' =>
    obtain ⟨ξ, rfl⟩ := hm
    rw [map_mul, δ.leibniz, hx', SymmetricAlgebra.lift_ι_apply, h]
    push_cast
    simp only [smul_eq_mul]
    ring

variable [Algebra.FiniteType k H] [IsAlgClosed k] [CharZero k] {ρ : RightComodule k H T}

/-- Invariant polynomials on an equivariant map are invariant. -/
theorem lift_mem_invariants (hρ : ρ.IsAlgebraCoaction)
    (hc : ∀ ξ, ρ.coact (c ξ) = c.rTensor H (show PointDerivation k H ⊗[k] H from
      (adjointComodule k H).toRightComodule.coact ξ))
    {p : SymmetricAlgebra k (PointDerivation k H)}
    (hp : ∀ g : WithConv (H →ₐ[k] k), adjointOnPolynomials g p = p) :
    SymmetricAlgebra.lift c p ∈ ρ.invariants := by
  have h : hρ.algHom.comp (SymmetricAlgebra.lift c) =
      (Algebra.TensorProduct.map (SymmetricAlgebra.lift c) (AlgHom.id k H)).comp
        (adjointPolynomialCoact k H) := by
    refine SymmetricAlgebra.algHom_ext (LinearMap.ext fun ξ ↦ ?_)
    have h (z : PointDerivation k H ⊗[k] H) : c.rTensor H z =
        Algebra.TensorProduct.map (SymmetricAlgebra.lift c) (AlgHom.id k H)
          ((SymmetricAlgebra.ι k (PointDerivation k H)).rTensor H z) := by
      induction z with
      | zero => simp
      | add z w hz hw => simp only [map_add, hz, hw]
      | tmul ξ a => simp
    have h' : adjointPolynomialCoact k H (SymmetricAlgebra.ι k _ ξ) =
        (SymmetricAlgebra.ι k (PointDerivation k H)).rTensor H (show PointDerivation k H ⊗[k] H from
          (adjointComodule k H).toRightComodule.coact ξ) := SymmetricAlgebra.lift_ι_apply _ ξ
    exact (congrArg ρ.coact (SymmetricAlgebra.lift_ι_apply c ξ)).trans ((hc ξ).trans ((h _).trans
      (congrArg _ h'.symm)))
  refine RightComodule.mem_invariants.2 ((DFunLike.congr_fun h p).trans ?_)
  rw [AlgHom.comp_apply, adjointPolynomialCoact_eq_tmul_one hp]
  simp

end

section

variable {k H : Type u} [Field k] [CommRing H] [HopfAlgebra k H] [IsAlgClosed k]
  [CharZero k] [Algebra.FiniteType k H] [ConnectedSpace (PrimeSpectrum H)]
  {S T : Type u} [CommRing S] [Algebra k S] [CommRing T] [Algebra k T]
  [Algebra S T] [IsScalarTower k S T] [Algebra.FiniteType S T] {ρ : RightComodule k H T}
  {hρ : ρ.IsAlgebraCoaction} {c : PointDerivation k H →ₗ[k] T}
  (hc : ∀ ξ, ρ.coact (c ξ) = c.rTensor H (show PointDerivation k H ⊗[k] H from
    (adjointComodule k H).toRightComodule.coact ξ))
  (htor : hρ.IsTorsor S) {δ : Derivation k T T} {a : T} (hδc : ∀ ξ, δ (c ξ) = a * c ξ)
  {Ω : Type u} [Field Ω] [IsAlgClosed Ω] [Algebra k Ω] {ψ : S →ₐ[k] Ω}

include hc htor hδc in
/-- **A nilpotent horizontal line has a parabolic subgroup.** -/
theorem IsReductive.exists_parabolic_ideal_of_lift_eq_zero (hG : IsReductive k H)
    (hnil : ∀ n : ℕ, 0 < n →
      ∀ p ∈ LinearMap.range (SymmetricAlgebra.ι k (PointDerivation k H)) ^ n,
        (∀ g : WithConv (H →ₐ[k] k), adjointOnPolynomials g p = p) →
          SymmetricAlgebra.lift c p = 0)
    (hψ : Function.Injective ψ) (h0 : c ≠ 0) :
    ∃ (H' : Type u) (_ : CommRing H') (_ : HopfAlgebra k H') (π : H →ₐc[k] H'),
      IsParabolic π ∧ ¬ Function.Injective π ∧ ∃ (I : Ideal T) (x : T →ₐ[k] Ω),
        (∀ b ∈ I, δ b ∈ I) ∧ (∀ s : S, x (algebraMap S T s) = ψ s) ∧
        ∀ g : WithConv (H →ₐ[k] Ω), (∀ b ∈ I, hρ.act x g b = 0) ↔
          ∃ v : H' →ₐ[k] Ω, g = toConv (v.comp (π : H →ₐ[k] H')) := by
  obtain ⟨X₀, _, _, φ, ι₀, _, R, _, F, M, hnd⟩ := exists_orbit_data hG
  obtain ⟨E, hE, hEJM, hcover⟩ := exists_finite_orbit_representatives hnd F hG
  obtain ⟨e, heE, x, hx, hxc⟩ := exists_point_of_type hc hnd htor hnil F hE hcover ψ
  obtain ⟨he, f, y, hf, hyf⟩ := hEJM e heE
  obtain ⟨H', i₁, i₂, π, hπ, hker⟩ := exists_isParabolic_ker_eq hnd he hf F hyf
  set B := LieModule.traceForm k (PointDerivation k H) M
  set W := weightAtLeast k ⁅e, f⁆ 2
  have hact (g : WithConv (H →ₐ[k] Ω)) (η) :
      hρ.act x g (c η) = g.ofConv (orbitFunction k H (B e) η) := by
    rw [act_apply_eq_orbitFunction hc (a := 1) (l := B e) (fun η ↦ (hxc η).trans
      (one_apply_orbitFunction (B e) η).symm), one_mul]
  refine ⟨H', i₁, i₂, π, hπ, fun hinj ↦ h0 ?_, Ideal.span (c '' B.orthogonal W), x,
    fun b hb ↦ ?_, hx, fun g ↦ ⟨fun h ↦ ?_, ?_⟩⟩
  · -- otherwise the element is zero
    let b := BialgEquiv.ofBijective π ⟨hinj, hπ.1⟩
    have h1 : W = ⊥ := (Submodule.eq_bot_iff _).2 fun w hw ↦ hnd.1 w fun η ↦ by
      have h := map_mem_orthogonal_of_ker_eq hnd he hf hker
        (PointDerivation.map (b.symm : H' →ₐc[k] H) η) w hw
      rwa [show PointDerivation.map π (PointDerivation.map (b.symm : H' →ₐc[k] H) η) = η from
        PointDerivation.ext fun a ↦ congrArg (PointDerivation.toForm k H η)
          (b.symm_apply_apply a)] at h
    have h2 : e = 0 := (Submodule.mem_bot k).1 (h1 ▸ mem_weightAtLeast_two hf)
    let P : AffineTorsor k H S := ⟨T, ρ, hρ, htor⟩
    let r := reductionOfPoint (T := P) (BialgHom.id k H) x hx
    let r' : AffineTorsor.Hom ψ P (productTorsor k H Ω) :=
      { toAlgHom := r.toAlgHom
        isEquivariant := LinearMap.ext fun a ↦ (r.coact_apply a).symm
        map_algebraMap := r.map_algebraMap }
    refine LinearMap.ext fun η ↦ r'.injective hψ (Eq.trans ?_ (map_zero _).symm)
    change Algebra.TensorProduct.map x (AlgHom.id k H) (ρ.coact (c η)) = 0
    rw [hc]
    induction (show PointDerivation k H ⊗[k] H from
      (adjointComodule k H).toRightComodule.coact η) with
    | zero => simp
    | add z w hz hw => rw [map_add, map_add, hz, hw, add_zero]
    | tmul η a => simp [hxc, h2]
  · induction hb using Submodule.span_induction with
    | mem b hb =>
      obtain ⟨η, hη, rfl⟩ := hb
      rw [hδc]
      exact Ideal.mul_mem_left _ _ (Ideal.subset_span ⟨η, hη, rfl⟩)
    | zero => simp
    | add b b' _ _ hb hb' => rw [map_add]; exact add_mem hb hb'
    | smul t b hb' hb =>
      rw [smul_eq_mul, δ.leibniz, smul_eq_mul, smul_eq_mul]
      exact add_mem (Ideal.mul_mem_left _ _ hb) (Ideal.mul_mem_right _ _ hb')
  · have h1 : RingHom.ker (π : H →ₐ[k] H') ≤ RingHom.ker g.ofConv := by
      rw [hker, Ideal.span_le]
      rintro _ ⟨η, hη, rfl⟩
      exact (hact g η).symm.trans (h _ (Ideal.subset_span ⟨η, hη, rfl⟩))
    exact ⟨AlgHom.liftOfSurjective (π : H →ₐ[k] H') hπ.1 g.ofConv h1,
      WithConv.ofConv_injective (AlgHom.liftOfSurjective_comp _ _ _ _).symm⟩
  · rintro ⟨v, rfl⟩ b hb
    refine RingHom.mem_ker.1 ((Ideal.span_le (I := RingHom.ker (hρ.act x _))).2 ?_ hb)
    rintro _ ⟨η, hη, rfl⟩
    refine RingHom.mem_ker.2 ((hact _ η).trans ?_)
    exact (congrArg v (RingHom.mem_ker.1 (hker.ge (Ideal.subset_span ⟨η, hη, rfl⟩)))).trans
      (map_zero v)

variable [Algebra.FiniteType k S] {d : Derivation k S S}
  (hd : ∀ I : Ideal S, I ≠ ⊥ → (∀ a ∈ I, d a ∈ I) → I = ⊤)
  (hδ : ∀ s, δ (algebraMap S T s) = algebraMap S T (d s))

include hc htor hδc hd hδ in
/-- **A horizontal line in the coadjoint bundle has a parabolic subgroup**, if the invariants of a
section of it are constants. -/
theorem IsReductive.exists_parabolic_ideal_of_line [LieAlgebra.IsKilling k (PointDerivation k H)]
    (hG : IsReductive k H)
    (hconst : ∀ p, (∀ g : WithConv (H →ₐ[k] k), adjointOnPolynomials g p = p) →
      ∃ κ : k, algebraMap k T κ = SymmetricAlgebra.lift c p)
    (hψ : Function.Injective ψ) (h0 : c ≠ 0) :
    ∃ (H' : Type u) (_ : CommRing H') (_ : HopfAlgebra k H') (π : H →ₐc[k] H'),
      IsParabolic π ∧ ¬ Function.Injective π ∧ ∃ (I : Ideal T) (x : T →ₐ[k] Ω),
        (∀ b ∈ I, δ b ∈ I) ∧ (∀ s : S, x (algebraMap S T s) = ψ s) ∧
        ∀ g : WithConv (H →ₐ[k] Ω), (∀ b ∈ I, hρ.act x g b = 0) ↔
          ∃ v : H' →ₐ[k] Ω, g = toConv (v.comp (π : H →ₐ[k] H')) := by
  by_cases hnil : ∀ n : ℕ, 0 < n →
      ∀ p ∈ LinearMap.range (SymmetricAlgebra.ι k (PointDerivation k H)) ^ n,
        (∀ g : WithConv (H →ₐ[k] k), adjointOnPolynomials g p = p) →
          SymmetricAlgebra.lift c p = 0
  · exact hG.exists_parabolic_ideal_of_lift_eq_zero hc htor hδc hnil hψ h0
  push Not at hnil
  obtain ⟨n, hn, p, hp, hinv, hne⟩ := hnil
  obtain ⟨κ, hκ⟩ := hconst p hinv
  have hκ0 : κ ≠ 0 := by
    rintro rfl
    exact hne (hκ.symm.trans (map_zero _))
  have ha : a = 0 := by
    have h1 := derivation_lift_eq_mul hδc hp
    rw [← hκ, δ.map_algebraMap, mul_right_comm, eq_comm] at h1
    have h2 : IsUnit ((n : T) * algebraMap k T κ) := by
      rw [← map_natCast (algebraMap k T), ← map_mul]
      exact (mul_ne_zero (Nat.cast_ne_zero.2 hn.ne') hκ0).isUnit.map _
    exact h2.mul_right_eq_zero.1 h1
  let _ : Algebra S Ω := ψ.toRingHom.toAlgebra
  have := htor.faithfullyFlat
  have : Nontrivial S := ψ.toRingHom.domain_nontrivial
  have : Nontrivial T := (FaithfulSMul.algebraMap_injective S T).nontrivial
  obtain ⟨y⟩ := exists_algHom_of_flat (S := S) (R := T) Ω hψ
  let x₀ : T →ₐ[k] Ω := ⟨y.toRingHom, fun r ↦ by
    refine (congrArg y (IsScalarTower.algebraMap_apply k S T r)).trans ((y.commutes _).trans ?_)
    exact ψ.commutes r⟩
  let b := Module.finBasis k (PointDerivation k H)
  let s : Ω ⊗[k] Module.Dual k (PointDerivation k H) := ∑ i, x₀ (c (b i)) ⊗ₜ b.coord i
  have hs : coadjointValue s = x₀.toLinearMap ∘ₗ c := b.ext fun i ↦ by
    simp [s, coadjointValue, Finsupp.single_apply]
  have hs' : ¬ IsNilpotentCoadjoint s := fun h ↦ by
    have h1 := isNilpotentCoadjoint_iff_points.1 h n hn p hp hinv
    have h2 : SymmetricAlgebra.lift (x₀.toLinearMap ∘ₗ c) = x₀.comp (SymmetricAlgebra.lift c) :=
      SymmetricAlgebra.algHom_ext (LinearMap.ext fun ξ ↦ by simp)
    rw [hs, h2, AlgHom.comp_apply, ← hκ, AlgHom.commutes, map_eq_zero] at h1
    exact hκ0 h1
  obtain ⟨H', i₁, i₂, π, hπ, hinj, I, x, hI, hx, h⟩ := hG.exists_parabolic_ideal hc htor hd hδ
    (fun ξ ↦ by rw [hδc, ha, zero_mul]) x₀ (fun ξ ↦ LinearMap.congr_fun hs ξ) hs'
  exact ⟨H', i₁, i₂, π, hπ, hinj, I, x, hI, fun s ↦ (hx s).trans (y.commutes s), h⟩

end

section

variable {k H : Type u} [Field k] [CommRing H] [HopfAlgebra k H] [IsAlgClosed k]
  [CharZero k] [Algebra.FiniteType k H] {d : ℕ}
  (e : Module.Basis (Fin d) k (PointDerivation k H)) (M : FDComod k H)

/-- The coadjoint orbit of a trace form in a basis. -/
theorem sum_traceForm_smul_adjointCoeff (i : Fin d) (ξ : PointDerivation k H) :
    ∑ l, LieModule.traceForm k (PointDerivation k H) M (e l) ξ • adjointCoeff (k := k) e i l =
      orbitFunction k H (LieModule.traceForm k (PointDerivation k H) M (e i)) ξ := by
  have := isReduced_of_charZero (k := k) (H := H)
  refine sub_eq_zero.1 (OpenOrbit.eq_zero_of_forall_point (k := k) _ fun g ↦ ?_)
  rw [map_sub, sub_eq_zero]
  refine Eq.trans ?_ (point_orbitFunction _ (toConv g) ξ).symm
  have h1 : lieAdjointRepresentation k H (toConv g)⁻¹ (e i) =
      ∑ l, g (adjointCoeff (k := k) e i l) • e l := by
    refine (convAction_adjointComodule_point ((toConv g)⁻¹).ofConv _).symm.trans ?_
    refine (RightComodule.convAction_apply _ _ _).trans ?_
    refine (congrArg _ (congrArg _ (FDComod.coact_basis (adjointComodule k H) e i))).trans ?_
    rw [map_sum, map_sum]
    rfl
  rw [← traceForm_lieAdjointRepresentation M (toConv g)⁻¹, Representation.inv_self_apply, h1]
  simp [mul_comm]

variable {B : Type u} [CommRing B] [Algebra k B] (P : AffineTorsor k H B)

/-- The section of the coadjoint bundle of a section of the adjoint bundle. -/
def coadjointOfRow (v : Fin d → P) : PointDerivation k H →ₗ[k] P :=
  ∑ l, (LieModule.traceForm k (PointDerivation k H) M (e l)).smulRight (v l)

omit [IsAlgClosed k] [CharZero k] [Algebra.FiniteType k H] in
/-- A non-degenerate form keeps the sections of the adjoint bundle apart. -/
theorem eq_zero_of_coadjointOfRow
    (h : (LieModule.traceForm k (PointDerivation k H) M).Nondegenerate) {v : Fin d → P}
    (hv : coadjointOfRow e M P v = 0) : v = 0 := by
  refine funext fun i ↦ ?_
  have h1 := LinearMap.congr_fun hv (LinearMap.BilinForm.dualBasis _ h e i)
  have h2 (j) : LieModule.traceForm k (PointDerivation k H) M (e j)
      (LinearMap.BilinForm.dualBasis _ h e i) = if j = i then 1 else 0 :=
    (LieModule.traceForm_comm k (PointDerivation k H) M _ _).trans
      (LinearMap.BilinForm.apply_dualBasis_left h e i j)
  simpa [coadjointOfRow, h2, ite_smul] using h1

omit [IsAlgClosed k] [CharZero k] [Algebra.FiniteType k H] in
/-- Sections that span a horizontal line. -/
theorem derivation_coadjointOfRow {δ : Derivation k P P} {a : P} {v : Fin d → P}
    (h : ∀ i, δ (v i) = a * v i) (ξ : PointDerivation k H) :
    δ (coadjointOfRow e M P v ξ) = a * coadjointOfRow e M P v ξ := by
  simp only [coadjointOfRow, LinearMap.sum_apply, LinearMap.smulRight_apply, map_sum,
    Finset.mul_sum, mul_smul_comm, ← h]
  exact Finset.sum_congr rfl fun i _ ↦ δ.map_smul _ _

/-- The section of the coadjoint bundle is equivariant. -/
theorem coact_coadjointOfRow (v : P.rows (adjointCoeff (k := k) e)) (ξ : PointDerivation k H) :
    P.coaction.coact (coadjointOfRow e M P v ξ) = (coadjointOfRow e M P v).rTensor H
      (show PointDerivation k H ⊗[k] H from (adjointComodule k H).toRightComodule.coact ξ) := by
  have hv := (RightComodule.IsAlgebraCoaction.mem_equivariantRows _ _).1 v.2
  have h (z : PointDerivation k H ⊗[k] H) : (coadjointOfRow e M P v).rTensor H z =
      ∑ l, (v : Fin d → P) l ⊗ₜ TensorProduct.lid k H
        ((LieModule.traceForm k (PointDerivation k H) M (e l)).rTensor H z) := by
    induction z with
    | zero => simp
    | add z w hz hw => simp only [map_add, TensorProduct.tmul_add, Finset.sum_add_distrib, hz, hw]
    | tmul η a => simp [coadjointOfRow, TensorProduct.sum_tmul, TensorProduct.smul_tmul']
  refine Eq.trans ?_ (h _).symm
  simp only [coadjointOfRow, LinearMap.sum_apply, LinearMap.smulRight_apply, map_sum, map_smul, hv,
    Finset.smul_sum, ← TensorProduct.tmul_smul]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [← TensorProduct.tmul_sum, sum_traceForm_smul_adjointCoeff]
  rfl

end

end HopfAlgebra
