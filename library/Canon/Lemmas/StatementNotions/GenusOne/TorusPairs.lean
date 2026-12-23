/-
Integral fractions on the commuting pairs of a torus and its normaliser.
-/
import Canon.Lemmas.AffineGroup.Smooth
import Canon.Lemmas.Comodule.ExternalTensor
import Canon.Lemmas.LanglandsSpectral.LS.InvariantIdeals
import Canon.Lemmas.StatementNotions.CommutingPairs.FiniteOrder
import Canon.Lemmas.StatementNotions.GenusOne.IntegralFractions
import Canon.Lemmas.StatementNotions.GenusOne.TorusNormaliser
import Canon.Lemmas.Unicity.Density

/-!
# Integral fractions on commuting pairs

The commuting pairs of a point of a torus and a point of its normaliser are the disjoint union of
finitely many cosets of subgroups of the square of the group, one for each coset of the torus in the
normaliser.  Affine groups are smooth in characteristic zero, so an integral fraction is a function
on each coset, and the functions are glued by the Chinese remainder theorem.

## Main results

* `StatementNotions.GenusOne.exists_forall_mul_sub_eq_zero`: the case of one coset.
* `StatementNotions.GenusOne.exists_mul_productMap_eq`
-/

noncomputable section

open AffineGroup StatementNotions.CommutingPairs Polynomial TensorProduct
open HopfAlgebra hiding Points

namespace StatementNotions.GenusOne

/-- **Integral fractions on a coset of a group of points** are functions. -/
theorem exists_forall_mul_sub_eq_zero.{u} {k A : Type u} [Field k] [CharZero k] [CommRing A]
    [HopfAlgebra k A] [Algebra.FiniteType k A] (S : Subgroup (Points k A k)) (z : Points k A k)
    {f g : A} {p : A[X]} (hp : p.Monic) (h : ∀ s ∈ S, (z * s).hom ((p.scaleRoots f).eval g) = 0) :
    ∃ e, ∀ s ∈ S, (z * s).hom (f * e - g) = 0 := by
  let I : Ideal A := ⨅ s ∈ S, RingHom.ker s.hom
  have hI (a) : a ∈ I ↔ ∀ s ∈ S, s.hom a = 0 := by simp [I, Submodule.mem_iInf]
  have : I.IsHopfIdeal k := LanglandsSpectral.isHopfIdeal_of_forall_mem_iff S hI
  have := smooth_of_finiteType_of_charZero k (A ⧸ I)
  have : Nontrivial (A ⧸ I) := (Bialgebra.counitAlgHom k (A ⧸ I)).toRingHom.domain_nontrivial
  -- functions on the coset
  let ψ : A →+* A ⧸ I := (Ideal.Quotient.mk I).comp (leftShiftEquiv z.hom : A →+* A)
  have hψ (a) : ψ a = 0 ↔ ∀ s ∈ S, (z * s).hom a = 0 :=
    Ideal.Quotient.eq_zero_iff_mem.trans <| (hI _).trans <| forall₂_congr fun s _ ↦
      Eq.congr_left (apply_leftShift z.hom s.hom a)
  have hψ' : Function.Surjective ψ :=
    Ideal.Quotient.mk_surjective.comp (leftShiftEquiv z.hom).surjective
  obtain ⟨c, hc⟩ := dvd_of_eval_scaleRoots k (f := ψ f) (g := ψ g) (hp.map ψ) (by
    rw [← map_scaleRoots _ _ _ (by simp [hp.leadingCoeff]), eval_map, eval₂_at_apply, (hψ _).2 h])
  obtain ⟨e, rfl⟩ := hψ' c
  exact ⟨e, (hψ _).1 (by rw [map_sub, map_mul, hc, sub_self])⟩

variable {H : Type} [CommRing H] [HopfAlgebra ℂ H]

/-- A pair of points as a point of the square of the group. -/
def pairPoint : Points ℂ H ℂ × Points ℂ H ℂ →* Points ℂ (H ⊗[ℂ] H) ℂ where
  toFun x := .of (Algebra.TensorProduct.productMap x.1.hom x.2.hom)
  map_one' := WithConv.ofConv_injective (Algebra.TensorProduct.ext' fun a b ↦ by
    change Algebra.TensorProduct.productMap _ _ (a ⊗ₜ[ℂ] b) = (1 : Points ℂ (H ⊗[ℂ] H) ℂ).hom _
    simp [mul_comm])
  map_mul' x y := by
    let z (x : Points ℂ H ℂ × Points ℂ H ℂ) : WithConv (H ⊗[ℂ] H →ₐ[ℂ] ℂ) :=
      .toConv (Algebra.TensorProduct.productMap x.1.hom x.2.hom)
    let i := FDComod.includeLeftBialgHom ℂ H H
    let j := FDComod.includeRightBialgHom ℂ H H
    have hi (x) : (z x).ofConv.comp (i : H →ₐ[ℂ] H ⊗[ℂ] H) = x.1.hom :=
      Algebra.TensorProduct.productMap_left ..
    have hj (x) : (z x).ofConv.comp (j : H →ₐ[ℂ] H ⊗[ℂ] H) = x.2.hom :=
      Algebra.TensorProduct.productMap_right ..
    refine WithConv.ofConv_injective (Algebra.TensorProduct.ext ?_ ?_)
    · have h := AlgHom.convMul_comp_bialgHom_distrib (z x) (z y) i
      rw [hi, hi] at h
      exact (hi (x * y)).trans h.symm
    · have h := AlgHom.convMul_comp_bialgHom_distrib (z x) (z y) j
      rw [hj, hj] at h
      exact (hj (x * y)).trans h.symm

variable {Λ : Type} [AddCommGroup Λ] {φ₀ : H →ₐc[ℂ] AddMonoidAlgebra ℂ Λ}

/-- A point that kills the equations of a closed torus is a point of the torus. -/
theorem exists_torusPoints_eq (hφ : Function.Surjective φ₀) {y : Points ℂ H ℂ}
    (hy : ∀ b, φ₀ b = 0 → y.hom b = 0) : ∃ τ, torusPoints φ₀ τ = y :=
  ⟨.of ((φ₀ : H →ₐ[ℂ] AddMonoidAlgebra ℂ Λ).liftOfSurjective hφ y.hom hy),
    WithConv.ofConv_injective (AlgHom.liftOfSurjective_comp ..)⟩

/-- **Integral fractions on the commuting pairs of the torus and its normaliser** are functions. -/
theorem exists_mul_productMap_eq [Algebra.FiniteType ℂ H] (hφ : Function.Surjective φ₀)
    {s : Finset (Points ℂ H ℂ)} (hs : (s : Set (Points ℂ H ℂ)) ⊆ torusNormaliser φ₀)
    (hs' : ∀ n ∈ torusNormaliser φ₀, ∃! m, m ∈ s ∧ ∃ τ, n = m * torusPoints φ₀ τ)
    {f g : H ⊗[ℂ] H} {p : (H ⊗[ℂ] H)[X]} (hp : p.Monic)
    (h : ∀ x y : Points ℂ H ℂ, Commute x y →
      Algebra.TensorProduct.productMap x.hom y.hom ((p.scaleRoots f).eval g) = 0) :
    ∃ e : H ⊗[ℂ] H, ∀ τ, ∀ n ∈ torusNormaliser φ₀, Commute (torusPoints φ₀ τ) n →
      Algebra.TensorProduct.productMap (torusPoints φ₀ τ).hom n.hom (f * e - g) = 0 := by
  have : Algebra.FiniteType ℂ (H ⊗[ℂ] H) := .trans (S := H) inferInstance inferInstance
  let T : Subgroup (Points ℂ H ℂ) := (torusPoints φ₀).range
  -- the pairs with second member in the coset of `m` are a coset of the subgroup `S m`
  let S (m : Points ℂ H ℂ) : Subgroup (Points ℂ (H ⊗[ℂ] H) ℂ) :=
    ((T ⊓ Subgroup.centralizer {m}).prod T).map pairPoint
  have hS (m a) : (∀ z ∈ S m, (pairPoint (1, m) * z).hom a = 0) ↔
      ∀ σ τ, Commute (torusPoints φ₀ σ) m → Algebra.TensorProduct.productMap
        (torusPoints φ₀ σ).hom (m * torusPoints φ₀ τ).hom a = 0 := by
    refine ⟨fun h σ τ hσ ↦ ?_, ?_⟩
    · have h := h _ ⟨(torusPoints φ₀ σ, torusPoints φ₀ τ),
        ⟨⟨⟨σ, rfl⟩, Subgroup.mem_centralizer_singleton_iff.2 hσ⟩, ⟨τ, rfl⟩⟩, rfl⟩
      rwa [← map_mul, Prod.mk_mul_mk, one_mul] at h
    · rintro h _ ⟨⟨_, _⟩, ⟨⟨⟨σ, rfl⟩, hσ⟩, ⟨τ, rfl⟩⟩, rfl⟩
      rw [← map_mul, Prod.mk_mul_mk, one_mul]
      exact h σ τ (Subgroup.mem_centralizer_singleton_iff.1 hσ)
  choose e he using fun m : s ↦ exists_forall_mul_sub_eq_zero (S m) (pairPoint (1, m)) hp
    ((hS m _).2 fun σ τ hσ ↦ h _ _ (hσ.mul_right ((commute_torus σ τ).map _)))
  -- the equations of the cosets
  let J (m : s) : Ideal (H ⊗[ℂ] H) := ⨅ z ∈ S m, RingHom.ker (pairPoint (1, m.1) * z).hom
  have hJ (m a) : a ∈ J m ↔ ∀ z ∈ S m, (pairPoint (1, m.1) * z).hom a = 0 := by
    simp [J, Submodule.mem_iInf]
  have hpt {m : s} {z : H ⊗[ℂ] H →ₐ[ℂ] ℂ} (hz : J m ≤ RingHom.ker z) :
      ∃ τ, Points.of (z.comp Algebra.TensorProduct.includeRight) = m.1 * torusPoints φ₀ τ := by
    let y : Points ℂ H ℂ := .of (z.comp Algebra.TensorProduct.includeRight)
    obtain ⟨τ, hτ⟩ := exists_torusPoints_eq hφ (y := m.1⁻¹ * y) fun b hb ↦ by
      refine (apply_leftShift m.1⁻¹.hom y.hom b).symm.trans
        (hz ((hJ m _).2 ((hS m _).2 fun σ τ _ ↦ ?_)))
      refine (Algebra.TensorProduct.productMap_right_apply ..).trans
        ((apply_leftShift m.1⁻¹.hom (m.1 * torusPoints φ₀ τ).hom b).trans ?_)
      change (m.1⁻¹ * (m.1 * torusPoints φ₀ τ)).hom b = 0
      rw [inv_mul_cancel_left]
      exact (congrArg τ.hom hb).trans (map_zero _)
    exact ⟨τ, by rw [hτ, mul_inv_cancel_left]⟩
  obtain ⟨a, ha⟩ := Ideal.exists_forall_sub_mem_ideal (I := J) (fun m m' hne ↦ by
    by_contra hco
    obtain ⟨P, hP, hle⟩ := Ideal.exists_le_maximal _ fun h ↦ hco (Ideal.isCoprime_iff_sup_eq.2 h)
    obtain ⟨z, rfl⟩ := Unicity.exists_algHom_ker_eq (k := ℂ) P
    obtain ⟨τ, hτ⟩ := hpt (le_sup_left.trans hle)
    have hn := mul_mem (hs m.2) (Subgroup.le_normalizer ⟨τ, rfl⟩)
    exact hne (Subtype.ext ((hs' _ hn).unique ⟨m.2, τ, rfl⟩
      ⟨m'.2, (hpt (le_sup_right.trans hle)).imp fun τ' hτ' ↦ hτ.symm.trans hτ'⟩))) e
  refine ⟨a, fun τ n hn hτ ↦ ?_⟩
  obtain ⟨m, ⟨hm, σ, rfl⟩, -⟩ := hs' n hn
  have hτ' : Commute (torusPoints φ₀ τ) m := by
    simpa using hτ.mul_right ((commute_torus τ σ).map (torusPoints φ₀)).inv_right
  have h1 := (hS m _).1 ((hJ ⟨m, hm⟩ _).1 (ha ⟨m, hm⟩)) τ σ hτ'
  rw [map_sub, sub_eq_zero] at h1
  rw [map_sub, map_mul, h1, ← map_mul, ← map_sub]
  exact (hS m _).1 (he ⟨m, hm⟩) τ σ hτ'

end StatementNotions.GenusOne

end
