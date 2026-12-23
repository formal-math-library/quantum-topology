/-
Weights of a reductive group as linear forms on its Lie algebra.
-/
import Canon.Lemmas.Links3.QuantumGroup.ReductiveLieAlgebraFinite
import Canon.Lemmas.Links3.QuantumGroup.VermaAction
import Canon.Published3.QuantumGroup.PositiveHalfCounit
import Mathlib.Algebra.Lie.InvariantForm
import Mathlib.LinearAlgebra.BilinearForm.Properties

/-!
# Weights as linear forms on the Lie algebra of a root datum

The Chevalley generators `e i` of the Lie algebra `𝔤` of a root datum are not zero, since `𝔤` maps
to Serre's Lie algebra of its Cartan matrix, which acts on Verma modules.  So every weight `x` is a
linear form on the Cartan subalgebra, with the value `⟨x, μ⟩` on `h μ`, and a nondegenerate
invariant symmetric form identifies the weights with members of the Cartan subalgebra.

## Main results

* `Published3.ReductiveLie.exists_serreHom`: the map to Serre's Lie algebra.
* `Published3.ReductiveLie.e_ne_zero`: the generators `e i` are not zero.
* `Published3.ReductiveLie.exists_weightForm`: weights as linear forms.
* `Published3.ReductiveLie.exists_weightVector`: weights in the Cartan subalgebra.
-/

open QuantumGroup QuantumGroup.ReductiveDatum QuantumGroup.ReductiveDatum.lieAlgebra Module

namespace Published3.ReductiveLie

/-- The generators `h i` of Serre's Lie algebra of a Cartan datum are not zero. -/
theorem serreH_ne_zero {I : Type*} [DecidableEq I] (C : CartanDatum I) (k : Type*) [Field k]
    (i : I) :
    serreH k C.cartan i ≠ 0 := fun h0 => by
  obtain ⟨ρ, ⟨-, hρ⟩, -⟩ := Published3.QuantumGroup.PositiveHalf.existsUnique_vermaAction (k := k)
    (C := C) 1
  have h1 := (hρ i).2
  rw [h0, map_zero, map_zero, LinearMap.zero_apply, Pi.one_apply, one_smul] at h1
  have h2 := congrArg (Published3.QuantumGroup.PositiveHalf.counit k 1 C) h1
  rw [map_zero, map_one] at h2
  exact zero_ne_one h2

/-- Homogeneous elements whose degrees do not cancel are orthogonal for an invariant form. -/
theorem form_eq_zero_of_degree {k L : Type*} [Field k] [CharZero k] [LieRing L] [LieAlgebra k L]
    {κ : LinearMap.BilinForm k L} {d : L} (hi : κ.lieInvariant L) {m n : ℤ} (hmn : m + n ≠ 0)
    {x y : L}
    (hx : ⁅d, x⁆ = (m : k) • x) (hy : ⁅d, y⁆ = (n : k) • y) : κ x y = 0 := by
  have h := hi d x y
  rw [hx, hy, map_smul, map_smul, LinearMap.smul_apply, smul_eq_mul, smul_eq_mul, ← sub_eq_zero,
    sub_neg_eq_add, ← add_mul, ← Int.cast_add] at h
  exact (mul_eq_zero.1 h).resolve_left (Int.cast_ne_zero.2 hmn)

variable {I : Type*} [Fintype I] {Λ : Type*} [AddCommGroup Λ] [Module.Free ℤ Λ]
  [Module.Finite ℤ Λ] (G : ReductiveDatum I Λ) (k : Type*) [Field k] [CharZero k]

/-- The Lie algebra of a root datum maps to Serre's Lie algebra of its Cartan matrix. -/
theorem exists_serreHom [DecidableEq I] :
    ∃ φ : G.lieAlgebra k →ₗ⁅k⁆ Matrix.ToLieAlgebra k G.cartan.cartan,
      (∀ i, φ (e G k i) = serreE k G.cartan.cartan i) ∧
      (∀ i, φ (f G k i) = serreF k G.cartan.cartan i) ∧
      ∀ i, φ (h G k (G.coroot i)) = serreH k G.cartan.cartan i := by
  set A := G.cartan.cartan
  let M := A.transpose.map (Int.cast : ℤ → k)
  have hM : IsUnit M.det := by
    rw [show M.det = ((A.transpose.det : ℤ) : k) from (RingHom.map_det
      (Int.castRingHom k) A.transpose).symm]
    exact isUnit_iff_ne_zero.2 (Int.cast_ne_zero.mpr
      (Matrix.nondegenerate_iff_det_ne_zero.mp G.isFiniteType.nondegenerate_transpose))
  let c (μ : Λ →+ ℤ) : I → k := M⁻¹.mulVec fun j => (μ (G.root j) : k)
  have hc (μ : Λ →+ ℤ) (j : I) : ∑ i, c μ i * (A i j : k) = (μ (G.root j) : k) := by
    have h1 : M.mulVec (c μ) = fun j => (μ (G.root j) : k) := by
      rw [Matrix.mulVec_mulVec, Matrix.mul_nonsing_inv _ hM, Matrix.one_mulVec]
    rw [← congrFun h1 j]
    exact Finset.sum_congr rfl fun i _ => mul_comm _ _
  have hcoroot (i : I) : c (G.coroot i) = Pi.single i 1 := by
    have h1 : (fun j => (G.coroot i (G.root j) : k)) = M.mulVec (Pi.single i 1) := by
      ext j
      rw [G.coroot_root, Matrix.mulVec_single_one]
      rfl
    change M⁻¹.mulVec _ = _
    rw [h1, Matrix.mulVec_mulVec, Matrix.nonsing_inv_mul _ hM, Matrix.one_mulVec]
  let h' : (Λ →+ ℤ) →+ Matrix.ToLieAlgebra k A :=
    AddMonoidHom.mk' (fun μ => ∑ i, c μ i • serreH k A i) fun μ ν => by
      have h1 : c (μ + ν) = c μ + c ν := by
        change M⁻¹.mulVec _ = M⁻¹.mulVec _ + M⁻¹.mulVec _
        rw [← Matrix.mulVec_add]
        refine congrArg M⁻¹.mulVec (funext fun j => ?_)
        rw [Pi.add_apply, AddMonoidHom.add_apply, Int.cast_add]
      simp only [h1, Pi.add_apply, add_smul, Finset.sum_add_distrib]
  have hh' (μ : Λ →+ ℤ) : h' μ = ∑ i, c μ i • serreH k A i := rfl
  have h1 (i : I) : h' (G.coroot i) = serreH k A i := by
    rw [hh', hcoroot, Finset.sum_eq_single i (fun j _ hj => by rw [Pi.single_eq_of_ne hj,
      zero_smul])
      fun hi => absurd (Finset.mem_univ i) hi, Pi.single_eq_same, one_smul]
  refine ⟨lift G h' (serreE k A) (serreF k A) (fun μ ν => ?_) (fun μ j => ?_) (fun μ j => ?_)
    (fun i => by rw [serre_lie_E_F_self, h1]) (fun i j hij => serre_lie_E_F_of_ne k A hij)
    (fun i j hij => ?_) (fun i j hij => ?_), fun i => lift_e _ _ _ _ _ _ _ _ _ _ i,
    fun i => lift_f _ _ _ _ _ _ _ _ _ _ i, fun i => (lift_h _ _ _ _ _ _ _ _ _ _ _).trans (h1 i)⟩
  · simp only [hh', sum_lie, lie_sum, smul_lie, lie_smul, serre_lie_H_H, smul_zero,
      Finset.sum_const_zero]
  · simp only [hh', sum_lie, smul_lie, serre_lie_H_E, smul_smul]
    rw [← Finset.sum_smul, hc]
  · simp only [hh', sum_lie, smul_lie, serre_lie_H_F, smul_neg, smul_smul, Finset.sum_neg_distrib]
    rw [← Finset.sum_smul, hc]
  · rw [serreExp_eq G.cartan hij]
    exact serre_ad_E k A i j
  · rw [serreExp_eq G.cartan hij]
    exact serre_ad_F k A i j

/-- The Chevalley generators `e i` are not zero. -/
theorem e_ne_zero (i : I) : e G k i ≠ 0 := fun h0 => by
  classical
  obtain ⟨φ, -, -, hH⟩ := exists_serreHom G k
  refine serreH_ne_zero G.cartan k i ?_
  rw [← hH, ← lie_e_f, h0, zero_lie, map_zero]

/-- There are combinations of the simple roots with any values on the simple coroots. -/
theorem exists_sum_root (x : I → k) :
    ∃ c : I → k, ∀ i, ∑ j, c j * (G.cartan.cartan i j : k) = x i := by
  classical
  have hM : IsUnit (G.cartan.cartan.map (Int.cast : ℤ → k)) := by
    rw [Matrix.isUnit_iff_isUnit_det, show (G.cartan.cartan.map (Int.cast : ℤ → k)).det =
      ((G.cartan.cartan.transpose.det : ℤ) : k) by
        rw [Matrix.det_transpose]; exact (RingHom.map_det (Int.castRingHom k) G.cartan.cartan).symm]
    exact isUnit_iff_ne_zero.2 (Int.cast_ne_zero.mpr
      (Matrix.nondegenerate_iff_det_ne_zero.mp G.isFiniteType.nondegenerate_transpose))
  obtain ⟨c, hc⟩ := Matrix.mulVec_surjective_iff_isUnit.2 hM x
  exact ⟨c, fun i => (Finset.sum_congr rfl fun j _ => mul_comm _ _).trans (congrFun hc i)⟩

variable {k} in
/-- An additive function of the coweights that vanishes on the simple coroots extends to the Lie
algebra. -/
theorem exists_character (c : (Λ →+ ℤ) →+ k) (hc : ∀ i, c (G.coroot i) = 0) :
    ∃ χ : Module.Dual k (G.lieAlgebra k), ∀ μ, χ (h G k μ) = c μ := by
  let _ : LieRing k := LieRing.ofAssociativeRing
  have h0 (a b : k) : ⁅a, b⁆ = 0 := by rw [Ring.lie_def, mul_comm, sub_self]
  exact ⟨(lift G c (fun _ => 0) (fun _ => 0) (fun _ _ => h0 _ _) (fun _ _ => by rw [h0, smul_zero])
    (fun _ _ => by rw [h0, smul_zero, neg_zero]) (fun i => by rw [h0, hc]) (fun _ _ _ => h0 _ _)
    (fun _ _ _ => map_zero _) (fun _ _ _ => map_zero _)).toLinearMap,
    fun μ => lift_h _ _ _ _ _ _ _ _ _ _ μ⟩

/-- **Weights as linear forms.** A weight of the group is a linear form on its Lie algebra, which
takes the value `⟨x, μ⟩` on the element `h μ` of the Cartan subalgebra. -/
theorem exists_weightForm (x : Λ) :
    ∃ χ : Module.Dual k (G.lieAlgebra k), ∀ μ : Λ →+ ℤ, χ (h G k μ) = (μ x : k) := by
  obtain ⟨c, hc⟩ := exists_sum_root G k fun i => (G.coroot i x : k)
  have hξ (i : I) : ∃ ξ : Module.Dual k (G.lieAlgebra k), ξ (e G k i) = 1 := by
    obtain ⟨ξ, hξ⟩ := not_forall.1 (mt (Module.forall_dual_apply_eq_zero_iff k _).1
      (e_ne_zero G k i))
    exact ⟨(ξ (e G k i))⁻¹ • ξ, inv_mul_cancel₀ hξ⟩
  choose ξ hξ using hξ
  obtain ⟨χ, hχ⟩ := exists_character G (AddMonoidHom.mk' (fun μ : Λ →+ ℤ =>
    (μ x : k) - ∑ j, c j * (μ (G.root j) : k)) fun μ ν => by
      simp only [AddMonoidHom.add_apply, Int.cast_add, mul_add, Finset.sum_add_distrib]
      ring) fun i => by
      simp only [AddMonoidHom.mk'_apply, G.coroot_root, hc, sub_self]
  refine ⟨χ - ∑ j, c j • (ξ j ∘ₗ LieAlgebra.ad k _ (e G k j)), fun μ => ?_⟩
  have h1 (j : I) : ξ j ⁅e G k j, h G k μ⁆ = -(μ (G.root j) : k) := by
    rw [← lie_skew, lie_h_e, map_neg, map_smul, hξ, smul_eq_mul, mul_one]
  simp [hχ, h1]

section Form

variable {G k} {κ : LinearMap.BilinForm k (G.lieAlgebra k)}

/-- An invariant form pairs the Cartan subalgebra with itself only: the pairings of any element with
it are those of a member. -/
theorem exists_mem_span_form_eq (hi : κ.lieInvariant (G.lieAlgebra k)) (x : G.lieAlgebra k) :
    ∃ t ∈ Submodule.span k (Set.range (h G k)),
      ∀ u ∈ Submodule.span k (Set.range (h G k)), κ x u = κ t u := by
  obtain ⟨d, hd, hde, hdf⟩ := exists_gradingElement G k
  have hx : x ∈ ⨆ n, degreePart k (e G k) (f G k) (h G k) n :=
    iSup_degreePart (sup_triangular_eq_top G k) ▸ Submodule.mem_top
  induction hx using Submodule.iSup_induction' with
  | mem n x hx =>
    by_cases hn : n = 0
    · rw [hn, degreePart_zero] at hx
      exact ⟨x, hx, fun u _ => rfl⟩
    · refine ⟨0, zero_mem _, fun u hu => ?_⟩
      rw [map_zero, LinearMap.zero_apply]
      refine form_eq_zero_of_degree (d := d) hi (m := n) (n := 0) (by omega) ?_ ?_
      · rw [← eigenspace_gradingElement hd hde hdf] at hx
        exact End.mem_eigenspace_iff.1 hx
      · rw [lie_eq_zero_of_mem_span hd hu, Int.cast_zero, zero_smul]
  | zero => exact ⟨0, zero_mem _, fun u _ => rfl⟩
  | add x y _ _ hx hy =>
    obtain ⟨t, ht, ht'⟩ := hx
    obtain ⟨u, hu, hu'⟩ := hy
    exact ⟨t + u, add_mem ht hu, fun z hz => by
      rw [map_add, map_add, LinearMap.add_apply, LinearMap.add_apply, ht' z hz, hu' z hz]⟩

/-- A nondegenerate invariant form is nondegenerate on the Cartan subalgebra. -/
theorem eq_of_form_eq (hκ : κ.Nondegenerate) (hi : κ.lieInvariant (G.lieAlgebra k)) (hs : κ.IsSymm)
    {t u : G.lieAlgebra k} (ht : t ∈ Submodule.span k (Set.range (h G k)))
    (hu : u ∈ Submodule.span k (Set.range (h G k)))
    (h0 : ∀ μ, κ t (h G k μ) = κ u (h G k μ)) : t = u := by
  refine (κ.toDual hκ).injective (LinearMap.ext fun x => ?_)
  change κ t x = κ u x
  obtain ⟨y, hy, hxy⟩ := exists_mem_span_form_eq hi x
  rw [hs.eq t x, hs.eq u x, hxy t ht, hxy u hu, hs.eq y t, hs.eq y u]
  clear hxy
  induction hy using Submodule.span_induction with
  | mem y hy => obtain ⟨μ, rfl⟩ := hy; exact h0 μ
  | zero => rw [map_zero, map_zero]
  | add y z _ _ hy hz => rw [map_add, map_add, hy, hz]
  | smul c y _ hy => rw [map_smul, map_smul, hy]

/-- **The weights in the Cartan subalgebra.** A nondegenerate invariant symmetric form identifies
the weights with members of the Cartan subalgebra. -/
theorem exists_weightVector (hκ : κ.Nondegenerate) (hi : κ.lieInvariant (G.lieAlgebra k))
    (hs : κ.IsSymm) : ∃ t : Λ →+ G.lieAlgebra k,
      (∀ x, t x ∈ Submodule.span k (Set.range (h G k))) ∧
        ∀ (x : Λ) (μ : Λ →+ ℤ), κ (t x) (h G k μ) = (μ x : k) := by
  have h1 (x : Λ) : ∃ t ∈ Submodule.span k (Set.range (h G k)),
      ∀ μ : Λ →+ ℤ, κ t (h G k μ) = (μ x : k) := by
    obtain ⟨χ, hχ⟩ := exists_weightForm G k x
    obtain ⟨t, ht, ht'⟩ := exists_mem_span_form_eq hi ((κ.toDual hκ).symm χ)
    refine ⟨t, ht, fun μ => ?_⟩
    rw [← ht' _ (Submodule.subset_span ⟨μ, rfl⟩), ← hχ]
    exact LinearMap.congr_fun ((κ.toDual hκ).apply_symm_apply χ) _
  choose t ht htμ using h1
  exact ⟨AddMonoidHom.mk' t fun x y => eq_of_form_eq hκ hi hs (ht _) (add_mem (ht x) (ht y))
    fun μ => by rw [map_add, LinearMap.add_apply, htμ, htμ, htμ, map_add, Int.cast_add], ht, htμ⟩

end Form

end Published3.ReductiveLie
