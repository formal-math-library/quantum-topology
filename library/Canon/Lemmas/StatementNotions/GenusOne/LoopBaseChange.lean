/-
The quantum group over its l-centre and the algebra of a loop.
-/
import Canon.Lemmas.StatementNotions.GenusOne.CoveringHom

/-!
# The quantum group as a base change of the algebra of a loop

Let `l` be the odd order of `q`, and `L` a subalgebra of the even part of the quantum group whose
fractions with denominators `K_(2 x)` are the even part.  Its intersection with the `l`-centre
contains the functions `O` on the classical group.  The quantum group over the `l`-centre `Z` is
the base change of `L` from `O` to `Z`.

* `StatementNotions.GenusOne.isBaseChange_of_evenPart`
-/

open Multiplicative QuantumGroup TensorProduct

noncomputable section

namespace StatementNotions.GenusOne

variable {I : Type} [Fintype I] {Λ : Type} [AddCommGroup Λ] [Module.Free ℤ Λ] [Module.Finite ℤ Λ]
  {G : ReductiveDatum I Λ} {q : ℂˣ}

open Uq.latticeSpecialization (K K_mul_K K_zero)

/-- Homomorphisms from the quantum group by their values on the algebra of a loop. -/
private theorem existsUnique_algHom_of_range (hq : Odd (orderOf q)) {L B : Type*} [Ring L]
    [Algebra ℂ L] [Ring B] [Algebra ℂ B] {φ : L →ₐ[ℂ] Uq.latticeSpecialization ℂ G.weightDatum q}
    (hφ : Function.Injective φ) (hφE : ∀ a, φ a ∈ evenPart G q)
    (hφK : ∀ x, (∀ i, 0 ≤ G.coroot i x) → K ℂ _ q (2 • x) ∈ φ.range)
    (hE : ∀ u ∈ evenPart G q, ∃ x, (∀ i, 0 ≤ G.coroot i x) ∧ K ℂ _ q (2 • x) * u ∈ φ.range)
    (j : L →ₐ[ℂ] B) (χ : Multiplicative Λ →* B) (hχ : ∀ y a, Commute (χ y) (j a))
    (hj : ∀ x, (∀ i, 0 ≤ G.coroot i x) → ∀ a, φ a = K ℂ _ q (orderOf q • 2 • x) →
      j a = χ (ofAdd (2 • x))) :
    ∃! F : Uq.latticeSpecialization ℂ G.weightDatum q →ₐ[ℂ] B,
      (∀ a, F (φ a) = j a) ∧ ∀ y, F (K ℂ _ q (orderOf q • y)) = χ (ofAdd y) := by
  have h : Uq.latticeSpecialization.map (AddMonoidHom.id Λ) (fun _ => rfl) (fun _ _ => rfl) =
      AlgHom.id ℂ (Uq.latticeSpecialization ℂ G.weightDatum q) := by
    refine AlgHom.ext_of_adjoin_eq_top Uq.latticeSpecialization.adjoin_eq_top ?_
    rintro _ ((⟨i, rfl⟩ | ⟨i, rfl⟩) | ⟨y, rfl⟩)
    · exact Uq.latticeSpecialization.map_E _ _ _ i
    · exact Uq.latticeSpecialization.map_F _ _ _ i
    · exact Uq.latticeSpecialization.map_K _ _ _ y
  have := existsUnique_algHom_of_evenPart hq (R := G.weightDatum) (f := AddMonoidHom.id Λ)
    Function.injective_id (fun _ => rfl) (fun _ _ => rfl) one_pos (Nat.coprime_one_left _)
    (fun y => ⟨1 • y, rfl⟩) hφ hφE hφK hE j χ hχ hj
  rwa [h] at this

/-- **The quantum group over its `l`-centre** comes from the algebra `L` of a loop over the
functions `O` on the group by a change of the base. -/
theorem isBaseChange_of_evenPart (hq : Odd (orderOf q)) {O L Z : Type*} [CommRing O] [Algebra ℂ O]
    [Ring L] [Algebra ℂ L] [Algebra O L] [IsScalarTower ℂ O L]
    {φ : L →ₐ[ℂ] Uq.latticeSpecialization ℂ G.weightDatum q} (hφ : Function.Injective φ)
    (hφE : ∀ a, φ a ∈ evenPart G q)
    (hφK : ∀ x, (∀ i, 0 ≤ G.coroot i x) → K ℂ _ q (2 • x) ∈ φ.range)
    (hE : ∀ u ∈ evenPart G q, ∃ x, (∀ i, 0 ≤ G.coroot i x) ∧ K ℂ _ q (2 • x) * u ∈ φ.range)
    -- the functions on the group
    (hOK : ∀ x, (∀ i, 0 ≤ G.coroot i x) →
      ∃ a : O, φ (algebraMap O L a) = K ℂ _ q (2 • orderOf q • x))
    (hO : ∀ u ∈ powerPart G q ⊓ evenPart G q, ∃ x, (∀ i, 0 ≤ G.coroot i x) ∧
      ∃ a : O, φ (algebraMap O L a) = K ℂ _ q (2 • orderOf q • x) * u)
    -- the centre
    [CommRing Z] [Algebra ℂ Z] [Algebra O Z] [IsScalarTower ℂ O Z]
    [Algebra Z (Uq.latticeSpecialization ℂ G.weightDatum q)]
    [IsScalarTower ℂ Z (Uq.latticeSpecialization ℂ G.weightDatum q)]
    [Module O (Uq.latticeSpecialization ℂ G.weightDatum q)]
    [IsScalarTower O Z (Uq.latticeSpecialization ℂ G.weightDatum q)]
    (hZ : Function.Injective (algebraMap Z (Uq.latticeSpecialization ℂ G.weightDatum q)))
    (hZK : ∀ x, K ℂ _ q (orderOf q • x) ∈
      (algebraMap Z (Uq.latticeSpecialization ℂ G.weightDatum q)).range)
    (hZO : ∀ t : Z, algebraMap Z (Uq.latticeSpecialization ℂ G.weightDatum q) t ∈
      Submodule.span ℂ {u | ∃ x, ∃ b ∈ powerPart G q ⊓ evenPart G q,
        K ℂ _ q (orderOf q • x) * b = u})
    {ψ : L →ₗ[O] Uq.latticeSpecialization ℂ G.weightDatum q} (hψ : ∀ a, ψ a = φ a) :
    IsBaseChange Z ψ := by
  let U := Uq.latticeSpecialization ℂ G.weightDatum q
  choose k hk using hZK
  let κ : Multiplicative Λ →* Z :=
    { toFun := fun x => k x.toAdd
      map_one' := hZ (by rw [hk, toAdd_one, smul_zero, K_zero, map_one])
      map_mul' := fun x y => hZ (by rw [hk, toAdd_mul, smul_add, ← K_mul_K, map_mul, hk, hk]) }
  have hOZ (a : O) : algebraMap Z U (algebraMap O Z a) = φ (algebraMap O L a) := by
    rw [← hψ, Algebra.algebraMap_eq_smul_one a (A := L), map_smul, hψ, map_one,
      ← algebraMap_smul Z a, Algebra.algebraMap_eq_smul_one (A := U)]
  -- the map from the quantum group to the base change
  obtain ⟨F, ⟨hFφ, hFK⟩, -⟩ := existsUnique_algHom_of_range hq hφ hφE hφK hE
    ((Algebra.TensorProduct.includeRight : L →ₐ[O] Z ⊗[O] L).restrictScalars ℂ)
    ((Algebra.TensorProduct.includeLeftRingHom : Z →+* Z ⊗[O] L).toMonoidHom.comp κ)
    (fun y a => by simp [Commute, SemiconjBy]) fun x hx a ha => by
      obtain ⟨s, hs⟩ := hOK x hx
      obtain rfl : algebraMap O L s = a := hφ (by rw [hs, ha, smul_comm])
      refine (Algebra.TensorProduct.tmul_one_eq_one_tmul s).symm.trans ?_
      exact congrArg (· ⊗ₜ[O] (1 : L)) (hZ ((hOZ s).trans (ha.trans (hk _).symm)))
  have hF (u) (hu : u ∈ Submodule.span ℂ {u | ∃ x, ∃ b ∈ powerPart G q ⊓ evenPart G q,
      K ℂ _ q (orderOf q • x) * b = u}) : ∃ t, algebraMap Z U t = u ∧ F u = t ⊗ₜ 1 := by
    induction hu using Submodule.span_induction with
    | mem u hu =>
      obtain ⟨x, b, hb, rfl⟩ := hu
      obtain ⟨y, -, s, hs⟩ := hO b hb
      have h : K ℂ _ q (orderOf q • x) * b =
          K ℂ _ q (orderOf q • (x - 2 • y)) * φ (algebraMap O L s) := by
        rw [hs, ← mul_assoc, K_mul_K, smul_sub, smul_comm 2, sub_add_cancel]
      refine ⟨k (x - 2 • y) * algebraMap O Z s, by rw [map_mul, hk, hOZ, h], ?_⟩
      rw [h, map_mul, hFK, hFφ]
      simp [κ]
    | zero => exact ⟨0, map_zero _, by rw [map_zero, zero_tmul]⟩
    | add u v _ _ hu hv =>
      obtain ⟨t, rfl, ht⟩ := hu
      obtain ⟨s, rfl, hs⟩ := hv
      exact ⟨t + s, map_add _ _ _, by rw [map_add, ht, hs, add_tmul]⟩
    | smul c u _ hu =>
      obtain ⟨t, rfl, ht⟩ := hu
      exact ⟨c • t, algebraMap.smul _ _ _, by rw [map_smul, ht, smul_tmul']⟩
  -- the map in the other direction
  let m : Z ⊗[O] L →ₗ[Z] U := ψ.liftBaseChange Z
  have hm (t a) : m (t ⊗ₜ a) = algebraMap Z U t * φ a := by
    rw [← Algebra.smul_def, ← hψ]
    rfl
  let μ : Z ⊗[O] L →ₐ[ℂ] U := .ofLinearMap (m.restrictScalars ℂ)
    ((hm 1 1).trans (by rw [map_one, map_one, one_mul]))
    (LinearMap.map_mul_of_map_mul_tmul (f := m) fun t s a b => by
      rw [hm, hm, hm, map_mul, map_mul, ← mul_assoc, ← mul_assoc, mul_assoc _ _ (φ a),
        Algebra.commutes s, ← mul_assoc])
  have hμ : μ.comp F = .id ℂ U :=
    (existsUnique_algHom_of_range hq hφ hφE hφK hE φ ((algebraMap Z U).toMonoidHom.comp κ)
      (fun y a => Algebra.commutes _ _) fun x hx a ha => ha.trans (hk _).symm).unique
      ⟨fun a => (congrArg μ (hFφ a)).trans ((hm 1 a).trans (by rw [map_one, one_mul])),
        fun y => (congrArg μ (hFK y)).trans ((hm _ 1).trans (by rw [map_one, mul_one]; rfl))⟩
      ⟨fun a => rfl, fun y => (hk y).symm⟩
  refine .of_equiv (.ofBijective m ⟨Function.LeftInverse.injective (g := F) fun x => ?_,
    fun u => ⟨F u, DFunLike.congr_fun hμ u⟩⟩) fun a =>
      (hm 1 a).trans (by rw [map_one, one_mul, hψ])
  induction x with
  | zero => rw [map_zero, map_zero]
  | add x y hx hy => rw [map_add, map_add, hx, hy]
  | tmul t a =>
    obtain ⟨s, hs, h⟩ := hF _ (hZO t)
    rw [hm, map_mul, h, hZ hs, hFφ]
    simp

end StatementNotions.GenusOne

end
