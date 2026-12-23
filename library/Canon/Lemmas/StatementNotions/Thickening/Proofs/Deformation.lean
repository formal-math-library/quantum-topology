/-
The deformation of the small moment map to an algebra map of the De Concini–Kac form.
-/
import Canon.Lemmas.StatementNotions.Thickening.Cochain
import Canon.Lemmas.StatementNotions.Thickening.Cocycle
import Canon.Lemmas.StatementNotions.Thickening.Proofs.Descent

/-!
# The deformation of the moment map

Let `A' → B` be an extension with square zero and `φ` an algebra map from the small quantum group to
`B` with a linear lift to `A'` that is exchanged with the elements by an action. The obstruction for
an algebra map is a two-cocycle with trivial coefficients. It becomes a coboundary on the De
Concini–Kac form, which so maps to `A'`. Where this map kills the central parameters the small
quantum group itself lifts.

## Main results

* `StatementNotions.Thickening.exists_deformation_of_cochain`: the deformation for any Hopf algebra.
* `StatementNotions.Thickening.exists_deformation`: the case of the small quantum group.
-/

open Coalgebra TensorProduct QuantumGroup

noncomputable section

namespace StatementNotions.Thickening

section Hopf

variable {k H A A' B : Type*} [Field k] [Ring H] [HopfAlgebra k H] [Ring A] [Algebra k A]
  [Ring A'] [Algebra k A'] [Ring B] [Algebra k B] {α : H →ₐ[k] Module.End k A} {π : A →ₐ[k] A'}
  {p : A' →ₐ[k] B}

/-- The value of a linear lift at one is central, with a central inverse. -/
private theorem exists_inverse_map_one (hπ : Function.Surjective π)
    (hp : ∀ a b, p a = 0 → p b = 0 → a * b = 0) {φ : H →ₐ[k] B} {θ : H →ₗ[k] A'}
    (hθ : ∀ h a, θ h * π a =
      ∑ i ∈ (ℛ k h).index, π (α ((ℛ k h).left i) a) * θ ((ℛ k h).right i))
    (hφ : ∀ h, p (θ h) = φ h) : ∃ z : A', (∀ a, Commute z a) ∧ p z = 1 ∧ θ 1 * z = 1 := by
  have h1 (a) : Commute (θ 1) a := by
    obtain ⟨a, rfl⟩ := hπ a
    have h := congrArg (LinearMap.mul' k A' ∘ₗ TensorProduct.map
      (π.toLinearMap ∘ₗ α.toLinearMap.flip a) θ) (ℛ k (1 : H)).eq
    rw [Bialgebra.comul_one, Algebra.TensorProduct.one_def, map_sum] at h
    exact (hθ 1 a).trans (h.trans (by simp))
  have h2 : p (θ 1 - 1) = 0 := by rw [map_sub, hφ, map_one, map_one, sub_self]
  refine ⟨1 - (θ 1 - 1), fun a => (Commute.one_left a).sub_left ((h1 a).sub_left (.one_left a)),
    by rw [map_sub, h2, map_one, sub_zero], ?_⟩
  have h := (Commute.one_left (θ 1 - 1)).mul_self_sub_mul_self_eq
  rwa [hp _ _ h2 h2, sub_zero, mul_one, add_sub_cancel, eq_comm] at h

/-- A corrected lift is exchanged with the elements like the lift. -/
private theorem exchange_of_correction {θ φ κ : H →ₗ[k] A'} (hθ : ∀ h a, θ h * π a =
      ∑ i ∈ (ℛ k h).index, π (α ((ℛ k h).left i) a) * θ ((ℛ k h).right i))
    (hκ : ∀ h a, Commute (κ h) (π a))
    (hφ : ∀ h, φ h = LinearMap.mul' k A' (TensorProduct.map θ κ (comul h))) (h : H) (a : A) :
    φ h * π a = ∑ i ∈ (ℛ k h).index, π (α ((ℛ k h).left i) a) * φ ((ℛ k h).right i) := by
  have h1 (h) : φ h = ∑ i ∈ (ℛ k h).index, θ ((ℛ k h).left i) * κ ((ℛ k h).right i) := by
    conv_lhs => rw [hφ, ← (ℛ k h).eq]
    simp
  have h2 := congrArg (LinearMap.mul' k A' ∘ₗ TensorProduct.map
    (π.toLinearMap ∘ₗ α.toLinearMap.flip a) (LinearMap.mul' k A' ∘ₗ TensorProduct.map θ κ))
    (sum_tmul_tmul_eq (ℛ k h) (fun i => ℛ k ((ℛ k h).left i)) fun i => ℛ k ((ℛ k h).right i))
  simp only [map_sum, LinearMap.comp_apply, TensorProduct.map_tmul, LinearMap.mul'_apply,
    AlgHom.toLinearMap_apply, LinearMap.flip_apply] at h2
  simp only [h1, Finset.mul_sum, Finset.sum_mul, mul_assoc, (hκ _ _).eq]
  rw [← h2]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [← mul_assoc, hθ, Finset.sum_mul]
  simp only [mul_assoc]

private theorem lTensor_map_comul {U : Type*} [Ring U] [Bialgebra k U] (s : U →ₐc[k] H) (x : U) :
    (s : U →ₐ[k] H).toLinearMap.lTensor H (Algebra.TensorProduct.map (s : U →ₐ[k] H)
      (AlgHom.id k U) (comul x)) = comul (s x) := by
  rw [← CoalgHomClass.map_comp_comul_apply]
  induction comul (R := k) x using TensorProduct.induction_on with
  | zero => simp
  | add t t' ht ht' => simp only [map_add, ht, ht']
  | tmul a b => rfl

private theorem rid_lTensor_map_comul {U : Type*} [Ring U] [Bialgebra k U] (s : U →ₐc[k] H)
    (x : U) : TensorProduct.rid k H (counit.lTensor H (Algebra.TensorProduct.map (s : U →ₐ[k] H)
      (AlgHom.id k U) (comul x))) = s x := by
  have h (t : U ⊗[k] U) : TensorProduct.rid k H (counit.lTensor H
      (Algebra.TensorProduct.map (s : U →ₐ[k] H) (AlgHom.id k U) t)) =
        s (TensorProduct.rid k U (counit.lTensor U t)) := by
    induction t using TensorProduct.induction_on with
    | zero => simp
    | add t t' ht ht' => simp only [map_add, ht, ht']
    | tmul a b => simp
  exact (h _).trans (by simp)

/-- **Deformations**: a linear lift of an algebra map along an extension with square zero gives an
algebra map of an algebra on which cocycles are coboundaries.  Where this map kills elements such
that cochains descend if they vanish there, the algebra map itself lifts. -/
theorem exists_deformation_of_cochain {A' : Type} [Ring A'] [Algebra k A'] {π : A →ₐ[k] A'}
    {p : A' →ₐ[k] B} {J U : Type*} [Ring U] [Bialgebra k U] {s : U →ₐc[k] H} {c : J → U}
    (hc : ∀ j, (s : U →ₗ[k] H).rTensor U (comul (c j)) = 1 ⊗ₜ c j)
    (hc0 : ∀ j, counit (R := k) (c j) = 0)
    (hU : ∀ {N : Type} [AddCommGroup N] [Module k N] {τ : H →ₗ[k] H →ₗ[k] N},
      (∀ a b c, counit (R := k) a • τ b c + τ a (b * c) =
        τ (a * b) c + counit (R := k) c • τ a b) →
      ∃ κ : U →ₗ[k] N, ∀ a b, κ (a * b) =
        counit (R := k) a • κ b + counit (R := k) b • κ a + τ (s a) (s b))
    (hH : ∀ {N : Type} [AddCommGroup N] [Module k N] {τ : H →ₗ[k] H →ₗ[k] N},
      (∀ a b c, counit (R := k) a • τ b c + τ a (b * c) =
        τ (a * b) c + counit (R := k) c • τ a b) →
      ∀ {κ : U →ₗ[k] N}, (∀ a b, κ (a * b) =
        counit (R := k) a • κ b + counit (R := k) b • κ a + τ (s a) (s b)) →
        (∀ j, κ (c j) = 0) → ∃ κ' : H →ₗ[k] N, ∀ a b, κ' (a * b) =
          counit (R := k) a • κ' b + counit (R := k) b • κ' a + τ a b)
    (hπ : Function.Surjective π) (hp : ∀ a b, p a = 0 → p b = 0 → a * b = 0) {φ : H →ₐ[k] B}
    {θ : H →ₗ[k] A'} (hθ : ∀ h a, θ h * π a =
      ∑ i ∈ (ℛ k h).index, π (α ((ℛ k h).left i) a) * θ ((ℛ k h).right i))
    (hφ : ∀ h, p (θ h) = φ h) :
    ∃ Θ : U →ₐ[k] A', (∀ x, p (Θ x) = φ (s x)) ∧ (∀ j a, Commute (Θ (c j)) a) ∧
      ∀ {A'' : Type} [Ring A''] [Algebra k A''] (σ : A' →ₐ[k] A''), (∀ j, σ (Θ (c j)) = 0) →
        ∃ φ' : H →ₐ[k] A'', (∀ h a, φ' h * σ (π a) = ∑ i ∈ (ℛ k h).index,
            σ (π (α ((ℛ k h).left i) a)) * φ' ((ℛ k h).right i)) ∧
          ∀ h, ∃ n, p n = 0 ∧ φ' h = σ (θ h + n) := by
  obtain ⟨z, hz, hpz, h1⟩ := exists_inverse_map_one hπ hp hθ hφ
  -- a lift that preserves one
  obtain ⟨θ₁, hθ₁⟩ : ∃ θ₁, θ₁ = LinearMap.mulRight k z ∘ₗ θ := ⟨_, rfl⟩
  have hθz (h) : θ₁ h = θ h * z := by rw [hθ₁]; rfl
  have hθ' (h a) : θ₁ h * π a =
      ∑ i ∈ (ℛ k h).index, π (α ((ℛ k h).left i) a) * θ₁ ((ℛ k h).right i) := by
    simp only [hθz, mul_assoc, (hz _).eq]
    rw [← mul_assoc, hθ, Finset.sum_mul]
    simp only [mul_assoc]
  have hφ' (h) : p (θ₁ h) = φ h := by rw [hθz, map_mul, hφ, hpz, mul_one]
  replace h1 : θ₁ 1 = 1 := (hθz 1).trans h1
  obtain ⟨τ, hτp, hτc, hτ, hθτ⟩ := exists_cocycle hπ hp hθ' hφ'
  -- the values of the cocycle
  let N : Submodule k A' := LinearMap.ker p.toLinearMap ⊓ (Subalgebra.center k A').toSubmodule
  have hN (a) (ha : a ∈ N) (b) (hb : b ∈ N) : a * b = 0 := hp a b ha.1 hb.1
  have hNc (a) (ha : a ∈ N) (b) : Commute a b :=
    ((Subalgebra.mem_center_iff (R := k)).1 ha.2 b).symm
  have hτN (a b) : τ a b ∈ N :=
    ⟨hτp a b, (Subalgebra.mem_center_iff (R := k)).2 fun x => (hτc a b x).symm⟩
  let τ' : H →ₗ[k] H →ₗ[k] N := LinearMap.mk₂ k (fun a b => ⟨τ a b, hτN a b⟩)
    (fun a b c => Subtype.ext (by simp)) (fun a b c => Subtype.ext (by simp))
    (fun a b c => Subtype.ext (by simp)) fun a b c => Subtype.ext (by simp)
  have hτ' (a b c) : counit (R := k) a • τ' b c + τ' a (b * c) =
      τ' (a * b) c + counit (R := k) c • τ' a b := Subtype.ext (hτ a b c)
  obtain ⟨κ, hκ⟩ := hU hτ'
  obtain ⟨Θ, hΘ⟩ := exists_algHom_of_cochain h1 hN (fun a ha h => hNc a ha _) hτN hθτ
    (Δ := (Algebra.TensorProduct.map (s : U →ₐ[k] H) (AlgHom.id k U)).comp
      (Bialgebra.comulAlgHom k U)) (ε := Bialgebra.counitAlgHom k U) (s := s)
    (lTensor_map_comul s) (rid_lTensor_map_comul s) (κ := N.subtype ∘ₗ κ) (fun x => (κ x).2)
    fun a b => congrArg N.subtype (hκ a b)
  have hΘc (j) : Θ (c j) = κ (c j) := by
    refine (hΘ _).trans ((congrArg _ (congrArg _ (hc j))).trans ?_)
    simp [h1, hc0]
  refine ⟨Θ, fun x => ?_, fun j a => hΘc j ▸ hNc _ (κ (c j)).2 a, fun {A''} _ _ σ hσ => ?_⟩
  · have h (t : H ⊗[k] U) : p (LinearMap.mul' k A' (TensorProduct.map θ₁ (Algebra.linearMap k A' ∘ₗ
        (Bialgebra.counitAlgHom k U).toLinearMap + N.subtype ∘ₗ κ) t)) =
          φ (TensorProduct.rid k H (counit.lTensor H t)) := by
      induction t using TensorProduct.induction_on with
      | zero => simp
      | add t t' ht ht' => simp only [map_add, ht, ht']
      | tmul h u =>
        have hu : p (κ u : A') = 0 := (κ u).2.1
        simp [hφ', hu, Algebra.algebraMap_eq_smul_one]
    exact (congrArg p (hΘ x)).trans ((h _).trans (congrArg φ (rid_lTensor_map_comul s x)))
  -- the lift of the algebra map itself
  let N' := N.map σ.toLinearMap
  let f : N →ₗ[k] N' := σ.toLinearMap.submoduleMap N
  have hN' (a) (ha : a ∈ N') (b) (hb : b ∈ N') : a * b = 0 := by
    obtain ⟨a, ha, rfl⟩ := ha
    obtain ⟨b, hb, rfl⟩ := hb
    exact (map_mul σ a b).symm.trans (by rw [hN a ha b hb, map_zero])
  have hNc' (a) (ha : a ∈ N') (b) : Commute a (σ b) := by
    obtain ⟨a, ha, rfl⟩ := ha
    exact (hNc a ha b).map σ
  obtain ⟨κ', hκ'⟩ := hH (τ := τ'.compr₂ f) (κ := f ∘ₗ κ)
    (fun a b c => by simpa using congrArg f (hτ' a b c))
    (fun a b => by simp [hκ]) fun j => Subtype.ext ((congrArg σ (hΘc j)).symm.trans (hσ j))
  obtain ⟨φ', hφ'⟩ := exists_algHom_of_cochain (θ := σ.toLinearMap ∘ₗ θ₁) (N := N')
    (τ := τ.compr₂ σ.toLinearMap) (Δ := Bialgebra.comulAlgHom k H)
    (ε := Bialgebra.counitAlgHom k H) (s := AlgHom.id k H) (κ := N'.subtype ∘ₗ κ')
    (by simp [h1]) hN' (fun a ha h => hNc' a ha _) (fun a b => ⟨_, hτN a b, rfl⟩)
    (fun a b => by simpa using congrArg σ (hθτ a b)) (fun x => by simp) (fun x => by simp)
    (fun x => (κ' x).2) fun a b => congrArg N'.subtype (hκ' a b)
  refine ⟨φ', exchange_of_correction (π := σ.comp π) (θ := σ.toLinearMap ∘ₗ θ₁)
    (φ := φ'.toLinearMap) (fun h a => by simpa using congrArg σ (hθ' h a)) (fun h a => ?_) hφ',
    fun h => ?_⟩
  · exact (Algebra.commute_algebraMap_left _ _).add_left (hNc' _ (κ' h).2 _)
  · suffices h' : ∀ t : H ⊗[k] H, ∃ n, p n = 0 ∧ LinearMap.mul' k A'' (TensorProduct.map
        (σ.toLinearMap ∘ₗ θ₁) (Algebra.linearMap k A'' ∘ₗ
          (Bialgebra.counitAlgHom k H).toLinearMap + N'.subtype ∘ₗ κ') t) =
          σ (θ (TensorProduct.rid k H (counit.lTensor H t)) + n) by
      obtain ⟨n, hn, h'⟩ := h' (comul h)
      exact ⟨n, hn, (hφ' h).trans (by simpa using h')⟩
    intro t
    induction t using TensorProduct.induction_on with
    | zero => exact ⟨0, map_zero p, by simp⟩
    | add t t' ht ht' =>
      obtain ⟨n, hn, ht⟩ := ht
      obtain ⟨n', hn', ht'⟩ := ht'
      refine ⟨n + n', by rw [map_add, hn, hn', add_zero], ?_⟩
      simp only [map_add, ht, ht']
      abel
    | tmul a b =>
      obtain ⟨m, hm, hb⟩ := (κ' b).2
      refine ⟨counit (R := k) b • (θ a * (z - 1)) + θ₁ a * m, ?_, ?_⟩
      · rw [map_add, map_smul, map_mul, map_mul, map_sub, hpz, map_one, sub_self, mul_zero,
          smul_zero, zero_add, show p m = 0 from hm.1, mul_zero]
      · simp [← show σ m = κ' b from hb, hθz, mul_add, mul_sub, Algebra.algebraMap_eq_smul_one,
          smul_sub]
        abel

end Hopf

open SmallHopf AzumayaFibre

variable {I : Type} [Fintype I] [DecidableEq I] {Λ : Type} [AddCommGroup Λ] [Module.Free ℤ Λ]
  [Module.Finite ℤ Λ] {G : ReductiveDatum I Λ} {q : ℂˣ} [hq : Fact (G.IsFrobeniusOrder q)]

/-- **The deformation of the moment map**: a linear lift along an extension with square zero gives
an algebra map of the De Concini–Kac form.  Where it kills the central parameters, the small quantum
group itself lifts. -/
theorem exists_deformation {D : RibbonDatum G ℂ q}
    (hD : ∀ x y : Λ, D.bicharacter (orderOf q • x) y = 1) {w : List I}
    (hw : G.cartan.IsLongestWord w) {A : Type*} [Ring A] [Algebra ℂ A]
    {α : SmallHopf G q →ₐ[ℂ] Module.End ℂ A} {A' B : Type} [Ring A'] [Algebra ℂ A'] [Ring B]
    [Algebra ℂ B] {π : A →ₐ[ℂ] A'} (hπ : Function.Surjective π) {p : A' →ₐ[ℂ] B}
    (hp : ∀ a b, p a = 0 → p b = 0 → a * b = 0) {φ : SmallHopf G q →ₐ[ℂ] B}
    {θ : SmallHopf G q →ₗ[ℂ] A'} (hθ : ∀ h a, θ h * π a =
      ∑ i ∈ (ℛ ℂ h).index, π (α ((ℛ ℂ h).left i) a) * θ ((ℛ ℂ h).right i))
    (hφ : ∀ h, p (θ h) = φ h) :
    ∃ Θ : Uq.deConciniKacSpecialization ℂ G.cartan q →ₐ[ℂ] A',
      (∀ x, p (Θ x) = φ (specToSmallHopf G q x)) ∧
      (∀ j a, Commute (Θ (centralParameter G q w j)) a) ∧
      ∀ {A'' : Type} [Ring A''] [Algebra ℂ A''] (σ : A' →ₐ[ℂ] A''),
        (∀ j, σ (Θ (centralParameter G q w j)) = 0) → ∃ φ' : SmallHopf G q →ₐ[ℂ] A'',
          (∀ h a, φ' h * σ (π a) = ∑ i ∈ (ℛ ℂ h).index,
            σ (π (α ((ℛ ℂ h).left i) a)) * φ' ((ℛ ℂ h).right i)) ∧
          ∀ h, ∃ n, p n = 0 ∧ φ' h = σ (θ h + n) := by
  let := Uq.specHopfAlgebra G.isFiniteType (isGoodValue (G := G) (q := q))
  let s : Uq.deConciniKacSpecialization ℂ G.cartan q →ₐc[ℂ] SmallHopf G q :=
    .ofAlgHom (specToSmallHopf G q) (AlgHom.ext counit_specToSmallHopf)
      (AlgHom.ext fun x => (comul_specToSmallHopf x).symm)
  refine exists_deformation_of_cochain (s := s)
    (fun j => rTensor_comulSpec_of_mem_lCenter hw (centralParameter_mem_lCenter hw j))
    (fun j => (counit_specToSmallHopf _).symm.trans ?_) (exists_cochain hD)
    (fun hτ _ hκ hκ0 => exists_cochain_smallHopf hw hτ hκ hκ0) hπ hp hθ hφ
  rw [specToSmallHopf_centralParameter hw, map_zero]

end StatementNotions.Thickening
