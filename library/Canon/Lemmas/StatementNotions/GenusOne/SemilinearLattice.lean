/-
The twist on the lattice of a block of a quantum group.
-/
import Canon.Lemmas.StatementNotions.GenusOne.ExtendedTwist
import Canon.Lemmas.StatementNotions.GenusOne.GermTwist
import Canon.Lemmas.StatementNotions.GenusOne.QuantumConnection
import Canon.Lemmas.StatementNotions.GenusOne.SemilinearQuotient
import Canon.Lemmas.StatementNotions.GenusOne.TwistMatrix

/-!
# The twist on the lattice of a block

Lemmas only.  Near a commuting pair, a quantum group `B` over a ring `R` has a twist `θ` over an
extension `S` of `R`.  It extends to a block `D` over the functions on the torus.  If `θ` lifts to
the columns over `D` on an object, there is a semilinear automorphism of the lattice that a block of
`B` acts on.

## Main results

* `StatementNotions.GenusOne.exists_coaction_tmul`: the extension of a coaction.
* `StatementNotions.GenusOne.exists_twist_extension`: the twist of `D`.
* `StatementNotions.GenusOne.exists_semilinear_lattice`: the semilinear automorphism.
-/

open Module TensorProduct
open scoped Matrix

namespace StatementNotions.GenusOne

section Coaction

variable {k R S A E : Type*} [CommRing k] [CommRing R] [Algebra k R] [CommRing S] [Algebra k S]
  [Algebra R S] [IsScalarTower k R S] [Ring A] [Algebra k A] [Algebra R A] [IsScalarTower k R A]
  [Ring E] [Algebra k E]

/-- **The extension of a coaction** that is trivial on the scalars. -/
theorem exists_coaction_tmul {δ : A →ₐ[k] E ⊗[k] A}
    (hδ : ∀ r, δ (algebraMap R A r) = 1 ⊗ₜ algebraMap R A r) :
    ∃ Δ : S ⊗[R] A →ₐ[k] E ⊗[k] (S ⊗[R] A), ∀ s a, Δ (s ⊗ₜ a) = 1 ⊗ₜ (s ⊗ₜ 1) *
      secondLeg E (Algebra.TensorProduct.includeRight.restrictScalars k : A →ₐ[k] S ⊗[R] A)
        (δ a) := by
  let i : A →ₐ[k] S ⊗[R] A := Algebra.TensorProduct.includeRight.restrictScalars k
  let f : S →+* E ⊗[k] (S ⊗[R] A) :=
    (Algebra.TensorProduct.includeRight : S ⊗[R] A →ₐ[k] E ⊗[k] (S ⊗[R] A)).toRingHom.comp
      (Algebra.TensorProduct.includeLeft : S →ₐ[R] S ⊗[R] A).toRingHom
  have hf (s : S) : f s = 1 ⊗ₜ (s ⊗ₜ 1) := rfl
  obtain ⟨F, hF⟩ := exists_ringHom_tmul (R := R) (f := f)
    (g := ((secondLeg E i).comp δ).toRingHom) (fun s x => by
      rw [hf]
      induction x with
      | zero => simp
      | add x y hx hy => rw [mul_add, add_mul, hx, hy]
      | tmul e a =>
        rw [Algebra.TensorProduct.tmul_mul_tmul, Algebra.TensorProduct.tmul_mul_tmul, one_mul,
          mul_one]
        exact congrArg (e ⊗ₜ ·) (Algebra.commutes s a)) fun r => by
      change _ = secondLeg E i (δ (algebraMap R A r))
      rw [hδ, hf, Algebra.TensorProduct.map_tmul, map_one]
      exact congrArg (1 ⊗ₜ ·) (Algebra.TensorProduct.tmul_one_eq_one_tmul r)
  refine ⟨{ F with commutes' := fun c => ?_ }, hF⟩
  refine (hF (algebraMap k S c) 1).trans ?_
  rw [map_one, mul_one]
  exact (AlgHom.commutes
    (Algebra.TensorProduct.includeRight : S ⊗[R] A →ₐ[k] E ⊗[k] (S ⊗[R] A)) c)

/-- Algebra maps on the two legs commute. -/
private theorem map_secondLeg {E' C : Type*} [Ring E'] [Algebra k E'] [Ring C] [Algebra k C]
    (m : E →ₐ[k] E') (f : A →ₐ[k] C) (x : E ⊗[k] A) :
    Algebra.TensorProduct.map m (.id k C) (secondLeg E f x) =
      secondLeg E' f (Algebra.TensorProduct.map m (.id k A) x) := by
  induction x with
  | zero => simp
  | add x y hx hy => simp only [map_add, hx, hy]
  | tmul e a => rfl

end Coaction

/-- **The twist on the extension of a block** by the functions on the torus. -/
theorem exists_twist_extension {k M : Type*} [Field k] [AddCommGroup M]
    {W : Subgroup (M ≃ₗ[ℤ] M)} {L : AddSubgroup M} (hW : ∀ w ∈ W, ∀ x, w x - x ∈ L)
    {c : Multiplicative M →* kˣ} {v : M ≃ₗ[ℤ] M} (hv : v ∈ W)
    (hvc : ∀ x ∈ L, c (.ofAdd (v x)) = c (.ofAdd x))
    -- the block and its extension
    {R S F H D : Type*} [CommRing R] [CommRing S] [Algebra R S] [Ring F] [Algebra R F]
    [Algebra (stableGerms W c) F] [CommRing H] [Algebra R H] [Algebra (torusGerm k M) H] [Ring D]
    [Algebra R D] [Algebra H D] [IsScalarTower R H D] {φ : F →ₐ[R] D}
    (hφ : ∀ d, d ∈ Submodule.span H (Set.range φ))
    (hφc : ∀ z : stableGerms W c, φ (algebraMap _ F z) =
      algebraMap H D (algebraMap (torusGerm k M) H z))
    (hφ0 : ∀ x : H ⊗[R] F, Algebra.TensorProduct.lift (Algebra.ofId H D) φ
      (fun h _ => Algebra.commute_algebraMap_left h _) x = 0 →
        x ∈ Ideal.span (Set.range fun z : stableGerms W c =>
          1 ⊗ₜ[R] algebraMap _ F z - algebraMap (torusGerm k M) H z ⊗ₜ 1))
    -- the twists
    {B : Type*} [Ring B] [Algebra R B] {p : B →ₐ[R] F} {θ : S ⊗[R] B ≃+* S ⊗[R] B} {ψ : S ≃+* S}
    {η : S ⊗[R] F ≃+* S ⊗[R] F} (hηθ : ∀ a, η (Algebra.TensorProduct.map (.id S S) p a) =
      Algebra.TensorProduct.map (.id S S) p (θ a)) (hη : ∀ s, η (s ⊗ₜ 1) = ψ s ⊗ₜ 1)
    (hηv : ∀ z z' : stableGerms W c, (z' : torusGerm k M) = v • (z : torusGerm k M) →
      η (1 ⊗ₜ algebraMap _ F z) = 1 ⊗ₜ algebraMap _ F z')
    {κ : S ⊗[R] H ≃+* S ⊗[R] H} (hκ : ∀ s, κ (s ⊗ₜ 1) = ψ s ⊗ₜ 1)
    (hκv : ∀ y : torusGerm k M, κ (1 ⊗ₜ algebraMap _ H y) = 1 ⊗ₜ algebraMap _ H (v • y)) :
    ∃ θ' : S ⊗[R] D ≃+* S ⊗[R] D, (∀ s, θ' (s ⊗ₜ 1) = ψ s ⊗ₜ 1) ∧
      (∀ u, θ' (Algebra.TensorProduct.map (.id R S) (φ.comp p) u) =
        Algebra.TensorProduct.map (.id R S) (φ.comp p) (θ u)) ∧
      ∀ u, θ' (Algebra.TensorProduct.map (.id R S) (IsScalarTower.toAlgHom R H D) u) =
        Algebra.TensorProduct.map (.id R S) (IsScalarTower.toAlgHom R H D) (κ u) := by
  have h (v : M ≃ₗ[ℤ] M) (hv : v ∈ W) (hvc : ∀ x ∈ L, c (.ofAdd (v x)) = c (.ofAdd x))
      (z : stableGerms W c) :
      ∃ z' : stableGerms W c, (z' : torusGerm k M) = v • (z : torusGerm k M) :=
    ⟨⟨_, smul_mem_stableGerms hW hv hvc z.2⟩, rfl⟩
  have hg {y y' : torusGerm k M} (h : y' = v • y) :
      κ (1 ⊗ₜ algebraMap _ H y) = 1 ⊗ₜ algebraMap _ H y' := by rw [hκv, h]
  obtain ⟨θ', h1, h2⟩ := exists_ringEquiv_extension hφ
    (X := Set.range fun z : stableGerms W c => (algebraMap _ F z, algebraMap (torusGerm k M) H z))
    (Set.forall_mem_range.2 hφc) (fun x hx => by rw [← Set.range_comp]; exact hφ0 x hx) hη hκ
    (Set.forall_mem_range.2 fun z => by
      obtain ⟨z', hz'⟩ := h v hv hvc z
      exact ⟨_, ⟨z', rfl⟩, hηv z z' hz', hg hz'⟩)
    (Set.forall_mem_range.2 fun z => by
      obtain ⟨z', hz'⟩ := h v⁻¹ (W.inv_mem hv) (fun x hx => by
        have h := L.add_mem (hW v⁻¹ (W.inv_mem hv) x) hx
        rw [sub_add_cancel] at h
        rw [← hvc _ h]
        exact congrArg (fun y => c (.ofAdd y)) (v.apply_symm_apply x)) z
      have hz : (z : torusGerm k M) = v • (z' : torusGerm k M) := by rw [hz', smul_inv_smul]
      exact ⟨_, ⟨z', rfl⟩, hηv z' z hz, hg hz⟩)
  have h3 (u : S ⊗[R] B) : Algebra.TensorProduct.map (.id R S) (φ.comp p) u =
      Algebra.TensorProduct.map (.id R S) φ (Algebra.TensorProduct.map (.id S S) p u) :=
    DFunLike.congr_fun (Algebra.TensorProduct.map_id_comp φ p) u
  refine ⟨θ', fun s => ?_, fun u => by rw [h3, h1, hηθ, ← h3], h2⟩
  have h := h1 (s ⊗ₜ 1)
  rw [hη] at h
  simpa using h

/-- **The semilinear automorphism of the lattice of a block.** -/
theorem exists_semilinear_lattice {k R S U B : Type*} [Field k] [CommRing R] [IsDomain R]
    [Algebra k R] [CommRing S] [Algebra k S] [Algebra R S] [IsScalarTower k R S] [Module.Flat R S]
    [Ring U] [HopfAlgebra k U] [Ring B] [Algebra k B] [Algebra R B] [IsScalarTower k R B]
    {j : U →ₐ[k] B} (hj : Submodule.span R (Set.range j) = ⊤)
    -- the coaction on an object
    {V ι : Type*} [AddCommGroup V] [Module k V] [Fintype ι] [DecidableEq ι] {b : Basis ι k V}
    {ρ : U →ₐ[k] End k V} {δ₀ : B →ₐ[k] End k V ⊗[k] B}
    (hδ₀ : ∀ u, δ₀ (j u) = secondLeg _ j (firstLeg ρ u))
    (hδR : ∀ r, δ₀ (algebraMap R B r) = 1 ⊗ₜ algebraMap R B r)
    -- the twist
    {ψ : S ≃+* S} {θ : S ⊗[R] B ≃+* S ⊗[R] B} (hθ : ∀ s, θ (s ⊗ₜ 1) = ψ s ⊗ₜ 1)
    {i τ : U →ₐ[k] S ⊗[R] B} (hi : ∀ u, i u = 1 ⊗ₜ j u) (hτ : ∀ u, θ (i u) = τ u)
    {P : End k V ⊗[k] U}
    (hΘ : ∀ Δ : S ⊗[R] B →ₐ[k] End k V ⊗[k] (S ⊗[R] B), (∀ s, Δ (s ⊗ₜ 1) = 1 ⊗ₜ (s ⊗ₜ 1)) →
      (∀ u, Δ (i u) = secondLeg _ i (firstLeg ρ u)) → ∃ Θ : (End k V ⊗[k] (S ⊗[R] B))ˣ,
        (∀ u, Θ * Δ (τ u) = secondLeg _ τ (firstLeg ρ u) * Θ) ∧
        Θ * secondLeg _ i P = secondLeg _ τ P * Θ)
    -- an extension `D` of the algebra, and the twist on it
    {D H : Type*} [Ring D] [Algebra k D] [Algebra R D] [IsScalarTower k R D] [CommRing H]
    [Algebra R H] [Algebra H D] [IsScalarTower R H D] {c : B →ₐ[R] D}
    {κ : S ⊗[R] H ≃+* S ⊗[R] H} {θ' : S ⊗[R] D ≃+* S ⊗[R] D}
    (hθ' : ∀ u, θ' (Algebra.TensorProduct.map (.id R S) c u) =
      Algebra.TensorProduct.map (.id R S) c (θ u))
    (hκ : ∀ u, θ' (Algebra.TensorProduct.map (.id R S) (IsScalarTower.toAlgHom R H D) u) =
      Algebra.TensorProduct.map (.id R S) (IsScalarTower.toAlgHom R H D) (κ u))
    -- an idempotent that is equivalent to its twist
    {e : D} (he : e * e = e) {a a' : S ⊗[R] D} (ha : θ' (1 ⊗ₜ e) * a = a * (1 ⊗ₜ e))
    (ha' : (1 ⊗ₜ e) * a' = a' * θ' (1 ⊗ₜ e)) {r : R} (hr : r ≠ 0)
    (haa' : r • (a * a' - θ' (1 ⊗ₜ e)) = 0) (ha'a : r • (a' * a - 1 ⊗ₜ e) = 0)
    -- the lattice of a block
    {F N : Type*} [Ring F] [Algebra R F] {p : B →ₐ[R] F} (hp : Function.Surjective p)
    {η : S ⊗[R] F ≃+* S ⊗[R] F} (hη : ∀ a, η (Algebra.TensorProduct.map (.id S S) p a) =
      Algebra.TensorProduct.map (.id S S) p (θ a))
    [AddCommGroup N] [Module R N] [Module.Finite R N] [IsTorsionFree R N] [Module F N]
    [IsScalarTower R F N] [Module H N] [IsScalarTower R H N] {δ : B →ₐ[R] Matrix ι ι D}
    (hδ : ∀ u, δ (j u) = (basisMatrix b (firstLeg ρ u)).map fun u => c (j u)) {X : Matrix ι ι D}
    (hX : X = (basisMatrix b P).map fun u => c (j u)) {χ : H} (hχ : κ (1 ⊗ₜ χ) = 1 ⊗ₜ χ)
    {π : (ι → D) →ₗ[R] N} (hπ : Function.Surjective π) (hπF : ∀ a w, π (δ a *ᵥ w) = p a • π w)
    (hπH : ∀ (a : H) w, π (a • w) = a • π w)
    (hπ0 : ∀ w, π w = 0 ↔ ∃ r : R, r ≠ 0 ∧ ∃ u : ι → D, ∀ i,
      r • (w i * e) = ((X *ᵥ u) i - χ • u i) * e) :
    ∃ σ : Extend R S N ≃+ Extend R S N, (∀ (u : S ⊗[R] F) n, σ (u • n) = η u • σ n) ∧
      ∀ (c : S ⊗[R] H) n, σ (c • n) = κ c • σ n := by
  let m : End k V →ₐ[k] Matrix ι ι k := (LinearMap.toMatrixAlgEquiv b).toAlgHom
  have hm (u) : firstLeg (m.comp ρ) u = Algebra.TensorProduct.map m (.id k U) (firstLeg ρ u) := by
    have h (x : U ⊗[k] U) : Algebra.TensorProduct.map (m.comp ρ) (.id k U) x =
        Algebra.TensorProduct.map m (.id k U) (Algebra.TensorProduct.map ρ (.id k U) x) := by
      induction x with
      | zero => simp
      | add x y hx hy => simp only [map_add, hx, hy]
      | tmul x y => rfl
    exact h _
  obtain ⟨Δ, hΔ⟩ := exists_coaction_tmul (S := S) hδR
  have hi' : i = (Algebra.TensorProduct.includeRight.restrictScalars k).comp j :=
    AlgHom.ext hi
  obtain ⟨Θ, hΘ₁, hΘ₂⟩ := hΘ Δ (fun s => by rw [hΔ, map_one, map_one, mul_one]) fun u => by
    rw [hi, hΔ, hδ₀, ← Algebra.TensorProduct.one_def, ← Algebra.TensorProduct.one_def, one_mul, hi']
    exact (DFunLike.congr_fun (Algebra.TensorProduct.map_id_comp ..) _).symm
  obtain ⟨d, d', T, Y, hd, hY, hd', hT, hTY⟩ := exists_twist_matrix hj (ρ := m.comp ρ)
    (δ := (Algebra.TensorProduct.map m (.id k B)).comp δ₀) (fun u => by
      rw [AlgHom.comp_apply, hδ₀, map_secondLeg, hm]) (fun r => by
      rw [AlgHom.comp_apply, hδR, Algebra.TensorProduct.map_tmul, map_one]; rfl) hθ hθ'
    (Δ := (Algebra.TensorProduct.map m (.id k _)).comp Δ) (fun s a => by
      rw [AlgHom.comp_apply, hΔ, map_mul, map_secondLeg, Algebra.TensorProduct.map_tmul, map_one]
      rfl) (τ := τ) (fun u => (congrArg θ (hi u).symm).trans (hτ u))
    (Θ.isUnit.map (Algebra.TensorProduct.map m (.id k _))) (fun u => by
      rw [AlgHom.comp_apply, ← map_mul, hΘ₁, map_mul, map_secondLeg, hm])
    (X := Algebra.TensorProduct.map m (.id k U) P) (by
      rw [← map_secondLeg, ← map_secondLeg, ← map_mul, ← map_mul, ← hi', hΘ₂])
  have hδd : δ = d := by
    refine AlgHom.toLinearMap_injective (LinearMap.ext_on_range hj fun u => ?_)
    change δ (j u) = d (j u)
    rw [hδ, ← hd, AlgHom.comp_apply, hδ₀, map_secondLeg]
    refine Eq.trans ?_ (matrixOfTensor_secondLeg (c.restrictScalars k) _).symm
    rw [matrixOfTensor_secondLeg, Matrix.map_map]
    rfl
  have hXY : X = Y := by
    rw [hX, ← hY]
    exact (matrixOfTensor_secondLeg ((c.restrictScalars k).comp j) _).symm
  subst hδd hXY
  have hψ (s : S) : θ' (s ⊗ₜ 1) = ψ s ⊗ₜ 1 := by
    have h := hθ' (s ⊗ₜ 1)
    rw [hθ] at h
    simpa using h
  let _ : Module B N := Module.compHom N (p : B →+* F)
  have : IsScalarTower R B N := .of_algebraMap_smul fun r n => by
    change p (algebraMap R B r) • n = r • n
    rw [p.commutes, algebraMap_smul]
  obtain ⟨σ, hσB, hσH⟩ := exists_semilinear_quotient_of_mul hπ hπF hπH hπ0 (θ := θ) (θ' := θ')
    (κ := κ) (ψ := ψ) hψ hκ hχ hd' hT hTY he ha ha' hr haa' ha'a
  have hp' (u : S ⊗[R] B) (n : Extend R S N) :
      Algebra.TensorProduct.map (.id S S) p u • n = u • n := by
    induction u with
    | zero => simp
    | add u v hu hv => rw [map_add, add_smul, add_smul, hu, hv]
    | tmul s a =>
      induction n using Extend.induction_on with
      | zero => simp
      | add n n' hn hn' => rw [smul_add, smul_add, hn, hn']
      | tmul t n =>
        rw [Extend.tmul_smul_tmul]
        exact Extend.tmul_smul_tmul R s t (p a) n
  refine ⟨σ, fun u n => ?_, hσH⟩
  obtain ⟨u, rfl⟩ := LinearMap.lTensor_surjective S (g := p.toLinearMap) hp u
  change σ (Algebra.TensorProduct.map (.id S S) p u • n) =
    η (Algebra.TensorProduct.map (.id S S) p u) • σ n
  rw [hp', hσB, hη, hp']

end StatementNotions.GenusOne
