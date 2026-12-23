/-
Natural families of endomorphisms that detect U(g) on pull-backs.
-/
import Canon.Lemmas.ChainFactorization.CharacterVarietyFrobenius.TraceInvariants

/-!
# The enveloping algebra in the endomorphisms of the fibre functor

Every element of `U(𝔤)` is the value on the pull-backs along the quantum Frobenius of a family of
endomorphisms that commutes with all morphisms of `Rep_q(G)`: `e_i` and `f_i` come from
`E_i^(ℓ)` and `F_i^(ℓ)`, and `h_μ` from the grading.

* `ShortProofs.CharacterVariety.Model.exists_natural_pullFree`: the family of an element.
-/

open CategoryTheory QuantumGroup ReductiveDatum ChainFactorization
open QuantumGroup.ReductiveDatum.envelopingAlgebra
open ChainFactorization.IsFrobeniusMap (pullFree)

noncomputable section

namespace ShortProofs.CharacterVariety.Model

variable {I : Type} [Fintype I] {Λ : Type} [AddCommGroup Λ] [Module.Free ℤ Λ] [Module.Finite ℤ Λ]
  {G : ReductiveDatum I Λ} {q : ℂˣ}

/-- On an object of finite rank there is an endomorphism with given eigenvalues on the pieces. -/
theorem exists_endo_smul_weight (c : Λ → ℂ) (U : FreeLusztigRep G ℂ q) :
    ∃ f : Module.End ℂ U.obj.V, ∀ x, ∀ v ∈ U.obj.weight x, f v = c x • v := by
  classical
  have : Module.Finite ℂ U.obj.V := U.property.1
  obtain ⟨S, hS⟩ := U.obj.exists_finset_weight
  refine ⟨∑ x ∈ S, c x • U.obj.proj x, fun x v hv => ?_⟩
  simp only [LinearMap.sum_apply, LinearMap.smul_apply]
  by_cases hx : x ∈ S
  · rw [Finset.sum_eq_single x (fun y _ hy => by
      rw [U.obj.proj_of_mem_of_ne hv (Ne.symm hy), smul_zero]) (fun h => absurd hx h),
      U.obj.proj_of_mem hv]
  · have h0 : v = 0 := by
      rw [← U.obj.proj_of_mem hv, show U.obj.proj x = 0 from
        U.obj.linearMap_ext_of_finset hS fun z hz u hu =>
          U.obj.proj_of_mem_of_ne hu fun e => hx (e ▸ hz), LinearMap.zero_apply]
    simp [h0]

variable (hq : G.IsFrobeniusOrder q)

/-- The elements of `U(𝔤)` that are values of natural families on the pull-backs. -/
def IsDetected (a : G.envelopingAlgebra ℂ) : Prop :=
  ∃ z : ∀ U : FreeLusztigRep G ℂ q, Module.End ℂ U.obj.V,
    (∀ ⦃U U' : FreeLusztigRep G ℂ q⦄ (f : U ⟶ U'), f.hom.1 ∘ₗ z U = z U' ∘ₗ f.hom.1) ∧
    ∀ (V : ClassicalRep G ℂ) [Module.Finite ℂ V.V], z (pullFree hq V) = V.ρ a

theorem isDetected_algebraMap (r : ℂ) : IsDetected hq (algebraMap ℂ _ r) :=
  ⟨fun _ => r • LinearMap.id, fun _ _ f => by simp [LinearMap.comp_smul, LinearMap.smul_comp],
    fun V _ => by rw [AlgHom.commutes]; rfl⟩

theorem IsDetected.add {a b : G.envelopingAlgebra ℂ} (ha : IsDetected hq a)
    (hb : IsDetected hq b) : IsDetected hq (a + b) := by
  obtain ⟨y, hy, hy'⟩ := ha
  obtain ⟨z, hz, hz'⟩ := hb
  exact ⟨fun U => y U + z U, fun _ _ f => by rw [LinearMap.comp_add, LinearMap.add_comp, hy, hz],
    fun V _ => (congrArg₂ (· + ·) (hy' V) (hz' V)).trans (map_add V.ρ a b).symm⟩

theorem IsDetected.mul {a b : G.envelopingAlgebra ℂ} (ha : IsDetected hq a)
    (hb : IsDetected hq b) : IsDetected hq (a * b) := by
  obtain ⟨y, hy, hy'⟩ := ha
  obtain ⟨z, hz, hz'⟩ := hb
  exact ⟨fun U => y U ∘ₗ z U,
    fun _ _ f => by rw [← LinearMap.comp_assoc, hy, LinearMap.comp_assoc, hz,
        ← LinearMap.comp_assoc],
    fun V _ => (congrArg₂ (· ∘ₗ ·) (hy' V) (hz' V)).trans (map_mul V.ρ a b).symm⟩

include hq

/-- An element whose image under the Frobenius is `a` detects it. -/
theorem isDetected_quantumFrobenius (u : RestrictedUq G.latticeDatum ℂ q) :
    IsDetected hq (G.quantumFrobenius q u) :=
  ⟨fun U => U.obj.ρ u, fun _ _ f => f.hom.2.1 u, fun _ _ => rfl⟩

theorem isDetected_h (μ : Λ →+ ℤ) : IsDetected hq (ι G ℂ (lieAlgebra.h G ℂ μ)) := by
  choose z hz using fun U : FreeLusztigRep G ℂ q =>
    exists_endo_smul_weight (fun x => (μ x : ℂ) / (orderOf q : ℂ)) U
  refine ⟨z, fun U U' f => U.obj.linearMap_ext fun x v hv => ?_, fun V _ => ?_⟩
  · rw [LinearMap.comp_apply, LinearMap.comp_apply, hz U x v hv, hz U' x _ (f.hom.2.2 x v hv),
      map_smul]
  · refine (pullFree hq V).obj.linearMap_ext fun x v hv => ?_
    rw [hz _ x v hv]
    refine IsQuantumFrobenius.pullbackWeight_induction V.ρ
      (P := LinearMap.eqLocus (((μ x : ℂ) / (orderOf q : ℂ)) • (LinearMap.id : V.V →ₗ[ℂ] V.V))
        (V.ρ (ι G ℂ (lieAlgebra.h G ℂ μ)))) hv fun y hy w hw => ?_
    change ((μ x : ℂ) / (orderOf q : ℂ)) • w = V.ρ _ w
    rw [mem_weightSpace.1 hw, ← hy, map_nsmul, nsmul_eq_mul, Int.cast_mul, Int.cast_natCast,
      mul_div_cancel_left₀ _ (Nat.cast_ne_zero.2 (Nat.ne_of_gt (lt_trans one_pos hq.one_lt)))]

/-- **Every element of `U(𝔤)` is the value of a natural family on the pull-backs.** -/
theorem exists_natural_pullFree (a : G.envelopingAlgebra ℂ) : IsDetected hq a := by
  let S : Subalgebra ℂ (G.envelopingAlgebra ℂ) :=
    { carrier := {a | IsDetected hq a}
      mul_mem' := fun ha hb => ha.mul hq hb
      add_mem' := fun ha hb => ha.add hq hb
      algebraMap_mem' := isDetected_algebraMap hq }
  let L : LieSubalgebra ℂ (G.lieAlgebra ℂ) :=
    { S.toSubmodule.comap (ιLinear G ℂ) with
      lie_mem' := fun {x y} hx hy => by
        change ι G ℂ ⁅x, y⁆ ∈ S
        rw [envelopingAlgebra.ι_lie]
        exact S.sub_mem (S.mul_mem hx hy) (S.mul_mem hy hx) }
  have hFr := isQuantumFrobenius_quantumFrobenius_of_isFrobeniusOrder hq
  have hι : ∀ x : G.lieAlgebra ℂ, ι G ℂ x ∈ S := fun x => by
    refine lieAlgebra.mem_of_generators G ℂ L (fun μ => isDetected_h hq μ) (fun i => ?_)
      (fun i => ?_) x
    · change IsDetected hq (ι G ℂ _)
      rw [← envelopingAlgebra.E_one, ← hFr.map_E_mul hq i 1]
      exact isDetected_quantumFrobenius hq _
    · change IsDetected hq (ι G ℂ _)
      rw [← envelopingAlgebra.F_one, ← hFr.map_F_mul hq i 1]
      exact isDetected_quantumFrobenius hq _
  have hle : Algebra.adjoin ℂ (LinearMap.range (ιLinear G ℂ) : Set (G.envelopingAlgebra ℂ)) ≤ S :=
      by
    refine Algebra.adjoin_le ?_
    rintro _ ⟨x, rfl⟩
    exact hι x
  rw [adjoin_range_ιLinear] at hle
  exact hle Algebra.mem_top

end ShortProofs.CharacterVariety.Model

end
