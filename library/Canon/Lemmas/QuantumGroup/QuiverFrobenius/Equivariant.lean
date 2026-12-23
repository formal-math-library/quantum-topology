/-
Equivariance through quantum Frobenius is checked on generators.
-/
import Canon.Lemmas.ChainFactorization.GlModuleAlgebraTransport
import Canon.Lemmas.QuantumGroup.QuiverFrobenius.NaturalAction
import Canon.Lemmas.QuantumGroup.RestrictedCharacter
import Mathlib.RingTheory.Coalgebra.Convolution

/-!
# Reduction of equivariance to generators

A homomorphism `φ` from a module algebra to one over the source of a bialgebra map `f` is
equivariant exactly when two algebra homomorphisms into a convolution algebra are equal, so it
is enough to compare them on generators of the algebra, and to check a natural action against
generators of the quantum group.

* `QuantumGroup.QuiverFrobenius.isRestrictedEquivariant_of_generators`: the check on the
  generators of the quantum group and on the coordinate functions.
* `QuantumGroup.QuiverFrobenius.isRestrictedEquivariant_framed`: equivariance passes to the
  localisation.
-/

noncomputable section

open scoped TensorProduct
open WithConv

universe u v

namespace QuantumGroup.QuiverFrobenius

attribute [local instance 100] LieRing.ofAssociativeRing

section Orbit

variable {H U Z A : Type*} [Semiring H] [Bialgebra ℂ H] [Semiring U] [Bialgebra ℂ U] [Ring Z]
  [Algebra ℂ Z] [Ring A] [Algebra ℂ A]

theorem moduleAlgebra_act_mul (M : Bialgebra.ModuleAlgebra ℂ H A) (h : H) (a b : A) :
    M.act h (a * b) = LinearMap.mul' ℂ A (TensorProduct.map (M.act.toLinearMap.flip a)
      (M.act.toLinearMap.flip b) (Coalgebra.comul (R := ℂ) h)) := by
  rw [M.act_mul]
  generalize Coalgebra.comul (R := ℂ) h = t
  induction t using TensorProduct.induction_on with
  | zero => simp
  | tmul x y => simp
  | add x y hx hy => simp only [TensorProduct.add_tmul, map_add, hx, hy]

variable (MA : Bialgebra.ModuleAlgebra ℂ H A) (φ : Z →ₐ[ℂ] A)

/-- The orbit maps of the images. -/
def imageOrbit : Z →ₐ[ℂ] WithConv (H →ₗ[ℂ] A) :=
  AlgHom.ofLinearMap
    { toFun := fun a => toConv (MA.act.toLinearMap.flip (φ a))
      map_add' := fun a b => WithConv.ext (LinearMap.ext fun h => by simp)
      map_smul' := fun c a => WithConv.ext (LinearMap.ext fun h => by simp) }
    (WithConv.ext (LinearMap.ext fun h => by
      simp [MA.act_one, LinearMap.convOne_apply, Algebra.algebraMap_eq_smul_one]))
    fun a b => WithConv.ext (LinearMap.ext fun h => by
      simp only [LinearMap.coe_mk, AddHom.coe_mk, map_mul]
      exact moduleAlgebra_act_mul MA h (φ a) (φ b))

variable (MZ : Bialgebra.ModuleAlgebra ℂ U Z) (f : H →ₐc[ℂ] U)

/-- The images of the orbit maps. -/
def orbitImage : Z →ₐ[ℂ] WithConv (H →ₗ[ℂ] A) :=
  AlgHom.ofLinearMap
    { toFun := fun a =>
        toConv (φ.toLinearMap ∘ₗ MZ.act.toLinearMap.flip a ∘ₗ (f : H →ₗ[ℂ] U))
      map_add' := fun a b => WithConv.ext (LinearMap.ext fun h => by simp)
      map_smul' := fun c a => WithConv.ext (LinearMap.ext fun h => by simp) }
    (WithConv.ext (LinearMap.ext fun h => by
      simp [MZ.act_one, LinearMap.convOne_apply, Algebra.algebraMap_eq_smul_one,
        CoalgHomClass.counit_comp_apply]))
    fun a b => WithConv.ext (LinearMap.ext fun h => by
      change φ (MZ.act (f h) (a * b)) = LinearMap.mul' ℂ A (TensorProduct.map
        (φ.toLinearMap ∘ₗ MZ.act.toLinearMap.flip a ∘ₗ (f : H →ₗ[ℂ] U))
        (φ.toLinearMap ∘ₗ MZ.act.toLinearMap.flip b ∘ₗ (f : H →ₗ[ℂ] U))
        (Coalgebra.comul (R := ℂ) h))
      rw [moduleAlgebra_act_mul, ← CoalgHomClass.map_comp_comul_apply]
      generalize Coalgebra.comul (R := ℂ) h = t
      induction t using TensorProduct.induction_on with
      | zero => simp
      | tmul x y => simp
      | add x y hx hy => simp only [map_add, hx, hy])

theorem orbit_eq_iff :
    imageOrbit MA φ = orbitImage φ MZ f ↔ ∀ h z, MA.act h (φ z) = φ (MZ.act (f h) z) :=
  ⟨fun e h z => congrArg (fun g : Z →ₐ[ℂ] WithConv (H →ₗ[ℂ] A) => (g z).ofConv h) e,
    fun e => AlgHom.ext fun z => WithConv.ext (LinearMap.ext fun h => e h z)⟩

variable {MA φ MZ f}

/-- The elements that act compatibly on an invariant subspace contain the subalgebra that their
generators generate. -/
theorem act_eq_of_adjoin {S : Set H} (hS : Algebra.adjoin ℂ S = ⊤) {V : Submodule ℂ Z}
    (hV : ∀ u : U, ∀ v ∈ V, MZ.act u v ∈ V)
    (h : ∀ s ∈ S, ∀ v ∈ V, MA.act s (φ v) = φ (MZ.act (f s) v)) (x : H) :
    ∀ v ∈ V, MA.act x (φ v) = φ (MZ.act (f x) v) := by
  have hx : x ∈ Algebra.adjoin ℂ S := hS ▸ Algebra.mem_top
  induction hx using Algebra.adjoin_induction with
  | mem s hs => exact h s hs
  | algebraMap r =>
    intro v _
    simp [AlgHomClass.commutes f r, Module.algebraMap_end_apply]
  | add a b _ _ ha hb => intro v hv; simp [ha v hv, hb v hv]
  | mul a b _ _ ha hb =>
    intro v hv
    rw [map_mul, map_mul, map_mul, Module.End.mul_apply, Module.End.mul_apply, hb v hv,
      ha _ (hV _ v hv)]

end Orbit

open SourceTargetQuiver ReductiveDatum

variable {Q : SourceTargetQuiver.{u, v}} [DecidableEq Q.I₀] {d : Q.I₀ → ℕ} {q : ℂˣ}
  {A : Type*} [Ring A] [Algebra ℂ A]

/-- The span of the entries of a family of matrices. -/
def entrySpan {Z : Type*} [Ring Z] [Algebra ℂ Z] (G : Q.MatrixFamily d Z) : Submodule ℂ Z :=
  Submodule.span ℂ (Set.range fun e : Q.Entry d => G e.1 e.2.1 e.2.2)

/-- A natural action preserves the span of the entries. -/
theorem act_mem_entrySpan {Z : Type*} [Ring Z] [Algebra ℂ Z] {G : Q.MatrixFamily d Z}
    {σ : GlModuleAlgebra d Z} (hσ : IsNaturalAction G σ) (w : Q.I₀)
    (u : (gl (d w)).envelopingAlgebra ℂ) {v : Z} (hv : v ∈ entrySpan G) :
    (σ.atVertex w).act u v ∈ entrySpan G := by
  have hG : ∀ x i j, G x i j ∈ entrySpan G := fun x i j =>
    Submodule.subset_span ⟨(⟨x, (i, j)⟩ : Q.Entry d), rfl⟩
  let L : LieSubalgebra ℂ ((gl (d w)).lieAlgebra ℂ) :=
    { carrier := {x | ∀ v ∈ entrySpan G,
        (σ.atVertex w).act (envelopingAlgebra.ι _ ℂ x) v ∈ entrySpan G}
      zero_mem' := fun v _ => by
        have e : envelopingAlgebra.ι (gl (d w)) ℂ 0 = 0 :=
          map_zero (envelopingAlgebra.ιLinear (gl (d w)) ℂ)
        simp [e]
      add_mem' := fun {a b} ha hb v hv => by
        have e : envelopingAlgebra.ι (gl (d w)) ℂ (a + b) =
            envelopingAlgebra.ι _ ℂ a + envelopingAlgebra.ι _ ℂ b :=
          map_add (envelopingAlgebra.ιLinear (gl (d w)) ℂ) a b
        simpa [e] using add_mem (ha v hv) (hb v hv)
      smul_mem' := fun c a ha v hv => by
        have e : envelopingAlgebra.ι (gl (d w)) ℂ (c • a) = c • envelopingAlgebra.ι _ ℂ a :=
          map_smul (envelopingAlgebra.ιLinear (gl (d w)) ℂ) c a
        simpa [e] using Submodule.smul_mem _ c (ha v hv)
      lie_mem' := fun {a b} ha hb v hv => by
        have e : envelopingAlgebra.ι (gl (d w)) ℂ ⁅a, b⁆ =
            envelopingAlgebra.ι _ ℂ a * envelopingAlgebra.ι _ ℂ b -
              envelopingAlgebra.ι _ ℂ b * envelopingAlgebra.ι _ ℂ a :=
          (LieHom.map_lie (UniversalEnvelopingAlgebra.ι ℂ) a b).trans (Ring.lie_def _ _)
        simpa [e] using sub_mem (ha _ (hb v hv)) (hb _ (ha v hv)) }
  have key : ∀ X : (gl (d w)).lieAlgebra ℂ,
      (∀ x i j, (σ.atVertex w).act (envelopingAlgebra.ι _ ℂ X) (G x i j) ∈ entrySpan G) →
        X ∈ L := fun X hX v hv => by
    induction hv using Submodule.span_induction with
    | mem v hv => obtain ⟨⟨x, i, j⟩, rfl⟩ := hv; exact hX x i j
    | zero => simp
    | add a b _ _ ha hb => rw [map_add]; exact add_mem ha hb
    | smul c a _ ha => rw [map_smul]; exact Submodule.smul_mem _ c ha
  induction u using envelopingAlgebra_induction (gl (d w)) generalizing v with
  | hr r =>
    rw [AlgHom.commutes, Module.algebraMap_end_apply]
    exact Submodule.smul_mem _ r hv
  | hmul a b ha hb => rw [map_mul, Module.End.mul_apply]; exact ha (hb hv)
  | hadd a b ha hb => rw [map_add, LinearMap.add_apply]; exact add_mem (ha hv) (hb hv)
  | hι X =>
    refine lieAlgebra.mem_of_generators (gl (d w)) ℂ L (fun μ => ?_) (fun p => ?_) (fun p => ?_)
      X v hv
    · refine key _ fun x i j => ?_
      rw [hσ.act_h]
      exact Submodule.smul_mem _ _ (hG x i j)
    · refine key _ fun x i j => ?_
      rw [hσ.act_e]
      refine sub_mem ?_ ?_ <;> split_ifs
      all_goals first | exact hG _ _ _ | exact zero_mem _
    · refine key _ fun x i j => ?_
      rw [hσ.act_f]
      refine sub_mem ?_ ?_ <;> split_ifs
      all_goals first | exact hG _ _ _ | exact zero_mem _

/-- **Equivariance holds once it holds for `K_μ`, `E^(n)` and `F^(n)` on the coordinate
functions.** -/
theorem isRestrictedEquivariant_of_generators {σ : GlModuleAlgebra d (QuiverCoordinateRing ℂ Q d)}
    (hσ : IsNaturalAction (QuiverCoordinateRing.gen ℂ Q d) σ) (ρ : QuantumGlModuleAlgebra q d A)
    (φ : QuiverCoordinateRing ℂ Q d →ₐ[ℂ] A)
    (hK : ∀ w μ x i j,
      (ρ.atVertex w).act (RestrictedUq.K (gl (d w)).latticeDatum ℂ q μ)
          (φ (QuiverCoordinateRing.gen ℂ Q d x i j)) =
        φ ((σ.atVertex w).act
          ((gl (d w)).quantumFrobenius q (RestrictedUq.K (gl (d w)).latticeDatum ℂ q μ))
          (QuiverCoordinateRing.gen ℂ Q d x i j)))
    (hE : ∀ w p n x i j,
      (ρ.atVertex w).act (RestrictedUq.E (gl (d w)).latticeDatum ℂ q p n)
          (φ (QuiverCoordinateRing.gen ℂ Q d x i j)) =
        φ ((σ.atVertex w).act
          ((gl (d w)).quantumFrobenius q (RestrictedUq.E (gl (d w)).latticeDatum ℂ q p n))
          (QuiverCoordinateRing.gen ℂ Q d x i j)))
    (hF : ∀ w p n x i j,
      (ρ.atVertex w).act (RestrictedUq.F (gl (d w)).latticeDatum ℂ q p n)
          (φ (QuiverCoordinateRing.gen ℂ Q d x i j)) =
        φ ((σ.atVertex w).act
          ((gl (d w)).quantumFrobenius q (RestrictedUq.F (gl (d w)).latticeDatum ℂ q p n))
          (QuiverCoordinateRing.gen ℂ Q d x i j))) :
    IsRestrictedEquivariant σ ρ φ := by
  intro w
  refine (orbit_eq_iff _ _ _ _).1 ?_
  refine MvPolynomial.algHom_ext fun e => WithConv.ext (LinearMap.ext fun h => ?_)
  refine act_eq_of_adjoin (MA := ρ.atVertex w) (V := entrySpan (QuiverCoordinateRing.gen ℂ Q d))
    (RestrictedUq.adjoin_generators _ ℂ q) (fun u v hv => act_mem_entrySpan hσ w u hv)
    (fun s hs v hv => ?_) h _ (Submodule.subset_span ⟨e, rfl⟩)
  induction hv using Submodule.span_induction with
  | mem v hv =>
    obtain ⟨⟨x, i, j⟩, rfl⟩ := hv
    rcases hs with (⟨pn, rfl⟩ | ⟨pn, rfl⟩) | ⟨μ, rfl⟩
    · exact hE w pn.1 pn.2 x i j
    · exact hF w pn.1 pn.2 x i j
    · exact hK w μ x i j
  | zero => simp
  | add a b _ _ ha hb => simp [ha, hb]
  | smul c a _ ha => simp [ha]

/-- **Equivariance passes to the localisation.** -/
theorem isRestrictedEquivariant_framed [Fintype Q.I₁]
    {σ : GlModuleAlgebra d (QuiverCoordinateRing ℂ Q d)}
    {σ' : GlModuleAlgebra d (FramedCoordinateRing ℂ Q d)}
    (hσ : ∀ w h z, (σ'.atVertex w).act h (toFramed z) = toFramed ((σ.atVertex w).act h z))
    (ρ : QuantumGlModuleAlgebra q d A) (φ : FramedCoordinateRing ℂ Q d →ₐ[ℂ] A)
    (hφ : IsRestrictedEquivariant σ ρ (φ.comp toFramed)) : IsRestrictedEquivariant σ' ρ φ := by
  intro w
  refine (orbit_eq_iff _ _ _ _).1 (AlgHom.coe_ringHom_injective ?_)
  refine IsLocalization.ringHom_ext (S := Localization.Away (framedDeterminant ℂ Q d))
    (Submonoid.powers (framedDeterminant ℂ Q d))
    (RingHom.ext fun z => WithConv.ext (LinearMap.ext fun h => ?_))
  exact (hφ w h z).trans (congrArg φ (hσ w _ z).symm)

end QuantumGroup.QuiverFrobenius

end
