/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.LanglandsStatement.Satake.Category
import Canon.Lemmas.LanglandsSatake.GLTwoCentralPoint
import Canon.Lemmas.LanglandsStatement.GLTwoSchubertBoundary
import Canon.Lemmas.LanglandsStatement.Satake.AmbientInclusion
import Canon.Lemmas.LanglandsStatement.Satake.JetTranslation
import Canon.Lemmas.SatakeTheory.CohomologyNotions.StableColimit
import Canon.Lemmas.SatakeCategory.IntermediateExtensionIso
import Canon.Lemmas.SatakeCategory.PushforwardIntermediate

/-!
# Equivariant modules vanish near whole orbits

The translation by an arc carries a point of an orbit to any other point of it, and an equivariant
module to itself. So an equivariant module vanishes near all points of an orbit or near none. For
`GL₂` the delta modules at the point of `diag(t, t⁻¹)` form a stable system of holonomic modules
that live on a Schubert variety but are not equivariant.

## Main results

* `SatakeTheory.exists_isZeroOn_iff_of_mem_schubertPoints`.
* `SatakeTheory.exists_pointSystem`, `SatakeTheory.exists_holonomicSystem_glTwo`.
-/

noncomputable section

universe u

open CategoryTheory Limits Opposite AlgebraicGeometry DerivedGeometry ClassicalLanglands
  LanglandsStatement LanglandsStatement.MatrixRealisation

namespace SatakeTheory

attribute [local instance] smooth_latticeAmbient isProper_latticeAmbient

section General

variable {k : Type u} [Field k] [CharZero k] [IsAlgClosed k] {H : Type u} [CommRing H]
  [HopfAlgebra k H] (ρ : MatrixRealisation k H) {N : ℕ}
  {M : SheafOfModules.{u} (differentialOperatorSheaf (ρ.latticeAmbient N k))}

section Support

variable [Algebra.Smooth k H] (hqc : isQuasicoherentDModule (ρ.latticeAmbient N k) M)
  (hM : IsInvariantAlong (ρ.ambientAction N) (ρ.ambientProjection N (JetAlgebra k H (2 * N))) M)

include hqc hM

omit [IsAlgClosed k] in
/-- An equivariant module vanishes near a point exactly when it does near its translates. -/
theorem exists_isZeroOn_jetTranslation_iff (φ : JetAlgebra k H (2 * N) →ₐ[k] k)
    (z : (ρ.latticeAmbient N k).left) :
    (∃ V, (ρ.jetTranslation N φ).hom.left z ∈ V ∧ IsZeroOn M V) ↔ ∃ V, z ∈ V ∧ IsZeroOn M V := by
  obtain ⟨i⟩ := ρ.nonempty_iso_transport_jetTranslation N φ hM hqc
  generalize ρ.jetTranslation N φ = e at i ⊢
  have h1 : ∀ y, e.inv.left (e.hom.left y) = y := fun y => by
    rw [← Scheme.Hom.comp_apply, ← Over.comp_left, e.hom_inv_id]; rfl
  have h2 : ∀ y, e.hom.left (e.inv.left y) = y := fun y => by
    rw [← Scheme.Hom.comp_apply, ← Over.comp_left, e.inv_hom_id]; rfl
  constructor
  · rintro ⟨V, hV, h⟩
    refine ⟨e.hom.left ⁻¹ᵁ V, hV, fun U hU => ?_⟩
    have : Subsingleton (DSections M (e.inv.left ⁻¹ᵁ U)) := h _ fun y hy => by
      have := hU hy
      rwa [Scheme.Hom.mem_preimage, h2] at this
    have : Subsingleton (DSections ((transportModules e).obj M) (e.inv.left ⁻¹ᵁ U)) :=
      (Function.LeftInverse.injective (g := i.hom.val.app (op (e.inv.left ⁻¹ᵁ U))) fun z =>
        congrArg (fun q : (transportModules e).obj M ⟶ (transportModules e).obj M =>
          q.val.app (op (e.inv.left ⁻¹ᵁ U)) z) i.inv_hom_id).subsingleton
    have hU : e.hom.left ⁻¹ᵁ e.inv.left ⁻¹ᵁ U = U := by
      ext y
      change e.inv.left (e.hom.left y) ∈ U ↔ y ∈ U
      rw [h1]
    rw [← hU]
    exact this
  · rintro ⟨V, hV, h⟩
    refine ⟨e.inv.left ⁻¹ᵁ V, ?_, fun W hW => ?_⟩
    · rwa [Scheme.Hom.mem_preimage, h1]
    · have : Subsingleton (DSections ((transportModules e).obj M) W) :=
        h (e.hom.left ⁻¹ᵁ W) fun y hy => by
          have := hW hy
          rwa [Scheme.Hom.mem_preimage, h1] at this
      exact (Function.LeftInverse.injective (g := i.inv.val.app (op W)) fun z =>
        congrArg (fun q : M ⟶ M => q.val.app (op W) z) i.hom_inv_id).subsingleton

variable {X : Type u} [AddCommGroup X] [Module.Free ℤ X] [Module.Finite ℤ X]
  (P : HopfAlgebra.BorelTorus k H X) {l : X →+ ℤ} {x y : (ρ.latticeAmbient N k).left}

/-- **An equivariant module vanishes near all points of an orbit or near none of them.** -/
theorem exists_isZeroOn_iff_of_mem_schubertPoints (hx : x ∈ ρ.schubertPoints P N l)
    (hy : y ∈ ρ.schubertPoints P N l) :
    (∃ V, x ∈ V ∧ IsZeroOn M V) ↔ ∃ V, y ∈ V ∧ IsZeroOn M V := by
  obtain ⟨-, φ, rfl⟩ := ρ.exists_jetTranslation_of_mem_schubertPoints N P hx
  obtain ⟨-, ψ, rfl⟩ := ρ.exists_jetTranslation_of_mem_schubertPoints N P hy
  rw [exists_isZeroOn_jetTranslation_iff ρ hqc hM, exists_isZeroOn_jetTranslation_iff ρ hqc hM]

end Support

variable {g : LoopGroup k H k}

/-- The delta modules at the point of a loop of level `N` form a stable system. -/
theorem exists_pointSystem (hg : ρ.IsBounded N g) :
    ∃ A : StableSystemCat k fun n => pushforwardDModule (ρ.ambientInclusion n k),
      ∀ n, N ≤ n → IsIntermediateExtensionOfStructure (ρ.latticeAmbient n k)
        {ρ.loopClosedPoint n g} (StableSystem.obj A n) := by
  obtain ⟨Z, f, hf, hZ, hr⟩ := LanglandsSatake.exists_closedImmersion_point ρ N g
  have : CompactSpace (ρ.latticeAmbient N k).left :=
    QuasiCompact.compactSpace_of_compactSpace (ρ.latticeAmbient N k).hom
  obtain ⟨M, hM⟩ := exists_isIntermediateExtensionOfStructure_of_isImmersion f
  rw [hr] at hM
  have : ∀ n, Nonempty (SheafOfModules.{u} (differentialOperatorSheaf (ρ.latticeAmbient n k))) :=
    fun n => ⟨structureModule _⟩
  let F := fun n => pushforwardDModule (ρ.ambientInclusion n k)
  refine ⟨StableSystemCat.spreadSystem k F N M, fun n hn => ?_⟩
  induction n, hn using Nat.le_induction with
  | base => exact hM.of_iso (StableSystemCat.spreadSystemIso k F N M).symm
  | succ n hn ih =>
    have := ρ.isClosedImmersion_ambientInclusion n k
    have h := ih.pushforwardDModule (ρ.ambientInclusion n k)
      (ρ.isClosed_loopClosedPoint g).isLocallyClosed
    rw [Set.image_singleton, ρ.ambientInclusion_loopClosedPoint n
      fun j a b i hi => hg j a b i (by omega)] at h
    exact h.of_iso (StableSystem.iso (StableSystemCat.spreadSystem k F N M) n hn)

/-- A delta module vanishes near all points but its own. -/
theorem exists_isZeroOn_iff_ne {x y : (ρ.latticeAmbient N k).left} (hx : IsClosed {x})
    (hM : IsIntermediateExtensionOfStructure (ρ.latticeAmbient N k) {x} M) :
    (∃ V, y ∈ V ∧ IsZeroOn M V) ↔ y ≠ x := by
  constructor
  · rintro ⟨V, hV, h⟩ rfl
    exact hM.subset_of_isZeroOn hx.isLocallyClosed isIrreducible_singleton
      V.isOpen.isClosed_compl (fun W hW => h W fun z hz => not_not.1 (hW hz)) rfl hV
  · exact fun h => ⟨⟨(closure {x})ᶜ, isClosed_closure.isOpen_compl⟩,
      fun hc => h (hx.closure_eq.subset hc), hM.2.1⟩

end General

section GLTwo

open HopfAlgebra.GLTwoBorelTorus GLTwoSchubert

variable (k : Type) [Field k] [IsAlgClosed k]

/-- The classes of `diag(t, t⁻¹)` and of `[[1, t⁻¹], [0, 1]]` are different. -/
theorem class_cochar_ne_class_line :
    loopQuotientPoint k (G k) (CommAlgCat.of k k) ((glTwo k).loopPoint cochar) ≠
      loopQuotientPoint k (G k) (CommAlgCat.of k k) (line k k 1) := by
  intro h
  obtain ⟨b, hb⟩ := loopQuotientPoint_ground_eq_iff.1 h.symm
  have h := congrArg (fun g : LoopGroup k (G k) k => ((loopMatrix k k g).val 1 1).coeff (-1))
    (eq_inv_mul_iff_mul_eq.1 hb)
  simp only [map_mul, Units.val_mul, loopPoint_cochar, Matrix.mul_apply, Fin.sum_univ_two,
    toLoopGroup_matrix, line, MulEquiv.apply_symm_apply, unipotent] at h
  simp [PowerSeries.coeff_coe] at h

variable [CharZero k]

/-- **The delta modules at the point of `diag(t, t⁻¹)`** form a stable system of holonomic modules
on a Schubert variety, which vanish near some points of the orbit but not near all. -/
theorem exists_holonomicSystem_glTwo :
    ∃ A : StableSystemCat k fun n => pushforwardDModule ((standard k).ambientInclusion n k),
      ∀ n, 1 ≤ n → IsHolonomicDModule (StableSystem.obj A n) ∧
        (∀ V : ((standard k).latticeAmbient n k).left.Opens,
          Disjoint (V : Set ((standard k).latticeAmbient n k).left)
            ((standard k).schubertVariety (glTwo k) n cochar) →
              IsZeroOn (StableSystem.obj A n) V) ∧
        ∃ x ∈ (standard k).schubertPoints (glTwo k) n cochar,
          ∃ y ∈ (standard k).schubertPoints (glTwo k) n cochar,
            ¬ (∃ V, x ∈ V ∧ IsZeroOn (StableSystem.obj A n) V) ∧
              ∃ V, y ∈ V ∧ IsZeroOn (StableSystem.obj A n) V := by
  have hb : (standard k).IsBounded 1 ((glTwo k).loopPoint cochar) :=
    LanglandsSatake.isBounded_glTwo_loopPoint k 1 fun i => by fin_cases i <;> simp [cochar, e]
  have hl := isBounded_line k 1
  obtain ⟨A, hA⟩ := exists_pointSystem (standard k) hb
  refine ⟨A, fun n hn => ?_⟩
  have hb' : (standard k).IsBounded n ((glTwo k).loopPoint cochar) :=
    fun j a b i hi => hb j a b i (by omega)
  have hl' : (standard k).IsBounded n (line k k 1) := fun j a b i hi => hl j a b i (by omega)
  have hx := (standard k).isClosed_loopClosedPoint (N := n) ((glTwo k).loopPoint cochar)
  have hxm : (standard k).loopClosedPoint n ((glTwo k).loopPoint cochar) ∈
      (standard k).schubertPoints (glTwo k) n cochar := ⟨_, ⟨hb', 1, by simp⟩, rfl⟩
  refine ⟨(hA n hn).1, fun V hV W hW => (hA n hn).2.1 W fun z hz => ?_, _, hxm, _,
    ⟨_, ⟨hl', line_mem_arcOrbit k one_ne_zero⟩, rfl⟩, ?_, ?_⟩
  · change z ∈ (closure {_})ᶜ
    rw [hx.closure_eq, Set.mem_compl_singleton_iff]
    rintro rfl
    exact Set.disjoint_left.1 hV (hW hz) (subset_closure hxm)
  · rw [exists_isZeroOn_iff_ne _ hx (hA n hn)]
    exact fun h => h rfl
  · rw [exists_isZeroOn_iff_ne _ hx (hA n hn)]
    exact fun h => class_cochar_ne_class_line k
      ((LanglandsSatake.loopClosedPoint_glTwo_eq_iff k hl' hb').1 h).symm

end GLTwo

end SatakeTheory

end
