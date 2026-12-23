/-
When two module categories M(L, ψ) over Vec_G^ω are equivalent, with the conjugate cochain.
-/
import Canon.Lemmas.SharedLemmas.Switch.TwistedModuleCat.ConjugateAlgebra
import Canon.Lemmas.TensorCat.GroupTheoretical.TwistedGroupAlgebraLink
import Canon.TensorCat.RightModuleCategory

/-!
# When two module categories `M(L, ψ)` are equivalent

* `TensorCat.isRightModuleEquivalent_twistedModuleCat_iff_switched`: the theorem
  `TensorCat.isRightModuleEquivalent_twistedModuleCat_iff`, proved with the conjugate cochain
  `TensorCat.VecG.conjugateCochain` as the only cochain on the conjugate algebra.
-/

open CategoryTheory MonoidalCategory groupCohomology TensorCat TensorCat.VecG
  TensorCat.RightAction

universe w

namespace SharedLemmas

/-- The conjugate subgroup as an image and as a preimage. -/
theorem map_conj_inv_eq_comap {G : Type*} [Group G] (L : Subgroup G) (g : G) :
    L.map (MulAut.conj g⁻¹).toMonoidHom = L.comap (MulAut.conj g : G →* G) := by
  rw [Subgroup.map_equiv_eq_comap_symm']
  congr 1
  ext x
  simp

/-- The conjugate cochain is the cochain of the fixed free module. -/
theorem conjugateCochain_eq_conjCochain {k : Type w} [Field k] {G : Type} [Group G]
    {ω : mulCocycles₃ G kˣ} {L L' : Subgroup G} (ψ : L → L → kˣ) (g : G)
    (hL : L' = L.map (MulAut.conj g⁻¹).toMonoidHom)
    (hL' : L' = L.comap (MulAut.conj g : G →* G)) (a b : L') :
    conjugateCochain ω g ψ hL.le a b =
      IsTwistedGroupAlgebra.conjCochain ω ψ g ⟨a, hL' ▸ a.2⟩ ⟨b, hL' ▸ b.2⟩ := by
  simp only [conjugateCochain, IsTwistedGroupAlgebra.conjCochain, IsTwistedGroupAlgebra.conjElem]
  rw [mul_right_comm (ω.1 _ g _), mul_comm (ω.1 _ g _ * _) (ψ _ _)]

end SharedLemmas

namespace TensorCat

open SharedLemmas

/-- When two module categories `M(L, ψ)` over `Vec_G^ω` are equivalent.

Route: the stabiliser of a simple object and its cochain are invariants of the module category
(`RightAction.IsTwistedGroupAlgebra.exists_conjugate_of_equivalence`); the converse is left
translation by `δ_{g⁻¹}` (`RightAction.IsTwistedGroupAlgebra.exists_equivalence_of_conjugate`).
The page gives no proof; the algebra form of the criterion is read off the basis of the conjugate
algebra, whose products are the conjugate cochain up to a coboundary
(`SharedLemmas.isTwistedGroupAlgebra_conjugateAlgebra`,
`SharedLemmas.nonempty_iso_conjugateAlgebra_iff`). Departure: the bare substitution of the remark
is replaced by the corrected conjugate cochain. -/
theorem isRightModuleEquivalent_twistedModuleCat_iff_switched {k : Type w} [Field k]
    [IsAlgClosed k] {G : Type} [Group G] [Finite G] (ω : mulCocycles₃ G kˣ)
    (hω : IsNormalizedMulCocycle₃ ω.1) (L : Subgroup G) (ψ : L → L → kˣ)
    (hψ : IsTwistedCochain ω L ψ) (hn : ∀ a : L, ψ 1 a = 1 ∧ ψ a 1 = 1) :
    (∀ g : G, ∃ hg : IsTwistedCochain ω (L.map (MulAut.conj g⁻¹).toMonoidHom)
          (conjugateCochain ω g ψ le_rfl),
        (∀ a : L.map (MulAut.conj g⁻¹).toMonoidHom, conjugateCochain ω g ψ le_rfl 1 a = 1 ∧
            conjugateCochain ω g ψ le_rfl a 1 = 1) ∧
          Nonempty (twistedGroupAlgebra ω (L.map (MulAut.conj g⁻¹).toMonoidHom)
              (conjugateCochain ω g ψ le_rfl) hg ≅
            conjugateAlgebra g (twistedGroupAlgebra ω L ψ hψ)) ∧
          ∀ (φ : L.map (MulAut.conj g⁻¹).toMonoidHom → L.map (MulAut.conj g⁻¹).toMonoidHom → kˣ)
            (hφ : IsTwistedCochain ω (L.map (MulAut.conj g⁻¹).toMonoidHom) φ),
            IsCohomologousCochain (conjugateCochain ω g ψ le_rfl) φ ↔
              Nonempty (twistedGroupAlgebra ω (L.map (MulAut.conj g⁻¹).toMonoidHom) φ hφ ≅
                conjugateAlgebra g (twistedGroupAlgebra ω L ψ hψ))) ∧
      ∀ (L' : Subgroup G) (ψ' : L' → L' → kˣ) (hψ' : IsTwistedCochain ω L' ψ'),
        (∀ a : L', ψ' 1 a = 1 ∧ ψ' a 1 = 1) →
          (IsRightModuleEquivalent k (VecG k ω) (TwistedModuleCat ω L ψ hψ)
              (TwistedModuleCat ω L' ψ' hψ') ↔
            ∃ (g : G) (hL : L' = L.map (MulAut.conj g⁻¹).toMonoidHom),
              IsCohomologousCochain (conjugateCochain ω g ψ hL.le) ψ') := by
  have hA := isTwistedGroupAlgebra_twistedGroupAlgebra ω L ψ hψ
  constructor
  · intro g
    have hg : IsTwistedCochain ω (L.map (MulAut.conj g⁻¹).toMonoidHom)
        (conjugateCochain ω g ψ le_rfl) := isTwistedCochain_conjugateCochain g hψ le_rfl
    have hiso : ∀ φ (hφ : IsTwistedCochain ω (L.map (MulAut.conj g⁻¹).toMonoidHom) φ),
        Nonempty (twistedGroupAlgebra ω (L.map (MulAut.conj g⁻¹).toMonoidHom) φ hφ ≅
          conjugateAlgebra g (twistedGroupAlgebra ω L ψ hψ)) ↔
        IsCohomologousCochain (conjugateCochain ω g ψ le_rfl) φ := fun φ hφ =>
      nonempty_iso_conjugateAlgebra_iff hω hA g rfl
        (isTwistedGroupAlgebra_twistedGroupAlgebra ω _ φ hφ)
    refine ⟨hg, fun a => ?_, (hiso _ hg).2 ⟨fun _ => 1, fun a b => by simp⟩,
      fun φ hφ => (hiso φ hφ).symm⟩
    have h11 : conjugateCochain ω g ψ (le_refl (L.map (MulAut.conj g⁻¹).toMonoidHom)) 1 1 =
        1 := by
      have hψ1 : ∀ (h : (1 : G) ∈ L), ψ ⟨1, h⟩ ⟨1, h⟩ = 1 := fun _ => (hn 1).1
      simp [conjugateCochain, hω.2, hω.map_one_fst, hψ1]
    refine ⟨?_, ?_⟩
    · rw [hg.map_one_left, h11, hω.map_one_fst, inv_one, mul_one]
    · rw [hg.map_one_right, h11, hω.2, one_mul]
  · intro L' ψ' hψ' _
    have hA' := isTwistedGroupAlgebra_twistedGroupAlgebra ω L' ψ' hψ'
    constructor
    · rintro ⟨F, hF, hadd, hlin, heq⟩
      obtain ⟨g, hL', c, hc⟩ := hA.exists_conjugate_of_equivalence hω hA' F
      have hL := hL'.trans (map_conj_inv_eq_comap L g).symm
      refine ⟨g, hL, c, fun a b => ?_⟩
      rw [conjugateCochain_eq_conjCochain ψ g hL hL' a b]
      exact hc a b
    · rintro ⟨g, hL, c, hc⟩
      have hL' := hL.trans (map_conj_inv_eq_comap L g)
      obtain ⟨F, hF, hadd, hlin, heq⟩ := hA.exists_equivalence_of_conjugate hω hA' g hL' c
        fun a b => by
          rw [← conjugateCochain_eq_conjCochain ψ g hL hL' a b]
          exact hc a b
      exact ⟨F, hF, hadd, hlin, heq⟩

end TensorCat
