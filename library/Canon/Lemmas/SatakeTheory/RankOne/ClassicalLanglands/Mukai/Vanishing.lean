import Canon.Lemmas.ClassicalLanglands.Mukai.Vanishing.Exterior
import Canon.Lemmas.ClassicalLanglands.Picard.Bridge.Frame
import Canon.Lemmas.SatakeTheory.RankOne.ClassicalLanglands.Mukai.Vanishing.Retraction

/-!
# Cohomology of a module carried to its exterior square by a multiplication

Let `m` and the projections `p₁`, `p₂` from `P` make `P` a product of `X` with itself over a
field in two ways, with a unit `e`. A quasi-coherent `L` without global sections with
`m^* L ≅ L ⊠ L` has no cohomology at all: a class of least degree pulls back to zero on `P`, and
the unit takes it back to `X`.

## Main results

* `AlgebraicGeometry.Scheme.Modules.forall_openCohomology_eq_zero_of_iso_exteriorTensor`
-/

universe u

open CategoryTheory TopologicalSpace Opposite Limits

noncomputable section

namespace SatakeTheory.RankOne.AlgebraicGeometry.Scheme.Modules

open _root_.AlgebraicGeometry _root_.AlgebraicGeometry.Scheme
  _root_.AlgebraicGeometry.Scheme.Modules

set_option backward.isDefEq.respectTransparency false

set_option backward.isDefEq.respectTransparency.types false

variable {X S P : Scheme.{u}} {p₁ p₂ m : P ⟶ X} {a : X ⟶ S}

/-- A scheme with a field as global functions has one point if it is affine. -/
lemma subsingleton_of_isField [IsAffine S] (hS : IsField Γ(S, ⊤)) : Subsingleton S := by
  let := hS.toField
  have : Subsingleton (Spec Γ(S, ⊤)) := inferInstanceAs (Subsingleton (PrimeSpectrum Γ(S, ⊤)))
  exact (Scheme.homeoOfIso S.isoSpec).toEquiv.subsingleton

/-- **Vanishing.** If `L` has no global sections and its pullback by the multiplication is its
exterior square, `L` has no cohomology. -/
theorem forall_openCohomology_eq_zero_of_iso_exteriorTensor [IsAffine S] (hS : IsField Γ(S, ⊤))
    [X.IsSeparated] [CompactSpace X] (H : IsPullback p₁ p₂ a a) (Hm : IsPullback m p₂ a a)
    {e : S ⟶ X} (he : e ≫ a = 𝟙 S) {L : X.Modules} [L.IsQuasicoherent]
    (φ : (Modules.pullback m).obj L ≅ exteriorTensor p₁ p₂ L L) (h₀ : ∀ s : Γ(L, ⊤), s = 0) (n : ℕ)
    (α : openCohomology (⊤ : X.Opens) L n) : α = 0 := by
  induction n using Nat.strong_induction_on with
  | _ n ih =>
  cases n with
  | zero =>
    obtain ⟨s, rfl⟩ := exists_openCohomologyMk₀ α
    rw [h₀ s, openCohomologyMk₀, map_zero, Abelian.Ext.mk₀_zero]
  | succ n =>
    have hP (β : openCohomology (⊤ : P.Opens) ((Modules.pullback m).obj L) (n + 1)) : β = 0 := by
      rw [← Abelian.Ext.comp_mk₀_id β, ← φ.hom_inv_id, ← Abelian.Ext.mk₀_comp_mk₀,
        ← Abelian.Ext.comp_assoc_of_second_deg_zero,
        forall_openCohomology_exteriorTensor_eq_zero hS H h₀
          (fun j hj γ ↦ ih j (Nat.lt_succ_iff.2 hj) γ) (β.comp _ _), Abelian.Ext.zero_comp]
    obtain ⟨r, U, haff, hU⟩ := exists_finite_affine_cover X
    have := (exact_cechAugmentation L hU).2
    refine (forall_openCohomology_eq_zero_iff (cechAugmentation U L) (cechAugmentation_comp_d U L)
      (exact_cechAugmentation L hU).1 (exact_cechComplex L hU) (fun k ↦ ?_) n).2 ?_ α
    · refine isAcyclicOn_pi fun s : FinsetComplex.Simplex (Fin r) k ↦ ?_
      have hs := isAffineOpen_finsetInf haff (Finset.card_pos.mp (by omega) : s.1.Nonempty)
      exact isAcyclicOn_extendOpen hs L (by simpa using hs)
    have := subsingleton_of_isField hS
    obtain ⟨V, hV, heV⟩ : ∃ V : X.Opens, IsAffineOpen V ∧ e ⁻¹ᵁ V = ⊤ := by
      cases isEmpty_or_nonempty S with
      | inl h => exact ⟨⊥, isAffineOpen_bot X, top_le_iff.1 fun s _ ↦ h.elim s⟩
      | inr h =>
        obtain ⟨s₀⟩ := h
        obtain ⟨_, ⟨V, hV, rfl⟩, hxV, -⟩ := X.isBasis_affineOpens.exists_subset_of_mem_open
          (Set.mem_univ (e s₀)) isOpen_univ
        exact ⟨V, hV, top_le_iff.1 fun s _ ↦ by rw [Subsingleton.elim s s₀]; exact hxV⟩
    have : ((Modules.pullback m).obj L).IsQuasicoherent := isQuasicoherent_pullback_obj m L
    let σ : X ⟶ P := Hm.lift (𝟙 X) (a ≫ e) (by rw [Category.id_comp, Category.assoc, he,
      Category.comp_id])
    refine exists_d_eq_of_retraction (σ := σ) (Hm.lift_fst _ _ _) L U hU (W := p₂ ⁻¹ᵁ V) ?_
      (isAcyclicOn_cechComplex_preimageCover Hm.flip _ hV haff) hP
    rw [← Scheme.Hom.comp_preimage, Hm.lift_snd, Scheme.Hom.comp_preimage, heV]
    rfl

end SatakeTheory.RankOne.AlgebraicGeometry.Scheme.Modules
