/-
Property F for a quantum group category with the simple objects of `SO(N)₂`.
-/
import Canon.Lemmas.Metaplectic.DimensionCriterion
import Canon.Lemmas.Tilting.LowRank.RootLatticeGrading
import Canon.Lemmas.Tilting.LowRank.Pointed
import Canon.Lemmas.Tilting.LowRank.Dual

/-!
# Property F for quantum group categories with the alcove of `SO(N)₂`

Let `C` be the Cartan datum of a simple Lie algebra and `q = exp(πi/(dκ))`.  If the weights of
the Weyl alcove are labelled by `1, Z, Y i, X a` with Weyl's quotients `1, 1, 2, √N`, are fixed by
`-w₀`, and only the two `X a` lie outside the root lattice, then the category of the quantum
group has property F for every braiding.

## Main results

* `Metaplectic.IsLevelTwoWeights`: the hypotheses on the weights.
* `Metaplectic.exists_simples_quantumGroupCategory_of_weights`: the simple objects.
* `Metaplectic.hasPropertyF_quantumGroupCategory_of_weights`: the statement above.
-/

open QuantumGroup CategoryTheory MonoidalCategory TensorCat

universe v

namespace Metaplectic

open Tilting

/-- Weights of the alcove at `ℓ = dκ` that behave like the simple objects of `SO(N)₂`: the
labelling exhausts the alcove, Weyl's quotients are `1, 1, 2, √N`, the classes modulo the root
lattice are graded by `IsSpinorial`, and a word of the Weyl group permutes the simple roots up
to sign and negates every weight of the alcove. -/
structure IsLevelTwoWeights {I : Type v} [Fintype I] [DecidableEq I] (C : CartanDatum I)
    (κ N : ℕ) {hN : Odd N} (wt : Label N hN → I → ℤ) (w : List I) : Prop where
  /-- Different labels have different weights. -/
  injective : Function.Injective wt
  /-- The unit has the weight zero. -/
  one : wt Label.one = 0
  /-- The weights are exactly those of the alcove. -/
  range_eq : Set.range wt = C.alcove (C.lacingNumber * κ)
  /-- Weyl's quotients are `1, 1, 2, √N`. -/
  dim : ∀ a, C.sinWeylDim (C.lacingNumber * κ) (wt a) = labelDim a
  /-- The classes modulo the root lattice respect the grading by `IsSpinorial`. -/
  parity : ∀ a b c, wt c - (wt a + wt b) ∈ AddSubgroup.closure (Set.range C.simpleRoot) →
    (IsSpinorial c ↔ ¬ (IsSpinorial a ↔ IsSpinorial b))
  /-- The word maps simple roots to the negatives of simple roots. -/
  weightWord_simpleRoot : ∀ i, ∃ j, C.weightWord w (C.simpleRoot i) = -C.simpleRoot j
  /-- The weights are self-dual. -/
  neg_weightWord : ∀ a, -C.weightWord w (wt a) = wt a

variable {I : Type v} [Fintype I] [DecidableEq I] {C : CartanDatum I} {κ N : ℕ} {hN : Odd N}
  {wt : Label N hN → I → ℤ} {w : List I} {s : ℂˣ}

/-- The simple objects of a quantum group category with the weights of `SO(N)₂` are labelled by
`1, Z, Y i, X a`, with the dimensions `1, 1, 2, √N`, and the indecomposable tilting modules of
the corresponding highest weights represent them; every one is self-dual. -/
theorem exists_simples_quantumGroupCategory_of_weights (h : IsLevelTwoWeights C κ N wt w)
    (hC : C.IsSimple) (hκ : C.dualCoxeterNumber ≤ κ)
    (hs : (s : ℂ) = Complex.exp (Real.pi * Complex.I / (C.lacingNumber * κ * C.index))) :
    ∃ T : Label N hN → (quantumGroupCategory.tilting C (s ^ C.index)).FullSubcategory,
      let L := fun a => (quantumGroupCategory.functor C (s ^ C.index)).obj (T a)
      (∀ a, IsIndecomposableTilting C (s ^ C.index) (wt a) (T a).obj) ∧
      Nonempty (L Label.one ≅ 𝟙_ _) ∧ (∀ a, Simple (L a)) ∧
      (∀ a b, Nonempty (L a ≅ L b) → a = b) ∧
      (∀ S : quantumGroupCategory C (s ^ C.index), Simple S → ∃ a, Nonempty (S ≅ L a)) ∧
      (∀ a, FPdim (L a) = labelDim a) ∧ ∀ a, Nonempty (ExactPairing (L a) (L a)) := by
  obtain ⟨-, hex, hiso, hsimp⟩ := quantumGroupCategory.isFusion_of_eq_exp C hC hκ hs
  have hmem : ∀ a, wt a ∈ C.alcove (C.lacingNumber * κ) := fun a => h.range_eq ▸ ⟨a, rfl⟩
  choose T hT using fun a => (hex (wt a) (hmem a)).1
  refine ⟨T, hT, (quantumGroupCategory.nonempty_iso_unit_iff C hC hκ hs (hmem _) (hT _)).2 h.one,
    fun a => (hex _ (hmem a)).2 _ (hT a),
    fun a b e => h.injective (hiso _ (hmem a) _ (hmem b) _ _ (hT a) (hT b) e), fun S hS => ?_,
    fun a => (quantumGroupCategory.FPdim_functor_obj C hC hκ hs (hmem a) (hT a)).trans (h.dim a),
    fun a => ?_⟩
  · obtain ⟨x, hx, T', hT', ⟨e⟩⟩ := hsimp S hS
    obtain ⟨a, rfl⟩ := h.range_eq.symm ▸ hx
    obtain ⟨f⟩ := nonempty_iso_of_isIndecomposableTilting_of_isFiniteType C _ hC.1 (hT a) hT'
    exact ⟨a, ⟨e ≪≫ (quantumGroupCategory.functor C (s ^ C.index)).mapIso
      (ObjectProperty.isoMk _ f.symm)⟩⟩
  · obtain ⟨-, rr, -, -, -⟩ := quantumGroupCategory.exists_isRMatrixRibbon_isRibbon C hC.1 s
    have hord := (orderOf_of_eq_exp C hC hκ hs).2
    obtain ⟨e⟩ := (quantumGroupCategory.nonempty_iso_rightDual_iff C s hC
      (fun hn => absurd (hord ▸ Dvd.intro κ rfl) hn)
      (fun _ => by rw [hord, Nat.mul_div_cancel_left κ hC.lacingNumber_pos]; exact hκ)
      h.weightWord_simpleRoot (x := wt a) (by rw [hord]; exact hmem a)
      (by rw [hord, h.neg_weightWord]; exact hmem a) (T a) (hT a)).2 (h.neg_weightWord a)
    exact ⟨exactPairingCongrRight e⟩

/-- A quantum group category whose alcove has the dimensions, the classes modulo the root
lattice and the self-duality of the simple objects of `SO(N)₂` has property F for every
braiding. -/
theorem hasPropertyF_quantumGroupCategory_of_weights (h : IsLevelTwoWeights C κ N wt w)
    (hC : C.IsSimple) (hκ : C.dualCoxeterNumber ≤ κ)
    (hs : (s : ℂ) = Complex.exp (Real.pi * Complex.I / (C.lacingNumber * κ * C.index)))
    (hN1 : 1 < N) [BraidedCategory (quantumGroupCategory C (s ^ C.index))] :
    PropertyF.HasPropertyF ℂ (quantumGroupCategory C (s ^ C.index)) := by
  obtain ⟨hfus, -⟩ := quantumGroupCategory.isFusion_of_eq_exp C hC hκ hs
  obtain ⟨T, hT, hone, hsimple, hinj, hall, hdim, hdual⟩ :=
    exists_simples_quantumGroupCategory_of_weights h hC hκ hs
  refine hasPropertyF_of_dimensions N hN1 hN _ hone hsimple hinj hall hdual hdim
    (fun a b c hne => h.parity a b c ?_)
  have := fun X Y : quantumGroupCategory C (s ^ C.index) =>
    IsLocallyFinite.finite_hom (k := ℂ) X Y
  obtain ⟨f, hf⟩ := (Module.finrank_pos_iff_exists_ne_zero (R := ℂ)).1 (Nat.pos_of_ne_zero hne)
  exact quantumGroupCategory.sub_mem_closure_simpleRoot_of_hom_tensor_ne_zero C _
    (T a) (T b) (T c) (hT a) (hT b) (hT c) f hf

end Metaplectic
