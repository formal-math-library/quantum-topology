/-
Semisimplicity of a category of comodules from growth and dominance of its simple objects.
-/
import Canon.Lemmas.SatakeCategory.Connected
import Canon.Lemmas.SatakeCategory.ConnectedLie
import Canon.Lemmas.SatakeCategory.UnitExtension
import Canon.Lemmas.TensorCat.SimpleDual

/-!
# Semisimplicity without purity

Let `C` be a rigid abelian monoidal category of objects of finite length with an equivalence to
the comodules of a commutative Hopf algebra over an algebraically closed field of characteristic
zero, compatible with the tensor products. Suppose that
* the tensor powers of every non-trivial simple object have infinitely many non-isomorphic
  simple subquotients;
* for every simple object `V` either the extensions of the unit by `V` split, or some simple `W`
  without non-trivial self-extensions is a subquotient of `W ⊗ V`.
Then the Hopf algebra has no idempotents besides `0` and `1`, so tensor products of simple
objects are semisimple by Chevalley's theorem, and `C` is semisimple.

In the Satake category the first condition holds since the support of the `n`-th power of `IC_ν`
is the closure of the orbit of `nν`, and the second since `IC_a` is a constituent of
`IC_a ⋆ IC_ν` for `a` far inside the dominant chamber.

## Main results

* `SatakeCategory.isSemisimpleCategory_of_growth_of_dominance`: the criterion.
-/

noncomputable section

open scoped TensorProduct

open CategoryTheory CategoryTheory.Limits MonoidalCategory

universe u v w z

namespace SatakeCategory

variable {k : Type u} [Field k] {H : Type w} [CommRing H] [HopfAlgebra k H]

/-- In an act-semisimple comodule every subobject is a direct summand. -/
theorem exists_retraction_of_isActSemisimple {N : FDComod k H} (hN : FDComod.IsActSemisimple N)
    {M : FDComod k H} (i : M ⟶ N) [Mono i] : ∃ r : N ⟶ M, i ≫ r = 𝟙 M := by
  let _ := FDComod.actModule M
  let _ := FDComod.actModule N
  have := (FDComod.isSemisimpleModule_iff_isActSemisimple N).2 hN
  obtain ⟨r, hr⟩ := IsSemisimpleModule.extension_property (FDComod.actLinearMapOfHom i)
    (FDComod.injective_of_mono i) LinearMap.id
  exact ⟨FDComod.homOfActLinearMap r,
    FDComod.hom_ext (LinearMap.ext fun v => LinearMap.congr_fun hr v)⟩

/-- A simple comodule all of whose vectors are invariant is the trivial line. -/
theorem nonempty_iso_unitObj (M : FDComod k H) [Simple M]
    (h : ∀ v : M, M.coact v = v ⊗ₜ[k] 1) : Nonempty (M ≅ FDComod.unitObj k H) := by
  have : Nontrivial M :=
    Module.nontrivial_of_finrank_pos (R := k)
      (Nat.pos_of_ne_zero (FDComod.finrank_ne_zero_of_simple M))
  obtain ⟨v, hv⟩ := exists_ne (0 : M)
  have htop : Submodule.span k {v} = ⊤ := by
    refine (FDComod.eq_bot_or_eq_top_of_simple M _ fun φ x hx => ?_).resolve_left fun h0 =>
      hv (Submodule.span_singleton_eq_bot.1 h0)
    rw [FDComod.act_apply, h, LinearMap.lTensor_tmul, TensorProduct.rid_tmul]
    exact Submodule.smul_mem _ _ hx
  refine ⟨(FDComod.isoOfLinearEquiv (M := FDComod.unitObj k H) (N := M)
    ((LinearEquiv.toSpanNonzeroSingleton k M v hv).trans (LinearEquiv.ofTop _ htop)) ?_).symm⟩
  refine LinearMap.ext_ring ?_
  simp [h]

variable [CharZero k] [IsAlgClosed k] {C : Type z} [Category.{v} C] [Abelian C]
  [MonoidalCategory C]

/-- The conditions for connectedness, read in the category `C`. -/
theorem eq_zero_or_one_of_category (E : C ⥤ FDComod k H) [E.IsEquivalence]
    (hE : ∀ X Y : C, Nonempty (E.obj (X ⊗ Y) ≅ FDComod.tensorObj (E.obj X) (E.obj Y)))
    (hE1 : Nonempty (E.obj (𝟙_ C) ≅ FDComod.unitObj k H))
    (hgrow : ∀ X : C, Simple X → IsEmpty (X ≅ 𝟙_ C) →
      ∃ S : ℕ → C, (∀ n, Simple (S n)) ∧ (∀ m n, Nonempty (S m ≅ S n) → m = n) ∧
        ∀ T : Set C, X ∈ T → (∀ A ∈ T, ∀ B ∈ T, A ⊗ B ∈ T) →
          ∀ n, ∃ P ∈ T, ∃ (W : C) (i : W ⟶ P) (p : W ⟶ S n), Mono i ∧ p ≠ 0)
    (e : H) (he : IsIdempotentElem e) : e = 0 ∨ e = 1 := by
  refine eq_zero_or_one_of_growth (k := k) (fun X hX hx => ?_) e he
  let Y := E.objPreimage X
  let j : E.obj Y ≅ X := E.objObjPreimageIso X
  have : Simple (E.obj Y) := Simple.of_iso j
  have hY : Simple Y := E.simple_of_simple_obj Y
  have hne : IsEmpty (Y ≅ 𝟙_ C) := by
    refine ⟨fun α => ?_⟩
    obtain ⟨β⟩ := hE1
    obtain ⟨x, hx⟩ := hx
    let g : X ≅ FDComod.unitObj k H := j.symm ≪≫ E.mapIso α ≪≫ β
    refine hx ?_
    have hg : FDComod.Hom.toLinearMap g.inv (FDComod.Hom.toLinearMap g.hom x) = x := by
      rw [← LinearMap.comp_apply, ← FDComod.toLinearMap_comp, g.hom_inv_id,
        FDComod.toLinearMap_id, LinearMap.id_apply]
    conv_lhs => rw [← hg]
    rw [FDComod.Hom.comm_apply, FDComod.unitObj_coact_apply, LinearMap.rTensor_tmul, hg]
  obtain ⟨S, hS, hinj, hsub⟩ := hgrow Y hY hne
  refine ⟨fun n => E.obj (S n), fun n => have := hS n; simple_obj E (S n),
    fun m n h => hinj m n (h.map E.preimageIso), fun n B hB => ?_⟩
  let T : Set C := {P | FDComod.coeffSpan (E.obj P) ≤ B.toSubmodule}
  have hiso : ∀ {M N : FDComod k H} (_ : M ≅ N), FDComod.coeffSpan M ≤ FDComod.coeffSpan N :=
    fun α => coeffSpan_le_of_injective_hopf α.hom (FDComod.injective_of_mono α.hom)
  obtain ⟨P, hP, W, i, p, hi, hp⟩ := hsub T ((hiso j).trans hB)
    (fun A hA A' hA' => (hiso (hE A A').some).trans (coeffSpan_tensorObj_le_of_le B hA hA')) n
  have := hS n
  have : Epi p := epi_of_nonzero_to_simple hp
  exact ((coeffSpan_le_of_surjective (E.map p) (FDComod.surjective_of_epi _)).trans
    (coeffSpan_le_of_injective_hopf (E.map i) (FDComod.injective_of_mono _))).trans hP

/-- In `C` the subobjects of a tensor product of two simple objects are direct summands. -/
theorem exists_retraction_tensor (E : C ⥤ FDComod k H) [E.IsEquivalence]
    (hH : ∀ e : H, IsIdempotentElem e → e = 0 ∨ e = 1)
    (hE : ∀ X Y : C, Nonempty (E.obj (X ⊗ Y) ≅ FDComod.tensorObj (E.obj X) (E.obj Y)))
    {X Y : C} [Simple X] [Simple Y] {A : C} (i : A ⟶ X ⊗ Y) [Mono i] :
    ∃ r : X ⊗ Y ⟶ A, i ≫ r = 𝟙 A := by
  obtain ⟨φ⟩ := hE X Y
  have : Simple (E.obj X) := simple_obj E X
  have : Simple (E.obj Y) := simple_obj E Y
  obtain ⟨r, hr⟩ := exists_retraction_of_isActSemisimple
    (isActSemisimple_tensor_of_simple hH (E.obj X) (E.obj Y)) (E.map i ≫ φ.hom)
  refine ⟨E.preimage (φ.hom ≫ r), E.map_injective ?_⟩
  rw [E.map_comp, E.map_preimage, ← Category.assoc, hr, E.map_id]

variable [MonoidalPreadditive C] [RigidCategory C]

/-- **Semisimplicity from growth and dominance.** -/
theorem isSemisimpleCategory_of_growth_of_dominance
    (hfl : ∀ X : C, TensorCat.HasFiniteLength X) (E : C ⥤ FDComod k H) [E.IsEquivalence]
    (hE : ∀ X Y : C, Nonempty (E.obj (X ⊗ Y) ≅ FDComod.tensorObj (E.obj X) (E.obj Y)))
    (hE1 : Nonempty (E.obj (𝟙_ C) ≅ FDComod.unitObj k H))
    (hgrow : ∀ X : C, Simple X → IsEmpty (X ≅ 𝟙_ C) →
      ∃ S : ℕ → C, (∀ n, Simple (S n)) ∧ (∀ m n, Nonempty (S m ≅ S n) → m = n) ∧
        ∀ T : Set C, X ∈ T → (∀ A ∈ T, ∀ B ∈ T, A ⊗ B ∈ T) →
          ∀ n, ∃ P ∈ T, ∃ (W : C) (i : W ⟶ P) (p : W ⟶ S n), Mono i ∧ p ≠ 0)
    (hdom : ∀ V : C, Simple V →
      (∀ (X : C) (f : V ⟶ X) (g : X ⟶ 𝟙_ C) (w : f ≫ g = 0),
        (ShortComplex.mk f g w).ShortExact → ∃ r : X ⟶ V, f ≫ r = 𝟙 V) ∨
      ∃ W : C, Simple W ∧ (∀ (P : C) (i : W ⟶ P) (q : P ⟶ W) (w : i ≫ q = 0),
        (ShortComplex.mk i q w).ShortExact → ∃ r : P ⟶ W, i ≫ r = 𝟙 W) ∧
        ∃ (A : C) (i : A ⟶ W ⊗ V) (p : A ⟶ W), Mono i ∧ p ≠ 0) : IsSemisimpleCategory C := by
  have hH := eq_zero_or_one_of_category E hE hE1 hgrow
  refine isSemisimpleCategory_of_internalEnd hfl fun V hV => ?_
  rcases hdom V hV with h | ⟨W, hW, hext, A, i, p, hi, hp⟩
  · exact Or.inl h
  · refine Or.inr ⟨W, hext, ?_⟩
    obtain ⟨ψ, hψ⟩ := exists_ne_zero_of_subquotient
      (fun i _ => exists_retraction_tensor E hH hE i) i hp
    have : Simple (ᘁW : C) := TensorCat.simple_of_simple_rightDual (ᘁW : C) W
      (fun Z => ⟨Zᘁ, ⟨inferInstance⟩⟩) (fun Z => ⟨(ᘁZ : C), ⟨inferInstance⟩⟩)
    exact nonempty_retract_internalEnd (fun f _ => exists_retraction_tensor E hH hE f) hψ

end SatakeCategory
