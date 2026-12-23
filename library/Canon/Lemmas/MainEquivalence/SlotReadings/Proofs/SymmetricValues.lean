import Canon.Lemmas.MainEquivalence.DegreeParts.EquivariantMaps
import Canon.Lemmas.MainEquivalence.Families.Proofs.MappedActions
import Canon.Lemmas.MainEquivalence.Families.Proofs.ReadActions
import Canon.Lemmas.MainEquivalence.Kernels.Proofs.InvariantKernels
import Canon.Lemmas.MainEquivalence.SlotReadings.Proofs.TransferredValues
import Canon.Lemmas.MainEquivalence.Zeros.Proofs.TupleSheaves

/-!
# Symmetric values of crystals under two functors

Let two functors take modules with colours to sheaves on spaces with points, and keep the colours of
crystals.  Let the permutations of the labels act on a module, and on a sheaf on tuples of points.  A
universal map from the crystals on the first spaces that respects the actions gives such a map on
the second ones.

## Main definitions and results

* `SatakeTheory.MainEquivalence.ActedSheaf.isEquivariant_tensor_iff`: maps from products of sheaves.
* `SatakeTheory.MainEquivalence.PointedSpaces.beside`: a symmetric sheaf on tuples beside a sheaf.
* `SatakeTheory.MainEquivalence.exists_symmetricTransfer`: the universal map.
-/

universe u

open CategoryTheory MonoidalCategory SSet DerivedGeometry InfinityCat LanglandsStatement
  AlgebraicGeometry InfinityCat.Operators LanglandsSpectral LanglandsSpectral.RankOne
  SatakeTheory.CoarseFunctor SatakeTheory.ModuleFibre
open DerivedGeometry.Prestack (pullbackColourMap)
open LanglandsTheory.RanTuples (Labels)
open CategoryTheory.Functor.LaxMonoidal
open InfinityCat.SegalFibration (mapHo)

noncomputable section

namespace SatakeTheory.MainEquivalence

private theorem comp_eq_iff {C : Type*} [Category* C] {a b c d : C} (x : a ≅ b) (n : c ≅ d)
    (f : b ⟶ d) (ε : a ⟶ c) : x.hom ≫ f = ε ≫ n.hom ↔ f ≫ n.inv = x.inv ≫ ε := by
  rw [Iso.comp_inv_eq, Category.assoc, Iso.eq_inv_comp]

/-- Maps from a product of sheaves with actions. -/
theorem ActedSheaf.isEquivariant_tensor_iff {k : Type u} [Field k] [CharZero k] {Y : Prestack k}
    {H : Type*} [Group H] {s : H → (Y ⟶ Y)} {hs : ∀ σ τ, s σ ≫ s τ = s (σ * τ)}
    {A O N : ActedSheaf hs} {ε : (A.tensor O).obj ⟶ N.obj} : (A.tensor O).IsEquivariant N ε ↔
      ∀ σ, μ (colourPullback (s σ)) A.obj O.obj ≫ (colourPullback (s σ)).map ε ≫ (N.move σ).inv =
        ((A.move σ).inv ⊗ₘ (O.move σ).inv) ≫ ε :=
  forall_congr' fun σ => by
    have h := comp_eq_iff (A.move σ ⊗ᵢ O.move σ) (N.move σ)
      (μ (colourPullback (s σ)) A.obj O.obj ≫ (colourPullback (s σ)).map ε) ε
    rw [Category.assoc] at h
    exact (Eq.congr_left (Category.assoc _ _ _)).trans h

namespace Deck

variable {G : Type} [Group G] {𝒳 𝒮 : Type*} [Category* 𝒳] [Category* 𝒮] {P : 𝒳 ⥤ 𝒮} {o : 𝒮}
  {ρ : G → (o ⟶ o)}

/-- Moves that are inverse to each other. -/
theorem ActedOver.move_comp_move_inv (X : ActedOver P ρ) (σ : G) :
    (X.move σ).hom ≫ (X.move σ⁻¹).hom = 𝟙 X.obj := by
  have h : (X.move 1).hom = 𝟙 _ := (cancel_epi (X.move 1).hom).1 (by
    rw [← X.move_mul, one_mul, Category.comp_id])
  rw [← X.move_mul, mul_inv_cancel, h]

end Deck

private theorem conj_eq {C : Type*} [Category* C] {a b : C} (j : a ≅ b) (f : a ⟶ a) :
    j.hom ≫ j.inv ≫ f ≫ j.hom = f ≫ j.hom :=
  j.hom_inv_id_assoc _

section Beside

variable {k : Type u} [Field k] [CharZero k] {X : Over (Spec (CommRingCat.of k))}
  (G : PointedSpaces X) {n : ℕ}

/-- The permutations of labels. -/
abbrev labelPerm (n : ℕ) : Equiv.Perm (Labels.{u} n) →* Equiv.Perm (Fin (n + 1)) :=
  Equiv.ulift.permCongrHom.toMonoidHom

omit [CharZero k] in
/-- The permutations keep the points that are not there. -/
theorem PointedSpaces.relabel_elim0 (φ : Fin (n + 1) → Fin (n + 1)) :
    G.relabel φ ≫ G.relabel Fin.elim0 = G.relabel (Fin.elim0 : Fin 0 → Fin (n + 1)) :=
  (G.relabel_comp Fin.elim0 φ).symm.trans (congrArg G.relabel (funext fun i => i.elim0))

/-- Pullbacks of maps of sheaves along maps of labels. -/
theorem PointedSpaces.map_map_pullSheaves {l m n : ℕ} {φ : Fin l → Fin m} {χ : Fin m → Fin n}
    {ω : Fin l → Fin n} (h : ∀ i, χ (φ i) = ω i) {A B : sheafColours (G.space l)} (f : A ⟶ B) :
    (G.pullSheaves χ).map ((G.pullSheaves φ).map f) ≫ eqToHom (G.pullSheaves_comp h B).symm =
      eqToHom (G.pullSheaves_comp h A).symm ≫ (G.pullSheaves ω).map f := by
  obtain rfl : χ ∘ φ = ω := funext h
  have e := Functor.congr_hom (colourPullback_of_comp (G.relabel_comp φ χ).symm) f
  exact (congrArg (· ≫ eqToHom _) e).trans (by simp)

/-- **A symmetric sheaf on tuples of points beside a sheaf** on the space without points. -/
abbrev PointedSpaces.beside (M : MainEquivalence.TupleSheaf X (Labels.{u} n))
    (O : sheafColours (G.space 0)) : ActedSheaf (BundleRead.relabel_mul (G := G) (labelPerm.{u} n)) :=
  (ActedSheaf.pullback M _ (G.tuple (n + 1)) fun σ => G.relabel_tuple (labelPerm n σ)).tensor
    (.ofBase (fun σ => G.relabel_elim0 (labelPerm n σ)) O)

/-- Maps from a symmetric sheaf beside a sheaf. -/
theorem PointedSpaces.isEquivariant_beside_iff [SSet.Quasicategory (DGAlgebra k)]
    (hm : IsCoCartesianFamily (moduleFamilyProj k))
    {M : MainEquivalence.TupleSheaf X (Labels.{u} n)} {O : sheafColours (G.space 0)}
    {N : ActedSheaf (BundleRead.relabel_mul (G := G) (labelPerm.{u} n))}
    {ε : (G.beside M O).obj ⟶ N.obj} : (G.beside M O).IsEquivariant N ε ↔
      ∀ σ, μ (G.pullSheaves (labelPerm n σ)) _ _ ≫ (G.pullSheaves (labelPerm n σ)).map ε ≫
          (N.move σ).inv =
        ((eqToHom (G.relabel_pullCrystals (hm := hm) (labelPerm n σ) M.obj) ≫
          (pullbackColourMap hm (G.tuple (n + 1))).map (M.move σ).inv) ⊗ₘ
            eqToHom (G.pullSheaves_comp (fun i => i.elim0) O).symm) ≫ ε :=
  ActedSheaf.isEquivariant_tensor_iff (A := ActedSheaf.pullback M _ (G.tuple (n + 1)) fun σ =>
    G.relabel_tuple (labelPerm n σ)) (O := .ofBase (fun σ => G.relabel_elim0 (labelPerm n σ)) O)
      (N := N) (ε := ε)

end Beside

section Transfer

variable {k : Type u} [Field k] [CharZero k] [SSet.Quasicategory (DGAlgebra k)]
  {hm : IsCoCartesianFamily (moduleFamilyProj k)} {X : Over (Spec (CommRingCat.of k))}
  {𝒴 : Type*} [Category* 𝒴] {P₀ : 𝒴 ⥤ PlainOperator.{u + 1}} {E₀ : SSet.{u + 1}}
  {p₀ : E₀ ⟶ nerve FactorisationOperad.{u + 1}} {g₀ : tupleFamily X ⟶ E₀}
  {hg₀ : g₀ ≫ p₀ = tupleFamily.proj X} {c₀ : 𝒴 ⥤ hoFunctor.obj E₀}
  {𝒴₁ : Type*} [Category* 𝒴₁] {P : 𝒴₁ ⥤ HeckeActionOperad.{u + 1}} {E : SSet.{u + 1}}
  {p : E ⟶ nerve FactorisationOperad.{u + 1}} {g : tupleFamily X ⟶ E}
  {hg : g ≫ p = tupleFamily.proj X} {c : 𝒴₁ ⥤ hoFunctor.obj E} {F : 𝒴 ⥤ 𝒴₁}
  {G : PointedSpaces X} {ℰ ℳ : ℕ → Type*} [∀ n, Category* (ℰ n)]
  {Z : ∀ n, ℰ n ⥤ FinPtd.{u + 1}} [∀ n, Category* (ℳ n)] {I : ∀ n, ℳ n ⥤ sheafColours (G.space n)}
  {T : BundleRead G P Z I} {hc : KeepsLifts P (indexFunctor p) HeckeActionOperad.algebraPart c}
  (K : CrystalOps T hg hm hc) (Φ : CrystalFunctor P₀ hg₀ c₀ P hg c F hm)
  {𝒴₂ : Type*} [Category* 𝒴₂] {P' : 𝒴₂ ⥤ HeckeActionOperad.{u + 1}} {E' : SSet.{u + 1}}
  {p' : E' ⟶ nerve FactorisationOperad.{u + 1}} {g' : tupleFamily X ⟶ E'}
  {hg' : g' ≫ p' = tupleFamily.proj X} {c' : 𝒴₂ ⥤ hoFunctor.obj E'} {F' : 𝒴 ⥤ 𝒴₂}
  {G' : PointedSpaces X} {ℰ' ℳ' : ℕ → Type*} [∀ n, Category* (ℰ' n)]
  {Z' : ∀ n, ℰ' n ⥤ FinPtd.{u + 1}} [∀ n, Category* (ℳ' n)]
  {I' : ∀ n, ℳ' n ⥤ sheafColours (G'.space n)} {T' : BundleRead G' P' Z' I'}
  {hc' : KeepsLifts P' (indexFunctor p') HeckeActionOperad.algebraPart c'}
  (K' : CrystalOps T' hg' hm hc') (Φ' : CrystalFunctor P₀ hg₀ c₀ P' hg' c' F' hm) {n : ℕ}
  {v : 𝒴} {Y : Deck.ActedOver P₀ fun σ : Equiv.Perm (Fin (n + 1)) => changeModule.{u} ⇑σ⁻¹}
  {M₀ : ℳ 0} {i : F.obj v ≅ (T.module 0).obj M₀}
  (hi : P.IsHomLift (𝟙 (HeckeActionOperad.moduleObject.{u + 1} 0)) i.hom)
  {L : ℳ (n + 1)} {j : F.obj Y.obj ≅ (T.module (n + 1)).obj L}
  (hj : P.IsHomLift (𝟙 (HeckeActionOperad.moduleObject.{u + 1} (n + 1))) j.hom)
  {M₀' : ℳ' 0} {i' : F'.obj v ≅ (T'.module 0).obj M₀'}
  (hi' : P'.IsHomLift (𝟙 (HeckeActionOperad.moduleObject.{u + 1} 0)) i'.hom)
  {L' : ℳ' (n + 1)} {j' : F'.obj Y.obj ≅ (T'.module (n + 1)).obj L'}
  (hj' : P'.IsHomLift (𝟙 (HeckeActionOperad.moduleObject.{u + 1} (n + 1))) j'.hom)
  (hI : IsColouring (indexFunctor p₀) P₀ c₀) {M : MainEquivalence.TupleSheaf X (Labels.{u} n)}

include K Φ K' Φ' hi hi' hI in
/-- **Symmetric values of crystals are transferred** from one functor to another. -/
theorem exists_symmetricTransfer {O : sheafColours (G.space 0)} {e : O ⟶ (I 0).obj M₀}
    (hv : P₀.obj v = PlainOperator.moduleObject 0)
    (hU : ∀ {A : ColoursQCoh hm (tuplesDeRham X (Labels.{u} n))} (x : CrystalPair P₀ hg₀ c₀ A 0 v),
      Function.Bijective fun f : {f : x.object ⟶ Y.obj //
          P₀.IsHomLift (actingCrystal n Fin.elim0) f} =>
        _ ◁ (G.pullSheaves Fin.elim0).map e ≫ Φ.value K x hi f.2 hj)
    (hF' : ∀ {a b : 𝒴}, P₀.obj a = PlainOperator.moduleObject (n + 1) →
      P₀.obj b = PlainOperator.moduleObject (n + 1) → ∀ {f : F'.obj a ⟶ F'.obj b},
        P'.IsHomLift (𝟙 (HeckeActionOperad.moduleObject.{u + 1} (n + 1))) f →
          ∃! g : a ⟶ b, P₀.IsHomLift (𝟙 (PlainOperator.moduleObject (n + 1))) g ∧ F'.map g = f)
    (hG : ∀ σ : Equiv.Perm (Fin (n + 1)), (G.pullSheaves σ).Faithful)
    {α : (G.beside M O).obj ⟶ (T.actedSheaf (labelPerm n) (Y.map Φ.keepsLifts) j hj).obj}
    (hα : ∀ A', Function.Bijective fun φ : A' ⟶ M.obj =>
      (pullbackColourMap hm (G.tuple (n + 1))).map φ ▷ _ ≫ α)
    (hα' : (G.beside M O).IsEquivariant (T.actedSheaf (labelPerm n) (Y.map Φ.keepsLifts) j hj) α) :
    ∃ ε : (G'.beside M ((I' 0).obj M₀')).obj ⟶
        (T'.actedSheaf (labelPerm n) (Y.map Φ'.keepsLifts) j' hj').obj,
      (∀ A', Function.Bijective fun φ : A' ⟶ M.obj =>
        (pullbackColourMap hm (G'.tuple (n + 1))).map φ ▷ _ ≫ ε) ∧
      (G'.beside M ((I' 0).obj M₀')).IsEquivariant
        (T'.actedSheaf (labelPerm n) (Y.map Φ'.keepsLifts) j' hj') ε := by
  obtain ⟨ε, hε, h⟩ := exists_transferredValue K Φ K' Φ' hi hj hi' hj' hI hv hU hF' hα
  refine ⟨ε, hε, (G'.isEquivariant_beside_iff hm).2 fun σ => ?_⟩
  let π := labelPerm n
  have := hG (π σ)
  have h₁ := (G.isEquivariant_beside_iff hm).1 hα' σ
  have h₂ := Y.isHomLift_move (π σ)
  exact h (π σ) ⇑(π σ)⁻¹ (fun i => (π σ).symm_apply_apply i) (fun i => i.elim0) (M.move σ).inv
    (b := (Y.move (π σ)⁻¹).hom) h₂ (Y.move_comp_move_inv (π σ))
    (BundleRead.isStronglyCocartesian_move (Y.map Φ.keepsLifts) j hj (π σ)) (conj_eq _ _)
    (q := eqToHom (G.pullSheaves_comp (fun i => i.elim0) O).symm)
    (G.map_map_pullSheaves (fun i => i.elim0) e) h₁
    (BundleRead.isStronglyCocartesian_move (Y.map Φ'.keepsLifts) j' hj' (π σ)).toIsHomLift
    (conj_eq _ _)

end Transfer

end SatakeTheory.MainEquivalence
