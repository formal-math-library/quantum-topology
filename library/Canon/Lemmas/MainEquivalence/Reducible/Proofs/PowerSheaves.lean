import Canon.Lemmas.MainEquivalence.Deformations.Proofs.SheafFunctor
import Canon.Lemmas.MainEquivalence.HighestParts.Proofs.PowerClasses
import Canon.Lemmas.MainEquivalence.LeviWeights.WeightParts
import Canon.Lemmas.MainEquivalence.Reducible.Proofs.LabelColours

/-!
# Values of words as sheaves of representations of a power

The values of a word of labels at several points are products.  If the labels have sheaves of
representations of a group, these products are the sheaves of representations of a power of this
group, and weights add.

## Main results

* `MainEquivalence.hasWeight_tensorTuple`: weights add.
* `MainEquivalence.LabelWord.exists_powerSheaf_iso`: the values of a word.
-/

noncomputable section

universe u

open CategoryTheory AlgebraicGeometry MonoidalCategory Opposite DerivedGeometry FDComod
  LanglandsStatement LanglandsSpectral LanglandsTheory SatakeTheory SatakeTheory.MainEquivalence
open DerivedGeometry.ClassicalPrestack (animatedPointsMap classifyingHom)
open DerivedGeometry.Prestack (point)
open LanglandsTheory.RanTuples (Labels)
open SatakeTheory.Tori (entryValue)

namespace MainEquivalence

/-- Objects over a monoidal functor have their product over it. -/
theorem nonempty_tensorTuple_iso {C D : Type*} [Category* C] [MonoidalCategory C] [Category* D]
    [MonoidalCategory D] (F : C ⥤ D) [F.Monoidal] {n : ℕ} {A : D} {B : Fin n → D} {U : C}
    {W : Fin n → C} (h : Nonempty (A ≅ F.obj U)) (h' : ∀ j, Nonempty (B j ≅ F.obj (W j))) :
    Nonempty (A ⊗ tensorTuple B ≅ F.obj (U ⊗ tensorTuple W)) := by
  obtain ⟨i⟩ := h
  have := isIso_tupleMap F fun j => (h' j).some.hom
  exact ⟨(i ⊗ᵢ asIso (tupleMap F fun j => (h' j).some.hom)) ≪≫ Functor.Monoidal.μIso F _ _⟩

section Weights

variable {k L K : Type u} [Field k] [CommRing L] [HopfAlgebra k L] [CommRing K] [HopfAlgebra k K]
  {δ : K →ₐc[k] AddMonoidAlgebra k ℤ}

/-- Restriction along a homomorphism keeps the weight. -/
theorem HasWeight.restrict {ζ : L →ₐc[k] AddMonoidAlgebra k ℤ} {p : L →ₐc[k] K}
    (h : δ.comp p = ζ) {w : ℤ} {U : FDComod.{u, u} k L} (hU : HasWeight ζ w U) :
    HasWeight δ w ((restrictRep p).obj U) := by
  subst h
  intro v
  exact (LinearMap.lTensor_comp_apply U δ.toCoalgHom.toLinearMap p.toCoalgHom.toLinearMap
    (U.coact v)).symm.trans (hU v)

/-- **Weights add** in products of tuples. -/
theorem hasWeight_tensorTuple {n : ℕ} {U : Fin n → FDComod.{u, u} k K} {c : Fin n → ℤ}
    (h : ∀ j, HasWeight δ (c j) (U j)) : HasWeight δ (∑ j, c j) (tensorTuple U) := by
  induction n with
  | zero => exact fun v => mem_weightSpace_unitObj δ v
  | succ n ih =>
    rw [Fin.sum_univ_succ]
    exact (h 0).tensor (ih fun j => h j.succ)

end Weights

namespace LabelWord

variable {k L K : Type u} [Field k] [CharZero k] [CommRing L] [HopfAlgebra k L] [CommRing K]
  [HopfAlgebra k K] {X : Over (Spec (CommRingCat.of k))} {x : point k ⟶ schemeDeRham X}
  {𝒱 : Type*} [Category* 𝒱] {BM : Prestack k}
  {η : classifyingPoints k L ⟶ BM.obj} {G : _} (hR : IsRealisation η G)
  {V : 𝒱ᵒᵖ ⥤ sheafColours BM} {n : ℕ}
  -- the power
  {e : affineGroupFunctor k K ≅ powerGroup k L (n + 1)} {p : Fin (n + 1) → (L →ₐc[k] K)}
  (hp : ∀ (R : CommAlgCat.{u} k) (g : HopfAlgebra.Points k K R) i,
    (e.hom.app R).hom g i = pointsPrecomp (p i) R g) {G' : _}
  (hK : IsRealisation (Z := prestackPower BM (n + 1))
    (animatedPointsMap (classifyingHom e.hom) ≫ powerClassifyingMap η (n + 1)) G')
  -- the degree
  {ζ : L →ₐc[k] AddMonoidAlgebra k ℤ} {δ : K →ₐc[k] AddMonoidAlgebra k ℤ}
  (hδ : ∀ j, δ.comp (p j) = ζ)

include hp in
/-- The value of a sheaf at a label is that of a representation of the power. -/
theorem nonempty_entrySheaf_iso (i : Fin (n + 1)) (U : FDComod.{u, u} k L) :
    Nonempty ((colourPullback (entryValue X BM ⟨i⟩)).obj (hR.sheaves.obj U) ≅
      (colourPullback (spreadValues X BM n)).obj (hK.sheaves.obj ((restrictRep (p i)).obj U))) := by
  obtain ⟨κ, _⟩ := IsRealisation.exists_sheaves_iso
    (isInducedClassifyingMap_powerEval η e hp i) hR hK
  have h : spreadValues X BM n ≫ ObjectProperty.homMk (powerEval BM (n + 1) i) =
      entryValue X BM ⟨i⟩ := ObjectProperty.hom_ext _ (powerLift_powerEval _ i)
  exact ⟨eqToIso (colourPullback_obj_of_comp h _) ≪≫
    (colourPullback (spreadValues X BM n)).mapIso (κ.app U)⟩

include hp hδ

/-- **The values of a word** at several points are the sheaf of a representation of the power. -/
theorem exists_powerSheaf_iso (b : LabelWord x 𝒱) (r : Fin (b.length + 1) → Fin (n + 1)) {d : ℤ}
    {c : Fin b.length → ℤ}
    (h : ∃ U, HasWeight ζ d U ∧ Nonempty (V.obj (op b.labels.1) ≅ hR.sheaves.obj U))
    (h' : ∀ j, ∃ U, HasWeight ζ (c j) U ∧
      Nonempty (V.obj (op (b.labels.2 j)) ≅ hR.sheaves.obj U)) :
    ∃ U : FDComod.{u, u} k K, HasWeight δ (d + ∑ j, c j) U ∧
      Nonempty (b.valuesAt V (fun j => entryValue X BM ⟨r j⟩) ≅
        (colourPullback (spreadValues X BM n)).obj (hK.sheaves.obj U)) := by
  obtain ⟨U₀, hU₀, ⟨e₀⟩⟩ := h
  choose U hU hi using h'
  have h₁ := nonempty_tensorTuple_iso (hK.sheaves ⋙ colourPullback (spreadValues X BM n))
    ((nonempty_entrySheaf_iso hR hp hK (r 0) U₀).map
      ((colourPullback (entryValue X BM (⟨r 0⟩ : Labels.{u} n))).mapIso e₀ ≪≫ ·)) fun j =>
    (nonempty_entrySheaf_iso hR hp hK (r j.succ) (U j)).map
      ((colourPullback (entryValue X BM (⟨r j.succ⟩ : Labels.{u} n))).mapIso (hi j).some ≪≫ ·)
  exact ⟨_, (hU₀.restrict (hδ (r 0))).tensor
    (hasWeight_tensorTuple fun j => (hU j).restrict (hδ (r j.succ))), h₁⟩

end LabelWord

end MainEquivalence

end
