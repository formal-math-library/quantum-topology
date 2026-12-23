import Canon.Lemmas.MainEquivalence.Covectors.Proofs.Characters
import Canon.Lemmas.MainEquivalence.Covectors.Proofs.CrystalRules
import Canon.Lemmas.MainEquivalence.Eigenobjects.Proofs.Basic

/-!
# Covectors of the values of representations on an eigenobject

At a point of the curve a representation of the dual group takes an eigenobject to a finite sum of
copies of itself.  So the field acts on the value, and covectors of the value are covectors of the
eigenobject.

## Main results

* `SatakeTheory.CoarseFunctor.Joint.IsCharacteristic.of_copies`: finite sums of copies of a crystal.
* `SatakeTheory.MainEquivalence.IsEigenobjectFor.exists_action`: values on an eigenobject.
-/

noncomputable section

universe u

open CategoryTheory

/-- An algebra that acts on an object acts on finite sums of its copies. -/
theorem CategoryTheory.Linear.exists_algHom_of_copies {k C A : Type*} [CommRing k] [Category* C]
    [Preadditive C] [Linear k C] [CommRing A] [Algebra k A] {X Y : C} (α : A →ₐ[k] End X) {n : ℕ}
    {i : Fin n → (X ⟶ Y)} {p : Fin n → (Y ⟶ X)} (h : ∀ j l, i j ≫ p l = if j = l then 𝟙 X else 0)
    (hp : ∑ j, p j ≫ i j = 𝟙 Y) : ∃ β : A →ₐ[k] End Y, ∀ j a, α a ≫ i j = i j ≫ β a := by
  let f (a : A) : Y ⟶ Y := ∑ j, p j ≫ α a ≫ i j
  have hf (j : Fin n) (a : A) : i j ≫ f a = α a ≫ i j := by
    rw [Preadditive.comp_sum, Finset.sum_eq_single j]
    · simp [reassoc_of% h j j]
    · exact fun l _ hl => by simp [reassoc_of% h j l, hl.symm]
    · simp
  have ext {g g' : Y ⟶ Y} (hg : ∀ j, i j ≫ g = i j ≫ g') : g = g' := by
    rw [← Category.id_comp g, ← Category.id_comp g', ← hp, Preadditive.sum_comp,
      Preadditive.sum_comp]
    exact Finset.sum_congr rfl fun j _ => by rw [Category.assoc, Category.assoc, hg]
  exact ⟨AlgHom.ofLinearMap
    { toFun := f
      map_add' a b := ext fun j => (hf j _).trans ((congrArg (· ≫ i j) (map_add α a b)).trans
        ((Preadditive.add_comp _ _ _ _ _ _).trans ((congrArg₂ (· + ·) (hf j a) (hf j b)).symm.trans
          (Preadditive.comp_add _ _ _ _ _ _).symm)))
      map_smul' c a := ext fun j => (hf j _).trans ((congrArg (· ≫ i j) (map_smul α c a)).trans
        ((Linear.smul_comp _ _ _ _ _ _).trans ((congrArg (c • ·) (hf j a)).symm.trans
          (Linear.comp_smul _ _ _ _ _ _).symm))) }
    (ext fun j => (hf j 1).trans ((congrArg (· ≫ i j) (map_one α)).trans
      ((Category.id_comp _).trans (Category.comp_id _).symm)))
    (fun a b => ext fun j => (hf j _).trans ((congrArg (· ≫ i j) (map_mul α a b)).trans
      ((Category.assoc _ _ _).trans ((congrArg (α b ≫ ·) (hf j a)).symm.trans
        ((Category.assoc _ _ _).symm.trans ((congrArg (· ≫ f a) (hf j b)).symm.trans
          (Category.assoc _ _ _))))))), fun j a => (hf j a).symm⟩

open Limits Simplicial AlgebraicGeometry ClassicalLanglands DerivedGeometry
  LanglandsStatement LanglandsTheory TensorProduct
open DerivedGeometry.ClassicalPrestack (Covector)
open DerivedGeometry.Prestack (isStableCategory_qcoh)

namespace SatakeTheory

variable {k : Type u} [Field k] [CharZero k]
  [∀ (R : Type u) [CommRing R] [Algebra k R],
    HasDerivedCategory.{u} (ModuleCat.{u} (differentialOperators k R))]

/-- **A finite sum of copies** of a crystal has no other covectors. -/
theorem CoarseFunctor.Joint.IsCharacteristic.of_copies {X : ClassicalPrestack k} {A : Type u}
    [CommRing A] [Algebra k A] [IsNoetherianRing A]
    {F G : StableHomotopy (isStableCategory_qcoh X.deRham)} {α : A →ₐ[k] End F}
    {β : A →ₐ[k] End G} {x : X.obj} [IsDomain (X.p.obj x)] {χ : A →ₐ[k] X.p.obj x} {ξ : Covector x}
    (h : IsCharacteristic β χ ξ) {n : ℕ} {i : Fin n → (F ⟶ G)} {p : Fin n → (G ⟶ F)}
    (hi : ∀ j a, α a ≫ i j = i j ≫ β a) (hp : ∑ j, p j ≫ i j = 𝟙 G) : IsCharacteristic α χ ξ := by
  obtain ⟨w, hw, m, c, g, l, hwl, h⟩ := h
  have := Algebra.FiniteType.isNoetherianRing A (A ⊗[k] X.p.obj w)
  let Φ := shiftFunctor (StableHomotopy (isStableCategory_qcoh X.deRham)) l ⋙ chartModule w
  have h₁ : ∑ j, Φ.map (p j) ≫ Φ.map (i j) = 𝟙 (Φ.obj G) := by
    rw [← Φ.map_id, ← hp, Φ.map_sum]
    exact Finset.sum_congr rfl fun j _ => (Φ.map_comp _ _).symm
  obtain ⟨-, h⟩ := h.exists_of_iSup_range (fun j => chartAction_comp_map (hi j) w l)
    (eq_top_iff.2 fun y _ => by
      have h₂ : ∑ j, (Φ.map (i j)).hom ((Φ.map (p j)).hom y) = y := by
        simpa using congrArg (fun f => f.hom y) h₁
      rw [← h₂]
      exact sum_mem fun j _ => Submodule.mem_iSup_of_mem j ⟨_, rfl⟩)
  exact ⟨w, hw, m, c, g, l, hwl, h⟩

namespace MainEquivalence

open DerivedGeometry.Prestack InfinityCat SSet LanglandsSpectral MonoidalCategory CoarseFunctor
open LanglandsTheory.RanTuples (Labels)

variable {H : Type u} [CommRing H] [HopfAlgebra k H] {X : Over (Spec (CommRingCat.of k))}
  {Hd : Type u} [CommRing Hd] [HopfAlgebra k Hd] {BG : Prestack k}
  {η : classifyingPoints k Hd ⟶ BG.obj} {L : StackLine (bunStack X (hopfGroup k H))}
  {b : (QCoh (spreadPrestack X BG (Labels.{u} 0)) : SSet.{u + 1}) ⊗
    (halfTwisted L : SSet.{u + 1}) ⟶ halfTwistedProd L (pointsStack X (Labels.{u} 0))}
  {N : StableHomotopy (isStableCategory_halfTwisted L)} {K : Type u} [Field K] [Algebra k K]
  {α : K →ₐ[k] End ((ofHalfTwisted L).obj N)}

/-- **Values of representations on an eigenobject**: the field acts on them, and their covectors are
covectors of the eigenobject. -/
theorem IsEigenobjectFor.exists_action (h : IsEigenobjectFor η b α) {V : FDComod.{u, u} k Hd}
    {c : SheafClasses BG} (hV : IsRepresentationClass η (degreeZero V) c)
    {O : (QCoh (spreadPrestack X BG (Labels.{u} 0)) : SSet.{u + 1}) _⦋0⦌}
    (hO : sheafClass O = pullbackClass (Tori.entryValue X BG ⟨0⟩) c)
    (x : Labels.{u} 0 → (testScheme (CommAlgCat.of k k) ⟶ X)) :
    let F := StableHomotopy.map (isStableCategory_halfTwisted L) (isStableCategory_halfTwisted L)
      (actionAtPoint b x O)
    ∃ β : K →ₐ[k] End ((ofHalfTwisted L).obj (F.obj N)),
      (∀ (a : K) (f : N ⟶ N), (ofHalfTwisted L).map f = α a →
        β a = (ofHalfTwisted L).map (F.map f)) ∧
        ∀ {E : (bunStack X (hopfGroup k H)).obj} {χ : K →ₐ[k] (bunStack X (hopfGroup k H)).p.obj E}
          {ξ : Covector E}, IsCovectorFor β χ ξ → IsCovectorFor α χ ξ := by
  intro F
  let Φ := ofHalfTwisted L
  obtain ⟨n, i, p, hi, hp, hF⟩ := h.exists_sum hV hO x
  have hp' : ∑ j, Φ.map (p j) ≫ Φ.map (i j) = 𝟙 (Φ.obj (F.obj N)) := by
    rw [← Φ.map_id, ← hp, Φ.map_sum]
    exact Finset.sum_congr rfl fun j _ => (Φ.map_comp _ _).symm
  obtain ⟨β, hβ⟩ := Linear.exists_algHom_of_copies α (i := fun j => Φ.map (i j))
    (p := fun j => Φ.map (p j)) (fun j l => by
      rw [← Φ.map_comp, hi]
      split_ifs
      · exact Φ.map_id N
      · exact Φ.map_zero _ _) hp'
  refine ⟨β, fun a f hf => ?_, ?_⟩
  · have h₁ (j : Fin n) : Φ.map (i j) ≫ β a = Φ.map (i j) ≫ Φ.map (F.map f) := by
      rw [← hβ, ← hf, ← Φ.map_comp, ← Φ.map_comp, hF a f hf]
    rw [← Category.id_comp (β a), ← Category.id_comp (Φ.map (F.map f)), ← hp',
      Preadditive.sum_comp, Preadditive.sum_comp]
    exact Finset.sum_congr rfl fun j _ => by rw [Category.assoc, Category.assoc, h₁]
  · rintro E χ ξ ⟨P, u, ξ', hd, hP, hu, h⟩
    exact ⟨P, u, ξ', hd, hP, hu, h.of_copies (fun j a => hβ j a) hp'⟩

end MainEquivalence

end SatakeTheory

end
