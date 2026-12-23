import Canon.Lemmas.MainEquivalence.LinearFunctions.Multiplication
import Canon.Lemmas.MainEquivalence.Reducible.TelescopeValues

/-!
# Functions that move labels

Let `T` be a telescope of products of labels with powers of an object `C` for the functions `A`, and
suppose that `T` is given by functions: the products map to `A` as products of powers of a function
`φ` of one label `l` and a function `γ` of `C`.  Maps `ι : J ⟶ C` move labels into `C`.  A product
of powers of `φ` and of the restriction of `γ` to `J`, on a vector, is a constant `f`.  To multiply
with `f` is to multiply with these powers, so it moves the labels of `T`.

## Main results

* `SatakeTheory.MainEquivalence.map_moveLabels_comp_functionMul`: maps that move labels, on functions.
* `SatakeTheory.MainEquivalence.LabelTelescope.HasValues.movesLabels`: these constants move labels.
-/

noncomputable section

universe w v' v u' u

open CategoryTheory Limits MonoidalCategory Pretriangulated BraidRep TensorCat Functor.LaxMonoidal
  Functor.OplaxMonoidal MainEquivalence

namespace SatakeTheory.MainEquivalence

variable {𝒟 : Type*} [Category* 𝒟] [MonoidalCategory 𝒟] {𝒞 : Type u} [Category.{v} 𝒞]
  [MonoidalCategory 𝒞] {Ψ : 𝒟 ⥤ 𝒞} [Ψ.Monoidal] {J : 𝒟} {C : 𝒞} {ι : Ψ.obj J ⟶ C}
  {𝒲 : Type*} [Category* 𝒲] [MonoidalCategory 𝒲] {F : 𝒞 ⥤ 𝒲} [F.Monoidal] {K : 𝒟}

/-- **A label that moves**, on functions. -/
theorem map_moveLabel_comp_functionMul (ψ : (Ψ ⋙ F).obj K ⟶ 𝟙_ 𝒲) (γ : F.obj C ⟶ 𝟙_ 𝒲) (n : ℕ) :
    F.map (moveLabel ι n K) ≫ functionMul F ψ (functionPower F γ (n + 1)) =
      functionMul F (functionMul (Ψ ⋙ F) ψ (F.map ι ≫ γ)) (functionPower F γ n) := by
  have h {S T U : 𝒞} {x : F.obj S ⟶ 𝟙_ 𝒲} {z : F.obj T ⟶ 𝟙_ 𝒲} (p : U ⟶ S ⊗ Ψ.obj J) :
      F.map ((p ≫ S ◁ ι) ▷ T ≫ (α_ S C T).hom) ≫ functionMul F x (functionMul F γ z) =
        functionMul F (F.map p ≫ functionMul F x (F.map ι ≫ γ)) z := by
    rw [F.map_comp, Category.assoc, map_associator_comp_functionMul,
      map_whiskerRight_comp_functionMul, F.map_comp, Category.assoc,
      map_whiskerLeft_comp_functionMul]
  exact (congrArg (F.map (moveLabel ι n K) ≫ functionMul F ψ ·)
    (functionPower_eq_functionMul n)).trans ((h _).trans (congrArg (functionMul F · _)
      (functionMul_comp _ _).symm))

/-- **Labels that move**, on functions. -/
theorem map_moveLabels_comp_functionMul (ψ : (Ψ ⋙ F).obj K ⟶ 𝟙_ 𝒲) (γ : F.obj C ⟶ 𝟙_ 𝒲)
    (n e : ℕ) : F.map (moveLabels ι n e K) ≫ functionMul F ψ (functionPower F γ (n + e)) =
      functionMul F (functionMul (Ψ ⋙ F) ψ (functionPower (Ψ ⋙ F) (F.map ι ≫ γ) e))
        (functionPower F γ n) := by
  induction e generalizing K with
  | zero =>
    exact (map_whiskerRight_comp_functionMul _).trans (congrArg (functionMul F · _)
      (functionMul_η_right.symm.trans (congrArg (functionMul (Ψ ⋙ F) (Y := 𝟙_ 𝒟) ψ)
        functionPower_zero.symm)))
  | succ e ih =>
    have h {U V S T : 𝒞} {p : U ⟶ V} {q : V ⟶ S} {r : S ⟶ T} {x : F.obj T ⟶ 𝟙_ 𝒲}
        {y : F.obj S ⟶ 𝟙_ 𝒲} {z : F.obj V ⟶ 𝟙_ 𝒲} (hx : F.map r ≫ x = y) (hy : F.map q ≫ y = z) :
        F.map (p ≫ q ≫ r) ≫ x = F.map p ≫ z := by
      rw [F.map_comp, F.map_comp, Category.assoc, Category.assoc, hx, hy]
    exact (h (map_moveLabel_comp_functionMul ψ γ (n + e)) (ih _)).trans
      ((map_whiskerRight_comp_functionMul _).trans (congrArg (functionMul F · _)
        (map_associator_inv_comp_functionMul.trans (congrArg (functionMul (Ψ ⋙ F)
          (Y := J ⊗ tensorPow J e) ψ) (functionPower_eq_functionMul _).symm))))

variable [SymmetricCategory 𝒞] {𝒯 : Type u'} [Category.{v'} 𝒯] [Preadditive 𝒯] [HasZeroObject 𝒯]
  [HasShift 𝒯 ℤ] [∀ n : ℤ, (shiftFunctor 𝒯 n).Additive] [Pretriangulated 𝒯] [HasCoproducts.{w} 𝒯]
  {Q : 𝒞 ⥤ 𝒯} {A : 𝒞}

/-- **Functions that move labels**: for a telescope given by functions, multiplication by a constant
made of the functions of its labels and of the labels inside `C` moves the labels. -/
theorem LabelTelescope.HasValues.movesLabels [Preadditive 𝒞] [Preadditive 𝒲] [F.Additive]
    [Q.Additive] {T : LabelTelescope.{w} ι Q (Q.obj A)} {β : F.obj A ⟶ 𝟙_ 𝒲} {l : 𝒟}
    {φ : (Ψ ⋙ F).obj l ⟶ 𝟙_ 𝒲} {γ : F.obj C ⟶ 𝟙_ 𝒲} (h : T.HasValues F β φ γ)
    (hβ : ∀ N, Function.Injective fun g : N ⟶ A => F.map g ≫ β) {f : 𝟙_ 𝒲 ⟶ 𝟙_ 𝒲} {g : A ⟶ A}
    (hg : F.map g ≫ β = β ≫ f) (hf : f ∈ AddSubgroup.closure {f | ∃ (j e : ℕ)
      (κ : 𝟙_ 𝒟 ⟶ tensorPow l j ⊗ tensorPow J e), f = ε (Ψ ⋙ F) ≫ (Ψ ⋙ F).map κ ≫ δ (Ψ ⋙ F) _ _ ≫
        (functionPower (Ψ ⋙ F) φ j ⊗ₘ functionPower (Ψ ⋙ F) (F.map ι ≫ γ) e) ≫ (λ_ _).hom}) :
    T.MovesLabels (Q.map g) := by
  obtain ⟨i, hi⟩ := h
  choose t ht ht' using hi
  intro m n
  have h {U V S : 𝒞} {p : U ⟶ V} {q : V ⟶ S} {r : S ⟶ A} {x : F.obj S ⟶ 𝟙_ 𝒲} {y : F.obj V ⟶ 𝟙_ 𝒲}
      {z : F.obj U ⟶ 𝟙_ 𝒲} (hx : F.map r ≫ β = x) (hy : F.map q ≫ x = y) (hz : F.map p ≫ y = z) :
      F.map (p ≫ q ≫ r) ≫ β = z := by
    rw [← hz, ← hy, ← hx]
    simp
  obtain ⟨x, hx, hx'⟩ : ∃ x, F.map x ≫ β = F.map (t m n) ≫ β ≫ f ∧ Q.map x ∈ AddSubgroup.closure
      {g | ∃ (m' e : ℕ) (κ : T.label m ⟶ T.label m' ⊗ tensorPow J e), g = Q.map
        ((labelProducts Ψ C n).map κ ≫ moveLabels ι n e _) ≫ T.toPart m' (n + e) ≫ T.proj m'} := by
    clear hg
    induction hf using AddSubgroup.closure_induction with
    | mem f hf =>
      obtain ⟨j, e, κ, rfl⟩ := hf
      obtain ⟨κ', hκ⟩ := exists_map_comp_functionMul (F := Ψ ⋙ F) (i m) (i (j + m))
        (tensorPowAdd l m j) (map_tensorPowAdd_comp_functionMul (a := φ) m j) κ
        (functionPower (Ψ ⋙ F) (F.map ι ≫ γ) e)
      refine ⟨(labelProducts Ψ C n).map κ' ≫ moveLabels ι n e _ ≫ t (j + m) (n + e), ?_, ?_⟩
      · exact (h (ht' _ _) (map_moveLabels_comp_functionMul _ _ _ _)
          (map_whiskerRight_comp_functionMul _)).trans ((congrArg (functionMul F · _) hκ).trans
            ((functionMul_comp_left _).trans ((congrArg (· ≫ _) (ht' m n).symm).trans
              (Category.assoc _ _ _))))
      · refine AddSubgroup.subset_closure ⟨j + m, e, κ', ?_⟩
        rw [← ht, Q.map_comp, Q.map_comp, Q.map_comp, Category.assoc]
    | zero => exact ⟨0, by simp, by simp⟩
    | add f f' _ _ h h' =>
      obtain ⟨x, hx, hx'⟩ := h
      obtain ⟨y, hy, hy'⟩ := h'
      exact ⟨x + y, by simp [hx, hy], by simpa using add_mem hx' hy'⟩
    | neg f _ h =>
      obtain ⟨x, hx, hx'⟩ := h
      exact ⟨-x, by simp [hx], by simpa using hx'⟩
  obtain rfl : x = t m n ≫ g := hβ _ (by simp [hx, hg])
  rwa [Q.map_comp, ht, Category.assoc] at hx'

end SatakeTheory.MainEquivalence

end
