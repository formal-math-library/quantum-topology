import Canon.Lemmas.MainEquivalence.LinearFunctions.VectorMultiples
import Canon.Lemmas.MainEquivalence.Reducible.LabelTelescopes

/-!
# Telescopes of symmetric algebras

Let the functions `e` be the symmetric algebra of `C`, and let labels move into `C`.  A vector of
the tensor product of a label `l` with labels that move gives a function `κ` with values in `l`, a
product of linear functions.  The telescope of the products `K m ⊗ e` along `κ` is a telescope of
products of the labels `K m` with powers of `C`.

## Main results

* `MainEquivalence.map_moveLabels_comp_vectorMul`: maps that move labels, on functions.
* `MainEquivalence.exists_labelTelescope_of_isSymmetricAlgebra`: the telescope.
-/

noncomputable section

universe w v' v u' u

open CategoryTheory Limits MonoidalCategory Pretriangulated BraidRep Functor.LaxMonoidal
  SatakeTheory.MainEquivalence SatakeTheory.CoarseFunctor Triangulated.CompactThick

namespace MainEquivalence

/-- Values after a composition. -/
private theorem map_comp_comp_eq {𝒞 𝒵 : Type*} [Category* 𝒞] [Category* 𝒵] {F : 𝒞 ⥤ 𝒵} {M : 𝒵}
    {U V S T : 𝒞} {p : U ⟶ V} {q : V ⟶ S} {r : S ⟶ T} {x : F.obj T ⟶ M} {y : F.obj S ⟶ M}
    {z : F.obj V ⟶ M} (hx : F.map r ≫ x = y) (hy : F.map q ≫ y = z) :
    F.map (p ≫ q ≫ r) ≫ x = F.map p ≫ z := by
  rw [F.map_comp, F.map_comp, Category.assoc, Category.assoc, hx, hy]

variable {𝒟 : Type*} [Category* 𝒟] [MonoidalCategory 𝒟] {𝒞 : Type u} [Category.{v} 𝒞]
  [MonoidalCategory 𝒞] {Ψ : 𝒟 ⥤ 𝒞} [Ψ.Monoidal] {J l : 𝒟} {C : 𝒞} {ι : Ψ.obj J ⟶ C}
  {𝒵 : Type*} [Category* 𝒵] [MonoidalCategory 𝒵]

section

variable {F : 𝒞 ⥤ 𝒵} [F.Monoidal] {K : 𝒟} {M : 𝒵}

/-- **A label that moves**, on multiples of vectors. -/
theorem map_moveLabel_comp_vectorMul (ψ : (Ψ ⋙ F).obj K ⟶ M) (γ : F.obj C ⟶ 𝟙_ 𝒵) (n : ℕ) :
    F.map (moveLabel ι n K) ≫ vectorMul F ψ (functionPower F γ (n + 1)) =
      vectorMul F (vectorMul (Ψ ⋙ F) ψ (F.map ι ≫ γ)) (functionPower F γ n) := by
  have h {S T U : 𝒞} {x : F.obj S ⟶ M} {z : F.obj T ⟶ 𝟙_ 𝒵} (p : U ⟶ S ⊗ Ψ.obj J) :
      F.map ((p ≫ S ◁ ι) ▷ T ≫ (α_ S C T).hom) ≫ vectorMul F x (functionMul F γ z) =
        vectorMul F (F.map p ≫ vectorMul F x (F.map ι ≫ γ)) z := by
    rw [F.map_comp, Category.assoc, map_associator_comp_vectorMul, map_whiskerRight_comp_vectorMul,
      F.map_comp, Category.assoc, map_whiskerLeft_comp_vectorMul]
  exact (congrArg (F.map (moveLabel ι n K) ≫ vectorMul F ψ ·)
    (functionPower_eq_functionMul n)).trans ((h _).trans (congrArg (vectorMul F · _)
      (comp_vectorMul _ _).symm))

/-- **Labels that move**, on multiples of vectors. -/
theorem map_moveLabels_comp_vectorMul (ψ : (Ψ ⋙ F).obj K ⟶ M) (γ : F.obj C ⟶ 𝟙_ 𝒵) (n e : ℕ) :
    F.map (moveLabels ι n e K) ≫ vectorMul F ψ (functionPower F γ (n + e)) =
      vectorMul F (vectorMul (Ψ ⋙ F) ψ (functionPower (Ψ ⋙ F) (F.map ι ≫ γ) e))
        (functionPower F γ n) := by
  induction e generalizing K with
  | zero =>
    exact (map_whiskerRight_comp_vectorMul _).trans (congrArg (vectorMul F · _)
      (vectorMul_η.symm.trans (congrArg (vectorMul (Ψ ⋙ F) (Y := 𝟙_ 𝒟) ψ)
        functionPower_zero.symm)))
  | succ e ih =>
    exact (map_comp_comp_eq (map_moveLabel_comp_vectorMul ψ γ (n + e)) (ih _)).trans
      ((map_whiskerRight_comp_vectorMul _).trans (congrArg (vectorMul F · _)
        (map_associator_inv_comp_vectorMul.trans (congrArg (vectorMul (Ψ ⋙ F)
          (Y := J ⊗ tensorPow J e) ψ) (functionPower_eq_functionMul _).symm))))

end

variable [SymmetricCategory 𝒞] [Preadditive 𝒞] [MonoidalPreadditive 𝒞] [IsIdempotentComplete 𝒞]
  [HasColimitsOfShape (Discrete ℕ) 𝒞]
  [∀ X : 𝒞, PreservesColimitsOfShape (Discrete ℕ) (tensorLeft X)] [SymmetricCategory 𝒵]
  {F : 𝒞 ⥤ 𝒵} [F.Braided] {𝒯 : Type u'} [Category.{v'} 𝒯] [Preadditive 𝒯] [HasZeroObject 𝒯]
  [HasShift 𝒯 ℤ] [∀ n : ℤ, (shiftFunctor 𝒯 n).Additive] [Pretriangulated 𝒯] [HasCoproducts.{w} 𝒯]
  {Q : 𝒞 ⥤ 𝒯} [Q.Additive] [PreservesColimitsOfShape (Discrete ℕ) Q]

/-- **Telescopes of symmetric algebras** along a function `κ` that is a product of linear functions,
as telescopes of products of labels. -/
theorem exists_labelTelescope_of_isSymmetricAlgebra
    (h𝒞 : ∀ n : ℕ, n ≠ 0 → ∀ X : 𝒞, IsIso (n • 𝟙 X))
    -- the functions `e`, a symmetric algebra
    {γ : F.obj C ⟶ 𝟙_ 𝒵} {e : 𝒞} {ε₁ : F.obj e ⟶ 𝟙_ 𝒵} (hs : IsSymmetricAlgebra F γ ε₁)
    (hε : ∀ K N : 𝒞, Function.Injective fun φ : N ⟶ K ⊗ e =>
      F.map φ ≫ vectorMul F (𝟙 (F.obj K)) ε₁)
    -- the function `κ`
    {n : ℕ} (v : 𝟙_ 𝒟 ⟶ l ⊗ tensorPow J n) {κ : 𝟙_ 𝒵 ⟶ (Ψ ⋙ F).obj l}
    (hκ : ε (Ψ ⋙ F) ≫ (Ψ ⋙ F).map v ≫
      vectorMul (Ψ ⋙ F) (𝟙 _) (functionPower (Ψ ⋙ F) (F.map ι ≫ γ) n) = κ)
    -- the labels, and the steps of the telescope
    {K : ℕ → 𝒟} (r : ∀ m, K m ⊗ l ⟶ K (m + 1)) {σ : ∀ m, Ψ.obj (K m) ⊗ e ⟶ Ψ.obj (K (m + 1)) ⊗ e}
    (hσ : ∀ m, F.map (σ m) ≫ vectorMul F (𝟙 _) ε₁ = vectorMul F (𝟙 _) ε₁ ≫ (ρ_ _).inv ≫
      (Ψ ⋙ F).obj (K m) ◁ κ ≫ μ (Ψ ⋙ F) (K m) l ≫ (Ψ ⋙ F).map (r m))
    -- the telescope
    {A : 𝒞} {t : ∀ m, Ψ.obj (K m) ⊗ e ⟶ A} {a : _ ⟶ Q.obj A} {b : Q.obj A ⟶ _}
    (hT : Triangle.mk (telescopeMap.{w} (fun m => Q.obj (Ψ.obj (K m) ⊗ e)) fun m => Q.map (σ m)) a
      b ∈ distTriang 𝒯)
    (ha : ∀ m, Sigma.ι (fun m : ULift.{w} ℕ => Q.obj (Ψ.obj (K m.down) ⊗ e)) ⟨m⟩ ≫ a =
      Q.map (t m)) :
    ∃ (w : ∀ j, tensorPow C j ⟶ e) (T : LabelTelescope.{w} ι Q (Q.obj A))
      (i : ∀ m, T.label m ≅ K m), (∀ j, F.map (w j) ≫ ε₁ = functionPower F γ j) ∧
        ∀ m j, T.toPart m j ≫ T.proj m =
          Q.map ((labelProducts Ψ C j).map (i m).hom ≫ Ψ.obj (K m) ◁ w j ≫ t m) := by
  obtain ⟨w, hw, hw'⟩ := hs
  have hsum (m : ℕ) : IsInvariantSum
      (fun j (τ : Equiv.Perm (Fin j)) => Q.map (Ψ.obj (K m) ◁ (permPow C j τ).hom))
        fun j => Q.map (Ψ.obj (K m) ◁ w j) := by
    have (j : ℕ) : Finite (Equiv.Perm (Fin j))ᵐᵒᵖ := .of_equiv _ MulOpposite.opEquiv
    have h₀ : IsInvariantSum (fun j (τ : (Equiv.Perm (Fin j))ᵐᵒᵖ) => (permPow C j τ.unop).hom) w :=
      ⟨fun j τ => hw'.1 j τ.unop, fun Z x hx => hw'.2 x fun j τ => hx j (.op τ)⟩
    have h₁ := h₀.map (fun j τ τ' => by rw [MulOpposite.unop_mul, map_mul]; rfl) h𝒞
      (tensorLeft (Ψ.obj (K m)) ⋙ Q)
    exact ⟨fun j τ => h₁.1 j (.op τ), fun Z x hx => h₁.2 x fun j τ => hx j τ.unop⟩
  have hstep (m j : ℕ) : Ψ.obj (K m) ◁ w j ≫ σ m = (labelProducts Ψ C j).map ((ρ_ (K m)).inv ≫
      K m ◁ v ≫ (α_ _ _ _).inv ≫ r m ▷ tensorPow J n) ≫ moveLabels ι j n _ ≫
        Ψ.obj (K (m + 1)) ◁ w (j + n) := by
    have h₁ (m j : ℕ) : F.map (Ψ.obj (K m) ◁ w j) ≫ vectorMul F (𝟙 _) ε₁ =
        vectorMul F (𝟙 _) (functionPower F γ j) := by rw [map_whiskerLeft_comp_vectorMul, hw]
    have h₂ := map_comp_vectorMul_id (F := Ψ ⋙ F) (c := functionPower (Ψ ⋙ F) (F.map ι ≫ γ) n) v
      (r m)
    rw [hκ] at h₂
    refine hε _ _ (Eq.trans ?_ ((map_comp_comp_eq (h₁ (m + 1) (j + n))
      (map_moveLabels_comp_vectorMul (𝟙 _) γ j n)).trans ((map_whiskerRight_comp_vectorMul _).trans
        (congrArg (vectorMul F · _) h₂))).symm)
    beta_reduce
    rw [F.map_comp, Category.assoc, hσ, reassoc_of% h₁, vectorMul_comp, Category.id_comp]
    rfl
  refine ⟨w, ⟨K, fun m => Q.obj (Ψ.obj (K m) ⊗ e), fun m j => Q.map (Ψ.obj (K m) ◁ w j), hsum,
    fun m => Q.map (σ m), n, fun m => (ρ_ (K m)).inv ≫ K m ◁ v ≫ (α_ _ _ _).inv ≫
      r m ▷ tensorPow J n, fun m j => ?_, fun m => Q.map (t m), a, b, hT, ha⟩, fun m => Iso.refl _,
    hw, fun m j => ?_⟩
  · rw [← Q.map_comp, hstep, ← Q.map_comp, Category.assoc]
  · simp

end MainEquivalence

end
