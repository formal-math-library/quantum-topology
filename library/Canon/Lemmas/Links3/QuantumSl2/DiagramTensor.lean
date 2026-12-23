/-
Temperley–Lieb diagrams side by side as tensor products of morphisms of tilting modules.
-/
import Canon.Lemmas.Semisimple.HandlePower
import Canon.Published3.QuantumSl2.DiagramFunctor

/-!
# Diagrams side by side

The functor from the Temperley–Lieb category to the tilting modules of quantum `sl₂` takes diagrams
side by side to tensor products of morphisms.

* `Published3.QuantumSl2.tensorPowAddIso_apply`: the isomorphism
  `V^{⊗(m + n)} ≅ V^{⊗m} ⊗ V^{⊗n}` cuts the words in two.
* `Published3.QuantumSl2.diagramHom_tensorLin`: the functor on diagrams side by side.
-/

namespace Published3.QuantumSl2

open CategoryTheory MonoidalCategory TemperleyLiebB Published3.TemperleyLieb
open CategoryTheory.Semisimple (tensorPowAddIso tensorPowSuccIso)
open _root_.QuantumSl2 (TiltingCat LusztigModule WeightModuleB)
open BraidRep (tensorPow)

universe u

variable {k : Type u} [Field k] {q : kˣ}

/-- A morphism of tilting modules takes the basis vectors to basis vectors, by the map `φ`. -/
def IsRelabelling {X Y : TiltingCat q} (f : X ⟶ Y) (φ : X.obj.obj.ι → Y.obj.obj.ι) : Prop :=
  f.hom.1.1 = (1 : Matrix Y.obj.obj.ι Y.obj.obj.ι k).submatrix id φ

/-- Relabellings compose. -/
theorem IsRelabelling.comp {X Y Z : TiltingCat q} {f : X ⟶ Y} {g : Y ⟶ Z}
    {φ : X.obj.obj.ι → Y.obj.obj.ι} {ψ : Y.obj.obj.ι → Z.obj.obj.ι}
    (hf : IsRelabelling f φ) (hg : IsRelabelling g ψ) : IsRelabelling (f ≫ g) (ψ ∘ φ) := by
  change g.hom.1.1 * f.hom.1.1 = _
  rw [hf, hg]
  ext z x
  simp [Matrix.mul_apply, Matrix.one_apply]

open scoped Kronecker in
/-- The tensor product of two relabellings. -/
theorem IsRelabelling.tensor {X Y X' Y' : TiltingCat q} {f : X ⟶ Y} {g : X' ⟶ Y'}
    {φ : X.obj.obj.ι → Y.obj.obj.ι} {ψ : X'.obj.obj.ι → Y'.obj.obj.ι}
    (hf : IsRelabelling f φ) (hg : IsRelabelling g ψ) :
    IsRelabelling (f ⊗ₘ g) (Prod.map φ ψ) := by
  change f.hom.1.1 ⊗ₖ g.hom.1.1 = (1 : Matrix (_ × _) (_ × _) k).submatrix id (Prod.map φ ψ)
  rw [hf, hg]
  ext ⟨z, z'⟩ ⟨x, x'⟩
  simp [Matrix.one_apply, Prod.ext_iff, ← ite_and, and_comm]

/-- The identity is a relabelling. -/
theorem isRelabelling_id (X : TiltingCat q) : IsRelabelling (𝟙 X) id :=
  (Matrix.submatrix_id_id _).symm

/-- The associator is a relabelling. -/
theorem isRelabelling_associator (X Y Z : TiltingCat q) :
    IsRelabelling (α_ X Y Z).hom (Equiv.prodAssoc _ _ _) := rfl

/-- The inverse associator is a relabelling. -/
theorem isRelabelling_associator_inv (X Y Z : TiltingCat q) :
    IsRelabelling (α_ X Y Z).inv (Equiv.prodAssoc _ _ _).symm := rfl

/-- The right unitor is a relabelling. -/
theorem isRelabelling_rightUnitor (X : TiltingCat q) :
    IsRelabelling (ρ_ X).hom Prod.fst := rfl

/-- The inverse right unitor is a relabelling. -/
theorem isRelabelling_rightUnitor_inv (X : TiltingCat q) :
    IsRelabelling (ρ_ X).inv (·, ()) := rfl

/-- The inverse left unitor is a relabelling. -/
theorem isRelabelling_leftUnitor_inv (X : TiltingCat q) :
    IsRelabelling (λ_ X).inv ((), ·) := rfl

/-- The isomorphism `V ⊗ V^{⊗n} ≅ V^{⊗n} ⊗ V` cuts off the last letter. -/
theorem exists_isRelabelling_tensorPowSuccIso : ∀ n : ℕ, ∃ φ,
    IsRelabelling (tensorPowSuccIso (TiltingCat.fundamental q) n).hom φ ∧
      ∀ w, (Fin.snoc (letters q n (φ w).1) (φ w).2 : Fin (n + 1) → Fin 2) = letters q (n + 1) w
  | 0 => ⟨_, (isRelabelling_rightUnitor _).comp (isRelabelling_leftUnitor_inv _), fun w => by
      obtain ⟨x, _⟩ := w
      funext i
      fin_cases i
      rfl⟩
  | n + 1 => by
    obtain ⟨φ, h1, h2⟩ := exists_isRelabelling_tensorPowSuccIso n
    refine ⟨_, ((isRelabelling_id (TiltingCat.fundamental q)).tensor h1).comp
      (isRelabelling_associator_inv _ _ _), fun w => ?_⟩
    obtain ⟨x, w⟩ := w
    change (Fin.snoc (Fin.cons x (letters q n (φ w).1)) (φ w).2 : Fin (n + 2) → Fin 2) =
      Fin.cons x (letters q (n + 1) w)
    rw [← h2 w]
    exact (Fin.cons_snoc_eq_snoc_cons (β := Fin 2) x (letters q n (φ w).1) (φ w).2).symm

/-- The isomorphism `V^{⊗(m + n)} ≅ V^{⊗m} ⊗ V^{⊗n}` cuts the words in two. -/
theorem exists_isRelabelling_tensorPowAddIso (m : ℕ) : ∀ n : ℕ, ∃ φ,
    IsRelabelling (tensorPowAddIso (TiltingCat.fundamental q) m n).hom φ ∧
      ∀ w, (Fin.append (letters q m (φ w).1) (letters q n (φ w).2) : Fin (m + n) → Fin 2) =
        letters q (m + n) w
  | 0 => ⟨_, isRelabelling_rightUnitor_inv _, fun w => by
      funext i
      exact Fin.append_left _ _ i⟩
  | n + 1 => by
    obtain ⟨φ, h1, h2⟩ := exists_isRelabelling_tensorPowAddIso m n
    obtain ⟨ψ, h3, h4⟩ := exists_isRelabelling_tensorPowSuccIso (q := q) m
    refine ⟨_, ((isRelabelling_id (TiltingCat.fundamental q)).tensor h1).comp
      ((isRelabelling_associator_inv _ _ _).comp
        ((h3.tensor (isRelabelling_id _)).comp (isRelabelling_associator _ _ _))), fun w => ?_⟩
    obtain ⟨x, w⟩ := w
    change (Fin.append (letters q m (ψ (x, (φ w).1)).1)
      (Fin.cons (ψ (x, (φ w).1)).2 (letters q n (φ w).2)) : Fin (m + (n + 1)) → Fin 2) =
        Fin.cons x (letters q (m + n) w)
    have h5 := h4 (x, (φ w).1)
    change (Fin.snoc _ _ : Fin (m + 1) → Fin 2) = Fin.cons x (letters q m (φ w).1) at h5
    rw [← h2 w]
    generalize letters q m (ψ (x, (φ w).1)).1 = s at h5 ⊢
    generalize (ψ (x, (φ w).1)).2 = y at h5 ⊢
    generalize letters q m (φ w).1 = s' at h5 ⊢
    generalize letters q n (φ w).2 = t
    change Fin 2 at x y
    rw [Fin.append_right_cons, h5, Fin.append_cons]
    rfl

/-- The matrix of the morphism of a combination of diagrams, on the words. -/
theorem diagramHom_apply {m n : ℕ} (f : Diagram m n →₀ k)
    (t : (tensorPow (TiltingCat.fundamental q) n).obj.obj.ι)
    (s : (tensorPow (TiltingCat.fundamental q) m).obj.obj.ι) :
    (diagramHom q f).hom.1.1 t s =
      f.sum fun d r => r * tensorMatrix (fundamentalForm q) d (letters q n t) (letters q m s) := by
  induction f using Finsupp.induction_linear with
  | zero =>
    rw [map_zero, Finsupp.sum_zero_index]
    rfl
  | add f₁ f₂ h₁ h₂ =>
    rw [Finsupp.sum_add_index' (by simp) (by intros; ring), ← h₁, ← h₂, map_add]
    rfl
  | single d r =>
    rw [diagramHom_single, Finsupp.sum_single_index (by simp)]
    rfl

/-- A word determines its two parts. -/
theorem append_letters_injective {m n : ℕ}
    {s s' : (tensorPow (TiltingCat.fundamental q) m).obj.obj.ι}
    {t t' : (tensorPow (TiltingCat.fundamental q) n).obj.obj.ι}
    (h : Fin.append (letters q m s) (letters q n t) =
      Fin.append (letters q m s') (letters q n t')) : (s, t) = (s', t') := by
  refine Prod.ext ((letters q m).injective (funext fun i => ?_))
    ((letters q n).injective (funext fun i => ?_))
  · have h := congrFun h (Fin.castAdd n i)
    rwa [Fin.append_left, Fin.append_left] at h
  · have h := congrFun h (Fin.natAdd m i)
    rwa [Fin.append_right, Fin.append_right] at h

/-- The entries of the isomorphism `V^{⊗(m + n)} ≅ V^{⊗m} ⊗ V^{⊗n}`: it cuts the words in two. -/
theorem tensorPowAddIso_apply {m n : ℕ} (s : (tensorPow (TiltingCat.fundamental q) m).obj.obj.ι)
    (t : (tensorPow (TiltingCat.fundamental q) n).obj.obj.ι)
    (w : (tensorPow (TiltingCat.fundamental q) (m + n)).obj.obj.ι) :
    (tensorPowAddIso (TiltingCat.fundamental q) m n).hom.hom.1.1 (s, t) w =
      if letters q (m + n) w = Fin.append (letters q m s) (letters q n t) then 1 else 0 := by
  obtain ⟨φ, h1, h2⟩ := exists_isRelabelling_tensorPowAddIso (q := q) m n
  refine (congrFun (congrFun h1 (s, t)) w).trans (if_congr ?_ rfl rfl)
  rw [← h2 w]
  exact ⟨fun h => by rw [← show (s, t) = φ w from h], fun h => append_letters_injective h.symm⟩

/-- The coordinates of a morphism to `V^{⊗m} ⊗ V^{⊗n}` that comes from `V^{⊗(m + n)}`. -/
theorem comp_tensorPowAddIso_apply {m n : ℕ} {X : TiltingCat q}
    (f : X ⟶ tensorPow (TiltingCat.fundamental q) (m + n))
    {s : (tensorPow (TiltingCat.fundamental q) m).obj.obj.ι}
    {t : (tensorPow (TiltingCat.fundamental q) n).obj.obj.ι}
    {w : (tensorPow (TiltingCat.fundamental q) (m + n)).obj.obj.ι}
    (hw : letters q (m + n) w = Fin.append (letters q m s) (letters q n t)) (x : X.obj.obj.ι) :
    (f ≫ (tensorPowAddIso (TiltingCat.fundamental q) m n).hom).hom.1.1 (s, t) x =
      f.hom.1.1 w x := by
  refine (Fintype.sum_eq_single w fun v hv => ?_).trans ?_
  · exact (congrArg (· * f.hom.1.1 v x) ((tensorPowAddIso_apply s t v).trans (if_neg fun h =>
      hv ((letters q (m + n)).injective (h.trans hw.symm))))).trans (zero_mul _)
  · exact (congrArg (· * f.hom.1.1 w x) ((tensorPowAddIso_apply s t w).trans (if_pos hw))).trans
      (one_mul _)

/-- Diagrams side by side have the tensor product of their morphisms. -/
theorem diagramHom_tensor {m n m' n' : ℕ} (d : Diagram m n) (d' : Diagram m' n') :
    (isHomMatrix_tensorMatrix q (d.tensor d')).hom ≫
        (tensorPowAddIso (TiltingCat.fundamental q) n n').hom =
      (tensorPowAddIso (TiltingCat.fundamental q) m m').hom ≫
        ((isHomMatrix_tensorMatrix q d).hom ⊗ₘ (isHomMatrix_tensorMatrix q d').hom) := by
  refine ObjectProperty.hom_ext _ (LusztigModule.hom_ext (WeightModuleB.hom_ext ?_))
  ext ⟨t, t'⟩ w
  change (∑ u, (tensorPowAddIso (TiltingCat.fundamental q) n n').hom.hom.1.1 (t, t') u *
    tensorMatrix (fundamentalForm q) (d.tensor d') (letters q _ u) (letters q _ w)) =
      ∑ v : _ × _, (tensorMatrix (fundamentalForm q) d (letters q n t) (letters q m v.1) *
        tensorMatrix (fundamentalForm q) d' (letters q n' t') (letters q m' v.2)) *
          (tensorPowAddIso (TiltingCat.fundamental q) m m').hom.hom.1.1 v w
  obtain ⟨s, hs⟩ := (letters q m).surjective fun i => letters q (m + m') w (Fin.castAdd m' i)
  obtain ⟨s', hs'⟩ := (letters q m').surjective fun i => letters q (m + m') w (Fin.natAdd m i)
  have hw : letters q (m + m') w = Fin.append (letters q m s) (letters q m' s') := by
    rw [hs, hs', Fin.append_castAdd_natAdd]
  obtain ⟨u, hu⟩ := (letters q (n + n')).surjective (Fin.append (letters q n t) (letters q n' t'))
  rw [Fintype.sum_eq_single u, Fintype.sum_eq_single (s, s')]
  · rw [tensorPowAddIso_apply, tensorPowAddIso_apply, if_pos hu, if_pos hw, hu, hw, one_mul,
      mul_one, tensorMatrix_tensor]
  · rintro ⟨v, v'⟩ hv
    rw [tensorPowAddIso_apply, if_neg, mul_zero]
    intro h
    exact hv (append_letters_injective (h.symm.trans hw))
  · intro u' hu'
    rw [tensorPowAddIso_apply, if_neg, zero_mul]
    intro h
    exact hu' ((letters q (n + n')).injective (h.trans hu.symm))

/-- Combinations of diagrams side by side have the tensor product of their morphisms. -/
theorem diagramHom_tensorLin {m n m' n' : ℕ} (x : Diagram m n →₀ k) (y : Diagram m' n' →₀ k) :
    diagramHom q (tensorLin x y) ≫ (tensorPowAddIso (TiltingCat.fundamental q) n n').hom =
      (tensorPowAddIso (TiltingCat.fundamental q) m m').hom ≫
        (diagramHom q x ⊗ₘ diagramHom q y) := by
  induction x using Finsupp.induction_linear with
  | zero => simp
  | add x₁ x₂ h₁ h₂ =>
    rw [map_add, map_add, LinearMap.add_apply, map_add, Preadditive.add_comp, h₁, h₂,
      MonoidalPreadditive.add_tensor, Preadditive.comp_add]
  | single d r =>
    induction y using Finsupp.induction_linear with
    | zero => simp
    | add y₁ y₂ h₁ h₂ =>
      rw [map_add, map_add, map_add, Preadditive.add_comp, h₁, h₂, MonoidalPreadditive.tensor_add,
        Preadditive.comp_add]
    | single d' r' =>
      rw [tensorLin_single_single, diagramHom_single, diagramHom_single, diagramHom_single,
        Linear.smul_comp, diagramHom_tensor, MonoidalCategory.tensorHom_def (r • _),
        MonoidalLinear.smul_whiskerRight, MonoidalLinear.whiskerLeft_smul, Linear.smul_comp,
        Linear.comp_smul, Linear.comp_smul, Linear.comp_smul, smul_smul,
        ← MonoidalCategory.tensorHom_def]

end Published3.QuantumSl2
