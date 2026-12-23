import Canon.Other.Proofs.Lemmas.Category.SymmetricMonoidalBicategory.Coherence.Gauge.TwoPairs
import Canon.Other.Proofs.Lemmas.Category.SymmetricMonoidalBicategory.Coherence.StructureCubes

/-!
# An inserted pair after a composite

The insertion of a unit, followed by the tensor product of the 1-morphism of a pair with some
1-morphism, is that 1-morphism followed by the insertion of the pair. This is natural in squares.

## Main definitions

* `insertMove`: the 1-morphism beside the pair is moved to the front.
* `insertFold`: the same for a composite of two 1-morphisms.

## Main results

* `isNatural_insertMove`: moving to the front is natural in squares.
* `isNatural_insertFold`: the same with the composite split in two layers.
-/

namespace Canon.SymmetricMonoidalBicategoryData

open CategoryTheory Bicategory CategoryTheory.Prod SymmetricMonoidalBicategory BicatSquare

universe w v u

variable {M : Type u} [Bicategory.{w, v} M] [SymmetricMonoidalBicategory M] {P x x' y y' : M}
  (c : unit ⟶ P)

/-- A 1-morphism beside that of a pair is moved in front of the insertion of the unit. -/
abbrev insertMove {x y : M} (h : x ⟶ y) :
    (leftUnitor x).inv ≫ tensorHom c h ≅ h ≫ (leftUnitor y).inv ≫ tensorHom c (𝟙 y) :=
  whiskerLeftIso _ (tensorSplit' c h) ≪≫ (α_ _ _ _).symm ≪≫
    whiskerRightIso (leftUnitorNat h).mate.symm _ ≪≫ α_ _ _ _

/-- The tensor product with the 1-morphism of a pair absorbs one with its target. -/
abbrev tensorFold {x y z : M} (n : x ⟶ y) (k : y ⟶ z) :
    tensorHom c n ≫ tensorHom (𝟙 P) k ≅ tensorHom c (n ≫ k) :=
  tensorComp c n (𝟙 P) k ≪≫ tensorIso (ρ_ c) (Iso.refl _)

/-- Two 1-morphisms beside that of a pair are moved in front of the insertion of the unit. -/
abbrev insertFold {x y z : M} (n : x ⟶ y) (k : y ⟶ z) :
    (leftUnitor x).inv ≫ tensorHom c n ≫ tensorHom (𝟙 P) k ≅
      (n ≫ k) ≫ (leftUnitor z).inv ≫ tensorHom c (𝟙 z) :=
  whiskerLeftIso _ (tensorFold c n k) ≪≫ insertMove c (n ≫ k)

/-- A square of squares turned over is natural when they are compatible. -/
theorem isNatural_of_isCompatible_symm {B : Type u} [Bicategory.{w, v} B] {a a' b b' : B}
    {u : a ⟶ b} {v : a' ⟶ b'} {f f₁ : a ⟶ a'} {g g₁ : b ⟶ b'} {s : BicatSquare u v f g}
    {t : BicatSquare u v f₁ g₁} {p : f ≅ f₁} {q : g ≅ g₁}
    (h : BicatSquare.IsCompatible (u := f) (v := g) (f := u) (g := v) s.symm t.symm p q) :
    BicatSquare.IsNatural s t p.hom q.hom := by
  simp only [BicatSquare.IsCompatible, Iso.symm_hom] at h
  simp only [BicatSquare.IsNatural]
  rw [Iso.eq_inv_comp] at h
  rw [← h]
  simp

/-- A change of the first edge commutes with composition. -/
theorem comp_changeEdge {B : Type u} [Bicategory.{w, v} B] {a a' a'' b b' b'' : B}
    {u u₁ : a ⟶ b} {v : a' ⟶ b'} {r : a'' ⟶ b''} {f : a ⟶ a'} {g : b ⟶ b'} {f' : a' ⟶ a''}
    {g' : b' ⟶ b''} (s : BicatSquare u v f g) (p : u ≅ u₁) (t : BicatSquare v r f' g') :
    BicatSquare.comp (BicatSquare.changeEdge s p) t =
      BicatSquare.changeEdge (BicatSquare.comp s t) p := by
  ext
  dsimp [whiskerLeftIso, whiskerRightIso]
  bicategory

/-- A change of the first edge commutes with a change of sides. -/
theorem changeSides_changeEdge {B : Type u} [Bicategory.{w, v} B] {a a' b b' : B}
    {u u₁ : a ⟶ b} {v : a' ⟶ b'} {f f₁ : a ⟶ a'} {g g₁ : b ⟶ b'} (s : BicatSquare u v f g)
    (i : u ≅ u₁) (p : f ≅ f₁) (q : g ≅ g₁) :
    BicatSquare.changeSides p q (BicatSquare.changeEdge s i) =
      BicatSquare.changeEdge (BicatSquare.changeSides p q s) i := by
  ext
  simp [whisker_exchange]

/-- A square tensored with the 1-morphism of a pair splits off the interchange. -/
theorem isNatural_tensor_coev {u : x ⟶ x'} {v : y ⟶ y'} {h : x ⟶ y} {h' : x' ⟶ y'}
    (X : BicatSquare u v h h') :
    BicatSquare.IsNatural (BicatSquare.tensor (BicatSquare.id c) X)
      (BicatSquare.comp (BicatSquare.tensor (BicatSquare.id (𝟙 unit)) X)
        (interchange c v : BicatSquare (tensorHom (𝟙 unit) v) (tensorHom (𝟙 P) v)
          (tensorHom c (𝟙 y)) (tensorHom c (𝟙 y'))))
      (tensorSplit' c h).hom (tensorSplit' c h').hom := by
  have e : (interchange c v : BicatSquare (tensorHom (𝟙 unit) v) (tensorHom (𝟙 P) v)
      (tensorHom c (𝟙 y)) (tensorHom c (𝟙 y'))) =
      BicatSquare.tensor (BicatSquare.id c) (BicatSquare.idSides v) := by
    ext; simp [interchange]
  have h₁ := BicatSquare.IsNatural.inv_cells (p := tensorIso (λ_ c) (ρ_ h))
    (q := tensorIso (λ_ c) (ρ_ h')) (by
      have k := (BicatSquare.isNatural_id (λ_ c).hom).tensor
        (BicatSquare.isNatural_comp_idSides X)
      rw [← BicatSquare.id_comp (𝟙 unit) c] at k
      exact k)
  rw [BicatSquare.tensor_comp] at h₁
  rw [e]
  convert h₁.trans (BicatSquare.isNatural_changeSides _ _ _).inv_cells using 1
  all_goals simp

/-- The insertion of a unit commutes with a square. -/
theorem isNatural_leftUnitorNat_mate {u : x ⟶ x'} {v : y ⟶ y'} {h : x ⟶ y} {h' : x' ⟶ y'}
    (X : BicatSquare u v h h') :
    BicatSquare.IsNatural
      (BicatSquare.comp (leftUnitorNat u).mate.symm
        (BicatSquare.tensor (BicatSquare.id (𝟙 unit)) X))
      (BicatSquare.comp X (leftUnitorNat v).mate.symm)
      (leftUnitorNat h).mate.inv (leftUnitorNat h').mate.inv := by
  have k := isCompatible_leftUnitorNat_mate_squares (u := h) (v := h') (f := u) (g := v) X.symm
  refine isNatural_of_isCompatible_symm (p := (leftUnitorNat h).mate.symm)
    (q := (leftUnitorNat h').mate.symm) ?_
  rw [BicatSquare.comp_symm, BicatSquare.comp_symm]
  convert k.symm using 1
  all_goals (ext; simp)

/-- Moving to the front is natural in squares. -/
theorem isNatural_insertMove {u : x ⟶ x'} {v : y ⟶ y'} {h : x ⟶ y} {h' : x' ⟶ y'}
    (X : BicatSquare u v h h') :
    BicatSquare.IsNatural
      (BicatSquare.comp (leftUnitorNat u).mate.symm (BicatSquare.tensor (BicatSquare.id c) X))
      (BicatSquare.comp X
        (BicatSquare.comp (leftUnitorNat v).mate.symm (interchange c v :
          BicatSquare (tensorHom (𝟙 unit) v) (tensorHom (𝟙 P) v)
            (tensorHom c (𝟙 y)) (tensorHom c (𝟙 y')))))
      (insertMove c h).hom (insertMove c h').hom := by
  let Q : BicatSquare (tensorHom (𝟙 (unit : M)) v) (tensorHom (𝟙 P) v)
    (tensorHom c (𝟙 y)) (tensorHom c (𝟙 y')) := interchange c v
  have h₁ := (BicatSquare.isNatural_refl (leftUnitorNat u).mate.symm).comp
    (isNatural_tensor_coev c X)
  have h₂ := BicatSquare.IsNatural.inv_cells (p := α_ _ _ _) (q := α_ _ _ _)
    (BicatSquare.isNatural_comp_assoc (leftUnitorNat u).mate.symm
      (BicatSquare.tensor (BicatSquare.id (𝟙 unit)) X) Q)
  have h₃ := (isNatural_leftUnitorNat_mate X).comp (BicatSquare.isNatural_refl Q)
  have h₄ := BicatSquare.isNatural_comp_assoc X (leftUnitorNat v).mate.symm Q
  convert ((h₁.trans h₂).trans h₃).trans h₄ using 1
  all_goals simp

/-- Moving two layers to the front is natural in squares. -/
theorem isNatural_insertFold {z z' : M} {u : x ⟶ x'} {v : y ⟶ y'} {r : z ⟶ z'} {n : x ⟶ y}
    {n' : x' ⟶ y'} {k : y ⟶ z} {k' : y' ⟶ z'} (N : BicatSquare u v n n')
    (K : BicatSquare v r k k') :
    BicatSquare.IsNatural
      (BicatSquare.comp (leftUnitorNat u).mate.symm
        (BicatSquare.comp (BicatSquare.tensor (BicatSquare.id c) N)
          (BicatSquare.tensor (BicatSquare.id (𝟙 P)) K)))
      (BicatSquare.comp (BicatSquare.comp N K)
        (BicatSquare.comp (leftUnitorNat r).mate.symm (interchange c r :
          BicatSquare (tensorHom (𝟙 unit) r) (tensorHom (𝟙 P) r)
            (tensorHom c (𝟙 z)) (tensorHom c (𝟙 z')))))
      (insertFold c n k).hom (insertFold c n' k').hom := by
  have h₁ := (BicatSquare.isNatural_changeSides
    (BicatSquare.comp (BicatSquare.tensor (BicatSquare.id c) N)
      (BicatSquare.tensor (BicatSquare.id (𝟙 P)) K))
    (tensorComp c n (𝟙 P) k) (tensorComp c n' (𝟙 P) k'))
  rw [← BicatSquare.tensor_comp, BicatSquare.id_comp] at h₁
  have h₂ := h₁.trans ((BicatSquare.isNatural_id (ρ_ c).hom).tensor
    (BicatSquare.isNatural_refl (BicatSquare.comp N K)))
  convert ((BicatSquare.isNatural_refl (leftUnitorNat u).mate.symm).comp h₂).trans
    (isNatural_insertMove c (BicatSquare.comp N K)) using 1
  all_goals simp

section Pair

variable {a b : M} (c : unit ⟶ tensorObj a b)

/-- One more pair is inserted last: its 1-morphism is moved behind those of the others. -/
abbrev pairStep {s x y z : M} (U : s ⟶ x) (n : x ⟶ y) (k : y ⟶ z) :
    (U ≫ (leftUnitor x).inv) ≫ tensorHom c n ≫
        tensorHom (𝟙 (tensorObj a b)) k ≫ (associator a b z).hom ≅
      (U ≫ n ≫ k) ≫ coevHead c z :=
  Iso.refl _ ≪⊗≫ whiskerLeftIso U (whiskerRightIso (insertFold c n k) (associator a b z).hom)
    ≪⊗≫ Iso.refl _

/-- One more pair inserted last is natural in squares. -/
theorem isNatural_pairStep {s s' z z' : M} {e : s ⟶ s'} {u : x ⟶ x'} {v : y ⟶ y'} {r : z ⟶ z'}
    {R : tensorObj a (tensorObj b z) ⟶ tensorObj a (tensorObj b z')} {U : s ⟶ x} {U' : s' ⟶ x'}
    {n : x ⟶ y} {n' : x' ⟶ y'} {k : y ⟶ z} {k' : y' ⟶ z'} (S : BicatSquare e u U U')
    (N : BicatSquare u v n n') (K : BicatSquare v r k k')
    (A : BicatSquare (tensorHom (𝟙 (tensorObj a b)) r) R (associator a b z).hom
      (associator a b z').hom) :
    BicatSquare.IsNatural
      (BicatSquare.comp (BicatSquare.comp S (leftUnitorNat u).mate.symm)
        (BicatSquare.comp (BicatSquare.tensor (BicatSquare.id c) N)
          (BicatSquare.comp (BicatSquare.tensor (BicatSquare.id (𝟙 (tensorObj a b))) K) A)))
      (BicatSquare.comp (BicatSquare.comp S (BicatSquare.comp N K))
        (BicatSquare.comp (leftUnitorNat r).mate.symm
          (BicatSquare.comp (interchange c r : BicatSquare (tensorHom (𝟙 unit) r)
            (tensorHom (𝟙 (tensorObj a b)) r) (tensorHom c (𝟙 z)) (tensorHom c (𝟙 z'))) A)))
      (pairStep c U n k).hom (pairStep c U' n' k').hom := by
  let m := (leftUnitorNat u).mate.symm
  let m' := (leftUnitorNat r).mate.symm
  let T₁ := BicatSquare.tensor (BicatSquare.id c) N
  let T₂ := BicatSquare.tensor (BicatSquare.id (𝟙 (tensorObj a b))) K
  let I : BicatSquare (tensorHom (𝟙 unit) r) (tensorHom (𝟙 (tensorObj a b)) r) (tensorHom c (𝟙 z))
    (tensorHom c (𝟙 z')) := interchange c r
  let NK := BicatSquare.comp N K
  have h₁ := BicatSquare.isNatural_comp_assoc S m (BicatSquare.comp T₁ (BicatSquare.comp T₂ A))
  have h₂ := ((BicatSquare.isNatural_refl m).comp (BicatSquare.IsNatural.inv_cells
      (p := α_ _ _ _) (q := α_ _ _ _) (BicatSquare.isNatural_comp_assoc T₁ T₂ A))).trans
    (BicatSquare.IsNatural.inv_cells (p := α_ _ _ _) (q := α_ _ _ _)
      (BicatSquare.isNatural_comp_assoc m (BicatSquare.comp T₁ T₂) A))
  have h₃ := (((isNatural_insertFold c N K).comp (BicatSquare.isNatural_refl A)).trans
    (BicatSquare.isNatural_comp_assoc NK (BicatSquare.comp m' I) A)).trans
      ((BicatSquare.isNatural_refl NK).comp (BicatSquare.isNatural_comp_assoc m' I A))
  have h₄ := BicatSquare.IsNatural.inv_cells (p := α_ _ _ _) (q := α_ _ _ _)
    (BicatSquare.isNatural_comp_assoc S NK (BicatSquare.comp m' (BicatSquare.comp I A)))
  convert (h₁.trans ((BicatSquare.isNatural_refl S).comp (h₂.trans h₃))).trans h₄ using 1
  all_goals simp [bicategoricalIsoComp, BicategoricalCoherence.iso]

end Pair

end Canon.SymmetricMonoidalBicategoryData
