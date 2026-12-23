/-
The axioms of a tricategory over strings of arrows.
-/
import Canon.CategoryTheory.Bicategory.TwoCore
import Canon.Lemmas.StatementNotions.SegalTricategory.ArrowString
import Canon.StatementNotions.Trifunctor

/-!
# The axioms of a tricategory over strings of arrows

The axioms of a tricategory say that diagrams of 3-morphisms commute. If all the cells lie over a
string of arrows, then so do both sides of an axiom, and they are equal. The same holds for the
axioms of a trifunctor.

* `StatementNotions.SegalTricategory.associahedron_of_strings`,
  `StatementNotions.SegalTricategory.unitPrisms_of_strings`: the axioms of a tricategory.
* `StatementNotions.SegalTricategory.ArrowString.pentagonator_naturality`,
  `StatementNotions.SegalTricategory.ArrowString.middleUnit_naturality`,
  `StatementNotions.SegalTricategory.ArrowString.leftUnit_naturality`,
  `StatementNotions.SegalTricategory.ArrowString.rightUnit_naturality`: its cells are modifications.
* `StatementNotions.SegalTricategory.ArrowString.hta1`,
  `StatementNotions.SegalTricategory.ArrowString.hta2`: the axioms of a trifunctor.
-/

universe w v u u₀

noncomputable section

open CategoryTheory AlgebraicTricategory
open Bicategory hiding idNat pasteNat
open scoped Pseudofunctor.StrongTrans CategoryTheory.Prod

namespace StatementNotions.SegalTricategory

variable {Obj : Type u₀} {Hom : Obj → Obj → Type u} [∀ a b, Bicategory.{w, v} (Hom a b)]
  {comp : ∀ a b c : Obj, Hom a b × Hom b c ⥤ᵖ Hom a c}
  {id : ∀ a : Obj, LocallyDiscrete (Discrete PUnit.{1}) ⥤ᵖ Hom a a}
  {associator : ∀ a b c d : Obj,
    Bicategory.Equivalence (assocSource comp a b c d) (assocTarget comp a b c d)}
  {leftUnitor : ∀ a b : Obj,
    Bicategory.Equivalence (idComp comp id a b) (Pseudofunctor.id (Hom a b))}
  {rightUnitor : ∀ a b : Obj,
    Bicategory.Equivalence (compId comp id a b) (Pseudofunctor.id (Hom a b))}
  (π : ∀ {a b c d e : Obj} (A : Hom a b) (B : Hom b c) (C : Hom c d) (D : Hom d e),
    compHom comp (assocApp associator A B C) (𝟙 D) ≫ assocApp associator A (compObj comp B C) D ≫
        compHom comp (𝟙 A) (assocApp associator B C D) ≅
      assocApp associator (compObj comp A B) C D ≫ assocApp associator A B (compObj comp C D))
  (μ : ∀ {a b c : Obj} (A : Hom a b) (B : Hom b c),
    assocApp associator A (idObj id b) B ≫ compHom comp (𝟙 A) (lApp leftUnitor B) ≅
      compHom comp (rApp rightUnitor A) (𝟙 B))
  (ℓ : ∀ {a b c : Obj} (A : Hom a b) (B : Hom b c),
    assocApp associator (idObj id a) A B ≫ lApp leftUnitor (compObj comp A B) ≅
      compHom comp (lApp leftUnitor A) (𝟙 B))
  (ρ : ∀ {a b c : Obj} (A : Hom a b) (B : Hom b c),
    assocApp associator A B (idObj id c) ≫ compHom comp (𝟙 A) (rApp rightUnitor B) ≅
      rApp rightUnitor (compObj comp A B))

/-- A pasting lies over a string if its cells do so. Here this is shown for the constraints of the
tricategory and of the string, and looked up among the hypotheses for other cells. -/
theorem lies_over {a b : Obj} {A B z : Hom a b} {x : A ⟶ z} {y : B ⟶ z} {u u' : A ⟶ B}
    (n : u ≫ y ≅ x) (n' : u' ≫ y ≅ x) (t : u ⟶ u') (h : TriangleComm n n' t := by
        try simp only [bicategoricalComp, BicategoricalCoherence.iso, compIso3, compHomIso,
          compNat, pasteNat, AlgebraicTricategory.idNat, Iso.trans_hom, Iso.trans_inv,
          Iso.symm_hom, Iso.symm_inv, Iso.refl_hom, Iso.refl_inv, Iso.prod_hom, Iso.prod_inv,
          whiskerLeftIso_hom, whiskerLeftIso_inv, whiskerRightIso_hom, whiskerRightIso_inv,
          PrelaxFunctor.map₂Iso_hom, PrelaxFunctor.map₂Iso_inv]
        with_reducible_and_instances repeat' first
          | apply TriangleComm.comp
          | exact TriangleComm.associator_hom _ _ _
          | exact TriangleComm.associator_inv _ _ _
          | exact TriangleComm.leftUnitor_hom _
          | exact TriangleComm.leftUnitor_inv _
          | exact TriangleComm.rightUnitor_hom _
          | exact TriangleComm.rightUnitor_inv _
          | exact TriangleComm.refl _
          | exact assocNat_triangleComm _ _ _ _ _
          | exact lNat_triangleComm _ _ _
          | exact rNat_triangleComm _ _ _
          | exact compTensorator_triangleComm _ _ _ _ _
          | exact compIdIso_triangleComm _ _ _
          | apply TriangleComm.whiskerLeft
          | apply TriangleComm.whiskerRight
          | exact assoc_triangleComm _ _
          | exact left_triangleComm _ _
          | exact right_triangleComm _ _
          | apply map₂_triangleComm
          | apply_assumption -exfalso -symm
          | apply TriangleComm.inv) : TriangleComm n n' t :=
  h

/-- Two pastings over a string are equal. They lie over it if their cells do so. -/
theorem eq_of_over {a b : Obj} {A B z : Hom a b} {x : A ⟶ z} {y : B ⟶ z} {u u' : A ⟶ B}
    {t t' : u ⟶ u'} (hy : Bicategory.IsEquivalence y) (n : u ≫ y ≅ x) (n' : u' ≫ y ≅ x)
    (h : TriangleComm n n' t := by exact lies_over _ _ _)
    (h' : TriangleComm n n' t' := by exact lies_over _ _ _) : t = t' :=
  TriangleComm.unique hy h h'

/-- The axiom on composites of five, from strings of five arrows. -/
theorem associahedron_of_strings
    (H : ∀ (v : Fin 6 → Obj) (A : Hom (v 0) (v 1)) (B : Hom (v 1) (v 2)) (C : Hom (v 2) (v 3))
      (D : Hom (v 3) (v 4)) (E : Hom (v 4) (v 5)),
      ∃ S : ArrowString associator leftUnitor rightUnitor v, S.PentagonatorOver π ∧
        ∃ (x : A ⟶ S.arr 0 1 (by decide)) (y : B ⟶ S.arr 1 2 (by decide))
        (z : C ⟶ S.arr 2 3 (by decide)) (w : D ⟶ S.arr 3 4 (by decide))
        (t : E ⟶ S.arr 4 5 (by decide)), Bicategory.IsEquivalence x ∧ Bicategory.IsEquivalence y ∧
          Bicategory.IsEquivalence z ∧ Bicategory.IsEquivalence w ∧ Bicategory.IsEquivalence t) :
    Associahedron @π := by
  intro a b c d e o
  obtain ⟨v, rfl, rfl, rfl, rfl, rfl, rfl⟩ : ∃ v : Fin 6 → Obj,
      v 0 = a ∧ v 1 = b ∧ v 2 = c ∧ v 3 = d ∧ v 4 = e ∧ v 5 = o :=
    ⟨![a, b, c, d, e, o], rfl, rfl, rfl, rfl, rfl, rfl⟩
  intro A B C D E
  obtain ⟨S, hπ, x, y, z, w, t, hx, hy, hz, hw, ht⟩ := H v A B C D E
  have h₀₁ : (0 : Fin 6) ≤ 1 := by decide
  have h₁₂ : (1 : Fin 6) ≤ 2 := by decide
  have h₂₃ : (2 : Fin 6) ≤ 3 := by decide
  have h₃₄ : (3 : Fin 6) ≤ 4 := by decide
  have h₄₅ : (4 : Fin 6) ≤ 5 := by decide
  have h₀₂ := h₀₁.trans h₁₂
  have h₀₃ := h₀₁.trans (h₁₂.trans h₂₃)
  have h₀₄ := h₀₁.trans (h₁₂.trans (h₂₃.trans h₃₄))
  have h₁₃ := h₁₂.trans h₂₃
  have h₁₄ := h₁₂.trans (h₂₃.trans h₃₄)
  have h₁₅ := h₁₂.trans (h₂₃.trans (h₃₄.trans h₄₅))
  have h₂₄ := h₂₃.trans h₃₄
  have h₂₅ := h₂₃.trans (h₃₄.trans h₄₅)
  have h₃₅ := h₃₄.trans h₄₅
  unfold ArrowString.PentagonatorOver at hπ
  exact eq_of_over (n := compTri
      (compTri (tensorTri (S.χ h₀₄ h₄₅) (tensorTri (S.χ h₀₃ h₃₄)
          (S.assoc h₀₁ h₁₂ h₂₃ x y z) (λ_ w)) (λ_ t))
        (compTri (tensorTri (S.χ h₀₄ h₄₅) (S.assoc h₀₁ h₁₃ h₃₄ x (S.fold h₁₂ h₂₃ y z) w) (λ_ t))
          (tensorTri (S.χ h₀₄ h₄₅) (tensorTri (S.χ h₀₁ h₁₄) (λ_ x)
            (S.assoc h₁₂ h₂₃ h₃₄ y z w)) (λ_ t))))
      (compTri (S.assoc h₀₁ h₁₄ h₄₅ x (S.fold h₁₂ h₂₄ y (S.fold h₂₃ h₃₄ z w)) t)
        (compTri (tensorTri (S.χ h₀₁ h₁₅) (λ_ x) (S.assoc h₁₂ h₂₄ h₄₅ y (S.fold h₂₃ h₃₄ z w) t))
          (tensorTri (S.χ h₀₁ h₁₅) (λ_ x) (tensorTri (S.χ h₁₂ h₂₅) (λ_ y)
            (S.assoc h₂₃ h₃₄ h₄₅ z w t))))))
    (n' := compTri
      (compTri (S.assoc h₀₃ h₃₄ h₄₅ (S.fold h₀₂ h₂₃ (S.fold h₀₁ h₁₂ x y) z) w t)
        (S.assoc h₀₂ h₂₃ h₃₅ (S.fold h₀₁ h₁₂ x y) z (S.fold h₃₄ h₄₅ w t)))
      (S.assoc h₀₁ h₁₂ h₂₅ x y (S.fold h₂₃ h₃₅ z (S.fold h₃₄ h₄₅ w t))))
    (S.isEquivalence_fold h₀₁ h₁₅ hx (S.isEquivalence_fold h₁₂ h₂₅ hy
      (S.isEquivalence_fold h₂₃ h₃₅ hz (S.isEquivalence_fold h₃₄ h₄₅ hw ht))))

/-- The two unit axioms, from strings of three arrows. -/
theorem unitPrisms_of_strings
    (H : ∀ (v : Fin 4 → Obj) (A : Hom (v 0) (v 1)) (B : Hom (v 1) (v 2)) (C : Hom (v 2) (v 3)),
      ∃ S : ArrowString associator leftUnitor rightUnitor v, S.PentagonatorOver π ∧
        S.MiddleUnitOver μ ∧ S.LeftUnitOver ℓ ∧ S.RightUnitOver ρ ∧
        ∃ (x : A ⟶ S.arr 0 1 (by decide)) (y : B ⟶ S.arr 1 2 (by decide))
        (z : C ⟶ S.arr 2 3 (by decide)), Bicategory.IsEquivalence x ∧ Bicategory.IsEquivalence y ∧
          Bicategory.IsEquivalence z) : UnitPrisms @π @μ @ℓ @ρ := by
  have h₀₁ : (0 : Fin 4) ≤ 1 := by decide
  have h₁₂ : (1 : Fin 4) ≤ 2 := by decide
  have h₂₃ : (2 : Fin 4) ≤ 3 := by decide
  have h₀₂ := h₀₁.trans h₁₂
  have h₁₃ := h₁₂.trans h₂₃
  constructor
  · intro a b c d
    obtain ⟨v, rfl, rfl, rfl, rfl⟩ : ∃ v : Fin 4 → Obj, v 0 = a ∧ v 1 = b ∧ v 2 = c ∧ v 3 = d :=
      ⟨![a, b, c, d], rfl, rfl, rfl, rfl⟩
    intro A B C
    obtain ⟨S, hπ, hμ, hℓ, -, x, y, z, hx, hy, hz⟩ := H v A B C
    unfold ArrowString.PentagonatorOver at hπ
    unfold ArrowString.MiddleUnitOver at hμ
    unfold ArrowString.LeftUnitOver at hℓ
    exact eq_of_over (n := compTri
        (compTri (tensorTri (S.χ (h₀₁.trans h₁₂) h₂₃) (S.assoc h₀₁ le_rfl h₁₂ x (S.ι 1) y) (λ_ z))
          (S.assoc h₀₁ h₁₂ h₂₃ x (S.fold le_rfl h₁₂ (S.ι 1) y) z))
        (tensorTri (S.χ h₀₁ h₁₃) (λ_ x) (tensorTri (S.χ h₁₂ h₂₃)
          (leftTri leftUnitor (S.γ h₁₂) y) (λ_ z))))
      (n' := compTri (S.assoc h₀₁ h₁₂ h₂₃ (S.fold h₀₁ le_rfl x (S.ι 1)) y z)
        (tensorTri (S.χ h₀₁ h₁₃) (rightTri rightUnitor (S.δ h₀₁) x) (λ_ (S.fold h₁₂ h₂₃ y z))))
      (S.isEquivalence_fold h₀₁ h₁₃ hx (S.isEquivalence_fold h₁₂ h₂₃ hy hz))
  · intro a b c d
    obtain ⟨v, rfl, rfl, rfl, rfl⟩ : ∃ v : Fin 4 → Obj, v 0 = a ∧ v 1 = b ∧ v 2 = c ∧ v 3 = d :=
      ⟨![a, b, c, d], rfl, rfl, rfl, rfl⟩
    intro A B C
    obtain ⟨S, hπ, hμ, -, hρ, x, y, z, hx, hy, hz⟩ := H v A B C
    unfold ArrowString.PentagonatorOver at hπ
    unfold ArrowString.MiddleUnitOver at hμ
    unfold ArrowString.RightUnitOver at hρ
    exact eq_of_over (n := compTri
        (compTri (tensorTri (S.χ (h₀₁.trans h₁₂) h₂₃) (S.assoc h₀₁ h₁₂ le_rfl x y (S.ι 2)) (λ_ z))
          (S.assoc h₀₁ h₁₂ h₂₃ x (S.fold h₁₂ le_rfl y (S.ι 2)) z))
        (tensorTri (S.χ h₀₁ h₁₃) (λ_ x) (tensorTri (S.χ h₁₂ h₂₃)
          (rightTri rightUnitor (S.δ h₁₂) y) (λ_ z))))
      (n' := compTri
        (compTri (S.assoc (h₀₁.trans h₁₂) le_rfl h₂₃ (S.fold h₀₁ h₁₂ x y) (S.ι 2) z)
          (S.assoc h₀₁ h₁₂ h₂₃ x y (S.fold le_rfl h₂₃ (S.ι 2) z)))
        (tensorTri (S.χ h₀₁ h₁₃) (λ_ x) (tensorTri (S.χ h₁₂ h₂₃) (λ_ y)
          (leftTri leftUnitor (S.γ h₂₃) z))))
      (S.isEquivalence_fold h₀₁ h₁₃ hx (S.isEquivalence_fold h₁₂ h₂₃ hy hz))

namespace ArrowString

variable {n : ℕ} {v : Fin (n + 1) → Obj} (S : ArrowString associator leftUnitor rightUnitor v)
  {i j k l m : Fin (n + 1)} (ij : i ≤ j) (jk : j ≤ k) (kl : k ≤ l) (lm : l ≤ m)
  {A A' : Hom (v i) (v j)} {B B' : Hom (v j) (v k)} {C C' : Hom (v k) (v l)}
  {D D' : Hom (v l) (v m)} {x : A' ⟶ S.arr i j ij} {y : B' ⟶ S.arr j k jk}
  {z : C' ⟶ S.arr k l kl} {w : D' ⟶ S.arr l m lm} (hx : Bicategory.IsEquivalence x)
  (hy : Bicategory.IsEquivalence y) (hz : Bicategory.IsEquivalence z)
  (hw : Bicategory.IsEquivalence w) (f : A ⟶ A') (g : B ⟶ B') (h : C ⟶ C') (q : D ⟶ D')

include hx hy hz hw in
/-- The pentagonator is a modification. -/
theorem pentagonator_naturality (hπ : S.PentagonatorOver π) :
    compHom comp (compHom comp (compHom comp f g) h) q ◁ (π A' B' C' D').hom ≫
        (pasteNat (assocNat associator (compHom comp f g) h q)
          (assocNat associator f g (compHom comp h q))).hom =
      (pasteNat (compNat comp (assocNat associator f g h) (idNat q))
          (pasteNat (assocNat associator f (compHom comp g h) q)
            (compNat comp (idNat f) (assocNat associator g h q)))).hom ≫
        (π A B C D).hom ▷ compHom comp f (compHom comp g (compHom comp h q)) := by
  unfold PentagonatorOver at hπ
  exact eq_of_over (n := compTri (tensorTri (S.χ (ij.trans (jk.trans kl)) lm)
        (tensorTri (S.χ (ij.trans jk) kl) (tensorTri (S.χ ij jk) (Iso.refl (f ≫ x))
          (Iso.refl (g ≫ y))) (Iso.refl (h ≫ z))) (Iso.refl (q ≫ w)))
        (S.leftPath ij jk kl lm x y z w))
    (n' := compTri (S.rightPath ij jk kl lm (f ≫ x) (g ≫ y) (h ≫ z) (q ≫ w))
      (tensorTri (S.χ ij (jk.trans (kl.trans lm))) (Iso.refl (f ≫ x))
        (tensorTri (S.χ jk (kl.trans lm)) (Iso.refl (g ≫ y)) (tensorTri (S.χ kl lm)
          (Iso.refl (h ≫ z)) (Iso.refl (q ≫ w))))))
    (S.isEquivalence_fold ij (jk.trans (kl.trans lm)) hx (S.isEquivalence_fold jk (kl.trans lm) hy
      (S.isEquivalence_fold kl lm hz hw)))

include hx hy in
/-- The middle unit cells form a modification. -/
theorem middleUnit_naturality (hμ : S.MiddleUnitOver μ) :
    compHom comp (compHom comp f (idHom id (v j))) g ◁ (μ A' B').hom ≫
        (compNat comp (rNat rightUnitor f) (idNat g)).hom =
      (pasteNat (assocNat associator f (idHom id (v j)) g)
          (compNat comp (idNat f) (lNat leftUnitor g))).hom ≫ (μ A B).hom ▷ compHom comp f g := by
  unfold MiddleUnitOver at hμ
  exact eq_of_over (n := compTri (tensorTri (S.χ ij jk) (tensorTri (S.χ ij le_rfl)
        (Iso.refl (f ≫ x)) (unitTri (S.ι j))) (Iso.refl (g ≫ y))) (S.middleSource ij jk x y))
    (n' := compTri (S.middleTarget ij jk (f ≫ x) (g ≫ y)) (tensorTri (S.χ ij jk)
      (Iso.refl (f ≫ x)) (Iso.refl (g ≫ y))))
    (S.isEquivalence_fold ij jk hx hy)

include hx hy in
/-- The left unit cells form a modification. -/
theorem leftUnit_naturality (hℓ : S.LeftUnitOver ℓ) :
    compHom comp (compHom comp (idHom id (v i)) f) g ◁ (ℓ A' B').hom ≫
        (compNat comp (lNat leftUnitor f) (idNat g)).hom =
      (pasteNat (assocNat associator (idHom id (v i)) f g)
          (lNat leftUnitor (compHom comp f g))).hom ≫ (ℓ A B).hom ▷ compHom comp f g := by
  unfold LeftUnitOver at hℓ
  exact eq_of_over (n := compTri (tensorTri (S.χ ij jk) (tensorTri (S.χ le_rfl ij)
        (unitTri (S.ι i)) (Iso.refl (f ≫ x))) (Iso.refl (g ≫ y))) (S.leftSource ij jk x y))
    (n' := compTri (S.leftTarget ij jk (f ≫ x) (g ≫ y)) (tensorTri (S.χ ij jk)
      (Iso.refl (f ≫ x)) (Iso.refl (g ≫ y))))
    (S.isEquivalence_fold ij jk hx hy)

include hx hy in
/-- The right unit cells form a modification. -/
theorem rightUnit_naturality (hρ : S.RightUnitOver ρ) :
    compHom comp (compHom comp f g) (idHom id (v k)) ◁ (ρ A' B').hom ≫
        (rNat rightUnitor (compHom comp f g)).hom =
      (pasteNat (assocNat associator f g (idHom id (v k)))
          (compNat comp (idNat f) (rNat rightUnitor g))).hom ≫ (ρ A B).hom ▷ compHom comp f g := by
  unfold RightUnitOver at hρ
  exact eq_of_over (n := compTri (tensorTri (S.χ (ij.trans jk) le_rfl)
        (tensorTri (S.χ ij jk) (Iso.refl (f ≫ x)) (Iso.refl (g ≫ y))) (unitTri (S.ι k)))
        (S.rightSource ij jk x y))
    (n' := compTri (S.rightTarget ij jk (f ≫ x) (g ≫ y)) (tensorTri (S.χ ij jk)
      (Iso.refl (f ≫ x)) (Iso.refl (g ≫ y))))
    (S.isEquivalence_fold ij jk hx hy)

end ArrowString

namespace ArrowString

open Trifunctor

variable {𝒯 : AlgebraicTricategory.{w, v, u, u₀}} {n : ℕ} {v : Fin (n + 1) → 𝒯.Obj}
  (S : ArrowString 𝒯.associator 𝒯.leftUnitor 𝒯.rightUnitor v) {i j k l m : Fin (n + 1)}
  (ij : i ≤ j) (jk : j ≤ k) (kl : k ≤ l) (lm : l ≤ m)

/-- The axiom (HTA1) of a trifunctor, at a string of four arrows. -/
theorem hta1 (hπ : S.PentagonatorOver 𝒯.pentagonator) :
    hta1Left (S.ω ij jk kl) (S.ω ij (jk.trans kl) lm) (S.ω jk kl lm) =
      hta1Right (S.ω ij jk (kl.trans lm)) (S.ω (ij.trans jk) kl lm) (Iso.refl _) := by
  unfold PentagonatorOver at hπ
  unfold hta1Left hta1Right
  exact eq_of_over (y := 𝟙 _)
    (n := compTri (S.rightPath ij jk kl lm (𝟙 _) (𝟙 _) (𝟙 _) (𝟙 _))
      (compTri (tensorTri (S.χ ij (jk.trans (kl.trans lm))) (λ_ (𝟙 _))
          (tensorTri (S.χ jk (kl.trans lm)) (λ_ (𝟙 _)) (compositeTri (S.χ kl lm))))
        (compTri (tensorTri (S.χ ij (jk.trans (kl.trans lm))) (λ_ (𝟙 _))
          (compositeTri (S.χ jk (kl.trans lm))))
        (compositeTri (S.χ ij (jk.trans (kl.trans lm)))))))
    (n' := compTri (compTri (tensorTri (S.χ (ij.trans (jk.trans kl)) lm)
          (tensorTri (S.χ (ij.trans jk) kl) (compositeTri (S.χ ij jk)) (λ_ (𝟙 _))) (λ_ (𝟙 _)))
        (tensorTri (S.χ (ij.trans (jk.trans kl)) lm) (compositeTri (S.χ (ij.trans jk) kl))
          (λ_ (𝟙 _)))) (compositeTri (S.χ (ij.trans (jk.trans kl)) lm)))
    (IsEquivalence.id _)

/-- The axiom (HTA2) of a trifunctor, at a string of two arrows. -/
theorem hta2 (hμ : S.MiddleUnitOver 𝒯.middleUnit) :
    hta2Left (S.χ ij jk) (S.γ jk) = hta2Right (S.ω ij le_rfl jk) (S.δ ij) (Iso.refl _) := by
  unfold MiddleUnitOver at hμ
  unfold hta2Left hta2Right
  exact eq_of_over (y := 𝟙 _) (n := compTri (S.assoc ij le_rfl jk (𝟙 _) (S.ι j) (𝟙 _))
      (compTri (compTri (tensorTri (S.χ ij jk) (λ_ (𝟙 _)) (tensorTri (S.χ le_rfl jk) (ρ_ (S.ι j))
          (λ_ (𝟙 _)))) (tensorTri (S.χ ij jk) (λ_ (𝟙 _)) (compositeTri (S.χ le_rfl jk))))
        (compositeTri (S.χ ij jk))))
    (n' := compTri (tensorTri (S.χ ij jk) (rightTri 𝒯.rightUnitor (S.δ ij) (𝟙 _)) (λ_ (𝟙 _)))
      (compositeTri (S.χ ij jk)))
    (IsEquivalence.id _)

end ArrowString

end StatementNotions.SegalTricategory
