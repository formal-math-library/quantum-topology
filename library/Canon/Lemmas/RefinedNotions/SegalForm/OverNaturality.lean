/-
Cells of a tricategory that lie over a string at one place do so everywhere.
-/
import Canon.Lemmas.Bicategory.MonoidalTransformationTransport
import Canon.Lemmas.RefinedNotions.SegalForm.Over

/-!
# Naturality of the cells over a string

The pentagonator and the unit cells of a tricategory are natural.  So if one of them lies over given
cells at some equivalences, then all of them do.

* `RefinedNotions.SegalForm.PentagonAt.over`, `RefinedNotions.SegalForm.MiddleAt.over`,
  `RefinedNotions.SegalForm.LeftAt.over`, `RefinedNotions.SegalForm.RightAt.over`.
-/

universe w v u u₀

open CategoryTheory AlgebraicTricategory
open Bicategory hiding idNat pasteNat
open StatementNotions StatementNotions.Trifunctor StatementNotions.SegalTricategory
open scoped Pseudofunctor.StrongTrans CategoryTheory.Prod

namespace RefinedNotions.SegalForm

section General

variable {B : Type u} [Bicategory.{w, v} B] {a b c z : B} {x : a ⟶ z} {y : b ⟶ z} {k : c ⟶ z}
  {u u' u'' : a ⟶ b} {s : b ⟶ c}

/-- If `t` and `t ≫ t'` lie over an object, so does `t'`. -/
theorem triangleComm_of_comp {n : u ≫ y ≅ x} {n' : u' ≫ y ≅ x} {n'' : u'' ≫ y ≅ x} {t : u ≅ u'}
    {t' : u' ⟶ u''} (h : TriangleComm n n' t.hom) (h' : TriangleComm n n'' (t.hom ≫ t')) :
    TriangleComm n' n'' t' := by
  have := h.inv.comp h'
  rwa [Iso.inv_hom_id_assoc] at this

/-- If the first part of a composite and the composite lie over an object, so does the rest. -/
theorem triangleComm_of_eq {n : u ≫ y ≅ x} {n' : u' ≫ y ≅ x} {n'' : u'' ≫ y ≅ x} {p : u ⟶ u'}
    {t : u' ⟶ u''} {r : u ⟶ u''} (e : p ≫ t = r) [IsIso p] (h : TriangleComm n n' p)
    (h' : TriangleComm n n'' r) : TriangleComm n' n'' t :=
  triangleComm_of_comp (t := asIso p) h (e ▸ h')

/-- A whiskering on the right lies over an object only if the cell does. -/
theorem triangleComm_of_whiskerRight {n : u ≫ y ≅ x} {n' : u' ≫ y ≅ x} {t : u ⟶ u'} (m : s ≫ k ≅ y)
    (h : TriangleComm (compTri n m) (compTri n' m) (t ▷ s)) : TriangleComm n n' t := by
  unfold TriangleComm at *
  simp only [compTri, Iso.trans_hom, whiskerLeftIso_hom] at h
  rw [associator_naturality_left_assoc, ← whisker_exchange_assoc] at h
  exact (cancel_epi _).1 ((cancel_epi _).1 h)

end General

/-- A pasting of cells over a string lies over it: this is shown for the constraints of the
tricategory and of the string, and looked up among the hypotheses for other cells. -/
theorem triangleComm_of_over {𝒯 : AlgebraicTricategory.{w, v, u, u₀}} {a b : 𝒯.Obj}
    {A B z : 𝒯.Hom a b} {x : A ⟶ z} {y : B ⟶ z} {u u' : A ⟶ B}
    {t : u ⟶ u'} (n : u ≫ y ≅ x) (n' : u' ≫ y ≅ x)
    (h : TriangleComm n n' t := by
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
        | apply TriangleComm.inv) : TriangleComm n n' t := h

variable {𝒯 : AlgebraicTricategory.{w, v, u, u₀}} {a b c d e : 𝒯.Obj}
  {f₀₁ : 𝒯.Hom a b} {f₁₂ : 𝒯.Hom b c} {f₂₃ : 𝒯.Hom c d} {f₃₄ : 𝒯.Hom d e} {f₀₂ : 𝒯.Hom a c}
  {f₁₃ : 𝒯.Hom b d} {f₂₄ : 𝒯.Hom c e} {f₀₃ : 𝒯.Hom a d} {f₁₄ : 𝒯.Hom b e} {f₀₄ : 𝒯.Hom a e}
  {χ₀₁₂ : compObj 𝒯.comp f₀₁ f₁₂ ⟶ f₀₂} {χ₀₁₃ : compObj 𝒯.comp f₀₁ f₁₃ ⟶ f₀₃}
  {χ₀₁₄ : compObj 𝒯.comp f₀₁ f₁₄ ⟶ f₀₄} {χ₀₂₃ : compObj 𝒯.comp f₀₂ f₂₃ ⟶ f₀₃}
  {χ₀₂₄ : compObj 𝒯.comp f₀₂ f₂₄ ⟶ f₀₄} {χ₀₃₄ : compObj 𝒯.comp f₀₃ f₃₄ ⟶ f₀₄}
  {χ₁₂₃ : compObj 𝒯.comp f₁₂ f₂₃ ⟶ f₁₃} {χ₁₂₄ : compObj 𝒯.comp f₁₂ f₂₄ ⟶ f₁₄}
  {χ₁₃₄ : compObj 𝒯.comp f₁₃ f₃₄ ⟶ f₁₄} {χ₂₃₄ : compObj 𝒯.comp f₂₃ f₃₄ ⟶ f₂₄}
  {A A' : 𝒯.Hom a b} {B B' : 𝒯.Hom b c} {C C' : 𝒯.Hom c d} {D D' : 𝒯.Hom d e}

section

variable {ω₀₁₂₃ : AssocCell χ₀₁₂ χ₀₂₃ χ₁₂₃ χ₀₁₃} {ω₀₁₂₄ : AssocCell χ₀₁₂ χ₀₂₄ χ₁₂₄ χ₀₁₄}
  {ω₀₁₃₄ : AssocCell χ₀₁₃ χ₀₃₄ χ₁₃₄ χ₀₁₄} {ω₀₂₃₄ : AssocCell χ₀₂₃ χ₀₃₄ χ₂₃₄ χ₀₂₄}
  {ω₁₂₃₄ : AssocCell χ₁₂₃ χ₁₃₄ χ₂₃₄ χ₁₂₄}

/-- The pentagonator lies over given cells at composites with the ends. -/
theorem PentagonAt.precomp {x' : A' ⟶ f₀₁} {y' : B' ⟶ f₁₂} {z' : C' ⟶ f₂₃} {w' : D' ⟶ f₃₄}
    (h : PentagonAt ω₀₁₂₃ ω₀₁₂₄ ω₀₁₃₄ ω₀₂₃₄ ω₁₂₃₄ x' y' z' w') {x : A ⟶ f₀₁} {y : B ⟶ f₁₂}
    {z : C ⟶ f₂₃} {w : D ⟶ f₃₄} {f : A ⟶ A'} {g : B ⟶ B'} {p : C ⟶ C'} {q : D ⟶ D'}
    (n : f ≫ x' ≅ x) (m : g ≫ y' ≅ y) (l : p ≫ z' ≅ z) (r : q ≫ w' ≅ w) :
    PentagonAt ω₀₁₂₃ ω₀₁₂₄ ω₀₁₃₄ ω₀₂₃₄ ω₁₂₃₄ x y z w := by
  unfold PentagonAt at *
  have h₁ := triangleComm_of_over (t := _ ◁ (𝒯.pentagonator A' B' C' D').hom ≫
      (pasteNat (assocNat 𝒯.associator (compHom 𝒯.comp f g) p q)
        (assocNat 𝒯.associator f g (compHom 𝒯.comp p q))).hom)
    (compTri (tensorTri χ₀₃₄ (tensorTri χ₀₂₃ (tensorTri χ₀₁₂ n m) l) r)
      (compTri (tensorTri χ₀₃₄ (assocTri 𝒯.associator ω₀₁₂₃ x' y' z') (λ_ w'))
      (compTri (assocTri 𝒯.associator ω₀₁₃₄ x' (compHom 𝒯.comp y' z' ≫ χ₁₂₃) w')
        (tensorTri χ₀₁₄ (λ_ x') (assocTri 𝒯.associator ω₁₂₃₄ y' z' w')))))
    (compTri (compTri (assocTri 𝒯.associator ω₀₂₃₄ (compHom 𝒯.comp x y ≫ χ₀₁₂) z w)
      (assocTri 𝒯.associator ω₀₁₂₄ x y (compHom 𝒯.comp z w ≫ χ₂₃₄)))
      (tensorTri χ₀₁₄ n (tensorTri χ₁₂₄ m (tensorTri χ₂₃₄ l r))))
  rw [𝒯.pentagonator_naturality] at h₁
  exact triangleComm_of_whiskerRight _ (triangleComm_of_comp (triangleComm_of_over _
    (compTri (compTri (tensorTri χ₀₃₄ (assocTri 𝒯.associator ω₀₁₂₃ x y z) (λ_ w))
      (compTri (assocTri 𝒯.associator ω₀₁₃₄ x (compHom 𝒯.comp y z ≫ χ₁₂₃) w)
        (tensorTri χ₀₁₄ (λ_ x) (assocTri 𝒯.associator ω₁₂₃₄ y z w))))
      (tensorTri χ₀₁₄ n (tensorTri χ₁₂₄ m (tensorTri χ₂₃₄ l r))))) h₁)

/-- A pair of equivalences is an equivalence. -/
theorem isEquivalence_pair {X : Type*} [Bicategory X] {Y : Type*} [Bicategory Y] {a a' : X}
    {b b' : Y} {x : a ⟶ a'} {y : b ⟶ b'} (hx : Bicategory.IsEquivalence x)
    (hy : Bicategory.IsEquivalence y) : Bicategory.IsEquivalence (x ×ₘ y) := by
  obtain ⟨x', ⟨i⟩, ⟨p⟩⟩ := hx
  obtain ⟨y', ⟨j⟩, ⟨q⟩⟩ := hy
  exact ⟨x' ×ₘ y', ⟨Iso.prod i j⟩, ⟨Iso.prod p q⟩⟩

/-- The end of a composite of equivalences is an equivalence. -/
theorem isEquivalence_end {f : 𝒯.Hom a b} {g : 𝒯.Hom b c} {h : 𝒯.Hom a c}
    {χ : compObj 𝒯.comp f g ⟶ h} (hχ : Bicategory.IsEquivalence χ) {x : A ⟶ f} {y : B ⟶ g}
    (hx : Bicategory.IsEquivalence x) (hy : Bicategory.IsEquivalence y) :
    Bicategory.IsEquivalence (compHom 𝒯.comp x y ≫ χ) :=
  (SymBicatGeneral.isEquivalence_pseudofunctor_map _ (isEquivalence_pair hx hy)).comp hχ

/-- Every 2-morphism factors through an equivalence. -/
theorem exists_factor {A₀ A₁ A₂ : 𝒯.Hom a b} {x' : A₁ ⟶ A₂} (h : Bicategory.IsEquivalence x')
    (x : A₀ ⟶ A₂) : ∃ f : A₀ ⟶ A₁, Nonempty (f ≫ x' ≅ x) := by
  obtain ⟨r, -, ⟨ε⟩⟩ := h
  exact ⟨x ≫ r, ⟨α_ _ _ _ ≪≫ whiskerLeftIso x ε ≪≫ ρ_ x⟩⟩

/-- The pentagonator lies over given cells if it does so at some equivalences. -/
theorem PentagonAt.over {x' : A' ⟶ f₀₁} {y' : B' ⟶ f₁₂} {z' : C' ⟶ f₂₃} {w' : D' ⟶ f₃₄}
    (h : PentagonAt ω₀₁₂₃ ω₀₁₂₄ ω₀₁₃₄ ω₀₂₃₄ ω₁₂₃₄ x' y' z' w') (hx : Bicategory.IsEquivalence x')
    (hy : Bicategory.IsEquivalence y') (hz : Bicategory.IsEquivalence z')
    (hw : Bicategory.IsEquivalence w') : PentagonOver ω₀₁₂₃ ω₀₁₂₄ ω₀₁₃₄ ω₀₂₃₄ ω₁₂₃₄ :=
  fun _ _ _ _ x y z w =>
    let ⟨_, ⟨n⟩⟩ := exists_factor hx x
    let ⟨_, ⟨m⟩⟩ := exists_factor hy y
    let ⟨_, ⟨l⟩⟩ := exists_factor hz z
    let ⟨_, ⟨r⟩⟩ := exists_factor hw w
    h.precomp n m l r

end

section Units

variable {i : 𝒯.Hom a a} {j : 𝒯.Hom b b} {k : 𝒯.Hom c c} {ι₀ : idObj 𝒯.id a ⟶ i}
  {ι₁ : idObj 𝒯.id b ⟶ j} {ι₂ : idObj 𝒯.id c ⟶ k} {χ₀₀₁ : compObj 𝒯.comp i f₀₁ ⟶ f₀₁}
  {χ₀₀₂ : compObj 𝒯.comp i f₀₂ ⟶ f₀₂} {χ₀₁₁ : compObj 𝒯.comp f₀₁ j ⟶ f₀₁}
  {χ₁₁₂ : compObj 𝒯.comp j f₁₂ ⟶ f₁₂} {χ₁₂₂ : compObj 𝒯.comp f₁₂ k ⟶ f₁₂}
  {χ₀₂₂ : compObj 𝒯.comp f₀₂ k ⟶ f₀₂}
  {x : A ⟶ f₀₁} {y : B ⟶ f₁₂} {x' : A' ⟶ f₀₁} {y' : B' ⟶ f₁₂} {f : A ⟶ A'} {g : B ⟶ B'}
  (n : f ≫ x' ≅ x) (m : g ≫ y' ≅ y)

section Middle

variable {ω₀₁₁₂ : AssocCell χ₀₁₁ χ₀₁₂ χ₁₁₂ χ₀₁₂} {γ₁₂ : LeftCell ι₁ χ₁₁₂}
    {δ₀₁ : RightCell ι₁ χ₀₁₁}

include n m in
/-- The middle unit cells lie over given cells at composites with the ends. -/
theorem MiddleAt.precomp (h : MiddleAt ω₀₁₁₂ γ₁₂ δ₀₁ x' y') : MiddleAt ω₀₁₁₂ γ₁₂ δ₀₁ x y := by
  unfold MiddleAt at *
  have h₁ := triangleComm_of_over (t := _ ◁ (𝒯.middleUnit A' B').hom ≫
      (compNat 𝒯.comp (rNat 𝒯.rightUnitor f) (idNat g)).hom)
    (compTri (tensorTri χ₀₁₂ (tensorTri χ₀₁₁ n (unitTri ι₁)) m)
      (compTri (assocTri 𝒯.associator ω₀₁₁₂ x' ι₁ y')
        (tensorTri χ₀₁₂ (λ_ x') (leftTri 𝒯.leftUnitor γ₁₂ y'))))
    (compTri (tensorTri χ₀₁₂ (rightTri 𝒯.rightUnitor δ₀₁ x) (λ_ y)) (tensorTri χ₀₁₂ n m))
  rw [𝒯.middleUnit_naturality] at h₁
  exact triangleComm_of_whiskerRight _ (triangleComm_of_comp (triangleComm_of_over _
    (compTri (compTri (assocTri 𝒯.associator ω₀₁₁₂ x ι₁ y)
        (tensorTri χ₀₁₂ (λ_ x) (leftTri 𝒯.leftUnitor γ₁₂ y))) (tensorTri χ₀₁₂ n m))) h₁)

/-- The middle unit cells lie over given cells if one does so at equivalences. -/
theorem MiddleAt.over (h : MiddleAt ω₀₁₁₂ γ₁₂ δ₀₁ x' y') (hx : Bicategory.IsEquivalence x')
    (hy : Bicategory.IsEquivalence y') : MiddleOver ω₀₁₁₂ γ₁₂ δ₀₁ :=
  fun _ _ x y =>
    let ⟨_, ⟨n⟩⟩ := exists_factor hx x
    let ⟨_, ⟨m⟩⟩ := exists_factor hy y
    h.precomp n m

end Middle

section Left

variable {ω₀₀₁₂ : AssocCell χ₀₀₁ χ₀₁₂ χ₀₁₂ χ₀₀₂} {γ₀₁ : LeftCell ι₀ χ₀₀₁}
    {γ₀₂ : LeftCell ι₀ χ₀₀₂}

include n m in
/-- The left unit cells lie over given cells at composites with the ends. -/
theorem LeftAt.precomp (h : LeftAt ω₀₀₁₂ γ₀₁ γ₀₂ x' y') : LeftAt ω₀₀₁₂ γ₀₁ γ₀₂ x y := by
  unfold LeftAt at *
  have h₁ := triangleComm_of_over (t := _ ◁ (𝒯.leftUnit A' B').hom ≫
      (compNat 𝒯.comp (lNat 𝒯.leftUnitor f) (idNat g)).hom)
    (compTri (tensorTri χ₀₁₂ (tensorTri χ₀₀₁ (unitTri ι₀) n) m)
      (compTri (assocTri 𝒯.associator ω₀₀₁₂ ι₀ x' y')
        (leftTri 𝒯.leftUnitor γ₀₂ (compHom 𝒯.comp x' y' ≫ χ₀₁₂))))
    (compTri (tensorTri χ₀₁₂ (leftTri 𝒯.leftUnitor γ₀₁ x) (λ_ y)) (tensorTri χ₀₁₂ n m))
  rw [𝒯.leftUnit_naturality] at h₁
  exact triangleComm_of_whiskerRight _ (triangleComm_of_comp (triangleComm_of_over _
    (compTri (compTri (assocTri 𝒯.associator ω₀₀₁₂ ι₀ x y)
      (leftTri 𝒯.leftUnitor γ₀₂ (compHom 𝒯.comp x y ≫ χ₀₁₂))) (tensorTri χ₀₁₂ n m))) h₁)

/-- The left unit cells lie over given cells if one does so at equivalences. -/
theorem LeftAt.over (h : LeftAt ω₀₀₁₂ γ₀₁ γ₀₂ x' y') (hx : Bicategory.IsEquivalence x')
    (hy : Bicategory.IsEquivalence y') : LeftOver ω₀₀₁₂ γ₀₁ γ₀₂ :=
  fun _ _ x y =>
    let ⟨_, ⟨n⟩⟩ := exists_factor hx x
    let ⟨_, ⟨m⟩⟩ := exists_factor hy y
    h.precomp n m

end Left

section Right

variable {ω₀₁₂₂ : AssocCell χ₀₁₂ χ₀₂₂ χ₁₂₂ χ₀₁₂} {δ₁₂ : RightCell ι₂ χ₁₂₂}
    {δ₀₂ : RightCell ι₂ χ₀₂₂}

include n m in
/-- The right unit cells lie over given cells at composites with the ends. -/
theorem RightAt.precomp (h : RightAt ω₀₁₂₂ δ₁₂ δ₀₂ x' y') : RightAt ω₀₁₂₂ δ₁₂ δ₀₂ x y := by
  unfold RightAt at *
  have h₁ := triangleComm_of_over (t := _ ◁ (𝒯.rightUnit A' B').hom ≫
      (rNat 𝒯.rightUnitor (compHom 𝒯.comp f g)).hom)
    (compTri (tensorTri χ₀₂₂ (tensorTri χ₀₁₂ n m) (unitTri ι₂))
      (compTri (assocTri 𝒯.associator ω₀₁₂₂ x' y' ι₂)
        (tensorTri χ₀₁₂ (λ_ x') (rightTri 𝒯.rightUnitor δ₁₂ y'))))
    (compTri (rightTri 𝒯.rightUnitor δ₀₂ (compHom 𝒯.comp x y ≫ χ₀₁₂)) (tensorTri χ₀₁₂ n m))
  rw [𝒯.rightUnit_naturality] at h₁
  exact triangleComm_of_whiskerRight _ (triangleComm_of_comp (triangleComm_of_over _
    (compTri (compTri (assocTri 𝒯.associator ω₀₁₂₂ x y ι₂)
      (tensorTri χ₀₁₂ (λ_ x) (rightTri 𝒯.rightUnitor δ₁₂ y))) (tensorTri χ₀₁₂ n m))) h₁)

/-- The right unit cells lie over given cells if one does so at equivalences. -/
theorem RightAt.over (h : RightAt ω₀₁₂₂ δ₁₂ δ₀₂ x' y') (hx : Bicategory.IsEquivalence x')
    (hy : Bicategory.IsEquivalence y') : RightOver ω₀₁₂₂ δ₁₂ δ₀₂ :=
  fun _ _ x y =>
    let ⟨_, ⟨n⟩⟩ := exists_factor hx x
    let ⟨_, ⟨m⟩⟩ := exists_factor hy y
    h.precomp n m

end Right

end Units

end RefinedNotions.SegalForm
