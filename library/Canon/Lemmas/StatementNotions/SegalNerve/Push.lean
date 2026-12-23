/-
Images of the cells of a tricategory over strings of arrows.
-/
import Canon.Lemmas.Bicategory.PushCancel
import Canon.Lemmas.StatementNotions.SegalTricategory.StringMaps

/-!
# Images of the cells of a tricategory over strings of arrows

Let the 2-morphisms from the arrows of a string to those of another string respect the comparisons
of composites. Then the comparisons with the associator lie over each other if and only if the
triangles of the associator over the first string have the ones over the second string as their
images. The same holds for the unitors.

* `StatementNotions.SegalTricategory.AssocPush`, `StatementNotions.SegalTricategory.LeftPush`: the
  images of the triangles of the associator and of the left unitor.
* `StatementNotions.SegalTricategory.assocPush_iff`, `StatementNotions.SegalTricategory.leftPush_iff`:
  the comparisons with the associator and with the left unitor.
-/

universe w v u u₀

noncomputable section

open CategoryTheory Bicategory AlgebraicTricategory
open scoped Pseudofunctor.StrongTrans CategoryTheory.Prod

namespace StatementNotions.SegalTricategory

variable {Obj : Type u₀} {Hom : Obj → Obj → Type u} [∀ a b, Bicategory.{w, v} (Hom a b)]
  {comp : ∀ a b c : Obj, Hom a b × Hom b c ⥤ᵖ Hom a c}
  {id : ∀ a : Obj, LocallyDiscrete (Discrete PUnit.{1}) ⥤ᵖ Hom a a}

/-- The image of the triangle of a comparison of composites. -/
theorem compositeTri_isPush {a b c : Obj} {f f' : Hom a b} {g g' : Hom b c} {h h' : Hom a c}
    {χ : compObj comp f g ⟶ h} {χ' : compObj comp f' g' ⟶ h'} {p : f ⟶ f'} {q : g ⟶ g'} {r : h ⟶ h'}
    (n : χ ≫ r ≅ compHom comp p q ≫ χ') :
    IsPush r (compositeTri χ) n (foldIso n.symm (λ_ p) (λ_ q)) (λ_ r) := by
  have h := compIdIso_triangleComm χ' p q
  unfold TriangleComm at h
  simp only [IsPush, compositeTri, foldIso, Iso.trans_hom, Iso.symm_hom, whiskerRightIso_hom,
    whiskerLeftIso_hom, Iso.symm_symm_eq, ← h, whisker_exchange_assoc]
  simp

section Associator

variable {associator : ∀ a b c d : Obj,
    Bicategory.Equivalence (assocSource comp a b c d) (assocTarget comp a b c d)}
  {a b c d : Obj} {f₀₁ g₀₁ : Hom a b} {f₁₂ g₁₂ : Hom b c} {f₂₃ g₂₃ : Hom c d} {f₀₂ g₀₂ : Hom a c}
  {f₁₃ g₁₃ : Hom b d} {f₀₃ g₀₃ : Hom a d}
  {χ₀₁₂ : compObj comp f₀₁ f₁₂ ⟶ f₀₂} {χ₀₂₃ : compObj comp f₀₂ f₂₃ ⟶ f₀₃}
  {χ₁₂₃ : compObj comp f₁₂ f₂₃ ⟶ f₁₃} {χ₀₁₃ : compObj comp f₀₁ f₁₃ ⟶ f₀₃}
  {ξ₀₁₂ : compObj comp g₀₁ g₁₂ ⟶ g₀₂} {ξ₀₂₃ : compObj comp g₀₂ g₂₃ ⟶ g₀₃}
  {ξ₁₂₃ : compObj comp g₁₂ g₂₃ ⟶ g₁₃} {ξ₀₁₃ : compObj comp g₀₁ g₁₃ ⟶ g₀₃}
  {ω : assocApp associator f₀₁ f₁₂ f₂₃ ≫ compHom comp (𝟙 f₀₁) χ₁₂₃ ≫ χ₀₁₃ ≅
    compHom comp χ₀₁₂ (𝟙 f₂₃) ≫ χ₀₂₃}
  {ω' : assocApp associator g₀₁ g₁₂ g₂₃ ≫ compHom comp (𝟙 g₀₁) ξ₁₂₃ ≫ ξ₀₁₃ ≅
    compHom comp ξ₀₁₂ (𝟙 g₂₃) ≫ ξ₀₂₃}
  {p₀₁ : f₀₁ ⟶ g₀₁} {p₁₂ : f₁₂ ⟶ g₁₂} {p₂₃ : f₂₃ ⟶ g₂₃} {p₀₂ : f₀₂ ⟶ g₀₂} {p₁₃ : f₁₃ ⟶ g₁₃}
  {p₀₃ : f₀₃ ⟶ g₀₃} {n₀₁₂ : χ₀₁₂ ≫ p₀₂ ≅ compHom comp p₀₁ p₁₂ ≫ ξ₀₁₂}
  {n₀₂₃ : χ₀₂₃ ≫ p₀₃ ≅ compHom comp p₀₂ p₂₃ ≫ ξ₀₂₃}
  {n₁₂₃ : χ₁₂₃ ≫ p₁₃ ≅ compHom comp p₁₂ p₂₃ ≫ ξ₁₂₃}
  {n₀₁₃ : χ₀₁₃ ≫ p₀₃ ≅ compHom comp p₀₁ p₁₃ ≫ ξ₀₁₃}

variable (ω ω' n₀₁₂ n₀₂₃ n₁₂₃ n₀₁₃) in
/-- The images of the triangles of the associator. -/
def AssocPush : Prop :=
  ∀ ⦃A : Hom a b⦄ ⦃B : Hom b c⦄ ⦃C : Hom c d⦄ ⦃x : A ⟶ f₀₁⦄ ⦃y : B ⟶ f₁₂⦄ ⦃z : C ⟶ f₂₃⦄
    ⦃x' : A ⟶ g₀₁⦄ ⦃y' : B ⟶ g₁₂⦄ ⦃z' : C ⟶ g₂₃⦄ (i : x ≫ p₀₁ ≅ x') (j : y ≫ p₁₂ ≅ y')
    (k : z ≫ p₂₃ ≅ z'), IsPush p₀₃ (assocTri associator ω x y z) (assocTri associator ω' x' y' z')
      (foldIso n₀₂₃.symm (foldIso n₀₁₂.symm i j) k) (foldIso n₀₁₃.symm i (foldIso n₁₂₃.symm j k))

/-- The triangle of the associator at equivalences has images for all of them. -/
theorem AssocPush.of_isEquivalence {A : Hom a b} {B : Hom b c} {C : Hom c d} {x : A ⟶ f₀₁}
    {y : B ⟶ f₁₂} {z : C ⟶ f₂₃} {x' : A ⟶ g₀₁} {y' : B ⟶ g₁₂} {z' : C ⟶ g₂₃} {i : x ≫ p₀₁ ≅ x'}
    {j : y ≫ p₁₂ ≅ y'} {k : z ≫ p₂₃ ≅ z'} (hx : Bicategory.IsEquivalence x)
    (hy : Bicategory.IsEquivalence y) (hz : Bicategory.IsEquivalence z)
    (h : IsPush p₀₃ (assocTri associator ω x y z) (assocTri associator ω' x' y' z')
      (foldIso n₀₂₃.symm (foldIso n₀₁₂.symm i j) k) (foldIso n₀₁₃.symm i (foldIso n₁₂₃.symm j k))) :
    AssocPush ω ω' n₀₁₂ n₀₂₃ n₁₂₃ n₀₁₃ := by
  intro A₀ B₀ C₀ x₀ y₀ z₀ x₀' y₀' z₀' i₀ j₀ k₀
  obtain ⟨u, n, n', hn⟩ := exists_isPush hx i₀ i
  obtain ⟨v, m, m', hm⟩ := exists_isPush hy j₀ j
  obtain ⟨w, l, l', hl⟩ := exists_isPush hz k₀ k
  exact (((tensorTri_isPush n₀₂₃.symm (tensorTri_isPush n₀₁₂.symm hn hm) hl).comp h).of_triangleComm
    (assocNat_triangleComm associator ω n m l)
    (assocNat_triangleComm associator ω' n' m' l')).of_comp_left
    (tensorTri_isPush n₀₁₃.symm hn (tensorTri_isPush n₁₂₃.symm hm hl))

/-- The comparisons with the associator lie over each other if and only if the triangles of the
associator have the corresponding images. -/
theorem assocPush_iff : AssocPush ω ω' n₀₁₂ n₀₂₃ n₁₂₃ n₀₁₃ ↔
    TriangleComm
      (compTri (assocTri associator ω' p₀₁ p₁₂ p₂₃)
        (compTri (tensorTri ξ₀₁₃ (λ_ p₀₁) n₁₂₃) n₀₁₃))
      (compTri (tensorTri ξ₀₂₃ n₀₁₂ (λ_ p₂₃)) n₀₂₃) ω.hom := by
  have h₁ := (tensorTri_isPush n₀₁₃.symm (IsPush.refl (λ_ p₀₁)) (compositeTri_isPush n₁₂₃)).comp
    (compositeTri_isPush n₀₁₃)
  have h₂ := (tensorTri_isPush n₀₂₃.symm (compositeTri_isPush n₀₁₂) (IsPush.refl (λ_ p₂₃))).comp
    (compositeTri_isPush n₀₂₃)
  have h₃ := assoc_triangleComm associator ω
  constructor
  · intro h
    exact IsPush.triangleComm ((h (λ_ p₀₁) (λ_ p₁₂) (λ_ p₂₃)).comp h₁) h₂ h₃
  · intro h
    exact AssocPush.of_isEquivalence (IsEquivalence.id _) (IsEquivalence.id _) (IsEquivalence.id _)
      ((h₂.of_triangleComm (t := ω.symm) h₃.inv h.inv).of_comp_left h₁)

end Associator

section Unitors

/-- The image of the triangle of the identity of an identity. -/
theorem unitTri_isPush {a : Obj} {i i' : Hom a a} {ι : idObj id a ⟶ i} {ι' : idObj id a ⟶ i'}
    {q : i ⟶ i'} (y : ι ≫ q ≅ ι') : IsPush q (unitTri ι) (unitTri ι') y y := by
  simp only [IsPush, unitTri, Iso.trans_hom, whiskerRightIso_hom, whisker_exchange_assoc]
  simp

/-- The image of the triangle of a comparison of identities. -/
theorem rightUnitor_isPush {a : Obj} {i i' : Hom a a} {ι : idObj id a ⟶ i} {ι' : idObj id a ⟶ i'}
    {q : i ⟶ i'} (y : ι ≫ q ≅ ι') : IsPush q (ρ_ ι) y y (λ_ q) := by
  simp [IsPush]

section Left

variable {leftUnitor : ∀ a b : Obj,
    Bicategory.Equivalence (idComp comp id a b) (Pseudofunctor.id (Hom a b))}
  {a b : Obj} {i i' : Hom a a} {f f' : Hom a b} {ι : idObj id a ⟶ i} {ι' : idObj id a ⟶ i'}
  {χ : compObj comp i f ⟶ f} {χ' : compObj comp i' f' ⟶ f'}
  {γ : compHom comp ι (𝟙 f) ≫ χ ≅ lApp leftUnitor f}
  {γ' : compHom comp ι' (𝟙 f') ≫ χ' ≅ lApp leftUnitor f'} {q : i ⟶ i'} {p : f ⟶ f'}
  {y : ι ≫ q ≅ ι'} {n : χ ≫ p ≅ compHom comp q p ≫ χ'}

variable (γ γ' y n) in
/-- The images of the triangles of the left unitor. -/
def LeftPush : Prop :=
  ∀ ⦃A : Hom a b⦄ ⦃x : A ⟶ f⦄ ⦃x' : A ⟶ f'⦄ (j : x ≫ p ≅ x'),
    IsPush p (leftTri leftUnitor γ x) (leftTri leftUnitor γ' x') (foldIso n.symm y j) j

/-- The comparisons with the left unitor lie over each other if and only if the triangles of the
left unitor have the corresponding images. -/
theorem leftPush_iff : LeftPush γ γ' y n ↔
    TriangleComm (compTri (tensorTri χ' y (λ_ p)) n) (leftTri leftUnitor γ' p) γ.hom := by
  have h₁ := (tensorTri_isPush n.symm (rightUnitor_isPush y) (IsPush.refl (λ_ p))).comp
    (compositeTri_isPush n)
  have h₂ := left_triangleComm leftUnitor γ
  constructor
  · intro h
    exact IsPush.triangleComm h₁ (h (λ_ p)) h₂
  · intro h A x x' j
    have h₃ := h₁.of_triangleComm h₂ h
    obtain ⟨u, m, m', hm⟩ := exists_isPush (IsEquivalence.id _) j (λ_ p)
    exact (((tensorTri_isPush n.symm (unitTri_isPush y) hm).comp h₃).of_triangleComm
      (lNat_triangleComm leftUnitor γ m) (lNat_triangleComm leftUnitor γ' m')).of_comp_left hm

end Left

section Right

variable {rightUnitor : ∀ a b : Obj,
    Bicategory.Equivalence (compId comp id a b) (Pseudofunctor.id (Hom a b))}
  {a b : Obj} {i i' : Hom b b} {f f' : Hom a b} {ι : idObj id b ⟶ i} {ι' : idObj id b ⟶ i'}
  {χ : compObj comp f i ⟶ f} {χ' : compObj comp f' i' ⟶ f'}
  {δ : compHom comp (𝟙 f) ι ≫ χ ≅ rApp rightUnitor f}
  {δ' : compHom comp (𝟙 f') ι' ≫ χ' ≅ rApp rightUnitor f'} {q : i ⟶ i'} {p : f ⟶ f'}
  {y : ι ≫ q ≅ ι'} {n : χ ≫ p ≅ compHom comp p q ≫ χ'}

/-- The comparisons with the right unitor lie over each other if the triangle of the right unitor
has the corresponding image. -/
theorem right_triangleComm_of_isPush (h : IsPush p (rightTri rightUnitor δ (𝟙 f))
      (rightTri rightUnitor δ' p) (foldIso n.symm (λ_ p) y) (λ_ p)) :
    TriangleComm (compTri (tensorTri χ' (λ_ p) y) n) (rightTri rightUnitor δ' p) δ.hom :=
  IsPush.triangleComm ((tensorTri_isPush n.symm (IsPush.refl (λ_ p)) (rightUnitor_isPush y)).comp
    (compositeTri_isPush n)) h (right_triangleComm rightUnitor δ)

end Right

end Unitors

end StatementNotions.SegalTricategory
