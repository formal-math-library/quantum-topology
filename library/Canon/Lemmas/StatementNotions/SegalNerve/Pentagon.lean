/-
The pentagonator over strings of four arrows.
-/
import Canon.Lemmas.Bicategory.TriangleCancel
import Canon.Lemmas.StatementNotions.SegalTricategory.Pairing
import Canon.Lemmas.StatementNotions.SegalTricategory.StringAxioms

/-!
# The pentagonator over strings of four arrows

The pentagonator lies over a string of four arrows if it does so at arrows that are equivalent to
those of the string. If all the cells but one of such a string are given, then there is a last cell
for which the pentagonator lies over it.

* `StatementNotions.SegalTricategory.Pentagon`: the pentagonator lies over a string of four arrows.
* `StatementNotions.SegalTricategory.Pentagon.of_isEquivalence`: one choice of arrows is enough.
* `StatementNotions.SegalTricategory.exists_pentagon`: the last cell.
-/

universe w v u u₀ w₁ v₁ u₁

noncomputable section

open CategoryTheory AlgebraicTricategory StatementNotions.Trifunctor
open Bicategory hiding idNat pasteNat
open scoped Pseudofunctor.StrongTrans CategoryTheory.Prod

namespace StatementNotions.SegalTricategory

section Bicategory

variable {B : Type u} [Bicategory.{w, v} B] {a b c z : B}

/-- A 1-cell factors through every equivalence with the same target. -/
theorem exists_comp_iso_of_target {x : a ⟶ c} (hx : Bicategory.IsEquivalence x) (y : b ⟶ c) :
    ∃ p : b ⟶ a, Nonempty (p ≫ x ≅ y) := by
  obtain ⟨r, -, ⟨ε⟩⟩ := hx
  exact ⟨y ≫ r, ⟨α_ _ _ _ ≪≫ whiskerLeftIso y ε ≪≫ ρ_ y⟩⟩

/-- The first triangle of a composite is determined by a 2-cell over an end. -/
theorem exists_compTri {x : a ⟶ z} {y : b ⟶ z} {k : c ⟶ z} {p : a ⟶ c} {r : a ⟶ b} {s : b ⟶ c}
    (t : p ≅ r ≫ s) (n : p ≫ k ≅ x) (m : s ≫ k ≅ y) :
    ∃ N : r ≫ y ≅ x, TriangleComm n (compTri N m) t.hom := by
  refine ⟨(α_ r s k ≪≫ whiskerLeftIso r m).symm ≪≫ whiskerRightIso t.symm k ≪≫ n, ?_⟩
  simp [TriangleComm, compTri]

/-- A triangle with its ends replaced along isomorphisms and their inverses. -/
theorem conjTri_symm {x x' : a ⟶ z} {y y' : b ⟶ z} {t : a ⟶ b} (n : t ≫ y' ≅ x') (i : x ≅ x')
    (j : y ≅ y') : conjTri (conjTri n i.symm j.symm) i j = n := by
  ext
  simp [conjTri]

/-- Every triangle of a transformation at an equivalence comes from a triangle at its target. -/
theorem exists_appTri {A : Type u₁} [Bicategory.{w₁, v₁} A] {T T' : A ⥤ᵖ B}
    (θ : Pseudofunctor.StrongTrans T T') {k o : A} {x : k ⟶ o} (hx : Bicategory.IsEquivalence x)
    {p : T.obj o ⟶ z} {q : T'.obj o ⟶ z} (N : θ.app k ≫ T'.map x ≫ q ≅ T.map x ≫ p) :
    ∃ ω : θ.app o ≫ q ≅ p, θ.appTri ω x = N := by
  obtain ⟨r, ⟨η⟩, ⟨ε⟩⟩ := hx
  let e := whiskerLeftIsoEquiv ((T.mapId k).symm ≪≫ T.map₂Iso η ≪≫ T.mapComp x r)
    ((T.mapComp r x).symm ≪≫ T.map₂Iso ε ≪≫ T.mapId o) (θ.app o ≫ q) p
  let P := (α_ _ _ _).symm ≪≫ whiskerRightIso (θ.naturality x).symm q ≪≫ α_ _ _ _
  obtain ⟨ω, h⟩ : ∃ ω, whiskerLeftIso (T.map x) ω = P.symm ≪≫ N := ⟨_, e.apply_symm_apply _⟩
  refine ⟨ω, ?_⟩
  unfold Pseudofunctor.StrongTrans.appTri
  rw [h]
  ext
  simp [P]

end Bicategory

variable {𝒯 : AlgebraicTricategory.{w, v, u, u₀}} {v₀ v₁ v₂ v₃ v₄ : 𝒯.Obj}
  {f₀₁ : 𝒯.Hom v₀ v₁} {f₀₂ : 𝒯.Hom v₀ v₂} {f₀₃ : 𝒯.Hom v₀ v₃} {f₀₄ : 𝒯.Hom v₀ v₄}
  {f₁₂ : 𝒯.Hom v₁ v₂} {f₁₃ : 𝒯.Hom v₁ v₃} {f₁₄ : 𝒯.Hom v₁ v₄}
  {f₂₃ : 𝒯.Hom v₂ v₃} {f₂₄ : 𝒯.Hom v₂ v₄} {f₃₄ : 𝒯.Hom v₃ v₄}
  {χ₀₁₂ : compObj 𝒯.comp f₀₁ f₁₂ ⟶ f₀₂} {χ₀₁₃ : compObj 𝒯.comp f₀₁ f₁₃ ⟶ f₀₃}
  {χ₀₁₄ : compObj 𝒯.comp f₀₁ f₁₄ ⟶ f₀₄} {χ₀₂₃ : compObj 𝒯.comp f₀₂ f₂₃ ⟶ f₀₃}
  {χ₀₂₄ : compObj 𝒯.comp f₀₂ f₂₄ ⟶ f₀₄} {χ₀₃₄ : compObj 𝒯.comp f₀₃ f₃₄ ⟶ f₀₄}
  {χ₁₂₃ : compObj 𝒯.comp f₁₂ f₂₃ ⟶ f₁₃} {χ₁₂₄ : compObj 𝒯.comp f₁₂ f₂₄ ⟶ f₁₄}
  {χ₁₃₄ : compObj 𝒯.comp f₁₃ f₃₄ ⟶ f₁₄} {χ₂₃₄ : compObj 𝒯.comp f₂₃ f₃₄ ⟶ f₂₄}

/-- The end of a composite of equivalences is an equivalence. -/
theorem isEquivalence_fold {A : 𝒯.Hom v₀ v₁} {B : 𝒯.Hom v₁ v₂} {x : A ⟶ f₀₁} {y : B ⟶ f₁₂}
    (hx : Bicategory.IsEquivalence x) (hy : Bicategory.IsEquivalence y)
    (hχ : Bicategory.IsEquivalence χ₀₁₂) :
    Bicategory.IsEquivalence (compHom 𝒯.comp x y ≫ χ₀₁₂) :=
  (isEquivalence_compHom _ hx hy).comp hχ

/-- Every triangle of the associator at equivalences comes from a cell `ω`. -/
theorem exists_assocTri {A : 𝒯.Hom v₀ v₁} {B : 𝒯.Hom v₁ v₂} {C : 𝒯.Hom v₂ v₃} {x : A ⟶ f₀₁}
    {y : B ⟶ f₁₂} {z : C ⟶ f₂₃} (hx : Bicategory.IsEquivalence x) (hy : Bicategory.IsEquivalence y)
    (hz : Bicategory.IsEquivalence z)
    (N : assocApp 𝒯.associator A B C ≫ compHom 𝒯.comp x (compHom 𝒯.comp y z ≫ χ₁₂₃) ≫ χ₀₁₃ ≅
      compHom 𝒯.comp (compHom 𝒯.comp x y ≫ χ₀₁₂) z ≫ χ₀₂₃) :
    ∃ ω : AssocCell χ₀₁₂ χ₀₂₃ χ₁₂₃ χ₀₁₃, assocTri 𝒯.associator ω x y z = N := by
  obtain ⟨x', ⟨u⟩, ⟨c⟩⟩ := hx
  obtain ⟨y', ⟨u'⟩, ⟨c'⟩⟩ := hy
  obtain ⟨z', ⟨u''⟩, ⟨c''⟩⟩ := hz
  obtain ⟨ω, hω⟩ := exists_appTri (𝒯.associator v₀ v₁ v₂ v₃).hom (k := ((A, B), C))
    (o := ((f₀₁, f₁₂), f₂₃)) (x := (x ×ₘ y) ×ₘ z)
    ⟨(x' ×ₘ y') ×ₘ z', ⟨Iso.prod (Iso.prod u u') u''⟩, ⟨Iso.prod (Iso.prod c c') c''⟩⟩
    (p := compHom 𝒯.comp χ₀₁₂ (𝟙 f₂₃) ≫ χ₀₂₃) (q := compHom 𝒯.comp (𝟙 f₀₁) χ₁₂₃ ≫ χ₀₁₃)
    (conjTri N (tensorTri χ₀₂₃ (Iso.refl (compHom 𝒯.comp x y ≫ χ₀₁₂)) (ρ_ z)).symm
      (tensorTri χ₀₁₃ (ρ_ x) (Iso.refl (compHom 𝒯.comp y z ≫ χ₁₂₃))).symm)
  exact ⟨ω, (congrArg (fun n => conjTri n _ _) hω).trans (conjTri_symm _ _ _)⟩

/-- The pentagonator lies over a string of four arrows. -/
def Pentagon (ω₀₁₂₃ : AssocCell χ₀₁₂ χ₀₂₃ χ₁₂₃ χ₀₁₃) (ω₀₁₂₄ : AssocCell χ₀₁₂ χ₀₂₄ χ₁₂₄ χ₀₁₄)
    (ω₀₁₃₄ : AssocCell χ₀₁₃ χ₀₃₄ χ₁₃₄ χ₀₁₄) (ω₀₂₃₄ : AssocCell χ₀₂₃ χ₀₃₄ χ₂₃₄ χ₀₂₄)
    (ω₁₂₃₄ : AssocCell χ₁₂₃ χ₁₃₄ χ₂₃₄ χ₁₂₄) : Prop :=
  ∀ ⦃A : 𝒯.Hom v₀ v₁⦄ ⦃B : 𝒯.Hom v₁ v₂⦄ ⦃C : 𝒯.Hom v₂ v₃⦄ ⦃D : 𝒯.Hom v₃ v₄⦄ (x : A ⟶ f₀₁)
    (y : B ⟶ f₁₂) (z : C ⟶ f₂₃) (w : D ⟶ f₃₄), TriangleComm
      (compTri (tensorTri χ₀₃₄ (assocTri 𝒯.associator ω₀₁₂₃ x y z) (λ_ w))
        (compTri (assocTri 𝒯.associator ω₀₁₃₄ x (compHom 𝒯.comp y z ≫ χ₁₂₃) w)
          (tensorTri χ₀₁₄ (λ_ x) (assocTri 𝒯.associator ω₁₂₃₄ y z w))))
      (compTri (assocTri 𝒯.associator ω₀₂₃₄ (compHom 𝒯.comp x y ≫ χ₀₁₂) z w)
        (assocTri 𝒯.associator ω₀₁₂₄ x y (compHom 𝒯.comp z w ≫ χ₂₃₄))) (𝒯.pentagonator A B C D).hom

variable {ω₀₁₂₃ : AssocCell χ₀₁₂ χ₀₂₃ χ₁₂₃ χ₀₁₃} {ω₀₁₂₄ : AssocCell χ₀₁₂ χ₀₂₄ χ₁₂₄ χ₀₁₄}
  {ω₀₁₃₄ : AssocCell χ₀₁₃ χ₀₃₄ χ₁₃₄ χ₀₁₄} {ω₀₂₃₄ : AssocCell χ₀₂₃ χ₀₃₄ χ₂₃₄ χ₀₂₄}
  {ω₁₂₃₄ : AssocCell χ₁₂₃ χ₁₃₄ χ₂₃₄ χ₁₂₄}

/-- If the pentagonator lies over a string at arrows that are equivalent to those of the string,
then it does so at all arrows. -/
theorem Pentagon.of_isEquivalence {A : 𝒯.Hom v₀ v₁} {B : 𝒯.Hom v₁ v₂} {C : 𝒯.Hom v₂ v₃}
    {D : 𝒯.Hom v₃ v₄} {x : A ⟶ f₀₁} {y : B ⟶ f₁₂} {z : C ⟶ f₂₃} {w : D ⟶ f₃₄}
    (hx : Bicategory.IsEquivalence x) (hy : Bicategory.IsEquivalence y)
    (hz : Bicategory.IsEquivalence z) (hw : Bicategory.IsEquivalence w)
    (h : TriangleComm
      (compTri (tensorTri χ₀₃₄ (assocTri 𝒯.associator ω₀₁₂₃ x y z) (λ_ w))
        (compTri (assocTri 𝒯.associator ω₀₁₃₄ x (compHom 𝒯.comp y z ≫ χ₁₂₃) w)
          (tensorTri χ₀₁₄ (λ_ x) (assocTri 𝒯.associator ω₁₂₃₄ y z w))))
      (compTri (assocTri 𝒯.associator ω₀₂₃₄ (compHom 𝒯.comp x y ≫ χ₀₁₂) z w)
        (assocTri 𝒯.associator ω₀₁₂₄ x y (compHom 𝒯.comp z w ≫ χ₂₃₄)))
      (𝒯.pentagonator A B C D).hom) :
    Pentagon ω₀₁₂₃ ω₀₁₂₄ ω₀₁₃₄ ω₀₂₃₄ ω₁₂₃₄ := by
  intro A' B' C' D' x' y' z' w'
  obtain ⟨f, ⟨i⟩⟩ := exists_comp_iso_of_target hx x'
  obtain ⟨g, ⟨j⟩⟩ := exists_comp_iso_of_target hy y'
  obtain ⟨k, ⟨l⟩⟩ := exists_comp_iso_of_target hz z'
  obtain ⟨q, ⟨m⟩⟩ := exists_comp_iso_of_target hw w'
  have hR := congrArg (TriangleComm
    (compTri (tensorTri χ₀₃₄ (tensorTri χ₀₂₃ (tensorTri χ₀₁₂ i j) l) m)
      (compTri (tensorTri χ₀₃₄ (assocTri 𝒯.associator ω₀₁₂₃ x y z) (λ_ w))
        (compTri (assocTri 𝒯.associator ω₀₁₃₄ x (compHom 𝒯.comp y z ≫ χ₁₂₃) w)
          (tensorTri χ₀₁₄ (λ_ x) (assocTri 𝒯.associator ω₁₂₃₄ y z w)))))
    (compTri (compTri (assocTri 𝒯.associator ω₀₂₃₄ (compHom 𝒯.comp x' y' ≫ χ₀₁₂) z' w')
        (assocTri 𝒯.associator ω₀₁₂₄ x' y' (compHom 𝒯.comp z' w' ≫ χ₂₃₄)))
      (tensorTri χ₀₁₄ i (tensorTri χ₁₂₄ j (tensorTri χ₂₃₄ l m)))))
    (𝒯.pentagonator_naturality f g k q)
  replace hR := hR.mp (lies_over _ _ _)
  exact TriangleComm.elim hR (lies_over _ _ _) TriangleComm.of_whiskerRight

variable (ω₀₁₂₃ ω₀₁₂₄ ω₀₁₃₄ ω₁₂₃₄) in
/-- The cell of the face without the second vertex is determined by the pentagonator. -/
theorem exists_pentagon (hχ : Bicategory.IsEquivalence χ₀₁₂) :
    ∃ ω₀₂₃₄ : AssocCell χ₀₂₃ χ₀₃₄ χ₂₃₄ χ₀₂₄, Pentagon ω₀₁₂₃ ω₀₁₂₄ ω₀₁₃₄ ω₀₂₃₄ ω₁₂₃₄ := by
  have hid {a b : 𝒯.Obj} (f : 𝒯.Hom a b) := IsEquivalence.id f
  obtain ⟨N, hN⟩ := exists_compTri (𝒯.pentagonator f₀₁ f₁₂ f₂₃ f₃₄)
    (compTri (tensorTri χ₀₃₄ (assocTri 𝒯.associator ω₀₁₂₃ (𝟙 _) (𝟙 _) (𝟙 _)) (λ_ (𝟙 _)))
        (compTri (assocTri 𝒯.associator ω₀₁₃₄ (𝟙 _) (compHom 𝒯.comp (𝟙 _) (𝟙 _) ≫ χ₁₂₃) (𝟙 _))
          (tensorTri χ₀₁₄ (λ_ (𝟙 _)) (assocTri 𝒯.associator ω₁₂₃₄ (𝟙 _) (𝟙 _) (𝟙 _)))))
    (assocTri 𝒯.associator ω₀₁₂₄ (𝟙 _) (𝟙 _) (compHom 𝒯.comp (𝟙 _) (𝟙 _) ≫ χ₂₃₄))
  obtain ⟨ω, rfl⟩ := exists_assocTri (isEquivalence_fold (hid _) (hid _) hχ) (hid _) (hid _) N
  exact ⟨ω, Pentagon.of_isEquivalence (hid _) (hid _) (hid _) (hid _) hN⟩

end StatementNotions.SegalTricategory
