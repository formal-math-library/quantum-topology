import Canon.Lemmas.MainEquivalence.Commutators.Proofs.GysinOperators
import Canon.Lemmas.SatakeTheory.CoarseFunctor.Prestacks.Proofs.TensoredArrows

/-!
# Integrals of Gysin maps over two labels

The class of the diagonal of a curve has integral one over the first point, also after a change of
base.  So the integral of the Gysin map of a map over one label is that map.

## Main results

* `SatakeTheory.MainEquivalence.IsDiagonalClass.isFibreIntegral`: the integral of the class.
* `SatakeTheory.MainEquivalence.IsGysinOperator.integratesTo`: integrals of Gysin maps.
-/

noncomputable section

universe u

open CategoryTheory MonoidalCategory DerivedGeometry LanglandsStatement LanglandsSpectral
  AlgebraicGeometry SatakeTheory.Tori DerivedGeometry.Prestack
open Functor.LaxMonoidal Functor.OplaxMonoidal
open LanglandsTheory.RanTuples (Labels)

namespace SatakeTheory.MainEquivalence

variable {k : Type u} [Field k] [CharZero k] {X : Over (Spec (CommRingCat.of k))}
  {T : sheafColours (tuplesDeRham X (Labels.{u} 1))} {H ℓ : sheafColours (point k)}
  {τ : 𝟙_ _ ⟶ T} {χ : T ⟶ (constantColour _).obj ℓ}
  {h : 𝟙_ _ ⟶ (constantColour (tuplesDeRham X (Labels.{u} 0))).obj H} {c : ℓ ⟶ H}

variable (X) in
/-- Sheaves from the point, at one of two points. -/
theorem atPoint_constantColour (i : Labels.{u} 1) (A : sheafColours (point k)) :
    (atPoint X i).obj ((constantColour _).obj A) = (constantColour _).obj A :=
  colourPullback_constantColour _ A

/-- The integral of the class of the diagonal, after a change of base. -/
theorem IsDiagonalClass.isFibreIntegral (hc : IsDiagonalClass τ χ h c) {D E : Type*} [Category* D]
    [Category* E] [MonoidalCategory D] [MonoidalCategory E] {R : D ⥤ E} [R.Monoidal]
    {F : sheafColours (tuplesDeRham X (Labels.{u} 1)) ⥤ E} [F.Monoidal]
    {G : sheafColours (tuplesDeRham X (Labels.{u} 0)) ⥤ D} (e : atPoint X ⟨1⟩ ⋙ F ≅ G ⋙ R) :
    IsFibreIntegral R (ε F ≫ F.map (ε (atPoint X ⟨0⟩) ≫ (atPoint X ⟨0⟩).map h ≫
        eqToHom ((atPoint_constantColour X _ H).trans (atPoint_constantColour X _ H).symm)) ≫
          e.hom.app _) (G.map ((constantColour _).map c))
      (η R ≫ (ε F ≫ F.map τ) ≫ F.map (χ ≫ eqToHom (atPoint_constantColour X ⟨1⟩ ℓ).symm) ≫
        e.hom.app _) (λ_ _).hom := by
  obtain ⟨x, hx, hx'⟩ := hc.exists_integral
  refine ⟨(λ_ _).hom ≫ G.map x, ?_, ?_⟩
  · have h₁ := e.hom.naturality x
    simp only [Functor.comp_map] at h₁
    have h₂ (A : D) : μ R (𝟙_ D) A ≫ R.map (λ_ A).hom = η R ▷ R.obj A ≫ (λ_ _).hom := by
      simp
    have h₃ (A : E) (f : 𝟙_ E ⟶ A) : (ρ_ (R.obj (𝟙_ D))).inv ≫ R.obj (𝟙_ D) ◁ f ≫ η R ▷ A ≫
        (λ_ A).hom = η R ≫ f := by
      rw [whisker_exchange_assoc, ← rightUnitor_inv_naturality_assoc]
      simp [unitors_equal]
    rw [R.map_comp, reassoc_of% h₂, reassoc_of% h₃]
    simp only [Category.assoc]
    rw [← h₁, ← F.map_comp_assoc, ← F.map_comp_assoc, ← Category.assoc τ, ← hx']
    simp only [Category.assoc, eqToHom_trans, eqToHom_refl, Category.comp_id]
  · rw [id_whiskerLeft]
    simp [← G.map_comp, hx]

variable {Y Y' : Prestack k} {f : Y ⟶ tuplesDeRham X (Labels.{u} 0)}
  {f' : Y' ⟶ tuplesDeRham X (Labels.{u} 1)} {d : Y ⟶ Y'}

/-- Maps from the sheaf of the diagonal are seen there, after a change of base. -/
theorem IsDiagonalClass.injective_map (hc : IsDiagonalClass τ χ h c)
    (hd : IsUniversallyLeftAdjointable (tuplesDiagonal X fun _ : Labels.{u} 1 => (⟨0⟩ : Labels 0)))
    (sq : IsPullback (Hom.points f) (Hom.points d)
      (Hom.points (tuplesDiagonal X fun _ : Labels.{u} 1 => (⟨0⟩ : Labels 0))) (Hom.points f'))
    {G : sheafColours Y'} (j : G ≅ (colourPullback f').obj T) (K Z : sheafColours Y') :
    Function.Injective ((colourPullback d).map : (K ⊗ G ⟶ Z) → _) := by
  have w : f ≫ tuplesDiagonal X (fun _ => ⟨0⟩) = d ≫ f' :=
    ObjectProperty.hom_ext _ (Over.OverMorphism.ext sq.w)
  obtain ⟨e, -, he⟩ := exists_colourPullback_square w
  have hu := isUniversalArrowTo_pullback_tensor hd
    (isDiscreteLeftFibration_tuplesDiagonal X _).leftFibrations sq (fun A => ⟨_, he A⟩)
      hc.isUniversalArrowTo_id K Z
  refine fun x y hxy => (cancel_epi (K ◁ j.inv)).1 ((cancel_epi (β_ _ K).hom).1 (hu.1 ?_))
  simp only [Functor.map_comp, hxy]

section

variable {W : Prestack k} {D E : Type*} [Category* D] [Category* E] [MonoidalCategory D]
  [MonoidalCategory E] {R : D ⥤ E} [R.Monoidal] {Δ : E ⥤ D} [Δ.Monoidal]
  {Q : sheafColours (spreadPrestack X W (Labels.{u} 0)) ⥤ D} [Q.Monoidal]
  {K : sheafColours (spreadPrestack X W (Labels.{u} 1)) ⥤ E} [K.Monoidal]
  (e : atLabel (X := X) (W := W) (⟨1⟩ : Labels.{u} 1) ⋙ K ≅ Q ⋙ R) (a : K ⋙ Δ ≅ atDiagonal X W ⋙ Q)
  [NatTrans.IsMonoidal a.hom] (r : R ⋙ Δ ≅ 𝟭 D) [NatTrans.IsMonoidal r.hom]
  (e' : atPoint X ⟨1⟩ ⋙ colourPullback (spreadProj X W _) ⋙ K ≅
    (colourPullback (spreadProj X W _) ⋙ Q) ⋙ R) {B : sheafColours (point k) ⥤ D}
  (j : constantColour _ ⋙ colourPullback (spreadProj X W (Labels.{u} 0)) ⋙ Q ≅ B)

/-- **The integral of a Gysin map** of a map over one label, along squares of functors. -/
theorem IsGysinOperator.integratesTo (he : ∀ M, ∃ h, e.hom.app M = eqToHom h)
    (ha : ∀ M, ∃ h, a.hom.app M = eqToHom h) (hr : ∀ M, ∃ h, r.hom.app M = eqToHom h)
    (he' : ∀ M, ∃ h, e'.hom.app M = eqToHom h) (hc : IsDiagonalClass τ χ h c)
    {M M' N : sheafColours (spreadPrestack X W (Labels.{u} 0))} {ω : M ⟶ M' ⊗ N}
    {θ : (atLabel (⟨1⟩ : Labels.{u} 1)).obj M ⟶ (atLabel (⟨1⟩ : Labels.{u} 1)).obj M' ⊗
      (atLabel (⟨0⟩ : Labels.{u} 1)).obj (N ⊗ (constantColour _).obj ℓ)}
    (hθ : IsGysinOperator τ χ ω θ) {T' : D} {t : Q.obj N ⟶ T'}
    {u : K.obj ((atLabel (⟨0⟩ : Labels.{u} 1)).obj (N ⊗ (constantColour _).obj ℓ)) ⟶
      R.obj (T' ⊗ B.obj ℓ)}
    (hu : Δ.map u ≫ r.hom.app _ = a.hom.app _ ≫ Q.map (eqToHom (atDiagonal_atLabel _ _)) ≫
      δ Q _ _ ≫ (t ⊗ₘ (Q.map (eqToHom (colourPullback_constantColour _ ℓ).symm) ≫ j.hom.app ℓ)))
    (hΔ : ∀ Z, Function.Injective (Δ.map : (R.obj (Q.obj M) ⊗ K.obj ((colourPullback
      (spreadProj X W (Labels.{u} 1))).obj T) ⟶ Z) → _)) :
    IntegratesTo R ((ε (colourPullback (spreadProj X W (Labels.{u} 1)) ⋙ K) ≫
        (colourPullback (spreadProj X W (Labels.{u} 1)) ⋙ K).map (ε (atPoint X ⟨0⟩) ≫
          (atPoint X ⟨0⟩).map h ≫ eqToHom ((atPoint_constantColour X _ H).trans
            (atPoint_constantColour X _ H).symm)) ≫ e'.hom.app _) ≫ R.map (j.hom.app H))
      (B.map c) u (transportedOperator e (𝟙 _) θ) ((Q.map ω ≫ δ Q _ _) ≫ Q.obj M' ◁ t) := by
  have hs (M) : Δ.map (e.hom.app M) ≫ r.hom.app (Q.obj M) =
      a.hom.app ((atLabel (⟨1⟩ : Labels.{u} 1)).obj M) ≫
        Q.map (eqToHom (atDiagonal_atLabel _ M)) := by
    obtain ⟨_, h₁⟩ := he M
    obtain ⟨_, h₂⟩ := ha ((atLabel (⟨1⟩ : Labels.{u} 1)).obj M)
    obtain ⟨_, h₃⟩ := hr (Q.obj M)
    rw [h₁, h₂, h₃, eqToHom_map, eqToHom_map]
    exact (eqToHom_trans _ _).trans (eqToHom_trans _ _).symm
  have h₁ := (IsGysinMap.transport e a (s' := fun M => r.hom.app M) hs
    (lK := 𝟙 (K.obj ((atLabel (⟨0⟩ : Labels.{u} 1)).obj (N ⊗ (constantColour _).obj ℓ))))
    (l' := a.hom.app _ ≫ Q.map (eqToHom (atDiagonal_atLabel _ _)) ≫ δ Q _ _)
    (by rw [Δ.map_id, Category.id_comp]) hθ).comp_diagonal
      (Q.map (eqToHom (colourPullback_constantColour _ ℓ).symm) ≫ j.hom.app ℓ)
  have h₂ := (((hc.isFibreIntegral e').congr (j.app H) (c' := B.map c) (l := j.inv.app ℓ)
    (by have := j.inv.naturality_assoc c (j.hom.app H); simpa using this)).comp (𝟙 _)
      (j.hom.app ℓ))
  refine h₁.integratesTo r (χ := K.map ((colourPullback (spreadProj X W _)).map (χ ≫
    eqToHom (atPoint_constantColour X ⟨1⟩ ℓ).symm)) ≫ e'.hom.app _ ≫ R.map (j.hom.app ℓ))
      ?_ ?_ ?_ (hΔ _)
  · convert h₂ using 1
    · simp
    · simp
    · rw [id_whiskerRight, Category.id_comp, leftUnitor_naturality, Category.assoc,
        Iso.inv_hom_id_app, Category.comp_id]
  · have h₃ := r.hom.naturality (j.hom.app ℓ)
    have h₄ := a.hom.naturality ((colourPullback (spreadProj X W (Labels.{u} 1))).map χ)
    obtain ⟨_, h₅⟩ := he' ((constantColour _).obj ℓ)
    obtain ⟨_, h₆⟩ := hr (((colourPullback (spreadProj X W (Labels.{u} 0))) ⋙ Q).obj
      ((constantColour _).obj ℓ))
    obtain ⟨_, h₇⟩ := ha ((colourPullback (spreadProj X W (Labels.{u} 1))).obj
      ((constantColour _).obj ℓ))
    simp only [Functor.comp_map, Functor.comp_obj, Functor.id_obj, Functor.id_map]
      at h₃ h₄ h₅ h₆ h₇ ⊢
    simp only [Functor.map_comp, Category.assoc]
    rw [h₃, h₅, h₆, ← reassoc_of% h₄, h₇]
    simp only [eqToHom_map, eqToHom_trans_assoc]
  · rw [hu, tensorHom_def']
    simp

end

end SatakeTheory.MainEquivalence
