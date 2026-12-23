import Canon.Lemmas.StatementNotions.WebsterWilliamson.Coefficients.WeightPart
import Canon.Lemmas.StatementNotions.WebsterWilliamson.Uniform.LargeSupport
import Canon.Lemmas.StatementNotions.WebsterWilliamson.Uniform.OpenStalks
import Mathlib.CategoryTheory.Abelian.DiagramLemmas.Four

/-!
# Stalks of the cone of a map between filtrations

Let `X ⟶ X'` be a map of complexes over a complex `M`. Its cone has a map to the cone of `X ⟶ M`. In
the cohomology of a degree this is a monomorphism, if the cone of `X' ⟶ M` has no cohomology in the
previous degree. So the stalks of the cone of `X ⟶ X'` vanish in the degrees below those of the
other cones. They also vanish in the degrees above those of `X` and `X'`.

## Main definitions

* `WebsterWilliamson.HasStalkBounds P e v X`: the degrees and weights of the stalks at a point.

## Main results

* `WebsterWilliamson.exists_mono_map`: the map to the cone of `X ⟶ M`.
* `WebsterWilliamson.isZero_largeCohomology_of_distTriang`: the stalks of the cone of `X ⟶ X'`.
-/

open CategoryTheory ComposableArrows Limits Pretriangulated StatementNotions.WebsterWilliamson

noncomputable section

namespace WebsterWilliamson

theorem IsKilledBy.of_isZero {K : Type} [Field K] {A : Set K}
    {X : Rep.{1} K (Multiplicative ℕ × Multiplicative ℕ)} (hX : IsZero X) : IsKilledBy A X :=
  ⟨1, one_ne_zero, fun α h ↦ by simp at h, LinearMap.ext fun _ ↦
    eq_zero_of_isZero (T := 𝟭 _) hX _⟩

section

variable {T T' D : Type*} [Category* T] [HasZeroObject T] [HasShift T ℤ] [Preadditive T]
  [∀ n : ℤ, (shiftFunctor T n).Additive] [Pretriangulated T] [Category* T'] [HasZeroObject T']
  [HasShift T' ℤ] [Preadditive T'] [∀ n : ℤ, (shiftFunctor T' n).Additive] [Pretriangulated T']
  [Category* D] [Abelian D]

section

variable (ι : T ⥤ T') [ι.CommShift ℤ] [ι.IsTriangulated] {Δ : Triangle T} (hΔ : Δ ∈ distTriang T)

include hΔ

theorem isZero_obj_of_distTriang (H : T' ⥤ D) [H.IsHomological]
    (h₁ : IsZero (H.obj (ι.obj Δ.obj₁))) (h₃ : IsZero (H.obj (ι.obj Δ.obj₃))) :
    IsZero (H.obj (ι.obj Δ.obj₂)) :=
  ((ι ⋙ H).map_distinguished_exact Δ hΔ).isZero_of_both_zeros (h₁.eq_of_src _ _) (h₃.eq_of_tgt _ _)

theorem isZero_obj_shift_of_distTriang (H : T' ⥤ D) [H.IsHomological]
    (h₁ : IsZero (H.obj (ι.obj (Δ.obj₁⟦(1 : ℤ)⟧))))
    (h₃ : IsZero (H.obj (ι.obj (Δ.obj₃⟦(1 : ℤ)⟧)))) : IsZero (H.obj (ι.obj (Δ.obj₂⟦(1 : ℤ)⟧))) :=
  isZero_obj_of_distTriang ι (Triangle.shift_distinguished Δ hΔ 1) H h₁ h₃

theorem isKilledBy_obj_of_distTriang {K : Type} [Field K]
    (H : T' ⥤ Rep.{1} K (Multiplicative ℕ × Multiplicative ℕ)) [H.IsHomological] {a : Set K}
    (h₁ : IsKilledBy a (H.obj (ι.obj Δ.obj₁))) (h₃ : IsKilledBy a (H.obj (ι.obj Δ.obj₃))) :
    IsKilledBy a (H.obj (ι.obj Δ.obj₂)) :=
  .of_exact ((ι ⋙ H).map_distinguished_exact Δ hΔ) h₁ h₃

end

variable {X X' M A A' C : T} {f : X ⟶ X'} {p : X' ⟶ C} {q : C ⟶ X⟦(1 : ℤ)⟧}
  (hf : Triangle.mk f p q ∈ distTriang T) {a : X ⟶ M} {b : M ⟶ A} {c : A ⟶ X⟦(1 : ℤ)⟧}
  (ha : Triangle.mk a b c ∈ distTriang T) {a' : X' ⟶ M} {b' : M ⟶ A'} {c' : A' ⟶ X'⟦(1 : ℤ)⟧}
  (ha' : Triangle.mk a' b' c' ∈ distTriang T) (h : f ≫ a' = a)

include hf

theorem isZero_obj_of_cone (ι : T ⥤ T') [ι.CommShift ℤ] [ι.IsTriangulated] (H : T' ⥤ D)
    [H.IsHomological] (h₁ : IsZero (H.obj (ι.obj X')))
    (h₂ : IsZero (H.obj (ι.obj (X⟦(1 : ℤ)⟧)))) : IsZero (H.obj (ι.obj C)) :=
  isZero_obj_of_distTriang ι (rot_of_distTriang _ hf) H h₁ h₂

theorem isKilledBy_obj_of_cone (ι : T ⥤ T') [ι.CommShift ℤ] [ι.IsTriangulated] {K : Type} [Field K]
    (H : T' ⥤ Rep.{1} K (Multiplicative ℕ × Multiplicative ℕ)) [H.IsHomological] {a : Set K}
    (h₁ : IsKilledBy a (H.obj (ι.obj X'))) (h₂ : IsZero (H.obj (ι.obj (X⟦(1 : ℤ)⟧)))) :
    IsKilledBy a (H.obj (ι.obj C)) :=
  isKilledBy_obj_of_distTriang ι (rot_of_distTriang _ hf) H h₁ (.of_isZero h₂)

include ha ha' h

/-- The cone of a map `X ⟶ X'` over `M` has a map to the cone of `X ⟶ M`. It is a monomorphism in
the cohomology if the cone of `X' ⟶ M` has no cohomology in the previous degree. -/
theorem exists_mono_map (H : T ⥤ D) [H.IsHomological] (h₀ : IsZero (H.obj (A'⟦(-1 : ℤ)⟧))) :
    ∃ g : C ⟶ A, Mono (H.map g) := by
  replace h : f ≫ a' = 𝟙 X ≫ a := h.trans (Category.id_comp a).symm
  obtain ⟨g, hp, hq⟩ := complete_distinguished_triangle_morphism _ _ hf ha (𝟙 X) a' h
  have h₁ : Mono (H.map a') :=
    (H.map_distinguished_exact _ (inv_rot_of_distTriang _ ha')).mono_g (h₀.eq_of_src _ _)
  have hH {X Y Y' Z : T} {u : X ⟶ Y} {v : Y ⟶ Z} {u' : X ⟶ Y'} {v' : Y' ⟶ Z}
      (h : u ≫ v = u' ≫ v') : H.map u ≫ H.map v = H.map u' ≫ H.map v' := by
    rw [← H.map_comp, h, H.map_comp]
  exact ⟨g, Abelian.mono_of_epi_of_mono_of_mono' (R₁ := mk₃ (H.map f) (H.map p) (H.map q))
    (R₂ := mk₃ (H.map a) (H.map b) (H.map c)) (homMk₃ (H.map (𝟙 X)) (H.map a') (H.map g)
      (H.map ((𝟙 X)⟦(1 : ℤ)⟧' )) (hH h) (hH hp) (hH hq))
    ((H.map_comp _ _).symm.trans
      ((congrArg H.map (comp_distTriang_mor_zero₁₂ _ hf)).trans (H.map_zero _ _)))
    (H.map_distinguished_exact _ (rot_of_distTriang _ hf)).exact_toComposableArrows
    (H.map_distinguished_exact _ ha).exact_toComposableArrows
    (inferInstanceAs (Epi (H.map (𝟙 X)))) h₁ (inferInstanceAs (Mono (H.map ((𝟙 X)⟦(1 : ℤ)⟧' ))))⟩

/-- Let the cone agree with its sections with support. Then it has no cohomology in the degrees
where the other cones have none with support. -/
theorem isZero_obj_of_support (ι : T ⥤ T') [ι.CommShift ℤ] [ι.IsTriangulated] {S : T' ⥤ T'}
    (ε : S ⟶ 𝟭 T') [IsIso (ε.app (ι.obj C))] (H : T' ⥤ D) [(S ⋙ H).IsHomological]
    (hA' : IsZero ((S ⋙ H).obj (ι.obj (A'⟦(-1 : ℤ)⟧)))) (hA : IsZero ((S ⋙ H).obj (ι.obj A))) :
    IsZero (H.obj (ι.obj C)) := by
  obtain ⟨g, _⟩ := exists_mono_map hf ha ha' h (ι ⋙ S ⋙ H) hA'
  exact (IsZero.of_mono ((ι ⋙ S ⋙ H).map g) hA).of_iso (H.mapIso (asIso (ε.app (ι.obj C))).symm)

end

open QuotientStack Weil

variable {k : Type} [Field k] [Fintype k] {S : QuotientStack k} [S.IsAlgebraic] {F : Type} [Field F]
  [Algebra k F] [IsAlgClosure k F] {ℓ : ℕ} [Fact ℓ.Prime] [NeZero (ℓ : k)]
  {E : IntermediateField ℚ_[ℓ] (AlgebraicClosure ℚ_[ℓ])} [FiniteDimensional ℚ_[ℓ] E]

/-- The stalks of the complex `X` at the point `P` vanish in degrees larger than `e`, and in degree
`j` they have weights at most `v + j`. -/
structure HasStalkBounds (P : GeometricPoint S F) (e v : ℤ) (X : RationalComplex S F E) : Prop where
  isZero {r : ℕ} (φ : frobeniusPoint^[r] P.toPoint ≅ P.toPoint) {j : ℤ} (hj : e < j) :
    IsZero ((largeCohomology φ j).obj ((toLarge S F E).obj X))
  isZero_shift {r : ℕ} (φ : frobeniusPoint^[r] P.toPoint ≅ P.toPoint) {j : ℤ} (hj : e ≤ j) :
    IsZero ((largeCohomology φ j).obj ((toLarge S F E).obj (X⟦(1 : ℤ)⟧)))
  isKilledBy {r : ℕ} (φ : frobeniusPoint^[r] P.toPoint ≅ P.toPoint) (hr : r ≠ 0) (j : ℤ) :
    IsKilledBy {α | ∃ u ≤ v + j, IsWeilNumber (Nat.card k ^ r) u α}
      ((largeCohomology φ j).obj ((toLarge S F E).obj X))

variable {P : GeometricPoint S F} {e v : ℤ}

theorem HasStalkBounds.of_distTriang {T : Triangle (RationalComplex S F E)} (hT : T ∈ distTriang _)
    (h₁ : HasStalkBounds P e v T.obj₁) (h₃ : HasStalkBounds P e v T.obj₃) :
    HasStalkBounds P e v T.obj₂ where
  isZero φ j hj := isZero_obj_of_distTriang (toLarge S F E) hT (largeCohomology φ j)
    (h₁.isZero φ hj) (h₃.isZero φ hj)
  isZero_shift φ j hj := isZero_obj_shift_of_distTriang (toLarge S F E) hT (largeCohomology φ j)
    (h₁.isZero_shift φ hj) (h₃.isZero_shift φ hj)
  isKilledBy φ hr j := isKilledBy_obj_of_distTriang (toLarge S F E) hT (largeCohomology φ j)
    (h₁.isKilledBy φ hr j) (h₃.isKilledBy φ hr j)

variable {X X' M A A' C : RationalComplex S F E} {f : X ⟶ X'} {p : X' ⟶ C} {q : C ⟶ X⟦(1 : ℤ)⟧}
  (hf : Triangle.mk f p q ∈ distTriang _) {a : X ⟶ M} {b : M ⟶ A} {c : A ⟶ X⟦(1 : ℤ)⟧}
  (ha : Triangle.mk a b c ∈ distTriang _) {a' : X' ⟶ M} {b' : M ⟶ A'} {c' : A' ⟶ X'⟦(1 : ℤ)⟧}
  (ha' : Triangle.mk a' b' c' ∈ distTriang _) (h : f ≫ a' = a)

include hf

/-- The weights of the stalks of the cone in the highest degree. -/
theorem isKilledBy_of_distTriang (hX : HasStalkBounds P e v X) (hX' : HasStalkBounds P e v X')
    {r : ℕ} (φ : frobeniusPoint^[r] P.toPoint ≅ P.toPoint) (hr : r ≠ 0) :
    IsKilledBy {α | ∃ u ≤ v + e, IsWeilNumber (Nat.card k ^ r) u α}
      ((largeCohomology φ e).obj ((toLarge S F E).obj C)) :=
  isKilledBy_obj_of_cone hf (toLarge S F E) (largeCohomology φ e) (hX'.isKilledBy φ hr e)
    (hX.isZero_shift φ le_rfl)

include ha ha' h

/-- At a point outside an open part on which the cone is zero, its stalks vanish in all degrees
except one. -/
theorem isZero_largeCohomology_of_distTriang {U : OpenPart S}
    (hU : IsZero ((largeOpen E U).obj ((toLarge S F E).obj C))) (hX : HasStalkBounds P e v X)
    (hX' : HasStalkBounds P e v X') {r : ℕ} (φ : frobeniusPoint^[r] P.toPoint ≅ P.toPoint) {j : ℤ}
    (hA' : j ≤ e → IsZero ((largeSupport E U ⋙ largeCohomology φ j).obj
      ((toLarge S F E).obj (A'⟦(-1 : ℤ)⟧))))
    (hA : j < e → IsZero ((largeSupport E U ⋙ largeCohomology φ j).obj ((toLarge S F E).obj A)))
    (hj : j ≠ e) : IsZero ((largeCohomology φ j).obj ((toLarge S F E).obj C)) := by
  obtain hj | hj := hj.lt_or_gt
  · obtain ⟨ε, hε⟩ := exists_support_natTrans (F := F) (E := E) U
    have := hε _ hU
    exact isZero_obj_of_support hf ha ha' h (toLarge S F E) ε _ (hA' hj.le) (hA hj)
  · exact isZero_obj_of_cone hf (toLarge S F E) (largeCohomology φ j) (hX'.isZero φ hj)
      (hX.isZero_shift φ hj.le)

end WebsterWilliamson
