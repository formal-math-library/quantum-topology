/-
Adjunctions between exact functors, tested on coherent sheaves that cover all others.
-/
import Canon.Lemmas.AlgebraicGeometry.EquivariantSheaf.AdjointKernels
import Canon.Lemmas.StatementNotions.EquivariantSheaf.KernelAdjoints.Cover

/-!
# Adjunctions tested on a covering class of coherent sheaves

Let two exact functors in opposite directions come with transformations `𝟭 ⟶ R F` and `F R ⟶ 𝟭`,
the second split after `F` and after `R`, and let the cone of the first be the identity twisted and
two degrees up.  At an object whose image lies in two neighbouring degrees the two composites are
then invertible for reasons of degree.  If such objects cover all coherent sheaves, `F` is left
adjoint to `R`, with the second as counit.  The same holds with the arrows reversed.

## Main results

* `FurtherTheory.EquivariantSheaf.exists_adjunction_counit_eq`
* `FurtherTheory.EquivariantSheaf.exists_adjunction_unit_eq`
-/

open CategoryTheory Limits Pretriangulated AlgebraicGeometry GradedRingDiagram

open DerivedCategory (homologyFunctor singleFunctor)

noncomputable section

namespace FurtherTheory.EquivariantSheaf

variable {P Q : Type} [Preorder P] [Preorder Q] {X : GradedRingDiagram P}
  {Y : GradedRingDiagram Q}

section Triangles

variable {C : Type*} [Category* C] [HasShift C ℤ] [HasZeroObject C] [Preadditive C]
  [∀ k : ℤ, (shiftFunctor C k).Additive] [Pretriangulated C] {K L M K' L' M' : C} {f : K ⟶ L}
  {g : L ⟶ M} {h : M ⟶ K⟦(1 : ℤ)⟧}

/-- A triangle with its first map moved along isomorphisms. -/
theorem exists_distTriang_conj_mor₁ (hT : Triangle.mk f g h ∈ distTriang C) (a : K ≅ K')
    (b : L ≅ L') : ∃ g' h', Triangle.mk (Z := M) (a.inv ≫ f ≫ b.hom) g' h' ∈ distTriang C := by
  have h₁ : (a.inv ≫ f ≫ b.hom) ≫ b.inv = a.inv ≫ f := by simp
  have h₂ : (b.inv ≫ g) ≫ 𝟙 M = b.inv ≫ g := by simp
  have h₃ : (h ≫ (shiftFunctor C (1 : ℤ)).map a.hom) ≫ (shiftFunctor C (1 : ℤ)).map a.inv =
      𝟙 M ≫ h := by simp [← Functor.map_comp]
  exact ⟨_, _, isomorphic_distinguished _ hT _
    (Triangle.isoMk _ _ a.symm b.symm (Iso.refl _) h₁ h₂ h₃)⟩

/-- A triangle with its second map moved along isomorphisms. -/
theorem exists_distTriang_conj_mor₂ (hT : Triangle.mk f g h ∈ distTriang C) (b : L ≅ L')
    (c : M ≅ M') : ∃ f' h', Triangle.mk (X := K) f' (b.inv ≫ g ≫ c.hom) h' ∈ distTriang C := by
  have h₁ : (f ≫ b.hom) ≫ b.inv = 𝟙 K ≫ f := by simp
  have h₂ : (b.inv ≫ g ≫ c.hom) ≫ c.inv = b.inv ≫ g := by simp
  have h₃ : (c.inv ≫ h) ≫ (𝟙 K)⟦(1 : ℤ)⟧' = c.inv ≫ h := by simp
  exact ⟨_, _, isomorphic_distinguished _ hT _
    (Triangle.isoMk _ _ (Iso.refl _) b.symm c.symm h₁ h₂ h₃)⟩

end Triangles

/-- The cohomology lies in two neighbouring degrees. -/
def InTwoDegrees (A : DerivedCategory X.Modules) : Prop :=
  ∃ a : ℤ, ∀ j, j < a ∨ a + 1 < j → IsZero ((homologyFunctor X.Modules j).obj A)

/-- An endomorphism over a map whose cone is the object, twisted and two degrees up. -/
theorem isIso_comp_of_isSplitEpi {A B C : DerivedCategory X.Modules} (hA : isBoundedCoherent X A)
    (h : InTwoDegrees A) {f : A ⟶ B} {g : B ⟶ C} {δ : C ⟶ A⟦(1 : ℤ)⟧}
    (hT : Triangle.mk f g δ ∈ distTriang _) {c : ℤ} (e : C ≅ ((X.derivedTwist c).obj A)⟦(-2 : ℤ)⟧)
    {p : B ⟶ A} (hp : IsSplitEpi p) : IsIso (f ≫ p) := by
  obtain ⟨a, ha⟩ := h
  refine isIso_of_epi_or_isSplitMono_homology hA _ fun j => Or.inl ?_
  by_cases hj : j < a ∨ a + 1 < j
  · exact ⟨fun _ _ _ => (ha j hj).eq_of_src _ _⟩
  have hz : IsZero ((homologyFunctor X.Modules j).obj C) :=
    (isZero_homology_twist_shift c (-2) j (j - 2) (by omega) (ha _ (by omega))).of_iso
      ((homologyFunctor X.Modules j).mapIso e)
  have := (DerivedCategory.HomologySequence.epi_homologyMap_mor₁_iff _ hT j).2 (hz.eq_of_tgt _ _)
  rw [Functor.map_comp]
  exact epi_comp' this inferInstance

/-- An endomorphism through a map whose fibre is the object, twisted and two degrees down. -/
theorem isIso_comp_of_isSplitMono {A B C : DerivedCategory X.Modules} (hA : isBoundedCoherent X A)
    (h : InTwoDegrees A) {k : C ⟶ B} {g : B ⟶ A} {δ : A ⟶ C⟦(1 : ℤ)⟧}
    (hT : Triangle.mk k g δ ∈ distTriang _) {c : ℤ} (e : C ≅ ((X.derivedTwist c).obj A)⟦(2 : ℤ)⟧)
    {s : A ⟶ B} (hs : IsSplitMono s) : IsIso (s ≫ g) := by
  obtain ⟨a, ha⟩ := h
  refine isIso_of_epi_or_isSplitMono_homology hA _ fun j => ?_
  by_cases hj : j < a ∨ a + 1 < j
  · exact Or.inl ⟨fun _ _ _ => (ha j hj).eq_of_src _ _⟩
  have hz (i : ℤ) (hi : j ≤ i) : IsZero ((homologyFunctor X.Modules i).obj C) :=
    (isZero_homology_twist_shift c 2 i (i + 2) (by omega) (ha _ (by omega))).of_iso
      ((homologyFunctor X.Modules i).mapIso e)
  have he := (DerivedCategory.HomologySequence.epi_homologyMap_mor₂_iff _ hT j (j + 1) rfl).2
    ((hz (j + 1) (by omega)).eq_of_tgt _ _)
  have hm := (DerivedCategory.HomologySequence.mono_homologyMap_mor₂_iff _ hT j).2
    ((hz j le_rfl).eq_of_src _ _)
  have : IsIso ((homologyFunctor X.Modules j).map g) := @isIso_of_mono_of_epi _ _ _ _ _ _ hm he
  rw [Functor.map_comp]
  exact Or.inr inferInstance

variable (F : DerivedCategory X.Modules ⥤ DerivedCategory Y.Modules)

/-- A functor raises the degrees of coherent sheaves by a bounded amount, and every coherent sheaf
is a quotient of one that it sends, in every degree, to two neighbouring degrees. -/
structure HasTwoDegreeCovers : Prop where
  exists_bound : ∃ b : ℤ, ∀ M, IsCoherent M → ∀ n j : ℤ, n + b < j →
    IsZero ((homologyFunctor Y.Modules j).obj (F.obj ((singleFunctor X.Modules n).obj M)))
  exists_cover : ∀ M : X.Modules, IsCoherent M → ∃ (L : X.Modules) (f : L ⟶ M),
    IsCoherent L ∧ Epi f ∧ ∀ n : ℤ, InTwoDegrees (F.obj ((singleFunctor X.Modules n).obj L))

variable [IsNoetherianFlat X] {F} [F.CommShift ℤ] [F.IsTriangulated]
  (hF : ∀ A, isBoundedCoherent X A → isBoundedCoherent Y (F.obj A))

include hF in
/-- A transformation is invertible if it is so where the functor has two neighbouring degrees. -/
theorem HasTwoDegreeCovers.isIso_app (h : HasTwoDegreeCovers F)
    (t : (isBoundedCoherent X).ι ⋙ F ⟶ (isBoundedCoherent X).ι ⋙ F)
    (ht : ∀ A, InTwoDegrees (F.obj A.obj) → IsIso (t.app A)) (A : BoundedCoherentDerived X) :
    IsIso (t.app A) := by
  obtain ⟨b, hb⟩ := h.exists_bound
  refine isIso_app_of_cover hF t b hb (fun M hM => ?_) A
  obtain ⟨L, f, hL, hf, h⟩ := h.exists_cover M hM
  exact ⟨L, hL, f, hf, fun n => ht _ (h n)⟩

variable [IsNoetherianFlat Y] {R : DerivedCategory Y.Modules ⥤ DerivedCategory X.Modules}
  [R.CommShift ℤ] [R.IsTriangulated]
  (hR : ∀ B, isBoundedCoherent Y B → isBoundedCoherent X (R.obj B))

/-- A transformation of functors to bounded coherent objects, in that category. -/
abbrev toBoundedCoherent {C : Type*} [Category C] {F G : C ⥤ BoundedCoherentDerived X}
    (t : F ⋙ (isBoundedCoherent X).ι ⟶ G ⋙ (isBoundedCoherent X).ι) : F ⟶ G :=
  ((isBoundedCoherent X).fullyFaithfulι.whiskeringRight _).preimage t

/-- **A right adjoint**, from transformations both ways. -/
theorem exists_adjunction_counit_eq (h₁ : HasTwoDegreeCovers F) (h₂ : HasTwoDegreeCovers R)
    (η : (isBoundedCoherent X).ι ⟶ (isBoundedCoherent X).ι ⋙ F ⋙ R)
    (ε : (isBoundedCoherent Y).ι ⋙ R ⋙ F ⟶ (isBoundedCoherent Y).ι) (c : ℤ)
    (hc : ∀ A, Nonempty (F.obj ((X.derivedTwist c).obj A) ≅ (Y.derivedTwist c).obj (F.obj A)))
    (hη : ∀ A : BoundedCoherentDerived X, ∃ (C : _) (g : R.obj (F.obj A.obj) ⟶ C)
      (δ : C ⟶ A.obj⟦(1 : ℤ)⟧), Triangle.mk (X := A.obj) (η.app A) g δ ∈ distTriang _ ∧
        Nonempty (C ≅ ((X.derivedTwist c).obj A.obj)⟦(-2 : ℤ)⟧))
    (hε₁ : ∀ A : BoundedCoherentDerived X, IsSplitEpi (ε.app ⟨F.obj A.obj, hF _ A.property⟩))
    (hε₂ : ∀ B, IsSplitEpi (R.map (ε.app B))) :
    ∃ adj : boundedCoherentRestrict F hF ⊣ boundedCoherentRestrict R hR,
      ∀ B, (adj.counit.app B).hom = ε.app B := by
  let F' := boundedCoherentRestrict F hF
  let R' := boundedCoherentRestrict R hR
  let η' : 𝟭 _ ⟶ F' ⋙ R' := toBoundedCoherent η
  let ε' : R' ⋙ F' ⟶ 𝟭 _ := toBoundedCoherent ε
  let t₁ : (isBoundedCoherent X).ι ⋙ F ⟶ (isBoundedCoherent X).ι ⋙ F :=
    Functor.whiskerRight (Functor.whiskerRight η' F' ≫ Functor.whiskerLeft F' ε')
      (isBoundedCoherent Y).ι
  let t₂ : (isBoundedCoherent Y).ι ⋙ R ⟶ (isBoundedCoherent Y).ι ⋙ R :=
    Functor.whiskerRight (Functor.whiskerLeft R' η' ≫ Functor.whiskerRight ε' R')
      (isBoundedCoherent X).ι
  have z₁ : ∀ A, IsIso (t₁.app A) := h₁.isIso_app hF t₁ fun A hA => by
    obtain ⟨C, g, δ, hT, ⟨i⟩⟩ := hη A
    obtain ⟨e⟩ := hc A.obj
    exact isIso_comp_of_isSplitEpi (hF _ A.property) hA (F.map_distinguished _ hT)
      (F.mapIso i ≪≫ (F.commShiftIso (-2 : ℤ)).app _ ≪≫ (shiftFunctor _ (-2 : ℤ)).mapIso e)
      (hε₁ A)
  have z₂ : ∀ B, IsIso (t₂.app B) := h₂.isIso_app hR t₂ fun B hB => by
    obtain ⟨C, g, δ, hT, ⟨i⟩⟩ := hη (R'.obj B)
    exact isIso_comp_of_isSplitEpi (hR _ B.property) hB hT i (hε₂ B)
  refine ⟨Adjunction.ofIsIsoZigzags η' ε'
    (fun A => @isIso_of_reflects_iso _ _ _ _ _ _ _ (isBoundedCoherent Y).ι (z₁ A) _)
    (fun B => @isIso_of_reflects_iso _ _ _ _ _ _ _ (isBoundedCoherent X).ι (z₂ B) _), fun B => ?_⟩
  rw [Adjunction.ofIsIsoZigzags_counit]
  rfl

/-- **A left adjoint**, from transformations both ways. -/
theorem exists_adjunction_unit_eq (h₁ : HasTwoDegreeCovers F) (h₂ : HasTwoDegreeCovers R)
    (η : (isBoundedCoherent Y).ι ⟶ (isBoundedCoherent Y).ι ⋙ R ⋙ F)
    (ε : (isBoundedCoherent X).ι ⋙ F ⋙ R ⟶ (isBoundedCoherent X).ι) (c : ℤ)
    (hc : ∀ A, Nonempty (F.obj ((X.derivedTwist c).obj A) ≅ (Y.derivedTwist c).obj (F.obj A)))
    (hε : ∀ A : BoundedCoherentDerived X, ∃ (C : _) (k : C ⟶ R.obj (F.obj A.obj))
      (δ : A.obj ⟶ C⟦(1 : ℤ)⟧), Triangle.mk (Z := A.obj) k (ε.app A) δ ∈ distTriang _ ∧
        Nonempty (C ≅ ((X.derivedTwist c).obj A.obj)⟦(2 : ℤ)⟧))
    (hη₁ : ∀ A : BoundedCoherentDerived X, IsSplitMono (η.app ⟨F.obj A.obj, hF _ A.property⟩))
    (hη₂ : ∀ B, IsSplitMono (R.map (η.app B))) :
    ∃ adj : boundedCoherentRestrict R hR ⊣ boundedCoherentRestrict F hF,
      ∀ B, (adj.unit.app B).hom = η.app B := by
  let F' := boundedCoherentRestrict F hF
  let R' := boundedCoherentRestrict R hR
  let η' : 𝟭 _ ⟶ R' ⋙ F' := toBoundedCoherent η
  let ε' : F' ⋙ R' ⟶ 𝟭 _ := toBoundedCoherent ε
  let t₁ : (isBoundedCoherent X).ι ⋙ F ⟶ (isBoundedCoherent X).ι ⋙ F :=
    Functor.whiskerRight (Functor.whiskerLeft F' η' ≫ Functor.whiskerRight ε' F')
      (isBoundedCoherent Y).ι
  let t₂ : (isBoundedCoherent Y).ι ⋙ R ⟶ (isBoundedCoherent Y).ι ⋙ R :=
    Functor.whiskerRight (Functor.whiskerRight η' R' ≫ Functor.whiskerLeft R' ε')
      (isBoundedCoherent X).ι
  have z₁ : ∀ A, IsIso (t₁.app A) := h₁.isIso_app hF t₁ fun A hA => by
    obtain ⟨C, k, δ, hT, ⟨i⟩⟩ := hε A
    obtain ⟨e⟩ := hc A.obj
    exact isIso_comp_of_isSplitMono (hF _ A.property) hA (F.map_distinguished _ hT)
      (F.mapIso i ≪≫ (F.commShiftIso (2 : ℤ)).app _ ≪≫ (shiftFunctor _ (2 : ℤ)).mapIso e)
      (hη₁ A)
  have z₂ : ∀ B, IsIso (t₂.app B) := h₂.isIso_app hR t₂ fun B hB => by
    obtain ⟨C, k, δ, hT, ⟨i⟩⟩ := hε (R'.obj B)
    exact isIso_comp_of_isSplitMono (hR _ B.property) hB hT i (hη₂ B)
  refine ⟨Adjunction.ofIsIsoZigzags' η' ε'
    (fun B => @isIso_of_reflects_iso _ _ _ _ _ _ _ (isBoundedCoherent X).ι (z₂ B) _)
    (fun A => @isIso_of_reflects_iso _ _ _ _ _ _ _ (isBoundedCoherent Y).ι (z₁ A) _), fun B => ?_⟩
  rw [Adjunction.ofIsIsoZigzags'_unit]
  rfl

section Transforms

variable {S T : DerivedCategory X.Modules ⥤ DerivedCategory X.Modules}
  {S' T' : DerivedCategory Y.Modules ⥤ DerivedCategory Y.Modules}
  (u : (isBoundedCoherent X).ι ⋙ S ≅ (isBoundedCoherent X).ι) (k : T ≅ F ⋙ R)
  (v : (isBoundedCoherent Y).ι ⋙ S' ≅ (isBoundedCoherent Y).ι) (k' : T' ≅ R ⋙ F) {c : ℤ}

include u k in
/-- **A right adjoint**, if functors isomorphic to the identities and to the composites are joined
by transformations. -/
theorem exists_adjunction_counit_eq' (h₁ : HasTwoDegreeCovers F) (h₂ : HasTwoDegreeCovers R)
    (hc : ∀ A, Nonempty (F.obj ((X.derivedTwist c).obj A) ≅ (Y.derivedTwist c).obj (F.obj A)))
    (η : S ⟶ T) (ε : T' ⟶ S')
    (hη : ∀ A, isBoundedCoherent X A → ∃ (C : _) (g : T.obj A ⟶ C) (δ : C ⟶ (S.obj A)⟦(1 : ℤ)⟧),
      Triangle.mk (η.app A) g δ ∈ distTriang _ ∧
        Nonempty (C ≅ ((X.derivedTwist c).obj A)⟦(-2 : ℤ)⟧))
    (hε₁ : ∀ A, IsSplitEpi (ε.app (F.obj A))) (hε₂ : ∀ B, IsSplitEpi (R.map (ε.app B))) :
    ∃ adj : boundedCoherentRestrict F hF ⊣ boundedCoherentRestrict R hR,
      ∀ B, (adj.counit.app B).hom = k'.inv.app B.obj ≫ ε.app B.obj ≫ v.hom.app B := by
  refine exists_adjunction_counit_eq hF hR h₁ h₂
    (u.inv ≫ Functor.whiskerLeft (isBoundedCoherent X).ι η ≫
      Functor.whiskerLeft (isBoundedCoherent X).ι k.hom)
    (Functor.whiskerLeft (isBoundedCoherent Y).ι k'.inv ≫
      Functor.whiskerLeft (isBoundedCoherent Y).ι ε ≫ v.hom) c hc (fun A => ?_) (fun A => ?_)
    (fun B => ?_)
  · obtain ⟨C, g, δ, hT, i⟩ := hη A.obj A.property
    obtain ⟨g', δ', h⟩ := exists_distTriang_conj_mor₁ hT (K' := A.obj) (L' := R.obj (F.obj A.obj))
      (u.app A) (k.app A.obj)
    exact ⟨C, g', δ', h, i⟩
  · exact isSplitEpi_comp_comp (k'.inv.app (F.obj A.obj)) (hε₁ A.obj)
      (v.hom.app ⟨F.obj A.obj, hF _ A.property⟩)
  · have h : R.map (k'.inv.app B.obj ≫ ε.app B.obj ≫ v.hom.app B) =
      R.map (k'.inv.app B.obj) ≫ R.map (ε.app B.obj) ≫ R.map (v.hom.app B) := by simp
    exact h ▸ isSplitEpi_comp_comp (R.map (k'.inv.app B.obj)) (hε₂ B.obj) (R.map (v.hom.app B))

include u k in
/-- **A left adjoint**, if functors isomorphic to the identities and to the composites are joined by
transformations. -/
theorem exists_adjunction_unit_eq' (h₁ : HasTwoDegreeCovers F) (h₂ : HasTwoDegreeCovers R)
    (hc : ∀ A, Nonempty (F.obj ((X.derivedTwist c).obj A) ≅ (Y.derivedTwist c).obj (F.obj A)))
    (ε : T ⟶ S) (η : S' ⟶ T')
    (hε : ∀ A, isBoundedCoherent X A → ∃ (C : _) (g : C ⟶ T.obj A) (δ : S.obj A ⟶ C⟦(1 : ℤ)⟧),
      Triangle.mk g (ε.app A) δ ∈ distTriang _ ∧
        Nonempty (C ≅ ((X.derivedTwist c).obj A)⟦(2 : ℤ)⟧))
    (hη₁ : ∀ A, IsSplitMono (η.app (F.obj A))) (hη₂ : ∀ B, IsSplitMono (R.map (η.app B))) :
    ∃ adj : boundedCoherentRestrict R hR ⊣ boundedCoherentRestrict F hF,
      ∀ B, (adj.unit.app B).hom = v.inv.app B ≫ η.app B.obj ≫ k'.hom.app B.obj := by
  refine exists_adjunction_unit_eq hF hR h₁ h₂
    (v.inv ≫ Functor.whiskerLeft (isBoundedCoherent Y).ι η ≫
      Functor.whiskerLeft (isBoundedCoherent Y).ι k'.hom)
    (Functor.whiskerLeft (isBoundedCoherent X).ι k.inv ≫
      Functor.whiskerLeft (isBoundedCoherent X).ι ε ≫ u.hom) c hc (fun A => ?_) (fun A => ?_)
    (fun B => ?_)
  · obtain ⟨C, g, δ, hT, i⟩ := hε A.obj A.property
    obtain ⟨g', δ', h⟩ := exists_distTriang_conj_mor₂ hT (M' := A.obj) (L' := R.obj (F.obj A.obj))
      (k.app A.obj) (u.app A)
    exact ⟨C, g', δ', h, i⟩
  · exact isSplitMono_comp_comp (v.inv.app ⟨F.obj A.obj, hF _ A.property⟩) (hη₁ A.obj)
      (k'.hom.app (F.obj A.obj))
  · have h : R.map (v.inv.app B ≫ η.app B.obj ≫ k'.hom.app B.obj) =
      R.map (v.inv.app B) ≫ R.map (η.app B.obj) ≫ R.map (k'.hom.app B.obj) := by simp
    exact h ▸ isSplitMono_comp_comp (R.map (v.inv.app B)) (hη₂ B.obj) (R.map (k'.hom.app B.obj))

end Transforms

end FurtherTheory.EquivariantSheaf
