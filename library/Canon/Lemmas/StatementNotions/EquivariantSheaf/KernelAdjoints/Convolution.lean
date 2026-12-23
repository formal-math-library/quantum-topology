/-
Adjoint functors of convolution from maps of kernels.
-/
import Canon.AlgebraicGeometry.EquivariantSheaf.Exactness
import Canon.Lemmas.AlgebraicGeometry.EquivariantSheaf.ConvolutionShiftTwist
import Canon.Lemmas.AlgebraicGeometry.EquivariantSheaf.KernelComposition
import Canon.Lemmas.StatementNotions.EquivariantSheaf.KernelAdjoints.Criterion

/-!
# Adjoint functors of convolution

Convolution with two kernels in turn is convolution with their composite, naturally in both.  Let a
map of kernels from the diagonal to the composite of `G` and `Q` have a twisted diagonal two degrees
up as its cone, and let a map from the other composite to the diagonal split on either side.  Then
convolution with `Q` is right adjoint to convolution with `G`, on kernels from any `X`, and the
cones of the counit are convolutions with the cone of the map to the diagonal.

## Main definitions and results

* `FurtherTheory.EquivariantSheaf.convolutionCompIso`
* `FurtherTheory.EquivariantSheaf.exists_adjunction_convolution_counit`
* `FurtherTheory.EquivariantSheaf.exists_adjunction_convolution_unit`
-/

open CategoryTheory Limits Pretriangulated AlgebraicGeometry GradedRingDiagram

noncomputable section

namespace FurtherTheory.EquivariantSheaf

/-- A map isomorphic to a split epimorphism is one. -/
theorem isSplitEpi_of_comp_hom_eq {C : Type*} [Category C] {V V' W W' : C} {f : V ⟶ W}
    {g : V' ⟶ W'} (e : V ≅ V') (i : W ≅ W') (h : f ≫ i.hom = e.hom ≫ g) (hg : IsSplitEpi g) :
    IsSplitEpi f := by
  rw [(Iso.eq_comp_inv i).2 h, Category.assoc]
  exact isSplitEpi_comp_comp _ hg _

/-- A map isomorphic to a split monomorphism is one. -/
theorem isSplitMono_of_comp_hom_eq {C : Type*} [Category C] {V V' W W' : C} {f : V ⟶ W}
    {g : V' ⟶ W'} (e : V ≅ V') (i : W ≅ W') (h : f ≫ i.hom = e.hom ≫ g) (hg : IsSplitMono g) :
    IsSplitMono f := by
  rw [(Iso.eq_comp_inv i).2 h, Category.assoc]
  exact isSplitMono_comp_comp _ hg _

section Composition

variable {κ : Type} [LinearOrder κ] [Fintype κ] [Nonempty κ] {μ : Type} [LinearOrder μ]
  [Fintype μ] [Nonempty μ] {P S : Type} [Preorder P] [Preorder S] (X : GradedRingDiagram P)
  {Y : GradedRingDiagram {t : Finset κ // t.Nonempty}}
  {Z : GradedRingDiagram {u : Finset μ // u.Nonempty}} {U : GradedRingDiagram S}

/-- Convolution with two kernels in turn is convolution with their composite. -/
def convolutionCompIso (R : DerivedCategory (Z.prod U).Modules)
    (Q : DerivedCategory (Y.prod Z).Modules) :
    (convolution X Y Z).obj Q ⋙ (convolution X Z U).obj R ≅
      (convolution X Y U).obj (((convolution Y Z U).obj R).obj Q) :=
  NatIso.ofComponents (convolutionObjAssocIso X Y Z U R Q) fun f => by
    have h := (convolutionAssocNatIso X Y Z U).hom.naturality
      (CategoryTheory.Prod.mkHom (𝟙 R) (CategoryTheory.Prod.mkHom (𝟙 Q) f))
    simpa [convolutionObjAssocIso] using h

theorem convolutionCompIso_naturality_left {R R' : DerivedCategory (Z.prod U).Modules} (r : R ⟶ R')
    (Q : DerivedCategory (Y.prod Z).Modules) (A : DerivedCategory (X.prod Y).Modules) :
    ((convolution X Z U).map r).app (((convolution X Y Z).obj Q).obj A) ≫
        (convolutionCompIso X R' Q).hom.app A =
      (convolutionCompIso X R Q).hom.app A ≫
        ((convolution X Y U).map (((convolution Y Z U).map r).app Q)).app A := by
  have h := (convolutionAssocNatIso X Y Z U).hom.naturality
    (CategoryTheory.Prod.mkHom r (CategoryTheory.Prod.mkHom (𝟙 Q) (𝟙 A)))
  simpa [convolutionObjAssocIso, convolutionCompIso] using h

theorem convolutionCompIso_naturality_right (R : DerivedCategory (Z.prod U).Modules)
    {Q Q' : DerivedCategory (Y.prod Z).Modules} (q : Q ⟶ Q')
    (A : DerivedCategory (X.prod Y).Modules) :
    ((convolution X Z U).obj R).map (((convolution X Y Z).map q).app A) ≫
        (convolutionCompIso X R Q').hom.app A =
      (convolutionCompIso X R Q).hom.app A ≫
        ((convolution X Y U).map (((convolution Y Z U).obj R).map q)).app A := by
  have h := (convolutionAssocNatIso X Y Z U).hom.naturality
    (CategoryTheory.Prod.mkHom (𝟙 R) (CategoryTheory.Prod.mkHom q (𝟙 A)))
  simpa [convolutionObjAssocIso, convolutionCompIso] using h

/-- A map of kernels split before `Q` is split after convolution with `Q`. -/
theorem isSplitEpi_convolution_map_app_obj {R R' : DerivedCategory (Z.prod U).Modules} (r : R ⟶ R')
    {Q : DerivedCategory (Y.prod Z).Modules} (h : IsSplitEpi (((convolution Y Z U).map r).app Q))
    (A : DerivedCategory (X.prod Y).Modules) :
    IsSplitEpi (((convolution X Z U).map r).app (((convolution X Y Z).obj Q).obj A)) :=
  isSplitEpi_of_comp_hom_eq ((convolutionCompIso X R Q).app A) ((convolutionCompIso X R' Q).app A)
    (convolutionCompIso_naturality_left X r Q A) (inferInstanceAs
      (IsSplitEpi (((convolution X Y U).flip.obj A).map (((convolution Y Z U).map r).app Q))))

/-- A map of kernels split after `R` is split before convolution with `R`. -/
theorem isSplitEpi_convolution_obj_map_app {R : DerivedCategory (Z.prod U).Modules}
    {Q Q' : DerivedCategory (Y.prod Z).Modules} (q : Q ⟶ Q')
    (h : IsSplitEpi (((convolution Y Z U).obj R).map q)) (A : DerivedCategory (X.prod Y).Modules) :
    IsSplitEpi (((convolution X Z U).obj R).map (((convolution X Y Z).map q).app A)) :=
  isSplitEpi_of_comp_hom_eq ((convolutionCompIso X R Q).app A) ((convolutionCompIso X R Q').app A)
    (convolutionCompIso_naturality_right X R q A) (inferInstanceAs
      (IsSplitEpi (((convolution X Y U).flip.obj A).map (((convolution Y Z U).obj R).map q))))

/-- A map of kernels split before `Q` is split after convolution with `Q`. -/
theorem isSplitMono_convolution_map_app_obj {R R' : DerivedCategory (Z.prod U).Modules} (r : R ⟶ R')
    {Q : DerivedCategory (Y.prod Z).Modules} (h : IsSplitMono (((convolution Y Z U).map r).app Q))
    (A : DerivedCategory (X.prod Y).Modules) :
    IsSplitMono (((convolution X Z U).map r).app (((convolution X Y Z).obj Q).obj A)) :=
  isSplitMono_of_comp_hom_eq ((convolutionCompIso X R Q).app A) ((convolutionCompIso X R' Q).app A)
    (convolutionCompIso_naturality_left X r Q A) (inferInstanceAs
      (IsSplitMono (((convolution X Y U).flip.obj A).map (((convolution Y Z U).map r).app Q))))

/-- A map of kernels split after `R` is split before convolution with `R`. -/
theorem isSplitMono_convolution_obj_map_app {R : DerivedCategory (Z.prod U).Modules}
    {Q Q' : DerivedCategory (Y.prod Z).Modules} (q : Q ⟶ Q')
    (h : IsSplitMono (((convolution Y Z U).obj R).map q)) (A : DerivedCategory (X.prod Y).Modules) :
    IsSplitMono (((convolution X Z U).obj R).map (((convolution X Y Z).map q).app A)) :=
  isSplitMono_of_comp_hom_eq ((convolutionCompIso X R Q).app A) ((convolutionCompIso X R Q').app A)
    (convolutionCompIso_naturality_right X R q A) (inferInstanceAs
      (IsSplitMono (((convolution X Y U).flip.obj A).map (((convolution Y Z U).obj R).map q))))

end Composition

section Adjoint

variable {κ : Type} [LinearOrder κ] [Fintype κ] [Nonempty κ] {μ : Type} [LinearOrder μ]
  [Fintype μ] [Nonempty μ] {P : Type} [Preorder P] {X : GradedRingDiagram P}
  {Y : GradedRingDiagram {t : Finset κ // t.Nonempty}}
  {Z : GradedRingDiagram {u : Finset μ // u.Nonempty}}
  [IsNoetherianFlat (X.prod Y)] [IsNoetherianFlat (X.prod Z)]
  {G : DerivedCategory (Y.prod Z).Modules} {Q : DerivedCategory (Z.prod Y).Modules}
  (hG : ∀ A, isBoundedCoherent (X.prod Y) A →
    isBoundedCoherent (X.prod Z) (((convolution X Y Z).obj G).obj A))
  (hQ : ∀ B, isBoundedCoherent (X.prod Z) B →
    isBoundedCoherent (X.prod Y) (((convolution X Z Y).obj Q).obj B))
  (h₁ : HasTwoDegreeCovers ((convolution X Y Z).obj G))
  (h₂ : HasTwoDegreeCovers ((convolution X Z Y).obj Q))
  {D : DerivedCategory (Y.prod Y).Modules} {E : DerivedCategory (Z.prod Z).Modules}
  (u : (isBoundedCoherent (X.prod Y)).ι ⋙ (convolution X Y Y).obj D ≅
    (isBoundedCoherent (X.prod Y)).ι)
  (v : (isBoundedCoherent (X.prod Z)).ι ⋙ (convolution X Z Z).obj E ≅
    (isBoundedCoherent (X.prod Z)).ι) {c : ℤ}

omit [IsNoetherianFlat (X.prod Y)] in
include u in
/-- Convolution with a shifted and twisted diagonal. -/
theorem nonempty_convolution_shiftTwist_iso {s : ℤ} {A : DerivedCategory (X.prod Y).Modules}
    (hA : isBoundedCoherent (X.prod Y) A) :
    Nonempty (((convolution X Y Y).obj ((shiftTwist _ s c).obj D)).obj A ≅
      (((X.prod Y).derivedTwist c).obj A)⟦s⟧) :=
  ⟨convolutionShiftTwistLeftIso X Y Y s c D A ≪≫
    (shiftTwist _ s c).mapIso (u.app ⟨A, hA⟩) ≪≫ (((X.prod Y).derivedTwist c).commShiftIso s).app A⟩

include h₁ h₂ u v in
/-- **The right adjoint of a convolution**, with the cones of its counit. -/
theorem exists_adjunction_convolution_counit {η : D ⟶ ((convolution Y Z Y).obj Q).obj G}
    {g : ((convolution Y Z Y).obj Q).obj G ⟶ (shiftTwist _ (-2) c).obj D}
    {δ : (shiftTwist _ (-2) c).obj D ⟶ D⟦(1 : ℤ)⟧} (hT : Triangle.mk η g δ ∈ distTriang _)
    {β : ((convolution Z Y Z).obj G).obj Q ⟶ E} {C : DerivedCategory (Z.prod Z).Modules} {s : E ⟶ C}
    {t : C ⟶ (((convolution Z Y Z).obj G).obj Q)⟦(1 : ℤ)⟧} (hC : Triangle.mk β s t ∈ distTriang _)
    (hβ₁ : IsSplitEpi (((convolution Y Z Z).map β).app G))
    (hβ₂ : IsSplitEpi (((convolution Z Z Y).obj Q).map β)) :
    ∃ adj : boundedCoherentRestrict _ hG ⊣ boundedCoherentRestrict _ hQ, ∀ B, ∃ s t,
      Triangle.mk (Z := ((convolution X Z Z).obj C).obj B.obj) (adj.counit.app B).hom s t ∈
        distTriang _ := by
  obtain ⟨adj, h⟩ := exists_adjunction_counit_eq' hG hQ u (convolutionCompIso X Q G).symm v
    (convolutionCompIso X G Q).symm h₁ h₂
    (fun A => ⟨((convolutionTwistRightIso X Y Z c).app G).app A⟩) ((convolution X Y Y).map η)
    ((convolution X Z Z).map β)
    (fun A hA => ⟨_, _, _, ((convolution X Y Y).flip.obj A).map_distinguished _ hT,
      nonempty_convolution_shiftTwist_iso u hA⟩)
    (isSplitEpi_convolution_map_app_obj X β hβ₁) (isSplitEpi_convolution_obj_map_app X β hβ₂)
  refine ⟨adj, fun B => ?_⟩
  rw [h]
  exact exists_distTriang_conj_mor₁ (((convolution X Z Z).flip.obj B.obj).map_distinguished _ hC)
    ((convolutionCompIso X G Q).symm.app B.obj) (v.app B)

include h₁ h₂ u v in
/-- **The left adjoint of a convolution**, with the cones of its unit. -/
theorem exists_adjunction_convolution_unit
    {k : (shiftTwist _ 2 c).obj D ⟶ ((convolution Y Z Y).obj Q).obj G}
    {ε : ((convolution Y Z Y).obj Q).obj G ⟶ D} {δ : D ⟶ ((shiftTwist _ 2 c).obj D)⟦(1 : ℤ)⟧}
    (hT : Triangle.mk k ε δ ∈ distTriang _) {β : E ⟶ ((convolution Z Y Z).obj G).obj Q}
    {C : DerivedCategory (Z.prod Z).Modules} {s : ((convolution Z Y Z).obj G).obj Q ⟶ C}
    {t : C ⟶ E⟦(1 : ℤ)⟧} (hC : Triangle.mk β s t ∈ distTriang _)
    (hβ₁ : IsSplitMono (((convolution Y Z Z).map β).app G))
    (hβ₂ : IsSplitMono (((convolution Z Z Y).obj Q).map β)) :
    ∃ adj : boundedCoherentRestrict _ hQ ⊣ boundedCoherentRestrict _ hG, ∀ B, ∃ s t,
      Triangle.mk (Z := ((convolution X Z Z).obj C).obj B.obj) (adj.unit.app B).hom s t ∈
        distTriang _ := by
  obtain ⟨adj, h⟩ := exists_adjunction_unit_eq' hG hQ u (convolutionCompIso X Q G).symm v
    (convolutionCompIso X G Q).symm h₁ h₂
    (fun A => ⟨((convolutionTwistRightIso X Y Z c).app G).app A⟩) ((convolution X Y Y).map ε)
    ((convolution X Z Z).map β)
    (fun A hA => ⟨_, _, _, ((convolution X Y Y).flip.obj A).map_distinguished _ hT,
      nonempty_convolution_shiftTwist_iso u hA⟩)
    (isSplitMono_convolution_map_app_obj X β hβ₁) (isSplitMono_convolution_obj_map_app X β hβ₂)
  refine ⟨adj, fun B => ?_⟩
  rw [h]
  exact exists_distTriang_conj_mor₁ (((convolution X Z Z).flip.obj B.obj).map_distinguished _ hC)
    (v.app B) ((convolutionCompIso X G Q).symm.app B.obj)

end Adjoint

end FurtherTheory.EquivariantSheaf
