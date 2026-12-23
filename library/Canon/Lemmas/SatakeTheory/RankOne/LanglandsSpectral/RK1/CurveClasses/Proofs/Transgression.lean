import Canon.Lemmas.SatakeTheory.RankOne.LanglandsSpectral.RK1.CurveClasses.Proofs.FrameKernel

/-!
# Transgression of a class of degree two to the pairs of frames

Let `c` be a non-zero class of degree two on the de Rham prestack of `X`, a prestack with a point
reaching it smooth locally whose automorphisms are `𝔾ₘ`.  There is a non-zero class `t` of degree
one on the de Rham prestack of `𝔾ₘ` such that, whenever `c` vanishes on `Y` and two maps of `Y`
to `X` lift to frames on `P₁` and `P₂`, the pullback of `t` along the transition between the two
frames is a difference of classes on `P₁` and `P₂`.

Original citation: Bott, Tu, Differential Forms in Algebraic Topology.
See more: Nicolaescu, Lectures on the Geometry of Manifolds.

## Main definitions and results

* `LanglandsSpectral.CurveClasses.pullHom`: pullback of maps between pullbacks;
* `LanglandsSpectral.CurveClasses.exists_transgression_prestack`,
  `LanglandsSpectral.FrameTorsor.exists_transgression`.
-/

universe u

open CategoryTheory CategoryTheory.Limits CategoryTheory.Pretriangulated SSet Simplicial Opposite
open InfinityCat InfinityCat.Operators InfinityFoundations
open InfinityCat.SymmetricMonoidalInfinityCategory
open DerivedGeometry DerivedGeometry.ClassicalPrestack DerivedGeometry.Prestack
  SatakeTheory.RankOne.DerivedGeometry.Prestack
open LanglandsSpectral.RK1 SatakeTheory.RankOne.LanglandsSpectral.RK1 AlgebraicGeometry
open SatakeTheory.RankOne.LanglandsStatement.RankOne (gmSpec)

noncomputable section

namespace SatakeTheory.RankOne.LanglandsSpectral

open _root_.LanglandsSpectral

attribute [local instance] DivisionRing.toRatAlgebra quasicategory_hoSheaves
  preadditive_hoSheaves hasShift_hoSheaves hasZeroObject_hoSheaves
  additive_shift_hoSheaves pretriangulated_hoSheaves

namespace CurveClasses

variable {k : Type u} [Field k] [CharZero k] {Z Z' Z'' B : Prestack k} {z : Z ⟶ B} {z' : Z' ⟶ B}
  {z'' : Z'' ⟶ B} {x y : hoFunctor.obj (QCoh B : SSet.{u + 1})}

/-- A map between pullbacks, pulled back further. -/
def pullHom (w : Z' ⟶ Z) (hw : w ≫ z = z')
    (φ : (hoPullback z).obj x ⟶ (hoPullback z).obj y) :
    (hoPullback z').obj x ⟶ (hoPullback z').obj y :=
  eqToHom ((congrArg (fun f => (hoPullback f).obj x) hw.symm).trans
      (Functor.congr_obj (hoPullback_comp w z) x)) ≫ (hoPullback w).map φ ≫
    eqToHom ((Functor.congr_obj (hoPullback_comp w z) y).symm.trans
      (congrArg (fun f => (hoPullback f).obj y) hw))

/-- The pullback of a pullback is the pullback. -/
theorem pullHom_map (w : Z' ⟶ Z) (hw : w ≫ z = z') (f : x ⟶ y) :
    pullHom w hw ((hoPullback z).map f) = (hoPullback z').map f := by
  subst hw
  refine (map_congr_eqToHom (hoPullback_comp w z).symm f _ _).trans ?_
  simp

/-- Pullback of maps keeps composites. -/
theorem pullHom_comp {v : hoFunctor.obj (QCoh B : SSet.{u + 1})} (w : Z' ⟶ Z) (hw : w ≫ z = z')
    (φ : (hoPullback z).obj x ⟶ (hoPullback z).obj y)
    (ψ : (hoPullback z).obj y ⟶ (hoPullback z).obj v) :
    pullHom w hw (φ ≫ ψ) = pullHom w hw φ ≫ pullHom w hw ψ := by
  simp [pullHom]

/-- Pullback of maps keeps identities. -/
theorem pullHom_id (w : Z' ⟶ Z) (hw : w ≫ z = z') :
    pullHom w hw (𝟙 ((hoPullback z).obj x)) = 𝟙 _ := by
  simp [pullHom]

/-- Pullback of maps keeps differences. -/
theorem pullHom_sub (w : Z' ⟶ Z) (hw : w ≫ z = z')
    (φ ψ : (hoPullback z).obj x ⟶ (hoPullback z).obj y) :
    pullHom w hw (φ - ψ) = pullHom w hw φ - pullHom w hw ψ := by
  have := additive_hoPullback w
  simp [pullHom, Functor.map_sub, Preadditive.comp_sub, Preadditive.sub_comp]

/-- Successive pullbacks of maps. -/
theorem pullHom_pullHom (w : Z' ⟶ Z) (hw : w ≫ z = z') (v : Z'' ⟶ Z') (hv : v ≫ z' = z'')
    (u : Z'' ⟶ Z) (hu : v ≫ w = u) (φ : (hoPullback z).obj x ⟶ (hoPullback z).obj y) :
    pullHom v hv (pullHom w hw φ) =
      pullHom u (by rw [← hu, Category.assoc, hw, hv]) φ := by
  subst hu hw hv
  simp only [pullHom, Functor.map_comp, eqToHom_map, Category.assoc, eqToHom_trans,
    eqToHom_trans_assoc]
  exact (map_congr_eqToHom (hoPullback_comp v w).symm φ _ _).trans rfl

/-- Where the connecting map dies, the triangle splits. -/
theorem exists_pullback_retraction {L M : hoFunctor.obj (QCoh B : SSet.{u + 1})} {ι : L ⟶ M}
    {β : M ⟶ x} {h : x ⟶ L⟦(1 : ℤ)⟧} (hT : Triangle.mk ι β h ∈ distTriang _)
    (hh : (hoPullback z).map h = 0) :
    (∃ r, (hoPullback z).map ι ≫ r = 𝟙 _) ∧ Epi ((hoPullback z).map β) ∧
      ∀ d : (hoPullback z).obj M ⟶ (hoPullback z).obj L, (hoPullback z).map ι ≫ d = 0 →
        ∃ t, d = (hoPullback z).map β ≫ t := by
  obtain ⟨_, _⟩ := exists_isTriangulated_hoPullback z
  let F := hoPullback z
  have hT' := F.map_distinguished _ hT
  have h3 : (F.mapTriangle.obj (Triangle.mk ι β h)).mor₃ = 0 :=
    (congrArg (· ≫ _) hh).trans zero_comp
  refine ⟨?_, (Triangle.mor₃_eq_zero_iff_epi₂ _ hT').1 h3, fun d hd => ?_⟩
  · exact (Triangle.yoneda_exact₂ _ (inv_rot_of_distTriang _ hT') (𝟙 (F.obj L))
      (by simp [h3]; exact zero_comp)).imp fun r hr => hr.symm
  · exact Triangle.yoneda_exact₂ _ hT' d hd

/-- A map of the pulled back unit to a pulled back object, as a class over the point. -/
def homClass {L : hoFunctor.obj (QCoh (Prestack.point k) : SSet.{u + 1})} (z : Z ⟶ B)
    (t : (hoPullback z).obj (unitSheaf B) ⟶
      (hoPullback z).obj ((hoPullback (toPoint B)).obj L)) :
    unitSheaf Z ⟶ (hoPullback (toPoint Z)).obj L :=
  eqToHom (hoPullback_obj_unitSheaf z).symm ≫ t ≫
    eqToHom (hoPullback_obj_base (toPoint_ext (z ≫ toPoint B) (toPoint Z)) L)

/-- Pullback of maps is pullback of classes. -/
theorem pointClassPullback_homClass {L : hoFunctor.obj (QCoh (Prestack.point k) : SSet.{u + 1})}
    (w : Z' ⟶ Z) (hw : w ≫ z = z')
    (t : (hoPullback z).obj (unitSheaf B) ⟶
      (hoPullback z).obj ((hoPullback (toPoint B)).obj L)) :
    pointClassPullback w (homClass z t) = homClass z' (pullHom w hw t) := by
  simp [pointClassPullback, pullClass, homClass, pullHom, eqToHom_map]

/-- Classes of differences. -/
theorem homClass_sub {L : hoFunctor.obj (QCoh (Prestack.point k) : SSet.{u + 1})}
    (t t' : (hoPullback z).obj (unitSheaf B) ⟶
      (hoPullback z).obj ((hoPullback (toPoint B)).obj L)) :
    homClass z (t - t') = homClass z t - homClass z t' := by
  simp [homClass, Preadditive.comp_sub, Preadditive.sub_comp]

/-- Maps with the same pullbacks agree over the pullback of the common base. -/
theorem map_comp_eqToHom_of_pullHom_eq {Z₁ : Prestack k} {p₁ p₂ : Z' ⟶ Z₁} {π : Z₁ ⟶ B}
    (h₁ : p₁ ≫ π = z') (h₂ : p₂ ≫ π = z')
    (σ : hoPullback π ⋙ hoPullback p₁ = hoPullback π ⋙ hoPullback p₂)
    {r : (hoPullback π).obj x ⟶ (hoPullback π).obj y} (h : pullHom p₁ h₁ r = pullHom p₂ h₂ r) :
    (hoPullback p₁).map r ≫ eqToHom (Functor.congr_obj σ y) =
      eqToHom (Functor.congr_obj σ x) ≫ (hoPullback p₂).map r := by
  subst h₁
  simp only [pullHom] at h
  rw [← cancel_epi (eqToHom (Functor.congr_obj (hoPullback_comp p₁ π) x)),
    ← cancel_mono (eqToHom ((Functor.congr_obj (hoPullback_comp p₂ π) y).symm.trans
      (congrArg (fun f => (hoPullback f).obj y) h₂)))]
  simpa using h

/-- **Transgression for prestacks**: `P` over `B` with two maps from `Q`, whose classes are those
of `A`, and pulling back a retraction along the two maps gives different maps. -/
theorem exists_transgression_prestack {P Q A : Prestack k} {π : P ⟶ B} {p₁ p₂ : Q ⟶ P} {zQ : Q ⟶ B}
    (h₁ : p₁ ≫ π = zQ) (h₂ : p₂ ≫ π = zQ) {sec : A ⟶ Q} {el : Q ⟶ A}
    (hel : ∀ {L : hoFunctor.obj (QCoh (Prestack.point k) : SSet.{u + 1})}
      (a : unitSheaf Q ⟶ (hoPullback (toPoint Q)).obj L),
      pointClassPullback el (pointClassPullback sec a) = a)
    {L : hoFunctor.obj (QCoh (Prestack.point k) : SSet.{u + 1})} (iL : L ≅
      (unitSheaf (Prestack.point k))⟦(2 : ℤ)⟧)
    {c : unitSheaf B ⟶ (hoPullback (toPoint B)).obj L} (hc : c ≠ 0)
    (hπ : pointClassPullback π c = 0)
    (hne : ∀ {M : hoFunctor.obj (QCoh B : SSet.{u + 1})}
      {ι : (hoPullback (toPoint B)).obj ((unitSheaf (Prestack.point k))⟦(1 : ℤ)⟧) ⟶ M}
      {β : M ⟶ unitSheaf B}
      {h : unitSheaf B ⟶ ((hoPullback (toPoint B)).obj
         ((unitSheaf (Prestack.point k))⟦(1 : ℤ)⟧))⟦(1 : ℤ)⟧},
      Triangle.mk ι β h ∈ distTriang _ → h ≠ 0 → (hoPullback π).map h = 0 →
      ∀ {r : (hoPullback π).obj M ⟶
        (hoPullback π).obj ((hoPullback (toPoint B)).obj
          ((unitSheaf (Prestack.point k))⟦(1 : ℤ)⟧))},
        (hoPullback π).map ι ≫ r = 𝟙 _ → pullHom p₁ h₁ r ≠ pullHom p₂ h₂ r) :
    ∃ tG : unitSheaf A ⟶ (hoPullback (toPoint A)).obj ((unitSheaf (Prestack.point k))⟦(1 : ℤ)⟧),
      tG ≠ 0 ∧ ∀ {Y P₁ P₂ W : Prestack k} (g : Y ⟶ B), pointClassPullback g c = 0 →
        ∀ (g₁ : P₁ ⟶ P) (g₂ : P₂ ⟶ P) (j₁ : P₁ ⟶ Y) (j₂ : P₂ ⟶ Y) (w₁ : W ⟶ P₁) (w₂ : W ⟶ P₂)
          (q : W ⟶ Q), g₁ ≫ π = j₁ ≫ g → g₂ ≫ π = j₂ ≫ g → w₁ ≫ j₁ = w₂ ≫ j₂ →
          q ≫ p₁ = w₁ ≫ g₁ → q ≫ p₂ = w₂ ≫ g₂ →
          ∃ ω₁ ω₂, pointClassPullback (q ≫ el) tG =
            pointClassPullback w₂ ω₂ - pointClassPullback w₁ ω₁ := by
  -- the triangle of the class
  obtain ⟨_, _⟩ := exists_isTriangulated_hoPullback (toPoint B)
  obtain ⟨j⟩ : Nonempty ((hoPullback (toPoint B)).obj L ≅
      ((hoPullback (toPoint B)).obj ((unitSheaf (Prestack.point k))⟦(1 : ℤ)⟧))⟦(1 : ℤ)⟧) :=
    ⟨(hoPullback (toPoint B)).mapIso
        (iL ≪≫ (shiftFunctorAdd' _ (1 : ℤ) 1 2 (by omega)).app (unitSheaf (Prestack.point k))) ≪≫
      ((hoPullback (toPoint B)).commShiftIso (1 : ℤ)).app _⟩
  have h0 : c ≫ j.hom ≠ 0 := fun e' => hc ((cancel_mono j.hom).1 (e'.trans zero_comp.symm))
  -- where the class dies, so does the connecting map
  have hdie : ∀ {Z : Prestack k} (z : Z ⟶ B), pointClassPullback z c = 0 →
      (hoPullback z).map (c ≫ j.hom) = 0 := fun {Z} z hz => by
    have := additive_hoPullback z
    have hz' : (hoPullback z).map c = 0 := by
      simpa [pointClassPullback, pullClass] using hz
    rw [Functor.map_comp, hz', zero_comp]
  generalize c ≫ j.hom = h at h0 hdie
  obtain ⟨M, ι, β, hT⟩ := distinguished_cocone_triangle₂ h
  obtain ⟨⟨r, hr⟩, -, -⟩ := exists_pullback_retraction hT (hdie π hπ)
  have hQ : (hoPullback zQ).map h = 0 := hdie _ <| by
    rw [← h₁, ← pointClassPullback_comp, hπ, pointClassPullback_zero]
  obtain ⟨-, -, hQd⟩ := exists_pullback_retraction hT hQ
  obtain ⟨t, ht⟩ := hQd (pullHom p₁ h₁ r - pullHom p₂ h₂ r) (by
    rw [Preadditive.comp_sub, sub_eq_zero]
    conv_lhs => rw [← pullHom_map p₁ h₁ ι, ← pullHom_comp, hr, pullHom_id]
    conv_rhs => rw [← pullHom_map p₂ h₂ ι, ← pullHom_comp, hr, pullHom_id])
  have ht0 : t ≠ 0 := fun e' => by
    rw [e', comp_zero, sub_eq_zero] at ht
    exact hne hT h0 (hdie π hπ) hr ht
  -- the class on the automorphisms
  refine ⟨pointClassPullback sec (homClass zQ t), fun e' => ht0 ?_, ?_⟩
  · have : homClass zQ t = 0 := by rw [← hel (homClass zQ t), e', pointClassPullback_zero]
    simpa [homClass] using this
  intro Y P₁ P₂ W g hg g₁ g₂ j₁ j₂ w₁ w₂ q k₁ k₂ hw hq₁ hq₂
  obtain ⟨⟨ρ, hρ⟩, -, -⟩ := exists_pullback_retraction hT (hdie g hg)
  have hres : ∀ {P' : Prestack k} {z : P' ⟶ B} (gi : P' ⟶ P) (ji : P' ⟶ Y) (hi : gi ≫ π = z)
      (hj : ji ≫ g = z), ∃ ω, pullHom ji hj ρ - pullHom gi hi r = (hoPullback z).map β ≫ ω :=
    fun {P' z} gi ji hi hj => by
      obtain ⟨-, -, hd⟩ := exists_pullback_retraction hT (z := z) <| hdie _ <| by
        rw [← hj, ← pointClassPullback_comp, hg, pointClassPullback_zero]
      refine hd _ ?_
      rw [Preadditive.comp_sub, sub_eq_zero]
      conv_lhs => rw [← pullHom_map ji hj ι, ← pullHom_comp, hρ, pullHom_id]
      conv_rhs => rw [← pullHom_map gi hi ι, ← pullHom_comp, hr, pullHom_id]
  obtain ⟨z₁, hz₁⟩ : ∃ z, j₁ ≫ g = z := ⟨_, rfl⟩
  obtain ⟨z₂, hz₂⟩ : ∃ z, j₂ ≫ g = z := ⟨_, rfl⟩
  obtain ⟨zW, hzW⟩ : ∃ z, q ≫ zQ = z := ⟨_, rfl⟩
  obtain ⟨ω₁, hω₁⟩ := hres g₁ j₁ (k₁.trans hz₁) hz₁
  obtain ⟨ω₂, hω₂⟩ := hres g₂ j₂ (k₂.trans hz₂) hz₂
  have hW₁ : w₁ ≫ z₁ = zW := by
    rw [← hzW, ← h₁, ← Category.assoc, hq₁, Category.assoc, k₁, hz₁]
  have hW₂ : w₂ ≫ z₂ = zW := by
    rw [← hzW, ← h₂, ← Category.assoc, hq₂, Category.assoc, k₂, hz₂]
  obtain ⟨-, _, -⟩ := exists_pullback_retraction hT (z := zW) <| hdie _ <| by
    rw [← hW₁, ← hz₁, ← pointClassPullback_comp, ← pointClassPullback_comp, hg,
      pointClassPullback_zero, pointClassPullback_zero]
  refine ⟨homClass z₁ ω₁, homClass z₂ ω₂, ?_⟩
  rw [← pointClassPullback_comp, hel, pointClassPullback_homClass q hzW,
    pointClassPullback_homClass w₂ hW₂, pointClassPullback_homClass w₁ hW₁, ← homClass_sub]
  refine congrArg _ ((cancel_epi ((hoPullback zW).map β)).1 ?_)
  have e₁ := congrArg (pullHom q hzW) ht
  have e₂ := congrArg (pullHom w₁ hW₁) hω₁
  have e₃ := congrArg (pullHom w₂ hW₂) hω₂
  rw [pullHom_sub, pullHom_comp, pullHom_map, pullHom_pullHom _ _ _ _ (w₁ ≫ g₁) hq₁,
    pullHom_pullHom _ _ _ _ (w₂ ≫ g₂) hq₂] at e₁
  rw [pullHom_sub, pullHom_comp, pullHom_map, pullHom_pullHom _ _ _ _ (w₁ ≫ j₁) rfl,
    pullHom_pullHom _ _ _ _ (w₁ ≫ g₁) rfl] at e₂
  rw [pullHom_sub, pullHom_comp, pullHom_map, pullHom_pullHom _ _ _ _ (w₁ ≫ j₁) hw.symm,
    pullHom_pullHom _ _ _ _ (w₂ ≫ g₂) rfl] at e₃
  rw [Preadditive.comp_sub, ← e₁, ← e₂, ← e₃]
  abel

end CurveClasses

namespace FrameTorsor

open _root_.LanglandsSpectral.FrameTorsor
open _root_.LanglandsSpectral.CurveClasses SatakeTheory.RankOne.LanglandsSpectral.CurveClasses

variable {k : Type u} [Field k] [CharZero k] {X : ClassicalPrestack k}
  (G : (ClassicalPrestack.base k).toBasedCategory ⥤ᵇ X.toBasedCategory)

/-- Classes of degree two die on the frames. -/
theorem eq_zero_of_class_bundle {L : hoFunctor.obj (QCoh (Prestack.point k) : SSet.{u + 1})}
    (iL : L ≅ (unitSheaf (Prestack.point k))⟦(2 : ℤ)⟧)
    (a : unitSheaf (bundle G).deRham ⟶ (hoPullback (toPoint (bundle G).deRham)).obj L) : a = 0 := by
  have := innerFibration_moduleFamilyProj k
  have := quasicategory_moduleFamily k
  have : (ClassicalPrestack.base k).p.Faithful := inferInstanceAs (𝟭 (CommAlgCat.{u} k)).Faithful
  refine pointClassPullback_injective
    (ClassicalPrestack.deRhamMap (frameSection (V := X.toFinal) G.w))
    (isEquivalence_pullback_deRhamMap _
      fun R _ => isEquivalence_inducedFunctor_frameSection G.w R) ?_
  exact (eq_zero_of_class_base two_ne_zero iL _).trans (pointClassPullback_zero _).symm

section Functor

variable {A : CommAlgCat.{u} k ⥤ Type u}
  (e : ∀ R : (ClassicalPrestack.base k).obj, {g : G.obj R ⟶ G.obj R // X.p.map g = 𝟙 _} ≃
    A.obj ((ClassicalPrestack.base k).p.obj R))
  (he : ∀ {R R' : (ClassicalPrestack.base k).obj} (m : R ⟶ R') (g : G.obj R ⟶ G.obj R)
    (hg : X.p.map g = 𝟙 _) (g' : G.obj R' ⟶ G.obj R') (hg' : X.p.map g' = 𝟙 _),
    G.map m ≫ g' = g ≫ G.map m →
      e R' ⟨g', hg'⟩ = A.map ((ClassicalPrestack.base k).p.map m) (e R ⟨g, hg⟩))
  (hG : ∀ (x : X.obj) (p : PrimeSpectrum (X.p.obj x)),
    ∃ (z : (ClassicalPrestack.base k).obj) (b : X.obj) (m : x ⟶ b), Nonempty (G.obj z ⟶ b) ∧
      (X.p.map m).hom.toRingHom.Smooth ∧
        p ∈ Set.range (PrimeSpectrum.comap (X.p.map m).hom.toRingHom))
  [Quasicategory (DGAlgebra k)] (hq : IsCoCartesianFamily (moduleFamilyProj k))
  {Gq : underlyingQCat (qcohMonoidal hq (ofFunctor A).deRham) ⟶
    underlyingQCat (qcohMonoidal hq (Prestack.point k))}
  (adjq : InfinityCat.Adjunction (underlyingFunctor (C := qcohMonoidal hq (Prestack.point k))
    (D := qcohMonoidal hq (ofFunctor A).deRham)
    (isSymMonFunctor_pullback hq (toPoint (ofFunctor A).deRham))) Gq)
  (hGq : SSet.PreservesSmallColimits.{u} Gq.hom)
  (hs : ∀ {F₀ : hoFunctor.obj (underlyingSSet (qcohMonoidal hq (Prestack.point k))) ⥤
      hoFunctor.obj (underlyingSSet (qcohMonoidal hq (ofFunctor A).deRham))}
    (_ : F₀ = HoCat.functor (underlyingFunctor (C := qcohMonoidal hq (Prestack.point k))
      (D := qcohMonoidal hq (ofFunctor A).deRham)
      (isSymMonFunctor_pullback hq (toPoint (ofFunctor A).deRham))))
    {R₀ : hoFunctor.obj (underlyingSSet (qcohMonoidal hq (ofFunctor A).deRham)) ⥤
      hoFunctor.obj (underlyingSSet (qcohMonoidal hq (Prestack.point k)))}
    (adj₀ : F₀ ⊣ R₀),
    letI e₀ : hoFunctor.obj (underlyingSSet (qcohMonoidal hq (Prestack.point k))) :=
      SSet.hoObj (structureSheaf (Prestack.point k))
    ∃ (p : R₀.obj (F₀.obj e₀) ⟶ e₀) (s : R₀.obj (F₀.obj e₀) ⟶ e₀⟦(-1 : ℤ)⟧)
      (j : e₀⟦(-1 : ℤ)⟧ ⟶ R₀.obj (F₀.obj e₀)),
      adj₀.unit.app e₀ ≫ p = 𝟙 e₀ ∧ j ≫ s = 𝟙 _ ∧
        (p ≫ adj₀.unit.app e₀ : _ ⟶ R₀.obj (F₀.obj e₀)) + s ≫ j = 𝟙 _)

include e he hG adjq hGq hs in
/-- Transgression for automorphisms represented by a functor whose de Rham prestack has the
sheaves of a circle. -/
theorem exists_transgression_functor {L : hoFunctor.obj (QCoh (Prestack.point k) : SSet.{u + 1})}
    (iL : L ≅ (unitSheaf (Prestack.point k))⟦(2 : ℤ)⟧)
    (c : unitSheaf X.deRham ⟶ (hoPullback (toPoint X.deRham)).obj L) (hc : c ≠ 0) :
    ∃ tG : unitSheaf (ofFunctor A).deRham ⟶
        (hoPullback (toPoint (ofFunctor A).deRham)).obj ((unitSheaf (Prestack.point k))⟦(1 : ℤ)⟧),
      tG ≠ 0 ∧ ∀ {Y P₁ P₂ W : Prestack k} (g : Y ⟶ X.deRham), pointClassPullback g c = 0 →
        ∀ (g₁ : P₁ ⟶ (bundle G).deRham) (g₂ : P₂ ⟶ (bundle G).deRham) (j₁ : P₁ ⟶ Y) (j₂ : P₂ ⟶ Y)
          (w₁ : W ⟶ P₁) (w₂ : W ⟶ P₂) (q : W ⟶ (framePairs G A).deRham),
          g₁ ≫ ClassicalPrestack.deRhamMap (toTarget G) = j₁ ≫ g →
          g₂ ≫ ClassicalPrestack.deRhamMap (toTarget G) = j₂ ≫ g →
          w₁ ≫ j₁ = w₂ ≫ j₂ →
          q ≫ ClassicalPrestack.deRhamMap (FrameTorsor.pairFst G (A := A)) = w₁ ≫ g₁ →
          q ≫ ClassicalPrestack.deRhamMap (FrameTorsor.pairSnd G e he) = w₂ ≫ g₂ →
          ∃ ω₁ ω₂, pointClassPullback
              (q ≫ ClassicalPrestack.deRhamMap (pairElement G (A := A))) tG =
            pointClassPullback w₂ ω₂ - pointClassPullback w₁ ω₁ :=
  exists_transgression_prestack (π := ClassicalPrestack.deRhamMap (toTarget G))
    (p₁ := ClassicalPrestack.deRhamMap (FrameTorsor.pairFst G (A := A)))
    (p₂ := ClassicalPrestack.deRhamMap (FrameTorsor.pairSnd G e he)) rfl
    (deRhamMap_congr (f := (FrameTorsor.pairSnd G e he).comp (toTarget G))
      (g := (FrameTorsor.pairFst G (A := A)).comp (toTarget G)) rfl)
    (sec := ClassicalPrestack.deRhamMap (pairSection G (A := A)))
    (el := ClassicalPrestack.deRhamMap (pairElement G (A := A)))
    (fun a => (pointClassPullback_comp _ _ a).trans
      ((pointClassPullback_eq_of_iso (pairRetraction G (A := A)) a).trans
        (pointClassPullback_id a)))
    iL hc (eq_zero_of_class_bundle G iL _) fun hT h0 hc' _ hr ht =>
      map_retraction_pairs_ne G e he hG hq adjq hGq hs ⟨Iso.refl _⟩ hT h0 hc' hr
        (map_comp_eqToHom_of_pullHom_eq rfl _ (hoPullback_toTarget_pairs G e he) ht)

end Functor

variable
  (e : ∀ R : (ClassicalPrestack.base k).obj, {g : G.obj R ⟶ G.obj R // X.p.map g = 𝟙 _} ≃
    ((Scheme.schemePoints (CommRingCat.of k)).obj (gmSpec (CommRingCat.of k))).obj
      ((ClassicalPrestack.base k).p.obj R))
  (he : ∀ {R R' : (ClassicalPrestack.base k).obj} (m : R ⟶ R') (g : G.obj R ⟶ G.obj R)
    (hg : X.p.map g = 𝟙 _) (g' : G.obj R' ⟶ G.obj R') (hg' : X.p.map g' = 𝟙 _),
    G.map m ≫ g' = g ≫ G.map m →
      e R' ⟨g', hg'⟩ = ((Scheme.schemePoints (CommRingCat.of k)).obj
        (gmSpec (CommRingCat.of k))).map
          ((ClassicalPrestack.base k).p.map m) (e R ⟨g, hg⟩))
  (hG : ∀ (x : X.obj) (p : PrimeSpectrum (X.p.obj x)),
    ∃ (z : (ClassicalPrestack.base k).obj) (b : X.obj) (m : x ⟶ b), Nonempty (G.obj z ⟶ b) ∧
      (X.p.map m).hom.toRingHom.Smooth ∧
        p ∈ Set.range (PrimeSpectrum.comap (X.p.map m).hom.toRingHom))

include e he hG in
/-- **Transgression**: a non-zero class of degree two gives a non-zero class of degree one on
`𝔾ₘ`, whose pullback along the transition of frames over a prestack killing the class is a
difference of classes on the two prestacks carrying the frames. -/
theorem exists_transgression {L : hoFunctor.obj (QCoh (Prestack.point k) : SSet.{u + 1})}
    (iL : L ≅ (unitSheaf (Prestack.point k))⟦(2 : ℤ)⟧)
    (c : unitSheaf X.deRham ⟶ (hoPullback (toPoint X.deRham)).obj L) (hc : c ≠ 0) :
    ∃ tG : unitSheaf (ofFunctor (k := k)
        ((Scheme.schemePoints (CommRingCat.of k)).obj (gmSpec (CommRingCat.of k)))).deRham ⟶
        (hoPullback (toPoint (ofFunctor (k := k)
            ((Scheme.schemePoints (CommRingCat.of k)).obj (gmSpec (CommRingCat.of k)))
            ).deRham)).obj ((unitSheaf (Prestack.point k))⟦(1 : ℤ)⟧),
      tG ≠ 0 ∧ ∀ {Y P₁ P₂ W : Prestack k} (g : Y ⟶ X.deRham), pointClassPullback g c = 0 →
        ∀ (g₁ : P₁ ⟶ (bundle G).deRham) (g₂ : P₂ ⟶ (bundle G).deRham) (j₁ : P₁ ⟶ Y) (j₂ : P₂ ⟶ Y)
          (w₁ : W ⟶ P₁) (w₂ : W ⟶ P₂) (q : W ⟶ (framePairs G
              ((Scheme.schemePoints (CommRingCat.of k)).obj (gmSpec (CommRingCat.of k)))).deRham),
          g₁ ≫ ClassicalPrestack.deRhamMap (toTarget G) = j₁ ≫ g →
          g₂ ≫ ClassicalPrestack.deRhamMap (toTarget G) = j₂ ≫ g →
          w₁ ≫ j₁ = w₂ ≫ j₂ →
          q ≫ ClassicalPrestack.deRhamMap (FrameTorsor.pairFst G (A :=
              ((Scheme.schemePoints (CommRingCat.of k)).obj (gmSpec (CommRingCat.of k)))
              )) = w₁ ≫ g₁ →
          q ≫ ClassicalPrestack.deRhamMap (FrameTorsor.pairSnd G e he) = w₂ ≫ g₂ →
          ∃ ω₁ ω₂, pointClassPullback
              (q ≫ ClassicalPrestack.deRhamMap (pairElement G (A :=
                  ((Scheme.schemePoints (CommRingCat.of k)).obj (gmSpec (CommRingCat.of k)))))) tG =
            pointClassPullback w₂ ω₂ - pointClassPullback w₁ ω₁ := by
  have := quasicategory_dgAlgebra k
  have hq := isCoCartesianFamily_moduleFamilyProj k
  obtain ⟨Gq, ⟨adjq⟩, hGq⟩ := LanglandsSpectral.exists_pushforward_deRhamGm k hq
  exact exists_transgression_functor G e he hG hq adjq hGq
    (fun {F₀} hF₀ {R₀} adj₀ => LanglandsSpectral.exists_splitting_unit_deRhamGm k hq
      (suspensionShiftIso (isStableCategory_qcoh (Prestack.point k))) (fun _ => Iff.rfl) hF₀ adj₀)
      iL c hc

end FrameTorsor

end SatakeTheory.RankOne.LanglandsSpectral

end
