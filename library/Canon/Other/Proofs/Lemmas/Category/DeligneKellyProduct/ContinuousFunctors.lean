import Canon.Other.Proofs.Category.DeligneKellyProduct
import Canon.Other.Proofs.Lemmas.Category.LocallyPresentable.DenseGenerator
import Mathlib.CategoryTheory.Adjunction.Whiskering
import Mathlib.CategoryTheory.Limits.Preserves.SigmaConst
import Mathlib.CategoryTheory.Linear.FunctorCategory
import Mathlib.CategoryTheory.Preadditive.AdditiveFunctor
import Mathlib.CategoryTheory.Preadditive.Biproducts
import Mathlib.CategoryTheory.Presentable.OrthogonalReflection

/-!
# Continuous linear functors out of a dense subcategory

For a small dense full subcategory `ℬ` of a linear category `D`, the functors `ℬᵒᵖ ⥤ C` that are
the restrictions of continuous linear functors `Dᵒᵖ ⥤ C` form a reflective, locally presentable
subcategory when `C` is locally presentable. It is the Deligne–Kelly product of `C` and `D`.
-/

open CategoryTheory Limits Opposite

namespace Canon

universe w u₁ u₂ u

/-- A locally presentable category has small limits. -/
theorem hasLimitsOfSize_of_isLocallyPresentable (C : Type u) [Category.{w} C]
    [IsLocallyPresentable.{w} C] : HasLimitsOfSize.{w, w} C := by
  obtain ⟨κ, _, _, ℬ, _, j, _, _, _, -⟩ := exists_dense_generator C
  have : Reflective (nerve j) :=
    { L := realization j
      adj := realizationAdjunction j }
  exact hasLimits_of_reflective (nerve j)

/-- A locally presentable category has small colimits. -/
theorem hasColimitsOfSize_of_isLocallyPresentable (C : Type u) [Category.{w} C]
    [IsLocallyPresentable.{w} C] : HasColimitsOfSize.{w, w} C := by
  obtain ⟨κ, _, _⟩ := IsLocallyPresentable.exists_cardinal.{w} C
  exact IsCardinalLocallyPresentable.toHasColimitsOfSize κ

namespace ContinuousLinear

variable {k : Type w} [CommRing k]
  {C : Type u₁} [Category.{w} C] [Preadditive C] [Linear k C] [HasColimitsOfSize.{w, w} C]
  {D : Type u₂} [Category.{w} D] [Preadditive D] [Linear k D] [HasColimitsOfSize.{w, w} D]
  {ℬ : Type w} [SmallCategory ℬ] (j : ℬ ⥤ D)

/-- The presheaf of maps out of an object. -/
abbrev homPresheaf (c : C) : (ℬᵒᵖ ⥤ C) ⥤ ℬᵒᵖ ⥤ Type w :=
  (Functor.whiskeringRight ℬᵒᵖ C (Type w)).obj (coyoneda.obj (op c))

/-- The copower of an object by presheaves. -/
noncomputable abbrev copower : C ⥤ (ℬᵒᵖ ⥤ Type w) ⥤ ℬᵒᵖ ⥤ C :=
  sigmaConst ⋙ Functor.whiskeringRight ℬᵒᵖ (Type w) C

/-- The copower is left adjoint to the presheaf of maps. -/
noncomputable def copowerAdjunction (c : C) :
    (copower (ℬ := ℬ)).obj c ⊣ homPresheaf c :=
  (sigmaConstAdj c).whiskerRight ℬᵒᵖ

omit [Preadditive C] in
/-- The copower by a presheaf preserves colimits in the object. -/
theorem preservesColimits_copower (Z : ℬᵒᵖ ⥤ Type w) :
    PreservesColimitsOfSize.{w, w}
      ((copower (C := C) (ℬ := ℬ)).flip.obj Z) :=
  ⟨fun {J} _ ↦ preservesColimitsOfShape_of_evaluation _ J fun b ↦ by
    have : PreservesColimitsOfShape J (colim (J := Discrete (Z.obj b)) (C := C)) :=
      colimConstAdj.leftAdjoint_preservesColimits.preservesColimitsOfShape
    have : PreservesColimitsOfShape J (Functor.const (Discrete (Z.obj b)) (C := C)) :=
      preservesColimitsOfShape_of_evaluation _ J fun _ ↦
        inferInstanceAs (PreservesColimitsOfShape J (𝟭 C))
    refine preservesColimitsOfShape_of_natIso (F := Functor.const (Discrete (Z.obj b)) ⋙ colim)
      (NatIso.ofComponents (fun c ↦ HasColimit.isoOfNatIso
        (Discrete.natIso fun _ ↦ Iso.refl c : (Functor.const (Discrete (Z.obj b))).obj c ≅
          Discrete.functor fun _ : Z.obj b ↦ c)) fun f ↦ ?_)
    apply colimit.hom_ext
    rintro ⟨x⟩
    simp⟩

variable [j.Full] [j.Faithful]

variable (k) in
/-- The endomorphism of an object of `ℬ` given by a scalar. -/
noncomputable def scalar (r : k) (b : ℬ) : b ⟶ b :=
  j.preimage (r • 𝟙 (j.obj b))

variable (k) in
/-- The functors `ℬᵒᵖ ⥤ C` which are restrictions of continuous linear functors on `Dᵒᵖ`: every
presheaf of maps into one is that of an object of `D`, and scalars act as scalars. -/
def property : ObjectProperty (ℬᵒᵖ ⥤ C) := fun F ↦
  (∀ c : C, IsIso ((realizationAdjunction j).unit.app ((homPresheaf c).obj F))) ∧
    ∀ (r : k) (b : ℬ), F.map (scalar k j r b).op = r • 𝟙 (F.obj (op b))

/-- The element of the presheaf of an object of `ℬ` given by its identity. -/
def generic (b : ℬ) : ((nerve j).obj (j.obj b)).obj (op b) :=
  ULift.up (𝟙 (j.obj b))

/-- The value at an object of `ℬ` of a map out of a copower of its presheaf. -/
noncomputable def value {c : C} {b : ℬ} {F : ℬᵒᵖ ⥤ C}
    (u : (copower.obj c).obj ((nerve j).obj (j.obj b)) ⟶ F) : c ⟶ F.obj (op b) :=
  Sigma.ι (fun _ ↦ c) (generic j b) ≫ u.app (op b)

omit [Preadditive C] [Preadditive D] [HasColimitsOfSize.{w, w} D] [j.Faithful] in
/-- Maps out of a copower of a representable presheaf are given by their value at the generic
element. -/
theorem ι_app {c : C} {b b' : ℬ} {F : ℬᵒᵖ ⥤ C}
    (u : (copower.obj c).obj ((nerve j).obj (j.obj b)) ⟶ F) (g : j.obj b' ⟶ j.obj b) :
    Sigma.ι (fun _ : ((nerve j).obj (j.obj b)).obj (op b') ↦ c) (ULift.up g) ≫ u.app (op b') =
      value j u ≫ F.map (j.preimage g).op := by
  rw [value, Category.assoc, ← u.naturality, ← Category.assoc]
  congr 1
  refine Eq.trans ?_ (Sigma.ι_comp_map' (f := fun _ : ((nerve j).obj (j.obj b)).obj (op b) ↦ c)
    (g := fun _ : ((nerve j).obj (j.obj b)).obj (op b') ↦ c)
    (fun x ↦ ((nerve j).obj (j.obj b)).map (j.preimage g).op x) (fun _ ↦ 𝟙 c) (generic j b)).symm
  simp [generic]
  congr 1
  exact ULift.ext _ _ (Category.comp_id g).symm

omit [Preadditive C] [Preadditive D] [HasColimitsOfSize.{w, w} D] in
/-- Maps out of a copower of the presheaf of an object of `ℬ` are maps to the value there. -/
theorem value_bijective (c : C) (b : ℬ) (F : ℬᵒᵖ ⥤ C) :
    Function.Bijective (value j : ((copower.obj c).obj ((nerve j).obj (j.obj b)) ⟶ F) → _) := by
  refine ⟨fun u v h ↦ NatTrans.ext (funext fun b' ↦ Sigma.hom_ext _ _ fun g ↦ ?_), fun x ↦ ?_⟩
  · obtain ⟨g⟩ := g
    exact (ι_app j u g).trans ((congrArg (· ≫ _) h).trans (ι_app j v g).symm)
  · refine ⟨{ app := fun b' ↦ Sigma.desc fun g ↦ x ≫ F.map (j.preimage g.down).op,
              naturality := fun b₁ b₂ f ↦ Sigma.hom_ext _ _ fun g ↦ ?_ }, ?_⟩
    · simp [sigmaConst, ← Functor.map_comp]
      congr 2
      apply Quiver.Hom.unop_inj
      apply j.map_injective
      simp
      rfl
    · simp [value, generic]

omit [Preadditive C] [Preadditive D] [HasColimitsOfSize.{w, w} D] [j.Faithful] in
/-- The value of a precomposition with a map of `ℬ`. -/
theorem value_map_comp {c : C} {b b' : ℬ} {F : ℬᵒᵖ ⥤ C} (h : j.obj b' ⟶ j.obj b)
    (u : (copower.obj c).obj ((nerve j).obj (j.obj b)) ⟶ F) :
    value j ((copower.obj c).map ((nerve j).map h) ≫ u) = value j u ≫ F.map (j.preimage h).op := by
  rw [← ι_app j u h, value, NatTrans.comp_app, ← Category.assoc]
  congr 1
  refine (Sigma.ι_comp_map' (f := fun _ : ((nerve j).obj (j.obj b')).obj (op b') ↦ c)
    (g := fun _ : ((nerve j).obj (j.obj b)).obj (op b') ↦ c)
    (fun x ↦ ((nerve j).map h).app (op b') x) (fun _ ↦ 𝟙 c) (generic j b')).trans ?_
  simp [generic]
  congr 1
  exact ULift.ext _ _ (Category.id_comp h)

omit [HasColimitsOfSize.{w, w} D] [Preadditive D] [Linear k D] [j.Full] [j.Faithful] in
/-- The value of a scalar multiple. -/
theorem value_smul {c : C} {b : ℬ} {F : ℬᵒᵖ ⥤ C} (r : k)
    (u : (copower.obj c).obj ((nerve j).obj (j.obj b)) ⟶ F) :
    value j ((r • 𝟙 _) ≫ u) = r • value j u := by
  simp [value]

omit [Preadditive C] [j.Full] [j.Faithful] in
/-- Maps into `F` extend uniquely along a copower of a map of presheaves exactly if maps into the
presheaf of maps into `F` extend uniquely along the map. -/
theorem precomp_copower_bijective_iff (c : C) {X Y : ℬᵒᵖ ⥤ Type w} (f : X ⟶ Y) (F : ℬᵒᵖ ⥤ C) :
    Function.Bijective (fun g : (copower.obj c).obj Y ⟶ F ↦ (copower.obj c).map f ≫ g) ↔
      Function.Bijective (fun g : Y ⟶ (homPresheaf c).obj F ↦ f ≫ g) := by
  let e := (copowerAdjunction (ℬ := ℬ) c).homEquiv
  have : (fun g : Y ⟶ (homPresheaf c).obj F ↦ f ≫ g) ∘ e Y F =
      e X F ∘ fun g : (copower.obj c).obj Y ⟶ F ↦ (copower.obj c).map f ≫ g :=
    funext fun g ↦ ((copowerAdjunction c).homEquiv_naturality_left f g).symm
  rw [← Function.Bijective.of_comp_iff _ (e Y F).bijective, this,
    Function.Bijective.of_comp_iff' (e X F).bijective]

variable (k) [IsLocallyPresentable.{w} C] [j.IsDense]

/-- Continuous linear functors are the local objects of a small set of maps between presentable
functors. -/
theorem exists_isLocal {κ : Cardinal.{w}} [Fact κ.IsRegular]
    (hj : ∀ b, IsCardinalPresentable (j.obj b) κ) :
    ∃ (W : MorphismProperty (ℬᵒᵖ ⥤ C)) (_ : MorphismProperty.IsSmall.{w} W) (κ' : Cardinal.{w})
      (_ : Fact κ'.IsRegular) (_ : IsCardinalLocallyPresentable (ℬᵒᵖ ⥤ C) κ'),
      property k j = W.isLocal ∧
        ∀ ⦃X Y : ℬᵒᵖ ⥤ C⦄ (f : X ⟶ Y), W f →
          IsCardinalPresentable X κ' ∧ IsCardinalPresentable Y κ' := by
  have := hasLimitsOfSize_of_isLocallyPresentable C
  have : HasLimitsOfSize.{0, 0} C := hasLimitsOfSizeShrink.{0, 0, w, w} C
  obtain ⟨ι, Z, hZ⟩ := exists_small_units j κ hj
  obtain ⟨_, _, _, 𝒜, _, i, _, _, _, -⟩ := exists_dense_generator C
  let adj := realizationAdjunction j
  let NL := realization j ⋙ nerve j
  let f₁ (p : 𝒜 × ι) := (copower.obj (i.obj p.1)).map (adj.unit.app (Z p.2))
  let P (p : 𝒜 × ℬ) := (copower.obj (i.obj p.1)).obj ((nerve j).obj (j.obj p.2))
  let f₂ (p : k × 𝒜 × ℬ) :=
    coequalizer.π ((copower.obj (i.obj p.2.1)).map ((nerve j).map (p.1 • 𝟙 (j.obj p.2.2))))
      (p.1 • 𝟙 (P p.2))
  let X : (𝒜 × ι) ⊕ (k × 𝒜 × ℬ) → ℬᵒᵖ ⥤ C :=
    Sum.elim (fun p ↦ (copower.obj (i.obj p.1)).obj (Z p.2)) fun p ↦ P p.2
  let Y : (𝒜 × ι) ⊕ (k × 𝒜 × ℬ) → ℬᵒᵖ ⥤ C :=
    Sum.elim (fun p ↦ (copower.obj (i.obj p.1)).obj (NL.obj (Z p.2))) fun p ↦
      coequalizer ((copower.obj (i.obj p.2.1)).map ((nerve j).map (p.1 • 𝟙 (j.obj p.2.2))))
        (p.1 • 𝟙 (P p.2))
  let f : ∀ q, X q ⟶ Y q := fun q ↦ match q with
    | .inl p => f₁ p
    | .inr p => f₂ p
  let W : MorphismProperty (ℬᵒᵖ ⥤ C) := MorphismProperty.ofHoms f
  obtain ⟨κ₀, _, _⟩ := IsLocallyPresentable.exists_cardinal.{w} (ℬᵒᵖ ⥤ C)
  obtain ⟨κ', _, hκ', hXY⟩ := exists_common_cardinal (Sum.elim X Y) κ₀
  refine ⟨W, inferInstance, κ', inferInstance, IsCardinalLocallyPresentable.of_le _ hκ',
    le_antisymm (fun F hF ↦ ?_) (fun F hF ↦ ?_), ?_⟩
  · rintro _ _ _ ⟨p | p⟩
    · refine (precomp_copower_bijective_iff (i.obj p.1) (adj.unit.app (Z p.2)) F).2 ?_
      have := hF.1 (i.obj p.1)
      have h := precomp_unit_bijective adj (Z p.2)
        ((realization j).obj ((homPresheaf (i.obj p.1)).obj F))
      let e := (asIso (adj.unit.app ((homPresheaf (i.obj p.1)).obj F))).homToEquiv
        (Z := (nerve j).obj ((realization j).obj (Z p.2)))
      have he : (fun g : (nerve j).obj ((realization j).obj (Z p.2)) ⟶ _ ↦
          adj.unit.app (Z p.2) ≫ g) ∘ e =
          (asIso (adj.unit.app ((homPresheaf (i.obj p.1)).obj F))).homToEquiv ∘
            fun g ↦ adj.unit.app (Z p.2) ≫ g :=
        funext fun g ↦ (Category.assoc _ _ _).symm
      refine (Function.Bijective.of_comp_iff'
        (asIso (adj.unit.app ((homPresheaf (i.obj p.1)).obj F))).homToEquiv.bijective _).1 ?_
      exact he ▸ h.comp e.bijective
    · have hu (u : P p.2 ⟶ F) :
          (copower.obj (i.obj p.2.1)).map ((nerve j).map (p.1 • 𝟙 (j.obj p.2.2))) ≫ u =
            (p.1 • 𝟙 (P p.2)) ≫ u := (value_bijective j _ _ F).1 (by
        rw [value_map_comp, value_smul, ← scalar, hF.2]
        simp)
      exact ⟨fun g g' h ↦ coequalizer.hom_ext h,
        fun u ↦ ⟨coequalizer.desc u (hu u), coequalizer.π_desc _ _⟩⟩
  · refine ⟨fun c ↦ hZ _ fun z ↦ ?_, fun r b ↦ ?_⟩
    · rw [← precomp_copower_bijective_iff]
      have := preservesColimits_copower (C := C) (ℬ := ℬ) ((𝟭 (ℬᵒᵖ ⥤ Type w)).obj (Z z))
      have := preservesColimits_copower (C := C) (ℬ := ℬ) (NL.obj (Z z))
      exact precomp_bijective_of_isColimit
        ((copower (C := C) (ℬ := ℬ)).flip.map (adj.unit.app (Z z))) F
        (isColimitOfPreserves _ (i.denseAt c)) (isColimitOfPreserves _ (i.denseAt c))
        fun a ↦ hF _ ⟨Sum.inl (a.left, z)⟩
    · refine (i.denseAt (F.obj (op b))).hom_ext fun a ↦ ?_
      obtain ⟨u, hu⟩ := (value_bijective j (i.obj a.left) b F).2 a.hom
      obtain ⟨g, hg⟩ := (hF _ ⟨Sum.inr (r, a.left, b)⟩).2 u
      replace hg : coequalizer.π _ _ ≫ g = u := hg
      have h : (copower.obj (i.obj a.left)).map ((nerve j).map (r • 𝟙 (j.obj b))) ≫ u =
          (r • 𝟙 (P (a.left, b))) ≫ u := by
        rw [← hg]
        exact coequalizer.condition_assoc _ _ _
      have h' := congrArg (value j) h
      rw [value_map_comp, value_smul, hu] at h'
      change (𝟙 _ ≫ a.hom) ≫ _ = (𝟙 _ ≫ a.hom) ≫ _
      simpa [scalar] using h'
  · rintro _ _ _ ⟨p | p⟩
    · exact ⟨hXY (Sum.inl (Sum.inl p)), hXY (Sum.inr (Sum.inl p))⟩
    · exact ⟨hXY (Sum.inl (Sum.inr p)), hXY (Sum.inr (Sum.inr p))⟩

end ContinuousLinear

end Canon
