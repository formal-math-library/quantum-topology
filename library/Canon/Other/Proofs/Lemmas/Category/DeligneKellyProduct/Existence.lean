import Canon.Other.Proofs.Lemmas.Category.DeligneKellyProduct.PureTensor
import Canon.Other.Proofs.Lemmas.Category.LocallyPresentable.DenseFamily
import Mathlib.CategoryTheory.Adjunction.FullyFaithful

/-!
# Existence of Deligne–Kelly products

Locally presentable linear categories have a Deligne–Kelly product: the pure tensors of continuous
linear functors are universal among bifunctors which are linear and cocontinuous in each variable,
for all natural transformations.
-/

open CategoryTheory Limits Opposite

namespace Canon

universe w u u₁ u₂

namespace ContinuousLinear

variable {k : Type w} [CommRing k]
  {C : Type u₁} [Category.{w} C] [Preadditive C] [Linear k C]
  {D : Type u₂} [Category.{w} D] [Preadditive D] [Linear k D]
  {L : Type u} [Category.{w} L] [Preadditive L] [Linear k L] [HasColimitsOfSize.{w, w} L]
  {ℬ : Type w} [SmallCategory ℬ] {j : ℬ ⥤ D} [j.IsDense]
  {𝒜 : Type w} [SmallCategory 𝒜] {i : 𝒜 ⥤ C} [i.IsDense]

variable {F : C ⥤ D ⥤ L}

variable (j i) in
include i in
/-- For a bifunctor cocontinuous in each variable and an object `l` of its target, the right
adjoints in the first variable form a continuous linear functor. -/
theorem exists_rightAdjointFamily [j.Full] [j.Faithful] [HasColimitsOfSize.{w, w} C]
    [HasColimitsOfSize.{w, w} D] (hF : IsCocontinuousBilinear k F) (l : L) :
    ∃ R : Product k j C, ∃ e : ∀ (c : C) (b : ℬ),
      ((F.obj c).obj (j.obj b) ⟶ l) ≃ₗ[k] (c ⟶ R.obj.obj (op b)),
      (∀ {c c' : C} (b : ℬ) (f : c ⟶ c') (u : (F.obj c').obj (j.obj b) ⟶ l),
        e c b ((F.map f).app (j.obj b) ≫ u) = f ≫ e c' b u) ∧
      ∀ (c : C) {b b' : ℬ} (h : b ⟶ b') (u : (F.obj c).obj (j.obj b') ⟶ l),
        e c b ((F.obj c).map (j.map h) ≫ u) = e c b' u ≫ R.obj.map h.op := by
  have hc (b : ℬ) : (F.flip.obj (j.obj b)).IsLeftAdjoint := by
    obtain ⟨_, _, _⟩ := hF.cocontinuousLinear_right (j.obj b)
    exact isLeftAdjoint_of_isDense i _
  let adj (b : ℬ) := Adjunction.ofIsLeftAdjoint (F.flip.obj (j.obj b))
  let G (b : ℬ) := (F.flip.obj (j.obj b)).rightAdjoint.obj l
  let e (c : C) (b : ℬ) : ((F.obj c).obj (j.obj b) ⟶ l) ≃ (c ⟶ G b) := (adj b).homEquiv c l
  have hl {c c' : C} (b : ℬ) (f : c ⟶ c') (u : (F.obj c').obj (j.obj b) ⟶ l) :
      e c b ((F.map f).app (j.obj b) ≫ u) = f ≫ e c' b u :=
    (adj b).homEquiv_naturality_left f u
  let m {b b' : ℬ} (h : b ⟶ b') : G b' ⟶ G b :=
    e _ b ((F.obj _).map (j.map h) ≫ (e _ b').symm (𝟙 _))
  have hr (c : C) {b b' : ℬ} (h : b ⟶ b') (u : (F.obj c).obj (j.obj b') ⟶ l) :
      e c b ((F.obj c).map (j.map h) ≫ u) = e c b' u ≫ m h := by
    have hu : (F.map (e c b' u)).app (j.obj b') ≫ (e _ b').symm (𝟙 _) = u :=
      (e c b').injective ((hl b' _ _).trans (by simp))
    simp only [m]
    rw [← hl, ← NatTrans.naturality_assoc, hu]
  let R : ℬᵒᵖ ⥤ C :=
    { obj := fun b ↦ G b.unop
      map := fun h ↦ m h.unop
      map_id := fun b ↦ by
        simp [m]
      map_comp := fun {b b' b''} h h' ↦ by
        have := hr (G b.unop) h'.unop ((F.obj _).map (j.map h.unop) ≫ (e _ _).symm (𝟙 _))
        simpa [m] using this }
  let el (c : C) (b : ℬ) : ((F.obj c).obj (j.obj b) ⟶ l) ≃ₗ[k] (c ⟶ G b) :=
    { e c b with
      map_add' := fun u v ↦ by
        have := (hF.cocontinuousLinear_right (j.obj b)).additive
        exact adjunction_homEquiv_add (adj b) u v
      map_smul' := fun r u ↦ by
        obtain ⟨_, _, _⟩ := hF.cocontinuousLinear_right (j.obj b)
        exact adjunction_homEquiv_smul (adj b) r u }
  have hR : property k j R := by
    refine ⟨fun c ↦ ?_, fun r b ↦ ?_⟩
    · have : (F.obj c).IsLeftAdjoint := by
        obtain ⟨_, _, _⟩ := hF.cocontinuousLinear_left c
        exact isLeftAdjoint_of_isDense j _
      let adj' := Adjunction.ofIsLeftAdjoint (F.obj c)
      refine Adjunction.isIso_unit_app_of_iso (realizationAdjunction j)
        (X := (F.obj c).rightAdjoint.obj l) (NatIso.ofComponents (fun b ↦ Equiv.toIso
          (((e c b.unop).symm.trans (adj'.homEquiv _ l)).trans Equiv.ulift.symm))
          fun {b b'} h ↦ ?_)
      ext (x : c ⟶ G b.unop)
      refine ULift.ext _ _ ?_
      change adj'.homEquiv _ l ((e c b'.unop).symm (x ≫ m h.unop)) =
        j.map h.unop ≫ adj'.homEquiv _ l ((e c b.unop).symm x)
      rw [← adj'.homEquiv_naturality_left]
      congr 1
      apply (e c b'.unop).injective
      rw [hr]
      simp
    · obtain ⟨_, _, _⟩ := hF.cocontinuousLinear_left (G b)
      change e (G b) b ((F.obj _).map (j.map (j.preimage _)) ≫ (e _ b).symm (𝟙 _)) = _
      rw [Functor.map_preimage, Functor.map_smul, Linear.smul_comp, CategoryTheory.Functor.map_id,
        Category.id_comp]
      exact ((el (G b) b).map_smul r _).trans
          (congrArg (r • ·) ((e (G b) b).apply_symm_apply (𝟙 _)))
  exact ⟨⟨R, hR⟩, el, hl, hr⟩

variable [HasColimitsOfSize.{w, w} C] [HasColimitsOfSize.{w, w} D] [j.Full] [j.Faithful]
  [(property k j (C := C)).ι.IsRightAdjoint]

include i in
/-- Every bifunctor cocontinuous in each variable extends along the generators. -/
theorem exists_extension_generators [HasColimitsOfSize.{w, w} (Product k j C)]
    (hF : IsCocontinuousBilinear k F) :
    ∃ G : Product k j C ⥤ L, IsCocontinuousLinear k G ∧
      Nonempty (generators k j i ⋙ G ≅ i.prod j ⋙ Functor.uncurry.obj F) := by
  let K := generators k j i
  have : K.IsDense := isDense_generators k j i
  obtain ⟨G, hG, -, hK⟩ := exists_linearExtension (y := K) (i.prod j ⋙ Functor.uncurry.obj F)
    fun l ↦ by
      obtain ⟨R, e, hl, hr⟩ := exists_rightAdjointFamily j i hF l
      let pe (x : 𝒜 × ℬ) : (K.obj x ⟶ R) ≃ₗ[k] (i.obj x.1 ⟶ R.obj.obj (op x.2)) :=
        { pointEquiv k j (i.obj x.1) x.2 R with
          map_add' := fun φ ψ ↦ ((pointEquiv_apply k j (φ + ψ)).trans
            (Preadditive.comp_add _ _ _ _ (φ.hom.app (op x.2)) (ψ.hom.app (op x.2)))).trans
            (congrArg₂ (· + ·) (pointEquiv_apply k j φ).symm (pointEquiv_apply k j ψ).symm)
          map_smul' := fun r φ ↦ ((pointEquiv_apply k j (r • φ)).trans
            (Linear.comp_smul _ _ _ _ r (φ.hom.app (op x.2)))).trans
            (congrArg (r • ·) (pointEquiv_apply k j φ).symm) }
      refine ⟨R, ⟨NatIso.ofComponents (fun x ↦ LinearEquiv.toModuleIso
        ((pe x.unop).trans (e (i.obj x.unop.1) x.unop.2).symm)) fun {x x'} f ↦ ?_⟩⟩
      ext (φ : K.obj x.unop ⟶ R)
      change (e (i.obj x'.unop.1) x'.unop.2).symm (pe x'.unop (K.map f.unop ≫ φ)) =
        ((F.map (i.map f.unop.1)).app (j.obj x'.unop.2) ≫
          (F.obj (i.obj x.unop.1)).map (j.map f.unop.2)) ≫
            (e (i.obj x.unop.1) x.unop.2).symm (pe x.unop φ)
      rw [LinearEquiv.symm_apply_eq, Category.assoc, hl, hr, LinearEquiv.apply_symm_apply]
      have hf : f.unop = Prod.mkHom f.unop.1 (𝟙 x'.unop.2) ≫ Prod.mkHom (𝟙 x.unop.1) f.unop.2 :=
        Prod.ext (Category.comp_id _).symm (Category.id_comp _).symm
      obtain ⟨g, rfl⟩ := (pointEquiv k j (i.obj x.unop.1) x.unop.2 R).symm.surjective φ
      have h₁ := map_left_comp k j i f.unop.1 x'.unop.2 (g ≫ R.obj.map f.unop.2.op)
      have h₂ := map_right_comp k j i x.unop.1 f.unop.2 g
      have key := ((congrArg (fun z ↦ K.map z ≫
        (pointEquiv k j (i.obj x.unop.1) x.unop.2 R).symm g) hf).trans
          ((congrArg (· ≫ _) (K.map_comp _ _)).trans (Category.assoc _ _ _))).trans
            ((congrArg (_ ≫ ·) h₂).trans h₁)
      exact ((congrArg (pointEquiv k j _ _ R) key).trans (Equiv.apply_symm_apply _ _)).trans
        (congrArg (fun z ↦ i.map f.unop.1 ≫ z ≫ R.obj.map f.unop.2.op)
          ((pointEquiv k j (i.obj x.unop.1) x.unop.2 R).apply_symm_apply g).symm)
  exact ⟨G, hG, hK⟩

variable {G G' : Product k j C ⥤ L}

omit [HasColimitsOfSize.{w, w} L] in
include i in
/-- Transformations of cocontinuous linear functors out of the product are those of their
composites with pure tensors. -/
theorem postcomp_map_bijective (hG : IsCocontinuousLinear k G) :
    Function.Bijective (fun η : G ⟶ G' ↦ Functor.whiskerLeft (pureTensor k j (C := C))
      ((Functor.whiskeringRight D _ L).map η)) := by
  have := isDense_generators k j i
  have := hG.preservesColimits
  have hB := (isCocontinuousBilinear_pureTensor k j (C := C)).comp k hG
  have (c : C) := (hB.cocontinuousLinear_left c).preservesColimits
  have (d : D) := (hB.cocontinuousLinear_right d).preservesColimits
  have hK := whiskerLeft_bijective_of_isDense (generators k j i) G G'
  refine ⟨fun η θ h ↦ hK.1 (NatTrans.ext (funext fun x ↦
    congr(($h).app (i.obj x.1) |>.app (j.obj x.2)))), fun θ ↦ ?_⟩
  obtain ⟨η, hη⟩ := hK.2
    { app := fun x ↦ (θ.app (i.obj x.1)).app (j.obj x.2)
      naturality := fun x y f ↦ by
        have h₁ := congr(($(θ.naturality (i.map f.1))).app (j.obj x.2))
        have h₂ := (θ.app (i.obj y.1)).naturality (j.map f.2)
        change G.map (_ ≫ _) ≫ _ = _ ≫ G'.map (_ ≫ _)
        dsimp at h₁ h₂ ⊢
        exact (congrArg (· ≫ _) (G.map_comp _ _)).trans ((Category.assoc _ _ _).trans
          ((congrArg (_ ≫ ·) h₂).trans ((Category.assoc _ _ _).symm.trans
            ((congrArg (· ≫ _) h₁).trans ((Category.assoc _ _ _).trans
              (congrArg (_ ≫ ·) (G'.map_comp _ _).symm)))))) }
  exact ⟨η, (whiskerLeft₂_bijective_of_isDense j i _ _).1 (NatTrans.ext (funext fun a ↦
    NatTrans.ext (funext fun b ↦ congr(($hη).app (a, b)))))⟩

include i in
/-- Every bifunctor cocontinuous in each variable factors through pure tensors. -/
theorem exists_factorization [HasColimitsOfSize.{w, w} (Product k j C)]
    (hF : IsCocontinuousBilinear k F) :
    ∃ G : Product k j C ⥤ L, IsCocontinuousLinear k G ∧
      Nonempty (pureTensor k j ⋙ (Functor.whiskeringRight D _ L).obj G ≅ F) := by
  obtain ⟨G, hG, ⟨θ⟩⟩ := exists_extension_generators (j := j) (i := i) hF
  refine ⟨G, hG, ?_⟩
  let B' := pureTensor k j (C := C) ⋙ (Functor.whiskeringRight D _ L).obj G
  have hB := (isCocontinuousBilinear_pureTensor k j (C := C)).comp k hG
  have (c : C) := (hF.cocontinuousLinear_left c).preservesColimits
  have (d : D) := (hF.cocontinuousLinear_right d).preservesColimits
  have (c : C) := (hB.cocontinuousLinear_left c).preservesColimits
  have (d : D) := (hB.cocontinuousLinear_right d).preservesColimits
  let W := (Functor.whiskeringLeft ℬ D L).obj j
  let curryIso : i ⋙ B' ⋙ W ≅ i ⋙ F ⋙ W :=
    NatIso.ofComponents (fun a ↦ NatIso.ofComponents (fun b ↦ θ.app (a, b))
      (fun {b b'} h ↦ by
        have := θ.hom.naturality (Prod.mkHom (𝟙 a) h)
        simp [generators, B', W] at this ⊢
        exact this))
      (fun {a a'} f ↦ by
        ext b
        have := θ.hom.naturality (Prod.mkHom f (𝟙 b))
        simp [generators, B', W] at this ⊢
        exact this)
  obtain ⟨α, hα⟩ := (whiskerLeft₂_bijective_of_isDense j i B' F).2 curryIso.hom
  obtain ⟨β, hβ⟩ := (whiskerLeft₂_bijective_of_isDense j i F B').2 curryIso.inv
  refine ⟨{ hom := α, inv := β, hom_inv_id := ?_, inv_hom_id := ?_ }⟩
  · refine (whiskerLeft₂_bijective_of_isDense j i B' B').1 ?_
    simp only [Functor.whiskerRight_comp, Functor.whiskerLeft_comp]
    exact ((congrArg₂ (· ≫ ·) hα hβ).trans curryIso.hom_inv_id).trans rfl
  · refine (whiskerLeft₂_bijective_of_isDense j i F F).1 ?_
    simp only [Functor.whiskerRight_comp, Functor.whiskerLeft_comp]
    exact ((congrArg₂ (· ≫ ·) hβ hα).trans curryIso.inv_hom_id).trans rfl

variable (L) in
include i in
/-- Composition with pure tensors identifies cocontinuous linear functors with bifunctors
cocontinuous in each variable. -/
theorem isEquivalence_postcomp [HasColimitsOfSize.{w, w} (Product k j C)] :
    ((isCocontinuousBilinear_pureTensor k j (C := C)).postcomp k L).IsEquivalence where
  faithful := ⟨fun {G G'} f g h ↦ ObjectProperty.hom_ext _
    ((postcomp_map_bijective (i := i) G.property).1 congr(($h).hom))⟩
  full := ⟨fun {G G'} θ ↦ by
    obtain ⟨η, hη⟩ := (postcomp_map_bijective (i := i) (G' := G'.obj) G.property).2 θ.hom
    exact ⟨ObjectProperty.homMk η, ObjectProperty.hom_ext _ hη⟩⟩
  essSurj := ⟨fun F ↦ by
    obtain ⟨G, hG, ⟨e⟩⟩ := exists_factorization (j := j) (i := i) F.property
    exact ⟨⟨G, hG⟩, ⟨ObjectProperty.isoMk _ e⟩⟩⟩

end ContinuousLinear

open ContinuousLinear

/-- Locally presentable linear categories have a Deligne–Kelly product, and composition with it is
an equivalence of categories, not only of groupoids. -/
theorem exists_isDeligneKellyProduct (k : Type w) [CommRing k]
    (C : Type u₁) [Category.{w} C] [Preadditive C] [Linear k C] [IsLocallyPresentable.{w} C]
    (D : Type u₂) [Category.{w} D] [Preadditive D] [Linear k D] [IsLocallyPresentable.{w} D] :
    ∃ (P : Type (max u₁ w)) (_ : Category.{w} P) (_ : Preadditive P) (_ : Linear k P)
      (_ : IsLocallyPresentable.{w} P) (B : C ⥤ D ⥤ P) (hB : IsDeligneKellyProduct k B),
      ∀ (L : Type u) [Category.{w} L] [Preadditive L] [Linear k L] [HasColimitsOfSize.{w, w} L],
        (hB.isCocontinuousBilinear.postcomp k L).IsEquivalence := by
  have := hasColimitsOfSize_of_isLocallyPresentable C
  have := hasColimitsOfSize_of_isLocallyPresentable D
  obtain ⟨κ, _, _, ℬ, _, j, _, _, _, hj⟩ := exists_dense_generator D
  obtain ⟨_, _, _, 𝒜, _, i, _, _, _, -⟩ := exists_dense_generator C
  have := isRightAdjoint_ι k j (C := C) hj
  have hP := isLocallyPresentable k j (C := C) hj
  have := hasColimitsOfSize_of_isLocallyPresentable (Product k j C)
  have hB : IsDeligneKellyProduct k (pureTensor k j (C := C)) :=
    { isLocallyPresentable := hP
      isCocontinuousBilinear := isCocontinuousBilinear_pureTensor k j
      isEquivalence := fun L _ _ _ _ ↦ by
        have := hasColimitsOfSize_of_isLocallyPresentable L
        have := isEquivalence_postcomp (k := k) (j := j) (i := i) L
        exact inferInstanceAs
          ((isCocontinuousBilinear_pureTensor k j).postcomp k
              L).asEquivalence.core.functor.IsEquivalence }
  exact ⟨_, _, _, _, hP, _, hB, fun L _ _ _ _ ↦ isEquivalence_postcomp (i := i) L⟩

end Canon
