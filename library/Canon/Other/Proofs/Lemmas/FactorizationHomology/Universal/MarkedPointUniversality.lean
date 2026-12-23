import Canon.Other.Proofs.Lemmas.Category.LoopedAction.MarkedPointComparison
import Canon.Other.Proofs.Lemmas.Category.LoopedAction.MarkedPointLinear
import Canon.Other.Proofs.Lemmas.Category.LoopedAction.MarkedPointTransformations
import Canon.Other.Proofs.Lemmas.FactorizationHomology.Universal.MarkedPointCocone
import Canon.Other.Proofs.Lemmas.FactorizationHomology.Universal.MarkedPointLiftBalanced

/-!
# Factorization homology with a marked point

When the cocone off a point is universal, the category at the marked point with the cocone of the
balanced bifunctor into it is the factorization homology of the surface with the marked point.

See more: Ben-Zvi, Brochier, Jordan, *Quantum character varieties and braided module categories*,
Section 5.

## Main results

* `Canon.isFactorizationHomology_markedPointCocone`
-/

open CategoryTheory Limits MonoidalCategory
open MonoidalLeftAction

noncomputable section

namespace Canon

universe w v u u' uS uE

variable {k : Type w} [CommRing k] {A : Type u} [Category.{v} A] [MonoidalCategory A]
  [BraidedCategory A] [BalancedBraided A] [Preadditive A] [Linear k A]
  {S : Type uS} [TopologicalSpace S] [T2Space S] {o : SurfaceOrientation S}
  {d : DiscEmbeddings o 1}

attribute [local instance] endofunctorMonoidalCategory
attribute [local instance] MarkedInterval.BoundaryAction.monoidal

open RightActionEnd

/-- An isomorphism of cocones at a marked point, backwards. -/
def MarkedPointCocone.Hom.symm {E : Type uE} [Category.{v} E] [Preadditive E] [Linear k E]
    {M : Type u'} [Category.{v} M] [Preadditive M] [Linear k M] [MonoidalLeftAction A M]
    [BraidedModuleCategory A M] {σ σ' : MarkedPointCocone k A E M d} (f : σ.Hom σ') :
    σ'.Hom σ where
  hom := f.hom.symm
  insertion_comm := fun {r} e a X ↦ by
    let i := ((precompAction A E M).obj a).mapIso (((f.hom.iso r).app ⟨e⟩).app X)
    let j := ((f.hom.iso (r + 1)).app ⟨d.punctureInterval.join r e⟩).app (Fin.cons a X)
    show i.inv ≫ _ = _ ≫ j.inv
    rw [Iso.inv_comp_eq, ← Category.assoc, Iso.eq_comp_inv]
    exact (f.insertion_comm e a X).symm

/-- An insertion square after a functor, from those of the two steps. -/
private theorem insertion_square {C : Type uE} [Category.{v} C] {U V W U₁ V₁ W₁ T R : C}
    {s : U ⟶ V} {n : V ⟶ W} {sn : U ⟶ W} {δ : U ⟶ U₁} {δ' : V ⟶ V₁} {δ'' : W ⟶ W₁}
    {b : U₁ ⟶ V₁} {c : V₁ ⟶ W₁} {ι : U₁ ⟶ T} {g : T ⟶ R} {j : W₁ ⟶ R}
    (hb : b ≫ c ≫ j = ι ≫ g) (hs : s ≫ δ' = δ ≫ b) (hn : n ≫ δ'' = δ' ≫ c) (hsn : sn = s ≫ n) :
    (δ ≫ ι) ≫ g = sn ≫ δ'' ≫ j := by
  rw [hsn, Category.assoc, Category.assoc, reassoc_of% hn, reassoc_of% hs, hb]

variable {M : Type u'} [Category.{v} M] [Preadditive M] [Linear k M] [MonoidalLeftAction A M]
  [BraidedModuleCategory A M] [IsLocallyPresentable.{v} M]
  [HasColimitsOfSize.{v, v} M] [∀ X : A, (actionLeft M X).Additive]
  [∀ X : A, (actionLeft M X).Linear k]
  [∀ X : A, PreservesColimitsOfSize.{v, v} (actionLeft M X)]
  [∀ m : M, (actionRight A m).Additive] [∀ m : M, (actionRight A m).Linear k]
  [∀ m : M, PreservesColimitsOfSize.{v, v} (actionRight A m)]
  [IsFinitelyAccessibleCategory.{v} A]
  {D : PresentableLinearCategory.{w, v, max u' v} k}
  {σ : DiscCocone k A D (o.restrict (U := {d.centrePoint}ᶜ) isClosed_singleton.isOpen_compl)}
  (B : d.punctureInterval.BoundaryAction σ) {G : D.carrier ⥤ A} [G.Additive] [G.Linear k]
  [PreservesColimitsOfSize.{v, v} G] [G.ReflectsIsomorphisms]
  (adj : B.act.flip.obj σ.distinguished ⊣ G) [∀ P a, IsIso (tau adj P a)]
  (L : LoopedAction B.act) (c : CoendCowedge A) (μB : c.pt ⟶ (algebra adj).X)
  (hA : RightDualFamily.{v} A)
  (hμ : ∀ (V : A) [HasRightDual V], c.ι V ≫ μB = transpose adj (L.contraction σ.distinguished V))
  (hdual : ∀ V : A, IsFinitelyPresentable.{v} V → Nonempty (HasRightDual V))
  (hloop : ∀ {r : ℕ}
    (e : DiscEmbeddings (o.restrict (U := {d.centrePoint}ᶜ) isClosed_singleton.isOpen_compl) r)
    (a : A) (X : Fin r → A),
    (L.loop a).hom.app (σ.value.obj e X) = (B.insertion.loopIso e a X).hom)

/-- The category at the marked point. -/
abbrev markedPointCategory : PresentableLinearCategory.{w, v, max u' v} k :=
  loopModuleCategory M c μB hA k

/-- The cocone of the category at the marked point. -/
def markedPointCocone :
    MarkedPointCocone k A (markedPointCategory (k := k) (M := M) B adj c μB hA).carrier M d :=
  markedPointCoconeOfBalanced B (loopTensorBalanced (M := M) adj c μB hA L hμ hdual)
    (loopTensor_isCocontinuousBilinear adj c μB hA) (loopShift_tensor adj c μB hA) hloop

variable (hσ : σ.IsUniversal) {E : PresentableLinearCategory.{w, v, max u' v} k}

omit [IsFinitelyAccessibleCategory.{v} A] [G.ReflectsIsomorphisms]
  [∀ P a, IsIso (tau adj P a)] in
theorem loopTensor_flip_comp (Φ : markedPointCategory (k := k) (M := M) B adj c μB hA ⟶ E)
    (m : M) :
    ∃ _ : ((loopTensor adj M c μB hA).flip.obj m ⋙ Φ.functor).Additive,
      ((loopTensor adj M c μB hA).flip.obj m ⋙ Φ.functor).Linear k ∧
        PreservesColimitsOfSize.{v, v} ((loopTensor adj M c μB hA).flip.obj m ⋙ Φ.functor) := by
  have h := (loopTensor_isCocontinuousBilinear (k := k) adj c μB hA).cocontinuousLinear_right m
  let F : D.carrier ⥤ (markedPointCategory (k := k) (M := M) B adj c μB hA).carrier :=
    (loopTensor adj M c μB hA).flip.obj m
  have : F.Additive := h.additive
  have : F.Linear k := h.linear
  have : PreservesColimitsOfSize.{v, v} F := h.preservesColimits
  have := Φ.additive
  have := Φ.linear
  have := Φ.preservesColimits
  exact ⟨inferInstanceAs (F ⋙ Φ.functor).Additive, inferInstanceAs ((F ⋙ Φ.functor).Linear k),
    inferInstanceAs (PreservesColimitsOfSize.{v, v} (F ⋙ Φ.functor))⟩

/-- The functors out of the values given by a functor out of the category at a marked point. -/
abbrev markedPointRestrict (Φ : markedPointCategory (k := k) (M := M) B adj c μB hA ⟶ E) (m : M) :
    ObjectProperty.FullSubcategory (fun F : D.carrier ⥤ E.carrier ↦
      ∃ _ : F.Additive, F.Linear k ∧ PreservesColimitsOfSize.{v, v} F) :=
  ⟨(loopTensor adj M c μB hA).flip.obj m ⋙ Φ.functor, loopTensor_flip_comp B adj c μB hA Φ m⟩

variable {Φ Φ' : markedPointCategory (k := k) (M := M) B adj c μB hA ⟶ E}

include hσ in
omit [G.ReflectsIsomorphisms] in
/-- An isomorphism of cocones gives transformations at every value, compatible with the
balancing. -/
theorem exists_natTrans_of_hom
    (f : ((markedPointCocone B adj L c μB hA hμ hdual hloop).postcomp Φ).Hom
      ((markedPointCocone B adj L c μB hA hμ hdual hloop).postcomp Φ')) :
    ∃ α : Φ.functor ⟶ Φ'.functor, ∀ {r : ℕ}
      (e : DiscEmbeddings (o.restrict (U := {d.centrePoint}ᶜ) isClosed_singleton.isOpen_compl) r)
      (X : Fin r → A) (m : M),
      α.app (((loopTensor adj M c μB hA).obj (σ.value.obj e X)).obj m) =
        (((f.hom.iso r).hom.app ⟨e⟩).app X).app m := by
  have := hσ E
  have := Φ.preservesColimits
  let R := markedPointRestrict B adj c μB hA Φ
  let R' := markedPointRestrict B adj c μB hA Φ'
  let t (m : M) : (σ.postcompTransformations E).obj (R m) ⟶
      (σ.postcompTransformations E).obj (R' m) :=
    { app := fun r ↦ Functor.whiskerRight (f.hom.iso r).hom
        ((Functor.whiskeringRight _ _ _).obj ((evaluation M E.carrier).obj m))
      relabel_comm := fun π ↦ by
        ext e X; exact congr_app (congr_app (congr_app (f.hom.relabel_comm π) e) X) m
      fuse_comm := fun r ↦ by
        ext e X; exact congr_app (congr_app (congr_app (f.hom.fuse_comm r) e) X) m
      unit_comm := fun r ↦ by
        ext e X; exact congr_app (congr_app (congr_app (f.hom.unit_comm r) e) X) m }
  let z (m : M) : (R m).1 ⟶ (R' m).1 :=
    ((σ.postcompTransformations E).preimage (t m)).hom
  have hz (m : M) {r : ℕ}
      (e : DiscEmbeddings (o.restrict (U := {d.centrePoint}ᶜ) isClosed_singleton.isOpen_compl) r)
      (X : Fin r → A) : (z m).app (σ.value.obj e X) = (((f.hom.iso r).hom.app ⟨e⟩).app X).app m :=
    congr_app (congr_app (congrArg (fun s ↦ DiscCocone.Transformation.app s r)
      ((σ.postcompTransformations E).map_preimage (t m))) ⟨e⟩) X
  have hnat : ∀ (P : D.carrier) {m m' : M} (g : m ⟶ m'),
      Φ.functor.map (((loopTensor adj M c μB hA).obj P).map g) ≫ (z m').app P =
        (z m).app P ≫ Φ'.functor.map (((loopTensor adj M c μB hA).obj P).map g) := fun P m m' g ↦
    congr_app (DiscCocone.natTrans_ext_values hσ (R m).2 (R' m').2
      (η := Functor.whiskerRight ((loopTensor adj M c μB hA).flip.map g) Φ.functor ≫ z m')
      (θ := z m ≫ Functor.whiskerRight ((loopTensor adj M c μB hA).flip.map g) Φ'.functor)
      fun r e X ↦ (congrArg (_ ≫ ·) (hz m' e X)).trans
        (((((f.hom.iso r).hom.app ⟨e⟩).app X).naturality g).trans
          (congrArg (· ≫ _) (hz m e X).symm))) P
  let ζ (P : D.carrier) : (loopTensor adj M c μB hA).obj P ⋙ Φ.functor ⟶
      (loopTensor adj M c μB hA).obj P ⋙ Φ'.functor :=
    { app := fun m ↦ (z m).app P, naturality := fun _ _ g ↦ hnat P g }
  have hshift : ∀ (P : D.carrier) (a : A) (m : M),
      Φ.functor.map (loopShift adj c μB hA P a m).hom ≫ (z m).app ((B.act.obj a).obj P) =
        (z (a ⊙ₗ m)).app P ≫ Φ'.functor.map (loopShift adj c μB hA P a m).hom := fun P a m ↦ by
    obtain ⟨_, _, _⟩ := (R' m).2
    obtain ⟨_, _, _⟩ := B.colinear.cocontinuousLinear_left a
    let s (Ψ : markedPointCategory (k := k) (M := M) B adj c μB hA ⟶ E) :
        (markedPointRestrict B adj c μB hA Ψ (a ⊙ₗ m)).1 ⟶
          B.act.obj a ⋙ (markedPointRestrict B adj c μB hA Ψ m).1 :=
      { app := fun P ↦ Ψ.functor.map (loopShift adj c μB hA P a m).hom
        naturality := fun _ _ g ↦ (Ψ.functor.map_comp _ _).symm.trans
          ((congrArg (fun t ↦ Ψ.functor.map t) (loopShift_natural_left adj c μB hA g a m)).trans
            (Ψ.functor.map_comp _ _)) }
    refine congr_app (DiscCocone.natTrans_ext_values hσ (R (a ⊙ₗ m)).2
      (G := B.act.obj a ⋙ (R' m).1) ⟨inferInstance, inferInstance, inferInstance⟩
      (η := s Φ ≫ Functor.whiskerLeft (B.act.obj a) (z m)) (θ := z (a ⊙ₗ m) ≫ s Φ')
      fun r e X ↦ ?_) P
    change Φ.functor.map (loopShift adj c μB hA (σ.value.obj e X) a m).hom ≫
        (z m).app ((B.act.obj a).obj (σ.value.obj e X)) =
      (z (a ⊙ₗ m)).app (σ.value.obj e X) ≫
        Φ'.functor.map (loopShift adj c μB hA (σ.value.obj e X) a m).hom
    let Kc := ((loopTensor adj M c μB hA).map (B.insertion.comparisonAt e a X).hom).app m
    have hi : (((f.hom.iso r).hom.app ⟨e⟩).app X).app (a ⊙ₗ m) ≫
        Φ'.functor.map ((loopShift adj c μB hA (σ.value.obj e X) a m).hom ≫ Kc) =
      Φ.functor.map ((loopShift adj c μB hA (σ.value.obj e X) a m).hom ≫ Kc) ≫
        (((f.hom.iso (r + 1)).hom.app ⟨d.punctureInterval.join r e⟩).app (Fin.cons a X)).app m :=
      congr_app (f.insertion_comm e a X) m
    have hn : Φ.functor.map Kc ≫ (z m).app (σ.value.obj _ (Fin.cons a X)) =
        (z m).app _ ≫ Φ'.functor.map Kc :=
      (z m).naturality (B.insertion.comparisonAt e a X).hom
    have : IsIso (Φ'.functor.map Kc) :=
      (Φ'.functor.mapIso (((loopTensor adj M c μB hA).mapIso
        (B.insertion.comparisonAt e a X)).app m)).isIso_hom
    refine (cancel_mono (Φ'.functor.map Kc)).1 ?_
    simp only [Category.assoc]
    rw [← hn, hz, hz]
    exact (Category.assoc _ _ _).symm.trans ((congrArg (· ≫ _)
      (Φ.functor.map_comp _ _).symm).trans (hi.symm.trans
        (congrArg (_ ≫ ·) (Φ'.functor.map_comp _ _))))
  let F : LoopModule M c μB ⥤ E.carrier := Φ.functor
  have : PreservesColimitsOfSize.{v, v} F := Φ.preservesColimits
  obtain ⟨α, hα⟩ := exists_natTrans_loopTensor adj c μB hA (Φ := F) ζ
    (fun g m ↦ (z m).naturality g) hshift
  exact ⟨α, fun e X m ↦ (hα _ m).trans (hz m e X)⟩

omit [∀ m : M, (actionRight A m).Additive] [∀ m : M, (actionRight A m).Linear k]
  [∀ m : M, PreservesColimitsOfSize.{v, v} (actionRight A m)] [IsFinitelyAccessibleCategory.{v} A]
  [G.Additive] [G.Linear k] [PreservesColimitsOfSize.{v, v} G] [G.ReflectsIsomorphisms] in
/-- Transformations out of the category at the marked point are fixed on inserted objects. -/
theorem markedPointCategory_natTrans_ext {α β : Φ.functor ⟶ Φ'.functor}
    (h : ∀ m, α.app (((loopTensor adj M c μB hA).obj σ.distinguished).obj m) =
      β.app (((loopTensor adj M c μB hA).obj σ.distinguished).obj m)) : α = β := by
  let F : LoopModule M c μB ⥤ E.carrier := Φ.functor
  have : PreservesColimitsOfSize.{v, v} F := Φ.preservesColimits
  exact loopModule_natTrans_ext adj c μB hA (Φ := F) h

include hσ in
omit [G.ReflectsIsomorphisms] in
/-- Composing with the cocone at the marked point is fully faithful. -/
theorem postcompFunctor_full_faithful :
    ((markedPointCocone (M := M) B adj L c μB hA hμ hdual hloop).postcompFunctor E).Full ∧
      ((markedPointCocone (M := M) B adj L c μB hA hμ hdual hloop).postcompFunctor E).Faithful := by
  refine ⟨⟨fun {Φ Φ'} f => ?_⟩, ⟨fun {Φ Φ' η θ} h => ?_⟩⟩
  · obtain ⟨α, hα⟩ := exists_natTrans_of_hom B adj L c μB hA hμ hdual hloop hσ f
    obtain ⟨β, hβ⟩ := exists_natTrans_of_hom B adj L c μB hA hμ hdual hloop hσ f.symm
    let j : Φ.functor ≅ Φ'.functor :=
      { hom := α
        inv := β
        hom_inv_id := markedPointCategory_natTrans_ext B adj c μB hA fun m =>
          (congrArg₂ (· ≫ ·) (hα (DiscEmbeddings.empty _) Fin.elim0 m)
            (hβ (DiscEmbeddings.empty _) Fin.elim0 m)).trans
            (congr_app (congr_app (congr_app (f.hom.iso 0).hom_inv_id _) Fin.elim0) m)
        inv_hom_id := markedPointCategory_natTrans_ext B adj c μB hA fun m =>
          (congrArg₂ (· ≫ ·) (hβ (DiscEmbeddings.empty _) Fin.elim0 m)
            (hα (DiscEmbeddings.empty _) Fin.elim0 m)).trans
            (congr_app (congr_app (congr_app (f.hom.iso 0).inv_hom_id _) Fin.elim0) m) }
    refine ⟨⟨j⟩, MarkedPointCocone.Hom.ext (DiscCocone.Hom.ext (funext fun r => Iso.ext ?_))⟩
    ext e X m
    exact hα e.as X m
  · refine PresentableLinearCategory.hom₂_ext fun X => ?_
    exact congr_app (markedPointCategory_natTrans_ext B adj c μB hA
      (α := η.iso.hom) (β := θ.iso.hom) fun m =>
        congr_app (congr_app (congr_app (congrArg
          (fun g => ((MarkedPointCocone.Hom.hom g).iso 0).hom)
          h) ⟨DiscEmbeddings.empty _⟩) Fin.elim0) m) X

variable (τ : MarkedPointCocone k A E M d)

omit [IsLocallyPresentable.{v} M] [HasColimitsOfSize.{v, v} M]
  [∀ X : A, (actionLeft M X).Additive] [∀ X : A, (actionLeft M X).Linear k]
  [∀ X : A, PreservesColimitsOfSize.{v, v} (actionLeft M X)]
  [∀ m : M, (actionRight A m).Additive] [∀ m : M, (actionRight A m).Linear k]
  [∀ m : M, PreservesColimitsOfSize.{v, v} (actionRight A m)]
  [IsFinitelyAccessibleCategory.{v} A] in
theorem liftBifunctor_distinguished :
    IsCocontinuousLinear k ((τ.liftBifunctor hσ).obj σ.distinguished) := by
  let i : (τ.toDiscCocone.value.obj (DiscEmbeddings.empty _) Fin.elim0) ≅
      (τ.liftBifunctor hσ).obj σ.distinguished :=
    (NatIso.ofComponents (fun m => τ.liftValueIso hσ (DiscEmbeddings.empty _) Fin.elim0 m)
      fun f => τ.liftValueIso_natural hσ (DiscEmbeddings.empty _) Fin.elim0 f).symm
  have := τ.additive_value (DiscEmbeddings.empty _) Fin.elim0
  have := τ.linear_value (DiscEmbeddings.empty _) Fin.elim0
  have := τ.preservesColimits_value (DiscEmbeddings.empty _) Fin.elim0
  have := Functor.additive_of_iso i
  exact ⟨this, Functor.linear_of_iso k i, preservesColimits_of_natIso i⟩

include hloop hμ hA hσ hdual in
/-- Every cocone at the marked point comes from the category at it. -/
theorem exists_postcomp_iso :
    ∃ Φ : markedPointCategory (k := k) (M := M) B adj c μB hA ⟶ E,
      Nonempty ((markedPointCocone B adj L c μB hA hμ hdual hloop).postcomp Φ ≅ τ) := by
  have := hσ E
  let Q := τ.liftBalanced hσ B hloop
  have hO := liftBifunctor_distinguished hσ τ
  have : (Q.functor.obj σ.distinguished).Additive := hO.additive
  have : (Q.functor.obj σ.distinguished).Linear k := hO.linear
  have : PreservesColimitsOfSize.{v, v} (Q.functor.obj σ.distinguished) := hO.preservesColimits
  have (m : M) : PreservesColimitsOfShape WalkingParallelPair (Q.functor.flip.obj m) := by
    have : PreservesColimitsOfSize.{v, v} (Q.functor.flip.obj m) :=
      ((τ.liftObjects hσ).obj m).2.2.2
    have : PreservesColimitsOfSize.{0, 0} (Q.functor.flip.obj m) :=
      preservesSmallestColimits_of_preservesColimits _
    infer_instance
  have : PreservesColimitsOfSize.{0, 0} G := preservesSmallestColimits_of_preservesColimits _
  have : HasColimitsOfSize.{0, 0} D.carrier := by
    obtain ⟨κ, _, _⟩ := D.isLocallyPresentable.exists_cardinal
    have : HasColimitsOfSize.{v, v} D.carrier :=
      IsCardinalLocallyPresentable.toHasColimitsOfSize κ
    exact hasSmallestColimitsOfHasColimits _
  let Φ : markedPointCategory (k := k) (M := M) B adj c μB hA ⟶ E :=
    { functor := Q.desc M adj c μB
      additive := Q.desc_additive adj c μB
      linear := Q.desc_linear adj c μB
      preservesColimits := Q.desc_preservesColimits adj c μB }
  refine ⟨Φ, ?_⟩
  let θ (m : M) : (markedPointRestrict B adj c μB hA Φ m).1 ≅ ((τ.liftObjects hσ).obj m).1 :=
    NatIso.ofComponents (fun P => Q.descIso adj c μB hA hμ P m)
      fun g => Q.descIso_natural_left adj c μB hA hμ g m
  let i (m : M) : (σ.postcompTransformations E).obj (markedPointRestrict B adj c μB hA Φ m) ≅
      τ.evalFunctor.obj m :=
    (σ.postcompTransformations E).mapIso (ObjectProperty.isoMk _ (θ m)) ≪≫
      (τ.liftObjectsIso hσ).app m
  let v {r : ℕ}
      (e : DiscEmbeddings (o.restrict (U := {d.centrePoint}ᶜ) isClosed_singleton.isOpen_compl) r)
      (X : Fin r → A) :
      ((loopTensor adj M c μB hA).obj (σ.value.obj e X)) ⋙ Φ.functor ≅
        τ.toDiscCocone.value.obj e X :=
    NatIso.ofComponents
      (fun m => Q.descIso adj c μB hA hμ (σ.value.obj e X) m ≪≫ τ.liftValueIso hσ e X m)
      fun {m m'} g => by
        refine ((Category.assoc _ _ _).symm.trans ((congrArg (· ≫ _)
          (Q.descIso_natural_right adj c μB hA hμ (σ.value.obj e X) g)).trans
            ((Category.assoc _ _ _).trans (Eq.trans ?_ (Category.assoc _ _ _).symm))))
        exact congrArg (_ ≫ ·) (τ.liftValueIso_natural hσ e X g)
  let f : ((markedPointCocone B adj L c μB hA hμ hdual hloop).postcomp Φ).Hom τ :=
    { hom :=
        { iso := fun r => NatIso.ofComponents
            (fun e => NatIso.ofComponents (fun X => v e.as X) fun {X Y} g => by
              ext m; exact (((i m).hom.app r).app e).naturality g)
            fun {e e'} p => by
              ext X m; exact congr_app (((i m).hom.app r).naturality p) X
          relabel_comm := fun π => by
            ext e X m; exact congr_app (congr_app ((i m).hom.relabel_comm π) e) X
          fuse_comm := fun r => by
            ext e X m; exact congr_app (congr_app ((i m).hom.fuse_comm r) e) X
          unit_comm := fun r => by
            ext e X m; exact congr_app (congr_app ((i m).hom.unit_comm r) e) X }
      insertion_comm := fun {r} e a X => by
        ext m
        exact insertion_square (τ.liftShift_value hσ e B a X m)
          (Q.descIso_shift adj c μB hA hμ (σ.value.obj e X) a m)
          (Q.descIso_natural_left adj c μB hA hμ (B.insertion.comparisonAt e a X).hom m)
          (Φ.functor.map_comp _ _) }
  refine ⟨Iso.mk f f.symm ?_ ?_⟩
  · exact MarkedPointCocone.Hom.ext (DiscCocone.Hom.ext (funext fun r =>
      (f.hom.iso r).self_symm_id))
  · exact MarkedPointCocone.Hom.ext (DiscCocone.Hom.ext (funext fun r =>
      (f.hom.iso r).symm_self_id))

include hσ in
/-- The category at a marked point is the factorization homology of the surface with the marked
point. -/
theorem isFactorizationHomology_markedPointCocone :
    (markedPointCocone (M := M) B adj L c μB hA hμ hdual hloop).IsFactorizationHomology := fun _ =>
  { faithful := (postcompFunctor_full_faithful B adj L c μB hA hμ hdual hloop hσ).2
    full := (postcompFunctor_full_faithful B adj L c μB hA hμ hdual hloop hσ).1
    essSurj := ⟨fun τ => exists_postcomp_iso B adj L c μB hA hμ hdual hloop hσ τ⟩ }

end Canon

end
