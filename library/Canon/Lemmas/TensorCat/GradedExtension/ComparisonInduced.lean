/-
Comparisons pulled back along induced bimodule functors.
-/
import Canon.Lemmas.TensorCat.GradedExtension.ComparisonScalar
import Canon.Lemmas.TensorCat.GradedExtension.Frame

/-!
# Comparisons along induced functors

An induced functor `H` between composites, followed by a comparison, is a comparison; so
equivalences of bimodule categories with induced isomorphisms of the composites pull frames back.

* `TensorCat.GradedExtension.Comparison.precomp`: the comparison.
* `TensorCat.GradedExtension.Comparison.assocMap_precomp_eq_smul`: its associativity isomorphism
  is `r • a` when the induced isomorphisms carry `a` to the old one up to `r`.
* `TensorCat.GradedExtension.Comparison.isInducedIso_of_comparison`: conversely, isomorphisms
  between two comparisons are induced.
* `TensorCat.GradedExtension.Frame.precomp`: the frame.
-/

noncomputable section

namespace TensorCat

open CategoryTheory MonoidalCategory

open scoped MonoidalLeftAction MonoidalRightAction

open Functor.LaxLeftLinear Functor.OplaxLeftLinear Functor.LaxRightLinear
  Functor.OplaxRightLinear

universe w t

namespace GradedExtension

variable {k : Type w} [Field k] {C : FinTensorCat.{w, w, w + 1} k} {G : Type t} [Group G]
  {E : GradedExtension C G}

theorem leftLineator_comp {Q Q' : FinBimodCat k C C} (H : Q ⟶ Q') (q : Q' ⟶ E.toBimod)
    (d : C.carrier) (y : Q.carrier) :
    leftLineator (H ≫ q) d y =
      (intoTotal q).map (δₗ H.toFunctor d y) ≫ leftLineator q d (H.toFunctor.obj y) :=
  rfl

theorem rightLineator_comp {Q Q' : FinBimodCat k C C} (H : Q ⟶ Q') (q : Q' ⟶ E.toBimod)
    (y : Q.carrier) (d : C.carrier) :
    rightLineator (H ≫ q) y d =
      (intoTotal q).map (δᵣ H.toFunctor y d) ≫ rightLineator q (H.toFunctor.obj y) d :=
  rfl

namespace Comparison

variable {M N Q M' N' Q' : FinBimodCat k C C} {c : FinBimodCat.Composite M N Q}
  {c' : FinBimodCat.Composite M' N' Q'} {F : M ⟶ M'} {F' : N ⟶ N'} {H : Q ⟶ Q'}
  {θ : ∀ (u : M.carrier) (v : N.carrier),
    H.toFunctor.obj ((c.functor.functor.obj u).obj v) ≅
      (c'.functor.functor.obj (F.toFunctor.obj u)).obj (F'.toFunctor.obj v)}
  {a : M' ⟶ E.toBimod} {b : N' ⟶ E.toBimod} {q : Q' ⟶ E.toBimod}

/-- A comparison after an induced isomorphism. -/
def precomp (hθ : c.IsInducedIso c' F F' H θ) (κ : Comparison c' a b q) :
    Comparison c (F ≫ a) (F' ≫ b) (H ≫ q) where
  iso u v := (intoTotal q).mapIso (θ u v) ≪≫ κ.iso _ _
  naturality_left {u u'} f v := by
    have h := hθ.1 f (𝟙 v)
    simp only [CategoryTheory.Functor.map_id, Category.comp_id] at h
    suffices H' : (intoTotal q).map (H.toFunctor.map ((c.functor.functor.map f).app v) ≫
          (θ u' v).hom) ≫ (κ.iso (F.toFunctor.obj u') (F'.toFunctor.obj v)).hom =
        (intoTotal q).map (θ u v).hom ≫ (κ.iso (F.toFunctor.obj u) (F'.toFunctor.obj v)).hom ≫
          (intoTotal a).map (F.toFunctor.map f) ▷ (intoTotal b).obj (F'.toFunctor.obj v) by
      rw [Functor.map_comp, Category.assoc, ← Category.assoc ((intoTotal q).map (θ u v).hom)] at H'
      exact H'
    rw [h, Functor.map_comp_assoc, κ.naturality_left]
  naturality_right u {v v'} f := by
    have h := hθ.1 (𝟙 u) f
    simp only [CategoryTheory.Functor.map_id, NatTrans.id_app, Category.id_comp] at h
    suffices H' : (intoTotal q).map (H.toFunctor.map ((c.functor.functor.obj u).map f) ≫
          (θ u v').hom) ≫ (κ.iso (F.toFunctor.obj u) (F'.toFunctor.obj v')).hom =
        (intoTotal q).map (θ u v).hom ≫ (κ.iso (F.toFunctor.obj u) (F'.toFunctor.obj v)).hom ≫
          (intoTotal a).obj (F.toFunctor.obj u) ◁ (intoTotal b).map (F'.toFunctor.map f) by
      rw [Functor.map_comp, Category.assoc, ← Category.assoc ((intoTotal q).map (θ u v).hom)] at H'
      exact H'
    rw [h, Functor.map_comp_assoc, κ.naturality_right]
  balancing u β v := by
    have h := hθ.2.1 u β v
    suffices H' : (intoTotal q).map (H.toFunctor.map (c.functor.balancing u β v).hom ≫
          (θ u (β ⊙ₗ v)).hom) ≫ (κ.iso (F.toFunctor.obj u) (F'.toFunctor.obj (β ⊙ₗ v))).hom ≫
            ((intoTotal a).obj (F.toFunctor.obj u) ◁ (intoTotal b).map (δₗ F'.toFunctor β v) ≫
              (intoTotal a).obj (F.toFunctor.obj u) ◁
                leftLineator b β (F'.toFunctor.obj v)) =
        (intoTotal q).map (θ (u ⊙ᵣ β) v).hom ≫
          (κ.iso (F.toFunctor.obj (u ⊙ᵣ β)) (F'.toFunctor.obj v)).hom ≫
            ((intoTotal a).map (δᵣ F.toFunctor u β) ▷ (intoTotal b).obj (F'.toFunctor.obj v) ≫
              rightLineator a (F.toFunctor.obj u) β ▷ (intoTotal b).obj (F'.toFunctor.obj v)) ≫
              (α_ ((intoTotal a).obj (F.toFunctor.obj u)) (E.ι.obj β).obj
                ((intoTotal b).obj (F'.toFunctor.obj v))).hom by
      rw [Functor.map_comp, Category.assoc, ← MonoidalCategory.whiskerLeft_comp,
        ← comp_whiskerRight, ← Category.assoc ((intoTotal q).map (θ (u ⊙ᵣ β) v).hom),
        ← Category.assoc ((intoTotal q).map (θ u (β ⊙ₗ v)).hom)] at H'
      exact H'
    rw [Category.assoc, ← reassoc_of% κ.naturality_right (F.toFunctor.obj u),
      ← Functor.map_comp_assoc, Category.assoc, h, Functor.map_comp_assoc, Functor.map_comp_assoc,
      κ.balancing, reassoc_of% κ.naturality_left]
  left d u v := by
    have h := hθ.2.2.1 d u v
    suffices H' : (intoTotal q).map (H.toFunctor.map (δₗ (c.functor.functor.flip.obj v) d u) ≫
          δₗ H.toFunctor d ((c.functor.functor.obj u).obj v)) ≫
            leftLineator q d (H.toFunctor.obj ((c.functor.functor.obj u).obj v)) ≫
              (E.ι.obj d).obj ◁ (intoTotal q).map (θ u v).hom ≫
                (E.ι.obj d).obj ◁ (κ.iso (F.toFunctor.obj u) (F'.toFunctor.obj v)).hom =
        (intoTotal q).map (θ (d ⊙ₗ u) v).hom ≫
          (κ.iso (F.toFunctor.obj (d ⊙ₗ u)) (F'.toFunctor.obj v)).hom ≫
            ((intoTotal a).map (δₗ F.toFunctor d u) ▷ (intoTotal b).obj (F'.toFunctor.obj v) ≫
              leftLineator a d (F.toFunctor.obj u) ▷ (intoTotal b).obj (F'.toFunctor.obj v)) ≫
              (α_ (E.ι.obj d).obj ((intoTotal a).obj (F.toFunctor.obj u))
                ((intoTotal b).obj (F'.toFunctor.obj v))).hom by
      rw [Functor.map_comp, Category.assoc, ← MonoidalCategory.whiskerLeft_comp,
        ← comp_whiskerRight, ← Category.assoc ((intoTotal q).map (θ (d ⊙ₗ u) v).hom),
        ← Category.assoc ((intoTotal q).map (δₗ H.toFunctor d
          ((c.functor.functor.obj u).obj v)))] at H'
      exact H'
    rw [Category.assoc, ← reassoc_of% leftLineator_naturality q d (θ u v).hom,
      ← Functor.map_comp_assoc, Category.assoc, h, Functor.map_comp_assoc, Functor.map_comp_assoc,
      κ.left, reassoc_of% κ.naturality_left]
  right u v d := by
    have h := hθ.2.2.2 u v d
    suffices H' : (intoTotal q).map (H.toFunctor.map (δᵣ (c.functor.functor.obj u) v d) ≫
          δᵣ H.toFunctor ((c.functor.functor.obj u).obj v) d) ≫
            rightLineator q (H.toFunctor.obj ((c.functor.functor.obj u).obj v)) d ≫
              (intoTotal q).map (θ u v).hom ▷ (E.ι.obj d).obj ≫
                (κ.iso (F.toFunctor.obj u) (F'.toFunctor.obj v)).hom ▷ (E.ι.obj d).obj =
        (intoTotal q).map (θ u (v ⊙ᵣ d)).hom ≫
          (κ.iso (F.toFunctor.obj u) (F'.toFunctor.obj (v ⊙ᵣ d))).hom ≫
            ((intoTotal a).obj (F.toFunctor.obj u) ◁ (intoTotal b).map (δᵣ F'.toFunctor v d) ≫
              (intoTotal a).obj (F.toFunctor.obj u) ◁ rightLineator b (F'.toFunctor.obj v) d) ≫
              (α_ ((intoTotal a).obj (F.toFunctor.obj u))
                ((intoTotal b).obj (F'.toFunctor.obj v)) (E.ι.obj d).obj).inv by
      rw [Functor.map_comp, Category.assoc, ← MonoidalCategory.whiskerLeft_comp,
        ← comp_whiskerRight, ← Category.assoc ((intoTotal q).map (θ u (v ⊙ᵣ d)).hom),
        ← Category.assoc ((intoTotal q).map (δᵣ H.toFunctor
          ((c.functor.functor.obj u).obj v) d))] at H'
      exact H'
    rw [Category.assoc, ← reassoc_of% rightLineator_naturality q (θ u v).hom d,
      ← Functor.map_comp_assoc, Category.assoc, h, Functor.map_comp_assoc, Functor.map_comp_assoc,
      κ.right, reassoc_of% κ.naturality_right]

/-- Isomorphisms that turn a comparison into a comparison of composed functors are induced. -/
theorem isInducedIso_of_comparison [(intoTotal q).Faithful] (κ : Comparison c' a b q)
    (κ₀ : Comparison c (F ≫ a) (F' ≫ b) (H ≫ q))
    (h : ∀ u v, (intoTotal q).map (θ u v).hom ≫ (κ.iso _ _).hom = (κ₀.iso u v).hom) :
    c.IsInducedIso c' F F' H θ := by
  refine ⟨fun {u u' v v'} f f' => ?_, fun u β v => ?_, fun d u v => ?_, fun u v d => ?_⟩
  · apply (intoTotal q).map_injective
    rw [← cancel_mono (κ.iso _ _).hom]
    simp only [Functor.map_comp, Category.assoc]
    have n := κ₀.naturality_left f v
    have n' := κ₀.naturality_right u' f'
    change (intoTotal q).map (H.toFunctor.map _) ≫ _ = _ at n n'
    rw [h, κ.naturality_right, reassoc_of% κ.naturality_left]
    erw [n']
    refine (Category.assoc _ _ _).symm.trans ((congrArg (· ≫ _) n).trans
      ((Category.assoc _ _ _).trans ?_))
    erw [reassoc_of% h]
    rfl
  · apply (intoTotal q).map_injective
    rw [← cancel_mono ((κ.iso (F.toFunctor.obj u) _).hom ≫
      (intoTotal a).obj (F.toFunctor.obj u) ◁ leftLineator b β (F'.toFunctor.obj v))]
    simp only [Functor.map_comp, Category.assoc]
    have e := κ₀.balancing u β v
    change (intoTotal q).map (H.toFunctor.map _) ≫ _ = _ at e
    rw [leftLineator_comp, rightLineator_comp] at e
    rw [κ.balancing, reassoc_of% κ.naturality_left, reassoc_of% h,
      reassoc_of% κ.naturality_right, reassoc_of% h, ← MonoidalCategory.whiskerLeft_comp,
      ← comp_whiskerRight_assoc]
    exact e
  · apply (intoTotal q).map_injective
    rw [← cancel_mono (leftLineator q d _ ≫ (E.ι.obj d).obj ◁ (κ.iso _ _).hom)]
    simp only [Functor.map_comp, Category.assoc]
    have e := κ₀.left d u v
    rw [leftLineator_comp, leftLineator_comp] at e
    rw [κ.left, reassoc_of% κ.naturality_left, reassoc_of% h,
      reassoc_of% leftLineator_naturality q d (θ u v).hom, ← MonoidalCategory.whiskerLeft_comp,
      h, ← comp_whiskerRight_assoc]
    erw [Category.assoc] at e
    exact e
  · apply (intoTotal q).map_injective
    rw [← cancel_mono (rightLineator q _ d ≫ (κ.iso _ _).hom ▷ (E.ι.obj d).obj)]
    simp only [Functor.map_comp, Category.assoc]
    have e := κ₀.right u v d
    rw [rightLineator_comp, rightLineator_comp] at e
    rw [κ.right, reassoc_of% κ.naturality_right, reassoc_of% h,
      reassoc_of% rightLineator_naturality q (θ u v).hom d, ← comp_whiskerRight, h,
      ← MonoidalCategory.whiskerLeft_comp_assoc]
    erw [Category.assoc] at e
    exact e

end Comparison

namespace Comparison

variable {M₁ M₂ M₃ M₁₂ M₂₃ X M₁' M₂' M₃' M₁₂' M₂₃' X' : FinBimodCat k C C}
  {cP : FinBimodCat.Composite M₁ M₂ M₁₂} {cX : FinBimodCat.Composite M₁₂ M₃ X}
  {cQ : FinBimodCat.Composite M₂ M₃ M₂₃} {cY : FinBimodCat.Composite M₁ M₂₃ X}
  {cP' : FinBimodCat.Composite M₁' M₂' M₁₂'} {cX' : FinBimodCat.Composite M₁₂' M₃' X'}
  {cQ' : FinBimodCat.Composite M₂' M₃' M₂₃'} {cY' : FinBimodCat.Composite M₁' M₂₃' X'}
  {F₁ : M₁ ⟶ M₁'} {F₂ : M₂ ⟶ M₂'} {F₃ : M₃ ⟶ M₃'} {FP : M₁₂ ⟶ M₁₂'} {FQ : M₂₃ ⟶ M₂₃'}
  {FX : X ⟶ X'}
  {θP : ∀ (u : M₁.carrier) (v : M₂.carrier),
    FP.toFunctor.obj ((cP.functor.functor.obj u).obj v) ≅
      (cP'.functor.functor.obj (F₁.toFunctor.obj u)).obj (F₂.toFunctor.obj v)}
  {θX : ∀ (u : M₁₂.carrier) (v : M₃.carrier),
    FX.toFunctor.obj ((cX.functor.functor.obj u).obj v) ≅
      (cX'.functor.functor.obj (FP.toFunctor.obj u)).obj (F₃.toFunctor.obj v)}
  {θQ : ∀ (u : M₂.carrier) (v : M₃.carrier),
    FQ.toFunctor.obj ((cQ.functor.functor.obj u).obj v) ≅
      (cQ'.functor.functor.obj (F₂.toFunctor.obj u)).obj (F₃.toFunctor.obj v)}
  {θY : ∀ (u : M₁.carrier) (v : M₂₃.carrier),
    FX.toFunctor.obj ((cY.functor.functor.obj u).obj v) ≅
      (cY'.functor.functor.obj (F₁.toFunctor.obj u)).obj (FQ.toFunctor.obj v)}
  {a₁ : M₁' ⟶ E.toBimod} {a₂ : M₂' ⟶ E.toBimod} {a₃ : M₃' ⟶ E.toBimod}
  {aP : M₁₂' ⟶ E.toBimod} {aQ : M₂₃' ⟶ E.toBimod} {q : X' ⟶ E.toBimod}
  (hP : cP.IsInducedIso cP' F₁ F₂ FP θP) (hX : cX.IsInducedIso cX' FP F₃ FX θX)
  (hQ : cQ.IsInducedIso cQ' F₂ F₃ FQ θQ) (hY : cY.IsInducedIso cY' F₁ FQ FX θY)
  (kP : Comparison cP' a₁ a₂ aP) (kX : Comparison cX' aP a₃ q)
  (kQ : Comparison cQ' a₂ a₃ aQ) (kY : Comparison cY' a₁ aQ q)
  [(intoTotal q).Full] [(intoTotal q).Faithful]
  [(intoTotal (FX ≫ q)).Full] [(intoTotal (FX ≫ q)).Faithful]

/-- The induced isomorphisms carry the associativity isomorphism of the pulled back comparisons
to that of the comparisons. -/
theorem assocMap_precomp (u : M₁.carrier) (v : M₂.carrier) (x : M₃.carrier) :
    FX.toFunctor.map (assocMap (kP.precomp hP) (kX.precomp hX) (kQ.precomp hQ)
        (kY.precomp hY) u v x).hom ≫ (θY u _).hom ≫
          (cY'.functor.functor.obj (F₁.toFunctor.obj u)).map (θQ v x).hom =
      (θX _ x).hom ≫ (cX'.functor.functor.map (θP u v).hom).app (F₃.toFunctor.obj x) ≫
        (assocMap kP kX kQ kY (F₁.toFunctor.obj u) (F₂.toFunctor.obj v)
          (F₃.toFunctor.obj x)).hom := by
  apply (intoTotal q).map_injective
  rw [← cancel_mono ((kY.iso _ _).hom ≫ (intoTotal a₁).obj _ ◁ (kQ.iso _ _).hom)]
  simp only [Functor.map_comp, Category.assoc]
  rw [map_assocMap, reassoc_of% kX.naturality_left, reassoc_of% kY.naturality_right]
  have h := map_assocMap (kP.precomp hP) (kX.precomp hX) (kQ.precomp hQ) (kY.precomp hY) u v x
  change (intoTotal q).map (FX.toFunctor.map _) ≫ ((intoTotal q).map (θY u _).hom ≫ _) ≫
      (intoTotal a₁).obj (F₁.toFunctor.obj u) ◁ ((intoTotal aQ).map (θQ v x).hom ≫ _) =
    ((intoTotal q).map (θX _ x).hom ≫ _) ≫
      ((intoTotal aP).map (θP u v).hom ≫ _) ▷ (intoTotal a₃).obj (F₃.toFunctor.obj x) ≫ _ at h
  rw [MonoidalCategory.whiskerLeft_comp, comp_whiskerRight] at h
  erw [Category.assoc, Category.assoc, Category.assoc] at h
  exact h

/-- If the induced isomorphisms carry `a` to the associativity isomorphism of the comparisons
up to the scalar `r`, the pulled back comparisons have associativity isomorphism `r • a`. -/
theorem assocMap_precomp_eq_smul [FX.toFunctor.Faithful] {r : k} {u : M₁.carrier} {v : M₂.carrier}
    {x : M₃.carrier}
    {f : (cX.functor.functor.obj ((cP.functor.functor.obj u).obj v)).obj x ⟶
      (cY.functor.functor.obj u).obj ((cQ.functor.functor.obj v).obj x)}
    (hf : (θX _ x).hom ≫ (cX'.functor.functor.map (θP u v).hom).app (F₃.toFunctor.obj x) ≫
        (assocMap kP kX kQ kY (F₁.toFunctor.obj u) (F₂.toFunctor.obj v)
          (F₃.toFunctor.obj x)).hom =
      r • (FX.toFunctor.map f ≫ (θY u _).hom ≫
        (cY'.functor.functor.obj (F₁.toFunctor.obj u)).map (θQ v x).hom)) :
    (assocMap (kP.precomp hP) (kX.precomp hX) (kQ.precomp hQ) (kY.precomp hY) u v x).hom =
      r • f := by
  obtain ⟨_, hl, -⟩ := FX.isRightExactLinear
  apply FX.toFunctor.map_injective
  rw [← cancel_mono ((θY u _).hom ≫
    (cY'.functor.functor.obj (F₁.toFunctor.obj u)).map (θQ v x).hom), assocMap_precomp, hf,
    FX.toFunctor.map_smul, Linear.smul_comp]

end Comparison

namespace Frame

variable {M M' : G → FinBimodCat k C C}
  {t : ∀ {g h m : G}, g * h = m → FinBimodCat.Composite (M g) (M h) (M m)}
  {t' : ∀ {g h m : G}, g * h = m → FinBimodCat.Composite (M' g) (M' h) (M' m)}

/-- A frame pulled back along equivalences with induced isomorphisms. -/
def precomp (K : E.Frame t') (Φ : ∀ g, M g ⟶ M' g) (hΦ : ∀ g, (Φ g).toFunctor.IsEquivalence)
    {θ : ∀ {g h m : G} (p : g * h = m) (u : (M g).carrier) (v : (M h).carrier),
      (Φ m).toFunctor.obj (((t p).functor.functor.obj u).obj v) ≅
        ((t' p).functor.functor.obj ((Φ g).toFunctor.obj u)).obj ((Φ h).toFunctor.obj v)}
    (hθ : ∀ {g h m : G} (p : g * h = m),
      (t p).IsInducedIso (t' p) (Φ g) (Φ h) (Φ m) (θ p)) :
    E.Frame t where
  map g := Φ g ≫ K.map g
  full g := by
    have := hΦ g
    exact inferInstanceAs ((Φ g).toFunctor ⋙ intoTotal (K.map g)).Full
  faithful g := by
    have := hΦ g
    exact inferInstanceAs ((Φ g).toFunctor ⋙ intoTotal (K.map g)).Faithful
  essImage g x := by
    have := hΦ g
    refine ⟨fun hx => ?_, fun ⟨u, ⟨e⟩⟩ => (K.essImage g x).2 ⟨_, ⟨e⟩⟩⟩
    obtain ⟨u, ⟨e⟩⟩ := (K.essImage g x).1 hx
    exact ⟨(Φ g).toFunctor.objPreimage u,
      ⟨(intoTotal (K.map g)).mapIso ((Φ g).toFunctor.objObjPreimageIso u) ≪≫ e⟩⟩
  cmp p := (K.cmp p).precomp (hθ p)

end Frame

end GradedExtension

end TensorCat

end
