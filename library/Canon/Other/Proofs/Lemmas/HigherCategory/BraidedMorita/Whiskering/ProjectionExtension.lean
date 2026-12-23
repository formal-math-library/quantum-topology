import Canon.Other.Proofs.Lemmas.HigherCategory.BraidedMorita.Whiskering.TripleExtension

/-!
# Extending the projection of triples to pairs

Out of pairs of an object of `C` and one of the composite `Q` of `D` and `G`, functors cocontinuous
in the second variable are given on triples. Hence the projection of triples to the iterated
composite extends to a monoidal functor on such pairs, cocontinuous in each variable.

See more: Brochier, Jordan, Snyder, *On dualizability of braided tensor categories*,
Definition-Proposition 3.6.
-/

open CategoryTheory Limits MonoidalCategory
open Functor.LaxMonoidal Functor.OplaxMonoidal
open scoped CategoryTheory.Prod

namespace Canon

universe w v u

namespace CentralAlgebraComposition

variable {k : Type w} [CommRing k] {A B E F : BraidedTensorCat.{w, v, u} k}
  {C : CentralAlgebra A B} {D : CentralAlgebra B E} {G : CentralAlgebra E F}
  {P : CentralAlgebra A E} {Q : CentralAlgebra B F} {T : CentralAlgebra A F}
  (γP : CentralAlgebraComposition C D P) (γT : CentralAlgebraComposition P G T)
  (γQ : CentralAlgebraComposition D G Q)

/-- The projection of triples to pairs of an object of `C` and one of `Q`. -/
abbrev pairBox : C.carrier × (D.carrier × G.carrier) ⥤ C.carrier × Q.carrier :=
  (𝟭 C.carrier).prod γQ.proj

/-- The middle isomorphism over `E` between values of the projection of triples to pairs. -/
noncomputable def pairBoxMiddle (e : E.carrier) :
    (pairBox (C := C) γQ).obj (leftE e) ⟶ (pairBox (C := C) γQ).obj (rightE e) :=
  𝟙 (𝟙_ C.carrier) ×ₘ γQ.middle.hom.app e

/-- Tensoring the middle isomorphism over `E` with a triple is tensoring it in `Q`. -/
theorem whiskeredMiddle_pairBoxMiddle (z : C.carrier × (D.carrier × G.carrier)) (e : E.carrier) :
    whiskeredMiddle (pairBox (C := C) γQ) (pairBoxMiddle γQ) z e =
      (𝟙 (z.1 ⊗ 𝟙_ C.carrier) ×ₘ whiskeredMiddle
        (l := fun e ↦ (D.rightFunctor.obj e, 𝟙_ G.carrier))
        (r := fun e ↦ (𝟙_ D.carrier, G.leftFunctor.obj e)) γQ.proj
        (fun e ↦ γQ.middle.hom.app e) z.2 e) := by
  refine Prod.ext ?_ rfl
  change 𝟙 _ ≫ z.1 ◁ 𝟙 _ ≫ 𝟙 _ = 𝟙 _
  simp

/-- The middle isomorphisms over `E` cross triples in pairs by the half-braidings. -/
theorem pairBoxMiddle_crosses (e : E.carrier) (y : C.carrier × (D.carrier × G.carrier)) :
    δ (pairBox (C := C) γQ) (leftE e) y ≫
        pairBoxMiddle γQ e ▷ (pairBox (C := C) γQ).obj y ≫
          μ (pairBox (C := C) γQ) (rightE e) y =
      (pairBox (C := C) γQ).map (((𝟙_ (DrinfeldCenter C.carrier)).2.β y.1).hom ×ₘ
          (((D.central.right.obj e).2.β y.2.1).hom ×ₘ
            ((𝟙_ (DrinfeldCenter G.carrier)).2.β y.2.2).hom)) ≫
        whiskeredMiddle (pairBox (C := C) γQ) (pairBoxMiddle γQ) y e ≫
          (pairBox (C := C) γQ).map (((𝟙_ (DrinfeldCenter C.carrier)).2.β y.1).inv ×ₘ
            (((𝟙_ (DrinfeldCenter D.carrier)).2.β y.2.1).inv ×ₘ
              ((G.central.left.obj e).2.β y.2.2).inv)) := by
  refine Prod.ext ?_ (γQ.middle_whiskerRight e y.2)
  change 𝟙 _ ≫ 𝟙 _ ▷ _ ≫ 𝟙 _ =
    ((λ_ y.1).hom ≫ (ρ_ y.1).inv) ≫ (𝟙 _ ≫ y.1 ◁ 𝟙 _ ≫ 𝟙 _) ≫ (ρ_ y.1).hom ≫ (λ_ y.1).inv
  simp

/-- Out of pairs of objects of `C` and `Q`, functors cocontinuous linear in the second variable
are given on triples. -/
theorem extendsAlong_pairBox (L : TensorCat.{w, v, u} k) :
    ExtendsAlong (pairBox (C := C) γQ)
      (IsWhiskeredMiddle (pairBox (C := C) γQ) (pairBoxMiddle γQ))
      (fun H : C.carrier × Q.carrier ⥤ L.carrier ↦
        ∀ c, IsCocontinuousLinear k ((Functor.curry.obj H).obj c)) where
  exists_natIso {H H'} hH hH' θ hθ := by
    let θc : ∀ c, γQ.proj ⋙ (Functor.curry.obj H).obj c ≅ γQ.proj ⋙ (Functor.curry.obj H').obj c :=
      fun c ↦ NatIso.ofComponents (fun y ↦ θ.app (c, y))
        (fun {y y'} g ↦ θ.hom.naturality (𝟙 c ×ₘ g))
    choose η hη using fun c ↦ (γQ.extendsAlong L).exists_natIso (hH c) (hH' c) (θc c)
      (fun x y f hf ↦ by
        obtain ⟨y, e⟩ := hf
        let w := whiskeredMiddle (pairBox (C := C) γQ) (pairBoxMiddle γQ) (c, y) e
        have h := map_conj_comp θ ((ρ_ c).inv ×ₘ 𝟙 (y ⊗ (D.rightFunctor.obj e, 𝟙_ G.carrier)))
          (hθ w (.mk (c, y) e))
          ((ρ_ c).hom ×ₘ 𝟙 (y ⊗ (𝟙_ D.carrier, G.leftFunctor.obj e)))
        refine Eq.trans (congrArg (fun t ↦ H.map t ≫ _) ?_) (h.trans (congrArg (_ ≫ ·) ?_))
        · simp only [w, whiskeredMiddle_pairBoxMiddle]
          refine Prod.ext ?_ ?_
          · change 𝟙 c = (ρ_ c).inv ≫ 𝟙 _ ≫ (ρ_ c).hom
            simp
          · change _ = γQ.proj.map (𝟙 _) ≫ _ ≫ γQ.proj.map (𝟙 _)
            simp
        · change H'.map _ ≫ H'.map w ≫ H'.map _ = H'.map _
          rw [← H'.map_comp, ← H'.map_comp]
          refine congrArg H'.map ?_
          simp only [w, whiskeredMiddle_pairBoxMiddle]
          refine Prod.ext ?_ ?_
          · change (ρ_ c).inv ≫ 𝟙 _ ≫ (ρ_ c).hom = 𝟙 c
            simp
          · change γQ.proj.map (𝟙 _) ≫ _ ≫ γQ.proj.map (𝟙 _) = _
            simp)
    have hc : ∀ {c c' : C.carrier} (f : c ⟶ c') q,
        H.map (f ×ₘ 𝟙 q) ≫ (η c').hom.app q = (η c).hom.app q ≫ H'.map (f ×ₘ 𝟙 q) :=
      fun {c c'} f q ↦ by
      refine (γQ.extendsAlong L).app_eq (hH c) (hH' c')
        (fun q ↦ H.map (f ×ₘ 𝟙 q) ≫ (η c').hom.app q)
        (fun q ↦ (η c).hom.app q ≫ H'.map (f ×ₘ 𝟙 q))
        (fun {q q'} u ↦ ?_) (fun {q q'} u ↦ ?_) (fun y ↦ ?_) q
      · have hn : H.map (𝟙 c' ×ₘ u) ≫ (η c').hom.app q' =
            (η c').hom.app q ≫ H'.map (𝟙 c' ×ₘ u) := (η c').hom.naturality u
        change H.map (𝟙 c ×ₘ u) ≫ _ ≫ _ = (_ ≫ _) ≫ H'.map (𝟙 c' ×ₘ u)
        rw [Category.assoc, ← hn, ← Functor.map_comp_assoc, ← Functor.map_comp_assoc]
        simp
      · have hn : H.map (𝟙 c ×ₘ u) ≫ (η c).hom.app q' =
            (η c).hom.app q ≫ H'.map (𝟙 c ×ₘ u) := (η c).hom.naturality u
        change H.map (𝟙 c ×ₘ u) ≫ _ ≫ _ = (_ ≫ _) ≫ H'.map (𝟙 c' ×ₘ u)
        rw [reassoc_of% hn, ← Functor.map_comp, Category.assoc, ← Functor.map_comp]
        simp
      · have e : (pairBox γQ).map (f ×ₘ 𝟙 y) = f ×ₘ 𝟙 (γQ.proj.obj y) :=
          Prod.ext rfl (γQ.proj.map_id y)
        rw [hη, hη, ← e]
        exact θ.hom.naturality (f ×ₘ 𝟙 y)
    refine ⟨NatIso.ofComponents (fun x ↦ (η x.1).app x.2) (fun {x x'} f ↦ ?_),
      fun x ↦ hη x.1 x.2⟩
    have e : f = (f.1 ×ₘ 𝟙 x.2) ≫ (𝟙 x'.1 ×ₘ f.2) := by simp
    have hn : H.map (𝟙 x'.1 ×ₘ f.2) ≫ (η x'.1).hom.app x'.2 =
        (η x'.1).hom.app x.2 ≫ H'.map (𝟙 x'.1 ×ₘ f.2) := (η x'.1).hom.naturality f.2
    change H.map f ≫ (η x'.1).hom.app x'.2 = (η x.1).hom.app x.2 ≫ H'.map f
    rw [e, H.map_comp, H'.map_comp, Category.assoc, hn, reassoc_of% (hc f.1 x.2)]
  app_eq {H H'} hH hH' f g hf hg hfg p :=
    (γQ.extendsAlong L).app_eq (hH p.1) (hH' p.1) (fun q ↦ f (p.1, q)) (fun q ↦ g (p.1, q))
      (fun u ↦ hf (𝟙 p.1 ×ₘ u)) (fun u ↦ hg (𝟙 p.1 ×ₘ u)) (fun y ↦ hfg (p.1, y)) p.2
  comp_tensorLeft e _ hH c := (hH c).comp (L.isCocontinuousLinear_tensorLeft e)
  comp_tensorRight e _ hH c := (hH c).comp (L.isCocontinuousLinear_tensorRight e)
  tensorLeft_comp p H hH c :=
    ((Q.toTensorCat.isCocontinuousLinear_tensorLeft p.2).comp (hH (p.1 ⊗ c))).of_iso
      (NatIso.ofComponents (fun q ↦ Iso.refl _) fun g ↦ by
        refine (Category.comp_id _).trans (Eq.trans ?_ (Category.id_comp _).symm)
        exact congrArg H.map (Prod.ext (MonoidalCategory.whiskerLeft_id p.1 c).symm rfl))
  tensorRight_comp p H hH c :=
    ((Q.toTensorCat.isCocontinuousLinear_tensorRight p.2).comp (hH (c ⊗ p.1))).of_iso
      (NatIso.ofComponents (fun q ↦ Iso.refl _) fun g ↦ by
        refine (Category.comp_id _).trans (Eq.trans ?_ (Category.id_comp _).symm)
        exact congrArg H.map (Prod.ext (id_whiskerRight (C := C.carrier) c p.1).symm rfl))

/-- The projection of the last two factors extends along the projection to `Q`, respecting the
middle isomorphisms. -/
theorem exists_pairExtension :
    ∃ (R : Q.carrier ⥤ T.carrier) (_ : IsCocontinuousLinear k R)
      (i : γQ.proj ⋙ R ≅ pairPart γP γT), ∀ y e,
      R.map (whiskeredMiddle (l := fun e ↦ (D.rightFunctor.obj e, 𝟙_ G.carrier))
          (r := fun e ↦ (𝟙_ D.carrier, G.leftFunctor.obj e)) γQ.proj
          (fun e ↦ γQ.middle.hom.app e) y e) ≫
          i.hom.app (y ⊗ (𝟙_ D.carrier, G.leftFunctor.obj e)) =
        i.hom.app (y ⊗ (D.rightFunctor.obj e, 𝟙_ G.carrier)) ≫
          whiskeredMiddle (l := fun e ↦ (D.rightFunctor.obj e, 𝟙_ G.carrier))
            (r := fun e ↦ (𝟙_ D.carrier, G.leftFunctor.obj e)) (pairPart γP γT)
            (fun e ↦ (pairMiddle γP γT).hom.app e) y e := by
  let := restrictRightAction D.rightFunctor D.carrier
  let := restrictLeftAction G.leftFunctor G.carrier
  have := T.isLocallyPresentable
  have := pairMiddle_isMonoidal γP γT
  have hb := isCocontinuousBilinear_pairPart γP γT
  obtain ⟨R, hR, i, hi₁, hi₂, hi₃⟩ := γQ.universal.exists_extension
    (middleBalancedFunctor (pairMiddle γP γT)
      (fun d ↦ (hb.cocontinuousLinear_left d).isRightExactLinear)
      (fun g ↦ (hb.cocontinuousLinear_right g).isRightExactLinear)) hb
  let ι : γQ.proj ⋙ R ≅ pairPart γP γT :=
    NatIso.ofComponents (fun y ↦ i y.1 y.2) (fun {y y'} f ↦ by
      have e : f = (f.1 ×ₘ 𝟙 y.2) ≫ (𝟙 y'.1 ×ₘ f.2) := by simp
      have h₁ : R.map (γQ.proj.map (f.1 ×ₘ 𝟙 y.2)) ≫ (i y'.1 y.2).hom =
          (i y.1 y.2).hom ≫ (pairPart γP γT).map (f.1 ×ₘ 𝟙 y.2) := hi₁ f.1 y.2
      have h₂ : R.map (γQ.proj.map (𝟙 y'.1 ×ₘ f.2)) ≫ (i y'.1 y'.2).hom =
          (i y'.1 y.2).hom ≫ (pairPart γP γT).map (𝟙 y'.1 ×ₘ f.2) := hi₂ y'.1 f.2
      change R.map (γQ.proj.map f) ≫ (i y'.1 y'.2).hom = (i y.1 y.2).hom ≫ (pairPart γP γT).map f
      rw [e, γQ.proj.map_comp, R.map_comp, (pairPart γP γT).map_comp]
      exact (Category.assoc _ _ _).trans ((congrArg (_ ≫ ·) h₂).trans
        ((Category.assoc _ _ _).symm.trans ((congrArg (· ≫ _) h₁).trans (Category.assoc _ _ _)))))
  refine ⟨R, hR, ι, fun y e ↦ ?_⟩
  let f : (y.1 ⊗ D.rightFunctor.obj e, y.2) ⟶ y ⊗ (D.rightFunctor.obj e, 𝟙_ G.carrier) :=
    𝟙 (y.1 ⊗ D.rightFunctor.obj e) ×ₘ (ρ_ y.2).inv
  let f' : y ⊗ (𝟙_ D.carrier, G.leftFunctor.obj e) ⟶ (y.1, G.leftFunctor.obj e ⊗ y.2) :=
    (ρ_ y.1).hom ×ₘ ((G.central.left.obj e).2.β y.2).inv
  have : IsIso f := (isIso_prod_iff _ _).2 ⟨inferInstance, inferInstance⟩
  have : IsIso f' :=
    (isIso_prod_iff _ _).2 ⟨(ρ_ y.1).isIso_hom, ((G.central.left.obj e).2.β y.2).isIso_inv⟩
  have hQ : MiddleCrosses (F := D.central.right) (G := G.central.left) γQ.middle :=
    fun e y ↦ γQ.middle_whiskerRight e y
  have h := hi₃ y.1 e y.2
  refine map_conj_cancel ι f f' _ _ ?_
  refine Eq.trans (congrArg (fun t ↦ R.map t ≫ _)
    (middleBalance_eq_whiskeredMiddle hQ y.1 e y.2).symm) (h.trans (congrArg (_ ≫ ·) ?_))
  exact middleBalance_eq_whiskeredMiddle (pairMiddle_crosses γP γT) y.1 e y.2

/-- The projection of the first factor. -/
abbrev firstPart : C.carrier ⥤ T.carrier :=
  inclLeft C.carrier (D.carrier × G.carrier) ⋙ tripleProj γP γT

/-- The projection of the first factor is cocontinuous and linear. -/
theorem isCocontinuousLinear_firstPart : IsCocontinuousLinear k (firstPart γP γT) := by
  refine ((γP.cocontinuousBilinear.cocontinuousLinear_right (𝟙_ D.carrier)).comp
    (γT.cocontinuousBilinear.cocontinuousLinear_right (𝟙_ G.carrier))).of_iso
      (NatIso.ofComponents (fun c ↦ Iso.refl _) fun {c c'} f ↦ ?_)
  exact (Category.comp_id _).trans (Category.id_comp _).symm

/-- The middle isomorphism over `E` of the last two factors, moved to triples. -/
theorem whiskeredMiddle_pairMiddle (y : D.carrier × G.carrier) (e : E.carrier) :
    whiskeredMiddle (l := fun e ↦ (D.rightFunctor.obj e, 𝟙_ G.carrier))
        (r := fun e ↦ (𝟙_ D.carrier, G.leftFunctor.obj e)) (pairPart γP γT)
        (fun e ↦ (pairMiddle γP γT).hom.app e) y e =
      (tripleProj γP γT).map ((λ_ (𝟙_ C.carrier)).inv ×ₘ
          𝟙 (y ⊗ (D.rightFunctor.obj e, 𝟙_ G.carrier))) ≫
        whiskeredMiddle (tripleProj γP γT) (tripleMiddleE γP γT) (𝟙_ C.carrier, y) e ≫
          (tripleProj γP γT).map ((λ_ (𝟙_ C.carrier)).hom ×ₘ
            𝟙 (y ⊗ (𝟙_ D.carrier, G.leftFunctor.obj e))) := by
  refine (whiskeredMiddle_comp (inclRight C.carrier (D.carrier × G.carrier)) (tripleProj γP γT)
    (l := fun e ↦ (D.rightFunctor.obj e, 𝟙_ G.carrier))
    (r := fun e ↦ (𝟙_ D.carrier, G.leftFunctor.obj e)) (tripleMiddleE γP γT) y e).trans ?_
  exact congr_arg₂ (fun a b ↦ (tripleProj γP γT).map a ≫ _ ≫ (tripleProj γP γT).map b)
    (Prod.ext (Functor.prod'_δ_fst _ _ _ _) (Functor.prod'_δ_snd _ _ _ _))
    (Prod.ext (Functor.prod'_μ_fst _ _ _ _) (Functor.prod'_μ_snd _ _ _ _))

/-- The middle isomorphism over `E` of the last two factors, tensored with an object of the first,
is the one tensored with a triple. -/
theorem whiskerLeft_splitPair_pairMiddle (c : C.carrier) (y : D.carrier × G.carrier)
    (e : E.carrier) :
    (firstPart γP γT).obj (c ⊗ 𝟙_ C.carrier) ◁
        whiskeredMiddle (l := fun e ↦ (D.rightFunctor.obj e, 𝟙_ G.carrier))
          (r := fun e ↦ (𝟙_ D.carrier, G.leftFunctor.obj e)) (pairPart γP γT)
          (fun e ↦ (pairMiddle γP γT).hom.app e) y e ≫
        (splitPair (tripleProj γP γT) (c ⊗ 𝟙_ C.carrier)
          (y ⊗ (𝟙_ D.carrier, G.leftFunctor.obj e))).inv =
      (splitPair (tripleProj γP γT) (c ⊗ 𝟙_ C.carrier)
          (y ⊗ (D.rightFunctor.obj e, 𝟙_ G.carrier))).inv ≫
        whiskeredMiddle (tripleProj γP γT) (tripleMiddleE γP γT) (c, y) e := by
  let Φ := tripleProj γP γT
  let u : C.carrier × (D.carrier × G.carrier) := (c ⊗ 𝟙_ C.carrier, 𝟙_ (D.carrier × G.carrier))
  let v : C.carrier × (D.carrier × G.carrier) := (𝟙_ C.carrier, y)
  let a : u ⊗ v ⟶ (c, y) := ((ρ_ _).hom ≫ (ρ_ c).hom) ×ₘ (λ_ y).hom
  let a' : (c, y) ⟶ u ⊗ v := ((ρ_ c).inv ≫ (ρ_ _).inv) ×ₘ (λ_ y).inv
  have haa : a ≫ a' = 𝟙 _ := Prod.ext
    (by change ((ρ_ _).hom ≫ (ρ_ c).hom) ≫ (ρ_ c).inv ≫ (ρ_ _).inv = 𝟙 _; simp)
    (λ_ y).hom_inv_id
  let f : (𝟙_ C.carrier, y ⊗ (D.rightFunctor.obj e, 𝟙_ G.carrier)) ⟶ v ⊗ leftE e :=
    (λ_ (𝟙_ C.carrier)).inv ×ₘ 𝟙 _
  let g : v ⊗ rightE e ⟶ (𝟙_ C.carrier, y ⊗ (𝟙_ D.carrier, G.leftFunctor.obj e)) :=
    (λ_ (𝟙_ C.carrier)).hom ×ₘ 𝟙 _
  have h₁ := whiskerLeft_conj Φ u f (whiskeredMiddle Φ (tripleMiddleE γP γT) v e) g
  have h₂ : Φ.obj u ◁ (Φ.map f ≫ whiskeredMiddle Φ (tripleMiddleE γP γT) v e ≫ Φ.map g) ≫
      μ Φ u (𝟙_ C.carrier, y ⊗ (𝟙_ D.carrier, G.leftFunctor.obj e)) =
      μ Φ u _ ≫ Φ.map (u ◁ f) ≫ (Φ.map (α_ u v (leftE e)).inv ≫
        whiskeredMiddle Φ (tripleMiddleE γP γT) (u ⊗ v) e ≫ Φ.map (α_ u v (rightE e)).hom) ≫
          Φ.map (u ◁ g) := by
    rw [← whiskerLeft_whiskeredMiddle, ← h₁, Functor.Monoidal.μ_δ_assoc]
  have h₃ := whiskeredMiddle_congr Φ (tripleMiddleE γP γT) a a' haa e
  rw [whiskeredMiddle_pairMiddle]
  change Φ.obj u ◁ (Φ.map f ≫ whiskeredMiddle Φ (tripleMiddleE γP γT) v e ≫ Φ.map g) ≫
      μ Φ u _ ≫ Φ.map ((ρ_ _).hom ×ₘ (λ_ _).hom) =
    (μ Φ u _ ≫ Φ.map ((ρ_ _).hom ×ₘ (λ_ _).hom)) ≫
      whiskeredMiddle Φ (tripleMiddleE γP γT) (c, y) e
  refine Eq.trans (Category.assoc _ _ _).symm ?_
  refine Eq.trans (congrArg (fun (t : _ ⟶ Φ.obj (u ⊗ (𝟙_ C.carrier,
    y ⊗ (𝟙_ D.carrier, G.leftFunctor.obj e)))) ↦ t ≫ Φ.map _) h₂) ?_
  rw [h₃]
  simp only [Category.assoc]
  refine congrArg (_ ≫ ·) (Eq.trans ?_ (congrArg (_ ≫ ·) (Category.comp_id _)))
  rw [← Φ.map_comp_assoc, ← Φ.map_comp_assoc, ← Φ.map_comp, ← Φ.map_comp, ← Φ.map_comp,
    ← Φ.map_id]
  congr 1
  · refine congrArg Φ.map (Prod.ext ?_ (Prod.ext ?_ ?_))
    · change (_ ◁ (λ_ (𝟙_ C.carrier)).inv ≫ (α_ _ _ _).inv) ≫
        ((ρ_ _).hom ≫ (ρ_ c).hom) ▷ 𝟙_ C.carrier = (ρ_ _).hom
      monoidal
    · change (𝟙_ D.carrier ◁ 𝟙 _ ≫ (α_ _ y.1 _).inv) ≫ (λ_ y.1).hom ▷ _ = (λ_ _).hom
      monoidal
    · change (𝟙_ G.carrier ◁ 𝟙 _ ≫ (α_ _ y.2 _).inv) ≫ (λ_ y.2).hom ▷ _ = (λ_ _).hom
      monoidal
  · congr 1
    refine congrArg Φ.map (Prod.ext ?_ (Prod.ext ?_ ?_))
    · change ((ρ_ c).inv ≫ (ρ_ _).inv) ▷ 𝟙_ C.carrier ≫ (α_ _ _ _).hom ≫
        _ ◁ (λ_ (𝟙_ C.carrier)).hom ≫ (ρ_ _).hom = 𝟙 _
      monoidal
    · change (λ_ y.1).inv ▷ _ ≫ (α_ _ y.1 _).hom ≫ 𝟙_ D.carrier ◁ 𝟙 _ ≫ (λ_ _).hom = 𝟙 _
      monoidal
    · change (λ_ y.2).inv ▷ _ ≫ (α_ _ y.2 _).hom ≫ 𝟙_ G.carrier ◁ 𝟙 _ ≫ (λ_ _).hom = 𝟙 _
      monoidal

/-- The projection of triples extends to pairs of objects of `C` and `Q`, monoidally and
cocontinuously in each variable, respecting the middle isomorphisms over `E`. -/
theorem exists_tripleExtension :
    ∃ (K : C.carrier × Q.carrier ⥤ T.carrier) (_ : K.Monoidal)
      (_ : IsCocontinuousBilinear k (Functor.curry.obj K))
      (α : pairBox (C := C) γQ ⋙ K ≅ tripleProj γP γT) (_ : NatTrans.IsMonoidal α.hom),
      ∀ z e, K.map (whiskeredMiddle (pairBox (C := C) γQ) (pairBoxMiddle γQ) z e) ≫
          α.hom.app (z ⊗ rightE e) =
        α.hom.app (z ⊗ leftE e) ≫
          whiskeredMiddle (tripleProj γP γT) (tripleMiddleE γP γT) z e := by
  obtain ⟨R, hR, i, hi⟩ := exists_pairExtension γP γT γQ
  let L := firstPart γP γT
  let K : C.carrier × Q.carrier ⥤ T.carrier := L.prod R ⋙ MonoidalCategory.tensor T.carrier
  have hKb : IsCocontinuousBilinear k (Functor.curry.obj K) :=
    { cocontinuousLinear_left := fun c ↦
        (hR.comp (T.toTensorCat.isCocontinuousLinear_tensorLeft (L.obj c))).of_iso
          (NatIso.ofComponents (fun q ↦ Iso.refl _) fun g ↦ by
            refine (Category.comp_id _).trans (Eq.trans ?_ (Category.id_comp _).symm)
            change L.obj c ◁ R.map g = L.map (𝟙 c) ⊗ₘ R.map g
            simp)
      cocontinuousLinear_right := fun q ↦
        ((isCocontinuousLinear_firstPart γP γT).comp
          (T.toTensorCat.isCocontinuousLinear_tensorRight (R.obj q))).of_iso
          (NatIso.ofComponents (fun c ↦ Iso.refl _) fun g ↦ by
            refine (Category.comp_id _).trans (Eq.trans ?_ (Category.id_comp _).symm)
            change L.map g ▷ R.obj q = L.map g ⊗ₘ R.map (𝟙 q)
            simp) }
  let α : pairBox (C := C) γQ ⋙ K ≅ tripleProj γP γT :=
    NatIso.ofComponents
      (fun x ↦ whiskerLeftIso (L.obj x.1) (i.app x.2) ≪≫
        (splitPair (tripleProj γP γT) x.1 x.2).symm)
      (fun {x x'} f ↦ by
        have hn : R.map (γQ.proj.map f.2) ≫ i.hom.app x'.2 =
            i.hom.app x.2 ≫ (pairPart γP γT).map f.2 := i.hom.naturality f.2
        have hs : (L.map f.1 ⊗ₘ (pairPart γP γT).map f.2) ≫
            (splitPair (tripleProj γP γT) x'.1 x'.2).inv =
            (splitPair (tripleProj γP γT) x.1 x.2).inv ≫ (tripleProj γP γT).map f :=
          splitPair_inv_naturality (P := tripleProj γP γT) f.1 f.2
        change (L.map f.1 ⊗ₘ R.map (γQ.proj.map f.2)) ≫
            L.obj x'.1 ◁ i.hom.app x'.2 ≫ (splitPair (tripleProj γP γT) x'.1 x'.2).inv =
          (L.obj x.1 ◁ i.hom.app x.2 ≫ (splitPair (tripleProj γP γT) x.1 x.2).inv) ≫
            (tripleProj γP γT).map f
        rw [← id_tensorHom, tensorHom_comp_tensorHom_assoc, Category.comp_id, hn, Category.assoc,
          ← hs, ← id_tensorHom, tensorHom_comp_tensorHom_assoc, Category.id_comp])
  have hα : ∀ z e, K.map (whiskeredMiddle (pairBox (C := C) γQ) (pairBoxMiddle γQ) z e) ≫
      α.hom.app (z ⊗ rightE e) = α.hom.app (z ⊗ leftE e) ≫
        whiskeredMiddle (tripleProj γP γT) (tripleMiddleE γP γT) z e := fun z e ↦ by
    let m := whiskeredMiddle (l := fun e ↦ (D.rightFunctor.obj e, 𝟙_ G.carrier))
      (r := fun e ↦ (𝟙_ D.carrier, G.leftFunctor.obj e)) γQ.proj
      (fun e ↦ γQ.middle.hom.app e) z.2 e
    rw [whiskeredMiddle_pairBoxMiddle]
    change (L.map (𝟙 (z.1 ⊗ 𝟙_ C.carrier)) ⊗ₘ R.map m) ≫
        L.obj (z.1 ⊗ 𝟙_ C.carrier) ◁ i.hom.app _ ≫ (splitPair (tripleProj γP γT) _ _).inv =
      (L.obj (z.1 ⊗ 𝟙_ C.carrier) ◁ i.hom.app _ ≫ (splitPair (tripleProj γP γT) _ _).inv) ≫ _
    rw [CategoryTheory.Functor.map_id, id_tensorHom, ← MonoidalCategory.whiskerLeft_comp_assoc,
      hi, MonoidalCategory.whiskerLeft_comp_assoc]
    exact (congrArg (_ ≫ ·) (whiskerLeft_splitPair_pairMiddle γP γT z.1 z.2 e)).trans
      (Category.assoc _ _ _).symm
  obtain ⟨hK, hμ, hε⟩ := (extendsAlong_pairBox γQ T.toTensorCat).exists_monoidal_middle
    (θ := tripleMiddleE γP γT) (pairBoxMiddle_crosses γQ) (tripleMiddleE_crosses γP γT)
    (fun c ↦ hKb.cocontinuousLinear_left c) α hα
  refine ⟨K, hK, hKb, α, { unit := ?_, tensor := fun x y ↦ ?_ }, hα⟩
  · rw [Functor.LaxMonoidal.comp_ε, Category.assoc]
    exact hε
  · rw [Functor.LaxMonoidal.comp_μ, Category.assoc]
    exact hμ x y

end CentralAlgebraComposition

end Canon
