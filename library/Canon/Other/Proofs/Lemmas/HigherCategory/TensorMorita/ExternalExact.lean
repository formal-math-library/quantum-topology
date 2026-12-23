import Canon.Other.Proofs.Lemmas.Category.FiniteCategory.FiniteOpposite
import Canon.Other.Proofs.Lemmas.Category.LocallyPresentable.LinearAdjoint
import Canon.Other.Proofs.Lemmas.HigherCategory.TensorMorita.ExternalProduct
import Mathlib.CategoryTheory.Adjunction.Limits

/-!
# Exactness of products of functors

If two functors between the factors of two Deligne products have left adjoints, so has the functor
they induce between the products: the left adjoint is induced by the left adjoints. In particular
the product of exact bimodule functors is exact.

See more: Douglas, Schommer-Pries, Snyder, *Dualizable tensor categories*, Theorem 2.2.17.
-/

open CategoryTheory Limits

namespace Canon

universe w

variable {k : Type w} [Field k]

section Adjoint

variable {A B A' B' X Y : Type (w + 1)} [Category.{w} A] [Abelian A] [Linear k A]
  [Category.{w} B] [Abelian B] [Linear k B] [Category.{w} A'] [Abelian A'] [Linear k A']
  [Category.{w} B'] [Abelian B'] [Linear k B'] [Category.{w} X] [Abelian X] [Linear k X]
  [Category.{w} Y] [Abelian Y] [Linear k Y] {p : A × B ⥤ X} {q : A' × B' ⥤ Y}

/-- A transformation given on pairs extends along a Deligne product. -/
theorem IsDeligneProduct.exists_natTrans_pair (hp : IsDeligneProduct k (Functor.curry.obj p))
    {T T' : X ⥤ Y} (hT : IsRightExactLinear k T) (hT' : IsRightExactLinear k T')
    (t : p ⋙ T ⟶ p ⋙ T') : ∃ α : T ⟶ T', ∀ m, α.app (p.obj m) = t.app m := by
  obtain ⟨α, hα⟩ := (hp.map_bijective Y T T' hT hT').2
    { app := fun a => { app := fun b => t.app (a, b)
                        naturality := fun _ _ g => t.naturality _ }
      naturality := fun _ _ f => NatTrans.ext (funext fun b => t.naturality _) }
  exact ⟨α, fun m => congr_app (congr_app hα m.1) m.2⟩

/-- A functor between Deligne products induced by two right adjoints is a right adjoint. -/
theorem IsDeligneProduct.isRightAdjoint_of_prod (hp : IsDeligneProduct k (Functor.curry.obj p))
    (hq : IsDeligneProduct k (Functor.curry.obj q)) {F : A ⥤ A'} {F' : B ⥤ B'}
    (hF : IsRightExactLinear k F) (hF' : IsRightExactLinear k F') [F.IsRightAdjoint]
    [F'.IsRightAdjoint] {H : X ⥤ Y} (hH : IsRightExactLinear k H)
    (i : p ⋙ H ≅ F.prod F' ⋙ q) : H.IsRightAdjoint := by
  let G := F.leftAdjoint
  let G' := F'.leftAdjoint
  let a : G ⊣ F := Adjunction.ofIsRightAdjoint F
  let a' : G' ⊣ F' := Adjunction.ofIsRightAdjoint F'
  have hG : IsRightExactLinear k G := by
    have := hF.additive
    have := hF.linear
    have := a.leftAdjoint_preservesColimits
    exact ⟨a.left_adjoint_additive, linear_leftAdjoint a, inferInstance⟩
  have hG' : IsRightExactLinear k G' := by
    have := hF'.additive
    have := hF'.linear
    have := a'.leftAdjoint_preservesColimits
    exact ⟨a'.left_adjoint_additive, linear_leftAdjoint a', inferInstance⟩
  have hb : IsRightExactBilinear k (Functor.curry.obj (G.prod G' ⋙ p)) :=
    ⟨fun c => (hG'.comp (hp.isRightExactBilinear.rightExactLinear_left (G.obj c))).of_iso
      (NatIso.ofComponents (fun _ => Iso.refl _) (fun f => by simp) :
        G' ⋙ (Functor.curry.obj p).obj (G.obj c) ≅ (Functor.curry.obj (G.prod G' ⋙ p)).obj c),
    fun d => (hG.comp (hp.isRightExactBilinear.rightExactLinear_right (G'.obj d))).of_iso
      (NatIso.ofComponents (fun _ => Iso.refl _) (fun f => by simp) :
        G ⋙ (Functor.curry.obj p).flip.obj (G'.obj d) ≅
          (Functor.curry.obj (G.prod G' ⋙ p)).flip.obj d)⟩
  obtain ⟨L, hL, ⟨l⟩⟩ := hq.exists_iso X _ hb
  let j : q ⋙ L ≅ G.prod G' ⋙ p := Functor.currying.fullyFaithfulInverse.preimageIso
    (NatIso.ofComponents (fun a => NatIso.ofComponents (fun b => (l.app a).app b)
        fun g => (l.hom.app a).naturality g)
      fun f => NatTrans.ext (funext fun b => congr_app (l.hom.naturality f) b))
  have hX : IsRightExactLinear k (𝟭 X) := ⟨inferInstance, inferInstance, inferInstance⟩
  have hY : IsRightExactLinear k (𝟭 Y) := ⟨inferInstance, inferInstance, inferInstance⟩
  let u : q ⋙ 𝟭 Y ⟶ q ⋙ L ⋙ H :=
    { app := fun n => q.map (Prod.mkHom (a.unit.app n.1) (a'.unit.app n.2)) ≫
          i.inv.app (G.obj n.1, G'.obj n.2) ≫ H.map (j.inv.app n)
      naturality := fun n n' f => by
        have h₁ := i.inv.naturality ((G.prod G').map f)
        have h₂ := congrArg H.map (j.inv.naturality f)
        have h₃ : q.map f ≫ q.map (Prod.mkHom (a.unit.app n'.1) (a'.unit.app n'.2)) =
            q.map (Prod.mkHom (a.unit.app n.1) (a'.unit.app n.2)) ≫
              q.map ((F.prod F').map ((G.prod G').map f)) := by
          rw [← q.map_comp, ← q.map_comp]
          exact congrArg q.map (Prod.ext (a.unit.naturality f.1) (a'.unit.naturality f.2))
        simp only [Functor.comp_map, Functor.map_comp] at h₁ h₂
        change q.map f ≫ _ = (_ ≫ _ ≫ _) ≫ H.map (L.map (q.map f))
        rw [reassoc_of% h₃]
        erw [reassoc_of% h₁]
        simp only [Category.assoc]
        erw [h₂]
        rfl }
  let v : p ⋙ H ⋙ L ⟶ p ⋙ 𝟭 X :=
    { app := fun m => L.map (i.hom.app m) ≫ j.hom.app (F.obj m.1, F'.obj m.2) ≫
          p.map (Prod.mkHom (a.counit.app m.1) (a'.counit.app m.2))
      naturality := fun m m' f => by
        have h₁ := congrArg L.map (i.hom.naturality f)
        have h₂ := j.hom.naturality ((F.prod F').map f)
        have h₃ : p.map ((G.prod G').map ((F.prod F').map f)) ≫
              p.map (Prod.mkHom (a.counit.app m'.1) (a'.counit.app m'.2)) =
            p.map (Prod.mkHom (a.counit.app m.1) (a'.counit.app m.2)) ≫ p.map f := by
          rw [← p.map_comp, ← p.map_comp]
          exact congrArg p.map (Prod.ext (a.counit.naturality f.1) (a'.counit.naturality f.2))
        simp only [Functor.comp_map, Functor.map_comp] at h₁ h₂
        change L.map (H.map (p.map f)) ≫ _ ≫ _ ≫ _ = (_ ≫ _ ≫ _) ≫ p.map f
        rw [reassoc_of% h₁]
        erw [reassoc_of% h₂, h₃]
        simp only [Category.assoc]
        rfl }
  obtain ⟨η, hη⟩ := hq.exists_natTrans_pair hY (hL.comp hH) u
  obtain ⟨ε, hε⟩ := hp.exists_natTrans_pair (hH.comp hL) hX v
  refine (Adjunction.mkOfUnitCounit (F := L) (G := H)
    { unit := η, counit := ε, left_triangle := ?_, right_triangle := ?_ }).isRightAdjoint
  · refine hq.natTrans_ext_pair (hY.comp hL) (hL.comp hX) fun n => ?_
    change L.map (η.app (q.obj n)) ≫ 𝟙 _ ≫ ε.app (L.obj (q.obj n)) = 𝟙 _
    have hn := ε.naturality (j.hom.app n)
    change L.map (H.map (j.hom.app n)) ≫ ε.app _ = ε.app _ ≫ j.hom.app n at hn
    rw [hη, Category.id_comp, ← cancel_mono (j.hom.app n), Category.assoc, ← hn, Category.id_comp]
    erw [hε]
    simp only [u, v, Functor.map_comp, Category.assoc]
    have hj : L.map (q.map (Prod.mkHom (a.unit.app n.1) (a'.unit.app n.2))) ≫
        j.hom.app (F.obj (G.obj n.1), F'.obj (G'.obj n.2)) =
        j.hom.app n ≫ p.map (Prod.mkHom (G.map (a.unit.app n.1)) (G'.map (a'.unit.app n.2))) :=
      j.hom.naturality _
    erw [← L.map_comp_assoc (H.map _) (H.map _), ← H.map_comp, j.inv_hom_id_app,
      CategoryTheory.Functor.map_id, CategoryTheory.Functor.map_id, Category.id_comp,
      ← L.map_comp_assoc (i.inv.app _), i.inv_hom_id_app, CategoryTheory.Functor.map_id,
      Category.id_comp, reassoc_of% hj, ← p.map_comp]
    erw [show Prod.mkHom (G.map (a.unit.app n.1)) (G'.map (a'.unit.app n.2)) ≫
        Prod.mkHom (a.counit.app (G.obj n.1)) (a'.counit.app (G'.obj n.2)) =
        𝟙 (G.obj n.1, G'.obj n.2) from
      Prod.ext (a.left_triangle_components n.1) (a'.left_triangle_components n.2), p.map_id]
    exact Category.comp_id _
  · refine hp.natTrans_ext_pair (hH.comp hY) (hX.comp hH) fun m => ?_
    change η.app (H.obj (p.obj m)) ≫ 𝟙 _ ≫ H.map (ε.app (p.obj m)) = 𝟙 _
    have hn := η.naturality (i.hom.app m)
    change i.hom.app m ≫ η.app _ = η.app _ ≫ H.map (L.map (i.hom.app m)) at hn
    rw [hε, Category.id_comp]
    simp only [v, Functor.map_comp]
    rw [← reassoc_of% hn]
    erw [hη]
    simp only [u, Category.assoc]
    have hi : i.inv.app (G.obj (F.obj m.1), G'.obj (F'.obj m.2)) ≫
        H.map (p.map (Prod.mkHom (a.counit.app m.1) (a'.counit.app m.2))) =
        q.map (Prod.mkHom (F.map (a.counit.app m.1)) (F'.map (a'.counit.app m.2))) ≫ i.inv.app m :=
      (i.inv.naturality _).symm
    erw [← H.map_comp_assoc (j.inv.app _), j.inv_hom_id_app, CategoryTheory.Functor.map_id,
      Category.id_comp, hi, ← q.map_comp_assoc]
    erw [show Prod.mkHom (a.unit.app (F.obj m.1)) (a'.unit.app (F'.obj m.2)) ≫
        Prod.mkHom (F.map (a.counit.app m.1)) (F'.map (a'.counit.app m.2)) =
        𝟙 (F.obj m.1, F'.obj m.2) from
      Prod.ext (a.right_triangle_components m.1) (a'.right_triangle_components m.2), q.map_id]
    erw [Category.id_comp]
    exact i.hom_inv_id_app m

end Adjoint

variable {C C' P D D' Q : FiniteTensorCat.{w, w, w + 1} k}
  {eC : FiniteTensorCat.ExternalProduct C C' P} {eD : FiniteTensorCat.ExternalProduct D D' Q}
  {M N : FiniteBimoduleCat.{w, w, w + 1} k C.carrier D.carrier}
  {M' N' : FiniteBimoduleCat.{w, w, w + 1} k C'.carrier D'.carrier}
  {R S : FiniteBimoduleCat.{w, w, w + 1} k P.carrier Q.carrier}
  {eM : FiniteBimoduleCat.ExternalProduct eC eD M M' R}
  {eN : FiniteBimoduleCat.ExternalProduct eC eD N N' S}
  {F : BimoduleFunctor k C.carrier D.carrier M.carrier N.carrier}
  {F' : BimoduleFunctor k C'.carrier D'.carrier M'.carrier N'.carrier}
  {H : BimoduleFunctor k P.carrier Q.carrier R.carrier S.carrier}

/-- The product of exact bimodule functors is exact. -/
theorem BimoduleFunctor.preservesFiniteLimits_externalProduct
    (h : BimoduleFunctor.ExternalProduct eM eN F F' H) [PreservesFiniteLimits F.toFunctor]
    [PreservesFiniteLimits F'.toFunctor] : PreservesFiniteLimits H.toFunctor := by
  have := F.rightExactLinear.additive
  have := F.rightExactLinear.linear
  have := F'.rightExactLinear.additive
  have := F'.rightExactLinear.linear
  have := isRightAdjoint_of_leftExact k F.toFunctor
  have := isRightAdjoint_of_leftExact k F'.toFunctor
  have := eM.isDeligneProduct.isRightAdjoint_of_prod eN.isDeligneProduct F.rightExactLinear
    F'.rightExactLinear H.rightExactLinear h.iso
  have := (Adjunction.ofIsRightAdjoint H.toFunctor).rightAdjoint_preservesLimits
  infer_instance

end Canon
