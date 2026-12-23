import Canon.Other.Proofs.Category.DeligneProduct
import Canon.Other.Proofs.Lemmas.HigherCategory.TensorMorita.Model.QuadrupleExtension

/-!
# The interchange of Deligne products with relative tensor products

A balanced functor on the Deligne products `M ⊠ M'` and `N ⊠ N'`, balanced over `D ⊠ D'`, whose
restriction to quadruples of objects is the Deligne product of relative tensor products over `D`
and `D'`, is itself a relative tensor product.

See more: Douglas, Schommer-Pries, Snyder, *Dualizable tensor categories*, Section 2.2.
-/

open CategoryTheory Limits MonoidalCategory
open MonoidalLeftAction MonoidalRightAction
open scoped CategoryTheory.Prod

namespace Canon

universe w v v₁ v₂ v₃ u u₁ u₂ u₃

namespace Balancing

variable {E : Type u₁} [Category.{v₁} E] [MonoidalCategory E]
  {U : Type u₂} [Category.{v₂} U] [MonoidalRightAction E U]
  {V : Type u₃} [Category.{v₃} V] [MonoidalLeftAction E V] {L : Type u} [Category.{v} L]
  {F F' F'' : U ⥤ V ⥤ L} {β : Balancing E F} {β' : Balancing E F'} {β'' : Balancing E F''}

theorem Commutes.comp {t : F ⟶ F'} {t' : F' ⟶ F''}
    (h : β.Commutes β' fun x y => (t.app x).app y)
    (h' : β'.Commutes β'' fun x y => (t'.app x).app y) :
    β.Commutes β'' fun x y => ((t ≫ t').app x).app y := fun x c y => by
  simp only [NatTrans.comp_app]
  rw [reassoc_of% (h x c y), h' x c y, Category.assoc]

theorem Commutes.inv {e : F ≅ F'} (h : β.Commutes β' fun x y => (e.hom.app x).app y) :
    β'.Commutes β fun x y => (e.inv.app x).app y := fun x c y => by
  rw [← cancel_epi ((e.hom.app (x ⊙ᵣ c)).app y), Iso.hom_inv_id_app_app_assoc,
    ← reassoc_of% (h x c y), Iso.hom_inv_id_app_app, Category.comp_id]

end Balancing

section Bases

variable {k : Type w} [Field k] {U : Type u₂} [Category.{v₂} U] {V : Type u₃} [Category.{v₃} V]
  {X Y L : Type u} [Category.{v} X] [Abelian X] [Linear k X] [Category.{v} Y] [Abelian Y]
  [Linear k Y] [Category.{v} L] [Abelian L] [Linear k L] {p : U ⥤ X} {p' : V ⥤ Y}
  (hp : IsTransformationBase k p) (hp' : IsTransformationBase k p') {T T' : X ⥤ Y ⥤ L}
  (hT : ∀ Z, IsRightExactLinear k (T.obj Z))
  (hT' : ∀ W, IsRightExactLinear k (T.flip.obj W))
  (hS : ∀ Z, IsRightExactLinear k (T'.obj Z))
  (hS' : ∀ W, IsRightExactLinear k (T'.flip.obj W))
include hp hp' hT hT' hS hS'

/-- Transformations of bifunctors are known on bases. -/
theorem restrictBoth_ext {α α' : T ⟶ T'}
    (h : ∀ x y, (α.app (p.obj x)).app (p'.obj y) = (α'.app (p.obj x)).app (p'.obj y)) :
    α = α' := by
  refine NatTrans.ext (funext fun Z => NatTrans.ext (funext fun W => ?_))
  exact hp.app_eq (hT' W) (hS' W) (fun Z => (α.app Z).app W) (fun Z => (α'.app Z).app W)
    (fun u => congr_app (α.naturality u) W) (fun u => congr_app (α'.naturality u) W)
    (fun x => congr_app (hp'.natTrans_ext (hT _) (hS _) (h x)) W) Z

/-- A transformation of bifunctors on bases extends. -/
theorem exists_restrictBoth_natTrans (t : restrictBoth T p p' ⟶ restrictBoth T' p p') :
    ∃ α : T ⟶ T', ∀ x y, (α.app (p.obj x)).app (p'.obj y) = (t.app x).app y := by
  choose a ha using fun x => hp'.exists_natTrans (hT (p.obj x)) (hS (p.obj x)) (t.app x)
  have n : ∀ {x x' : U} (f : x ⟶ x') W,
      (T.map (p.map f)).app W ≫ (a x').app W = (a x).app W ≫ (T'.map (p.map f)).app W :=
    fun {x x'} f W => congr_app (hp'.natTrans_ext (hT _) (hS _)
      (η := T.map (p.map f) ≫ a x') (θ := a x ≫ T'.map (p.map f)) fun y => by
        rw [NatTrans.comp_app, NatTrans.comp_app, ha, ha]
        exact congr_app (t.naturality f) y) W
  choose b hb using fun W => hp.exists_natTrans (hT' W) (hS' W)
    { app := fun x => (a x).app W, naturality := fun _ _ f => n f W }
  refine ⟨{ app := fun Z =>
              { app := fun W => (b W).app Z
                naturality := fun W W' g => ?_ }
            naturality := fun Z Z' u => NatTrans.ext (funext fun W => (b W).naturality u) },
    fun x y => (hb _ x).trans (ha x y)⟩
  exact congr_app (hp.natTrans_ext (hT' W) (hS' W') (η := T.flip.map g ≫ b W')
    (θ := b W ≫ T'.flip.map g) fun x => by
      rw [NatTrans.comp_app, NatTrans.comp_app, hb, hb]
      exact (a x).naturality g) Z

/-- An isomorphism of bifunctors on bases extends. -/
theorem exists_restrictBoth_natIso (t : restrictBoth T p p' ≅ restrictBoth T' p p') :
    ∃ α : T ≅ T', ∀ x y, (α.hom.app (p.obj x)).app (p'.obj y) = (t.hom.app x).app y := by
  obtain ⟨α, hα⟩ := exists_restrictBoth_natTrans hp hp' hT hT' hS hS' t.hom
  obtain ⟨α', hα'⟩ := exists_restrictBoth_natTrans hp hp' hS hS' hT hT' t.inv
  refine ⟨⟨α, α', restrictBoth_ext hp hp' hT hT' hT hT' fun x y => ?_,
    restrictBoth_ext hp hp' hS hS' hS hS' fun x y => ?_⟩, hα⟩
  · simp only [NatTrans.comp_app, hα, hα']
    exact Iso.hom_inv_id_app_app t x y
  · simp only [NatTrans.comp_app, hα, hα']
    exact Iso.inv_hom_id_app_app t x y

end Bases

namespace BaseActions

variable {k : Type w} [Field k] {E : Type u₁} [Category.{v₁} E] [MonoidalCategory E]
  {Q : Type u} [Category.{v} Q] [Abelian Q] [Linear k Q] [MonoidalCategory Q]
  {U : Type u₂} [Category.{v₂} U] [MonoidalRightAction E U]
  {V : Type u₃} [Category.{v₃} V] [MonoidalLeftAction E V]
  {X : Type u} [Category.{v} X] [Abelian X] [Linear k X] [MonoidalRightAction Q X]
  {Y : Type u} [Category.{v} Y] [Abelian Y] [Linear k Y] [MonoidalLeftAction Q Y]
  {L : Type u} [Category.{v} L] [Abelian L] [Linear k L]
  {b : E ⥤ Q} [b.Monoidal] {p : U ⥤ X} {p' : V ⥤ Y} (a : BaseActions b p p')

omit [Abelian Q] [Linear k Q] in
/-- A balanced transformation commutes with the restricted balancings. -/
theorem commutes_of_balanced {G G' : BalancedFunctor k Q X Y L} (η : G ⟶ G') :
    (a.balancing G).Commutes (a.balancing G')
      fun x y => (η.toNatTrans.app (p.obj x)).app (p'.obj y) := fun x c y => by
  change ((G.toFunctor.map (a.right x c).inv).app _ ≫ (G.balance _ _ _).hom ≫
      (G.toFunctor.obj (p.obj x)).map (a.left c y).hom) ≫ _ =
    _ ≫ (G'.toFunctor.map (a.right x c).inv).app _ ≫ (G'.balance _ _ _).hom ≫
      (G'.toFunctor.obj (p.obj x)).map (a.left c y).hom
  rw [Category.assoc, Category.assoc, NatTrans.naturality, reassoc_of% η.comm,
    ← NatTrans.comp_app_assoc, η.toNatTrans.naturality, NatTrans.comp_app_assoc]

end BaseActions

section Quadruples

variable {k : Type w} [CommRing k]
  {D : Type u₁} [Category.{v₁} D] [MonoidalCategory D]
  {D' : Type u₁} [Category.{v₁} D'] [MonoidalCategory D']
  {M : Type u₂} [Category.{v₂} M] [Abelian M] [Linear k M] [MonoidalRightAction D M]
  {M' : Type u₂} [Category.{v₂} M'] [Abelian M'] [Linear k M'] [MonoidalRightAction D' M']
  {N : Type u₃} [Category.{v₃} N] [Abelian N] [Linear k N] [MonoidalLeftAction D N]
  {N' : Type u₃} [Category.{v₃} N'] [Abelian N'] [Linear k N'] [MonoidalLeftAction D' N']
  {R : Type u} [Category.{v} R] [Abelian R] [Linear k R]
  {R' : Type u} [Category.{v} R'] [Abelian R'] [Linear k R']
  {L : Type u} [Category.{v} L]
  (B : BalancedFunctor k D M N R) (B' : BalancedFunctor k D' M' N' R')

attribute [local instance] prodLeftAction prodRightAction

/-- A transformation of bifunctors gives one on quadruples. -/
abbrev quadMap {H H' : R ⥤ R' ⥤ L} (τ : H ⟶ H') : quadFunctor B B' H ⟶ quadFunctor B B' H' :=
  Functor.whiskerLeft _ (Functor.whiskerLeft _ ((Functor.whiskeringRight (N × N') (R × R') L).map
    (Functor.uncurry.map τ)))

theorem commutes_quadMap {H H' : R ⥤ R' ⥤ L} (τ : H ⟶ H') :
    (quadBalancing B B' H).Commutes (quadBalancing B B' H')
      fun x y => ((quadMap B B' τ).app x).app y :=
  fun x c y => (Functor.uncurry.map τ).naturality
    (Iso.prod (B.balance x.1 c.1 y.1) (B'.balance x.2 c.2 y.2)).hom

end Quadruples

variable {k : Type w} [Field k]
  {D D' M M' N N' R R' Q X Y Z : Type w}
  [Category.{w} D] [MonoidalCategory D] [Category.{w} D'] [MonoidalCategory D']
  [Category.{w} M] [Abelian M] [Linear k M] [MonoidalRightAction D M]
  [Category.{w} M'] [Abelian M'] [Linear k M'] [MonoidalRightAction D' M']
  [Category.{w} N] [Abelian N] [Linear k N] [MonoidalLeftAction D N]
  [Category.{w} N'] [Abelian N'] [Linear k N'] [MonoidalLeftAction D' N']
  [Category.{w} R] [Abelian R] [Linear k R] [Category.{w} R'] [Abelian R'] [Linear k R']
  [Category.{w} Q] [Abelian Q] [Linear k Q] [MonoidalCategory Q]
  [Category.{w} X] [Abelian X] [Linear k X] [MonoidalRightAction Q X]
  [Category.{w} Y] [Abelian Y] [Linear k Y] [MonoidalLeftAction Q Y]
  [Category.{w} Z] [Abelian Z] [Linear k Z]

attribute [local instance] prodLeftAction prodRightAction

variable {b : D × D' ⥤ Q} [b.Monoidal] {p : M × M' ⥤ X} {p' : N × N' ⥤ Y}
  (a : BaseActions b p p') (hb : IsExtensionBase k b) (hp : IsExtensionBase k p)
  (hp' : IsExtensionBase k p')
  (hX₁ : ∀ q : Q, IsRightExactLinear k (MonoidalRightAction.actionRight X q))
  (hX₂ : ∀ Z : X, IsRightExactLinear k (MonoidalRightAction.actionLeft Q Z))
  (hY₁ : ∀ q : Q, IsRightExactLinear k (MonoidalLeftAction.actionLeft Y q))
  (hY₂ : ∀ W : Y, IsRightExactLinear k (MonoidalLeftAction.actionRight Q W))
  (hlp : IsRightExactBilinear k (Functor.curry.obj p))
  (hlp' : IsRightExactBilinear k (Functor.curry.obj p'))
include hb hp hp' hX₁ hX₂ hY₁ hY₂ hlp hlp'

/-- Interchange: if the restriction to quadruples of a balanced functor is a Deligne product of
two relative tensor products, then it is a relative tensor product. -/
theorem isRelativeTensor_of_isDeligneProduct {B : BalancedFunctor k D M N R}
    {B' : BalancedFunctor k D' M' N' R'} (hB : B.IsRelativeTensor) (hB' : B'.IsRelativeTensor)
    {H : R ⥤ R' ⥤ Z} (hH : IsDeligneProduct k H) (G : BalancedFunctor k Q X Y Z)
    (e : restrictBoth G.toFunctor p p' ≅ quadFunctor B B' H)
    (he : (a.balancing G).Commutes (quadBalancing B B' H) fun x y => (e.hom.app x).app y) :
    G.IsRelativeTensor := by
  intro L _ _ _
  -- the restriction of a composite with `G`
  let c : (Z ⥤ L) → (R ⥤ R' ⥤ L) := fun T => H ⋙ (Functor.whiskeringRight R' Z L).obj T
  let eT : ∀ T : RightExactLinearFunctor k Z L,
      restrictBoth (G.postcompObj T).toFunctor p p' ≅ quadFunctor B B' (c T.obj) := fun T =>
    NatIso.ofComponents (fun x => NatIso.ofComponents (fun y => T.obj.mapIso ((e.app x).app y))
      fun {y y'} g => by
        change T.obj.map _ ≫ T.obj.map _ = T.obj.map _ ≫ T.obj.map _ ≫ T.obj.map _
        rw [← Functor.map_comp, ← Functor.map_comp, ← Functor.map_comp]
        exact congrArg T.obj.map ((e.hom.app x).naturality g))
      fun {x x'} f => NatTrans.ext (funext fun y => by
        change T.obj.map _ ≫ T.obj.map _ = T.obj.map _ ≫ T.obj.map _ ≫ T.obj.map _
        rw [← Functor.map_comp, ← Functor.map_comp, ← Functor.map_comp]
        exact congrArg T.obj.map (congr_app (e.hom.naturality f) y))
  have heT : ∀ T, (a.balancing (G.postcompObj T)).Commutes (quadBalancing B B' (c T.obj))
      fun x y => ((eT T).hom.app x).app y := fun T x d y => by
    change (T.obj.map _ ≫ T.obj.map _ ≫ T.obj.map _) ≫ T.obj.map _ =
      T.obj.map _ ≫ T.obj.map _ ≫ T.obj.map _
    rw [← Functor.map_comp, ← Functor.map_comp, ← Functor.map_comp, ← Functor.map_comp,
      ← Functor.map_comp]
    exact congrArg T.obj.map (he x d y)
  have hH₁ := hH.isRightExactBilinear.rightExactLinear_left
  have hH₂ := hH.isRightExactBilinear.rightExactLinear_right
  have hc₁ : ∀ (T : RightExactLinearFunctor k Z L) r, IsRightExactLinear k ((c T.obj).obj r) :=
    fun T r => (hH₁ r).comp T.property
  have hc₂ : ∀ (T : RightExactLinearFunctor k Z L) r',
      IsRightExactLinear k ((c T.obj).flip.obj r') :=
    fun T r' => (hH₂ r').comp T.property
  have : (G.postcomp L).Faithful := ⟨fun {T T'} τ τ' h => by
    refine ObjectProperty.hom_ext _ ((hH.map_bijective L _ _ T.property T'.property).1
      (quadTrans_ext hB hB' (hc₁ T) (hc₂ T) (hc₁ T') (hc₂ T') fun m n m' n' => ?_))
    have h' : τ.hom.app ((G.toFunctor.obj (p.obj (m, m'))).obj (p'.obj (n, n'))) =
        τ'.hom.app ((G.toFunctor.obj (p.obj (m, m'))).obj (p'.obj (n, n'))) :=
      congrArg (fun t => ((BalancedTransformation.toNatTrans t).app (p.obj (m, m'))).app
        (p'.obj (n, n'))) h
    let i := (e.app (m, m')).app (n, n')
    change τ.hom.app ((H.obj ((B.toFunctor.obj m).obj n)).obj _) = τ'.hom.app _
    rw [← cancel_epi (T.obj.map i.hom)]
    exact (τ.hom.naturality i.hom).trans ((congrArg (· ≫ _) h').trans
      (τ'.hom.naturality i.hom).symm)⟩
  have : (G.postcomp L).Full := ⟨fun {T T'} η => by
    let t : quadFunctor B B' (c T.obj) ⟶ quadFunctor B B' (c T'.obj) :=
      (eT T).inv ≫ Functor.whiskerLeft p (Functor.whiskerRight η.toNatTrans
        ((Functor.whiskeringLeft (N × N') Y L).obj p')) ≫ (eT T').hom
    obtain ⟨σ, hσ⟩ := exists_quadTrans hB hB' (hc₁ T) (hc₂ T) (hc₁ T') (hc₂ T') t
      ((heT T).inv.comp ((a.commutes_of_balanced η).comp (heT T')))
    obtain ⟨τ, hτ⟩ := (hH.map_bijective L _ _ T.property T'.property).2 σ
    refine ⟨ObjectProperty.homMk τ,
        BalancedFunctor.hom_ext (restrictBoth_ext hp.toIsTransformationBase
      hp'.toIsTransformationBase
      (G.postcompObj T).rightExactLinear_left (G.postcompObj T).rightExactLinear_right
      (G.postcompObj T').rightExactLinear_left (G.postcompObj T').rightExactLinear_right
      fun x y => ?_)⟩
    let i : (G.toFunctor.obj (p.obj x)).obj (p'.obj y) ≅
        (H.obj ((B.toFunctor.obj x.1).obj y.1)).obj ((B'.toFunctor.obj x.2).obj y.2) :=
      (e.app x).app y
    change τ.app ((G.toFunctor.obj (p.obj x)).obj (p'.obj y)) =
      (η.toNatTrans.app (p.obj x)).app (p'.obj y)
    refine (cancel_mono (T'.obj.map i.hom)).1 ?_
    rw [← τ.naturality i.hom]
    refine (congrArg (T.obj.map i.hom ≫ ·) ((congr_app (congr_app hτ _) _).trans (hσ x y))).trans ?_
    change T.obj.map i.hom ≫ T.obj.map i.inv ≫ _ ≫ T'.obj.map i.hom = _
    rw [← Functor.map_comp_assoc, Iso.hom_inv_id, CategoryTheory.Functor.map_id,
      Category.id_comp]
    rfl⟩
  have : (G.postcomp L).EssSurj := ⟨fun K => by
    obtain ⟨H', hH'₁, hH'₂, e', he'⟩ := exists_quadBifunctor hB hB' (a.balancing K)
      (fun m' y => (((hlp.rightExactLinear_right m').comp
          (K.rightExactLinear_right (p'.obj y))).of_iso
        (NatIso.ofComponents (fun _ => Iso.refl _) fun f => by
          dsimp
          simp)))
      (fun x n' => (((hlp'.rightExactLinear_right n').comp
          (K.rightExactLinear_left (p.obj x))).of_iso
        (NatIso.ofComponents (fun _ => Iso.refl _) fun f => by
          dsimp
          simp)))
      (fun m y => (((hlp.rightExactLinear_left m).comp
          (K.rightExactLinear_right (p'.obj y))).of_iso
        (NatIso.ofComponents (fun _ => Iso.refl _) fun f => by
          dsimp
          simp)))
      (fun x n => (((hlp'.rightExactLinear_left n).comp
          (K.rightExactLinear_left (p.obj x))).of_iso
        (NatIso.ofComponents (fun _ => Iso.refl _) fun f => by
          dsimp
          simp)))
    obtain ⟨T, hT, ⟨i⟩⟩ := hH.exists_iso L H' ⟨hH'₁, hH'₂⟩
    let T₀ : RightExactLinearFunctor k Z L := ⟨T, hT⟩
    let q : quadFunctor B B' (c T) ≅ quadFunctor B B' H' :=
      Functor.isoWhiskerLeft _ (Functor.isoWhiskerLeft _
        (((Functor.whiskeringRight (N × N') (R × R') L).mapIso (Functor.uncurry.mapIso i))))
    let j : restrictBoth (G.postcompObj T₀).toFunctor p p' ≅ restrictBoth K.toFunctor p p' :=
      eT T₀ ≪≫ q ≪≫ e'
    have hj : (a.balancing (G.postcompObj T₀)).Commutes (a.balancing K)
        fun x y => (j.hom.app x).app y :=
      (heT T₀).comp ((commutes_quadMap B B' i.hom).comp he')
    obtain ⟨α, hα⟩ := exists_restrictBoth_natIso hp.toIsTransformationBase
      hp'.toIsTransformationBase
      (G.postcompObj T₀).rightExactLinear_left (G.postcompObj T₀).rightExactLinear_right
      K.rightExactLinear_left K.rightExactLinear_right j
    refine ⟨T₀, ⟨⟨⟨α.hom, a.balanced_of_commutes hb hp hp' hX₁ hX₂ hY₁ hY₂ α.hom ?_⟩,
      ⟨α.inv, a.balanced_of_commutes hb hp hp' hX₁ hX₂ hY₁ hY₂ α.inv ?_⟩,
      BalancedFunctor.hom_ext α.hom_inv_id, BalancedFunctor.hom_ext α.inv_hom_id⟩⟩⟩
    · simp only [hα]
      exact hj
    · have h' : ∀ x y, (α.inv.app (p.obj x)).app (p'.obj y) = (j.inv.app x).app y := fun x y => by
        rw [← cancel_epi ((j.hom.app x).app y), Iso.hom_inv_id_app_app, ← hα,
          Iso.hom_inv_id_app_app]
        rfl
      simp only [h']
      exact hj.inv⟩
  exact { }

end Canon
