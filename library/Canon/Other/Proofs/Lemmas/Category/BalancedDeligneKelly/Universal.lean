import Canon.Other.Proofs.Lemmas.Category.BalancedDeligneKelly.DenseBalancing
import Canon.Other.Proofs.Lemmas.Category.BalancedDeligneKelly.Presentation
import Canon.Other.Proofs.Lemmas.Category.LocallyPresentable.DenseFamily
import Canon.Other.Proofs.Lemmas.Category.LocallyPresentable.LinearPresentation
import Canon.Other.Proofs.Lemmas.Category.DeligneKellyProduct.ContinuousFunctors

/-!
# The universal balanced functor

Balancings are adjoined to a Deligne–Kelly product on small dense families. The balanced functor so
obtained is universal among balanced functors which are linear and cocontinuous in each variable.

See more: Brochier, Jordan, Snyder, *On dualizability of braided tensor categories*,
Definition-Proposition 3.2.
-/

open CategoryTheory Limits MonoidalCategory Opposite
open scoped MonoidalLeftAction MonoidalRightAction

namespace Canon

universe v u₁ u₂ u₃ u₄

namespace BalancingFamilies

variable {k : Type v} [CommRing k] {A : Type u₁} [Category.{v} A] [MonoidalCategory A]
  {M : Type u₂} [Category.{v} M] [Preadditive M] [Linear k M] [MonoidalRightAction A M]
  {N : Type u₃} [Category.{v} N] [Preadditive N] [Linear k N] [MonoidalLeftAction A N]
  {P₀ : Type u₄} [Category.{v} P₀] [Preadditive P₀] [Linear k P₀] [IsLocallyPresentable.{v} P₀]
  (D : BalancingFamilies.{v} A M N P₀) {B : M ⥤ N ⥤ P₀} (hB : IsCocontinuousBilinear k B)
  [(inducedFunctor D.X).IsDense] [(inducedFunctor D.Y).IsDense] [(inducedFunctor D.Z).IsDense]
  [(inducedFunctor (D.obj B)).IsDense]
  [∀ a : A, PreservesColimitsOfSize.{v, v} (MonoidalRightAction.actionRight M a)]
  [∀ m : M, PreservesColimitsOfSize.{v, v} (MonoidalRightAction.actionLeft A m)]
  [∀ a : A, PreservesColimitsOfSize.{v, v} (MonoidalLeftAction.actionLeft N a)]
  [∀ n : N, PreservesColimitsOfSize.{v, v} (MonoidalLeftAction.actionRight A n)]
  [∀ a : A, PreservesColimitsOfSize.{v, v} (tensorLeft a)]
  [∀ a : A, PreservesColimitsOfSize.{v, v} (tensorRight a)]
  (hE : ∀ (L : Type (v + 1)) [Category.{v} L] [Preadditive L] [Linear k L]
    [HasColimitsOfSize.{v, v} L], (hB.postcomp k L).IsEquivalence)

instance isDense_mObj : (inducedFunctor D.mObj).IsDense :=
  isDense_of_contains (inducedFunctor D.X) (inducedFunctor D.mObj) fun x ↦
    ⟨(Sum.inl x : D.MIndex), ⟨Iso.refl _⟩⟩

instance isDense_aObj : (inducedFunctor D.aObj).IsDense :=
  isDense_of_contains (inducedFunctor D.Y) (inducedFunctor D.aObj) fun x ↦
    ⟨(Sum.inl x : D.AIndex), ⟨Iso.refl _⟩⟩

instance isDense_nObj : (inducedFunctor D.nObj).IsDense :=
  isDense_of_contains (inducedFunctor D.Z) (inducedFunctor D.nObj) fun x ↦
    ⟨(Sum.inl x : D.NIndex), ⟨Iso.refl _⟩⟩

include D hE in
/-- The balanced Deligne–Kelly product on small dense families, universal for all cocomplete
linear categories. -/
theorem exists_balancedProduct :
    ∃ (P : Type (v + 1)) (_ : Category.{v} P) (_ : Preadditive P) (_ : Linear k P)
      (_ : IsLocallyPresentable.{v} P) (T : BalancedFunctor k A M N P)
      (hT : IsCocontinuousBilinear k T.toFunctor),
      ∀ (L : Type (v + 1)) [Category.{v} L] [Preadditive L] [Linear k L]
        [HasColimitsOfSize.{v, v} L],
        (BalancedFunctor.cocontinuousPostcomp hT L).IsEquivalence := by
  let jK := inducedFunctor (D.obj B)
  let q : D.Free B ⥤ D.Presented B := CategoryTheory.Quotient.functor _
  obtain ⟨P, _, _, _, _, y, _, _, hy⟩ := exists_linearPresentation k jK (D.incl B)
  have := hasColimitsOfSize_of_isLocallyPresentable P
  have := hasColimitsOfSize_of_isLocallyPresentable P₀
  obtain ⟨Q, hQ, hQl, ⟨θ⟩⟩ := exists_linearExtension (k := k) (y := jK) (D.incl B ⋙ y)
    fun l ↦ (hy ((linearNerve k y).obj l)).1 ⟨l, ⟨Iso.refl _⟩⟩
  let H : M ⥤ N ⥤ P := B ⋙ (Functor.whiskeringRight N P₀ P).obj Q
  have hH : IsCocontinuousBilinear k H := hB.comp k hQ
  have (m : M) : PreservesColimitsOfSize.{v, v} (H.obj m) :=
    (hH.cocontinuousLinear_left m).preservesColimits
  have (n : N) : PreservesColimitsOfSize.{v, v} (H.flip.obj n) :=
    (hH.cocontinuousLinear_right n).preservesColimits
  -- morphisms of the presenting category, as maps between values of `Q`
  let c {x x' : D.Base B} (f : (D.incl B).obj x ⟶ (D.incl B).obj x') :
      Q.obj (D.obj B x) ⟶ Q.obj (D.obj B x') :=
    θ.hom.app x ≫ y.map f ≫ θ.inv.app x'
  have hc {x x' x'' : D.Base B} (f : (D.incl B).obj x ⟶ (D.incl B).obj x')
      (g : (D.incl B).obj x' ⟶ (D.incl B).obj x'') : c (f ≫ g) = c f ≫ c g := by
    simp [c]
  have hold {x x' : D.Base B} (g : D.obj B x ⟶ D.obj B x') :
      c ((D.incl B).map (InducedCategory.homMk g)) = Q.map g := by
    have h : Q.map g ≫ θ.hom.app x' =
        θ.hom.app x ≫ y.map ((D.incl B).map (InducedCategory.homMk g)) :=
      θ.hom.naturality (InducedCategory.homMk g)
    change θ.hom.app x ≫ y.map _ ≫ θ.inv.app x' = _
    rw [← Category.assoc, ← h, Category.assoc]
    exact (congrArg (Q.map g ≫ ·) (θ.hom_inv_id_app x')).trans (Category.comp_id _)
  have hrel {x x' : D.Base B} {f g : (Adjoin.incl _ _).obj x ⟶ (Adjoin.incl _ _).obj x'}
      (r : D.Rel B f g) : c (q.map f) = c (q.map g) :=
    congrArg c (CategoryTheory.Quotient.sound _ r)
  have hq {x x' x'' : D.Base B}
      (f : (Adjoin.incl _ _).obj x ⟶ ((Adjoin.incl _ _).obj x' : D.Free B))
      (g : (Adjoin.incl _ _).obj x' ⟶ (Adjoin.incl _ _).obj x'') :
      c (q.map (f ≫ g)) = c (q.map f) ≫ c (q.map g) :=
    (congrArg c (q.map_comp f g)).trans (hc _ _)
  have hold' {x x' : D.Base B} (g : D.obj B x ⟶ D.obj B x') : c (q.map (old g)) = Q.map g :=
    hold g
  let ψ (t : D.Triple) : Q.obj (D.obj B (D.src B t)) ≅ Q.obj (D.obj B (D.tgt B t)) :=
    θ.app (D.src B t) ≪≫ y.mapIso (D.balanceIso B t) ≪≫ (θ.app (D.tgt B t)).symm
  have hψ (t : D.Triple) : c (q.map (fwd t)) = (ψ t).hom := rfl
  have hnat {t t' : D.Triple} (g : D.obj B (D.src B t) ⟶ D.obj B (D.src B t'))
      (g' : D.obj B (D.tgt B t) ⟶ D.obj B (D.tgt B t'))
      (r : D.Rel B (old g ≫ fwd t') (fwd t ≫ old g')) :
      Q.map g ≫ (ψ t').hom = (ψ t).hom ≫ Q.map g' := by
    have h := hrel r
    rw [hq, hq] at h
    rw [← hold g, ← hold g']
    exact h
  obtain ⟨η, hη⟩ := exists_balanceIso H (inducedFunctor D.mObj) (inducedFunctor D.aObj)
    (inducedFunctor D.nObj) (fun a b c ↦ ψ (a, b, c))
    (fun f b n ↦ hnat _ _ (Rel.natural₁ f.hom b n))
    (fun a _ _ g n ↦ hnat _ _ (Rel.natural₂ a g.hom n))
    (fun a b _ _ h ↦ hnat _ _ (Rel.natural₃ a b h.hom))
  let bal (m : M) (a : A) (n : N) : (H.obj (m ⊙ᵣ a)).obj n ≅ (H.obj m).obj (a ⊙ₗ n) :=
    ((η.app m).app a).app n
  have n₁ : ∀ {m m' : M} (f : m ⟶ m') (a : A) (n : N),
      (H.map (f ⊵ᵣ a)).app n ≫ (bal m' a n).hom =
        (bal m a n).hom ≫ (H.map f).app (a ⊙ₗ n) :=
    fun f a n ↦ congr_app (congr_app (η.hom.naturality f) a) n
  have n₂ : ∀ (m : M) {a a' : A} (g : a ⟶ a') (n : N),
      (H.map (m ⊴ᵣ g)).app n ≫ (bal m a' n).hom =
        (bal m a n).hom ≫ (H.obj m).map (g ⊵ₗ n) :=
    fun m _ _ g n ↦ congr_app ((η.hom.app m).naturality g) n
  have n₃ : ∀ (m : M) (a : A) {n n' : N} (h : n ⟶ n'),
      (H.obj (m ⊙ᵣ a)).map h ≫ (bal m a n').hom =
        (bal m a n).hom ≫ (H.obj m).map (a ⊴ₗ h) :=
    fun m a _ _ h ↦ ((η.hom.app m).app a).naturality h
  have hbal (t : D.Triple) :
      (bal (D.mObj t.1) (D.aObj t.2.1) (D.nObj t.2.2)).hom = (ψ t).hom := hη t.1 t.2.1 t.2.2
  let T : BalancedFunctor k A M N P :=
    { toFunctor := H
      rightExactLinear_left := fun m ↦ (hH.cocontinuousLinear_left m).isRightExactLinear k
      rightExactLinear_right := fun n ↦ (hH.cocontinuousLinear_right n).isRightExactLinear k
      balance := bal
      balance_naturality_left := n₁
      balance_naturality_middle := n₂
      balance_naturality_right := n₃
      pentagon := fun m a b n ↦ balance_pentagon_of_dense (inducedFunctor D.X)
        (inducedFunctor D.Y) (inducedFunctor D.Z) (fun m a n ↦ (bal m a n).hom) n₁ n₂ n₃
        (fun x y' z' w ↦ by
          have h := hrel (Rel.pentagon (B := B) x y' z' w)
          rw [hq, hq, hq, hq] at h
          let t₁ : D.Triple := (.inl x, .inr (.inl (y', z')), .inl w)
          let t₂ : D.Triple := (.inr (x, y'), .inl z', .inl w)
          let t₃ : D.Triple := (.inl x, .inl y', .inr (z', w))
          have eL := hold' (x := D.tgt B t₁) (x' := D.tgt B t₃)
            ((B.obj (D.X x)).map (αₗ (D.Y y') (D.Y z') (D.Z w)).hom)
          have eR := hold' (x := D.src B t₁) (x' := D.src B t₂)
            ((B.map (αᵣ (D.X x) (D.Y y') (D.Y z')).hom).app (D.Z w))
          have e1 : c (q.map (old (x := D.tgt B t₂) (y := D.src B t₃) (𝟙 _))) = 𝟙 _ :=
            (hold' _).trans (Q.map_id _)
          exact (congr_arg₂ (· ≫ ·) (hbal t₁) eL.symm).trans (h.trans (congr_arg₂ (· ≫ ·) eR
            (congr_arg₂ (· ≫ ·) (hbal t₂).symm ((congrArg (· ≫ (ψ t₃).hom) e1).trans
              ((Category.id_comp _).trans (hbal t₃).symm)))))) m a b n
      triangle := fun m n ↦ balance_triangle_of_dense (inducedFunctor D.mObj)
        (inducedFunctor D.nObj) (fun m a n ↦ (bal m a n).hom) n₁ n₃
        (fun x z ↦ by
          have h := hrel (Rel.triangle (B := B) x z)
          rw [hq] at h
          let t : D.Triple := (x, .inr (.inr PUnit.unit), z)
          have eL := hold' (x := D.tgt B t) (x' := D.pair B (x, z))
            ((B.obj (D.mObj x)).map (λₗ (D.nObj z)).hom)
          have eR := hold' (x := D.src B t) (x' := D.pair B (x, z))
            ((B.map (ρᵣ (D.mObj x)).hom).app (D.nObj z))
          exact (congr_arg₂ (· ≫ ·) (hbal t) eL.symm).trans (h.trans eR)) m n }
  refine ⟨P, _, _, _, inferInstance, T, hH, fun L _ _ _ _ ↦ ?_⟩
  have := hE L
  have key {G : P ⥤ L} (hG : IsCocontinuousLinear k G) : G.IsLeftAdjoint := by
    obtain ⟨κ, _, _, 𝒬, _, jP, _, _, _, -⟩ := exists_dense_generator P
    have := hG.preservesColimits
    exact isLeftAdjoint_of_isDense jP G
  -- comparison of transformations on the presenting category with those on the product
  have hθ (G : P ⥤ L) (x : D.Base B) :
      G.map (θ.inv.app x) ≫ G.map (θ.hom.app x) = 𝟙 (G.obj (y.obj ((D.incl B).obj x))) :=
    (G.map_comp _ _).symm.trans ((congrArg G.map (θ.inv_hom_id_app x)).trans (G.map_id _))
  have hθ' (G : P ⥤ L) (x : D.Base B) :
      G.map (θ.hom.app x) ≫ G.map (θ.inv.app x) = 𝟙 (G.obj (Q.obj (D.obj B x))) :=
    (G.map_comp _ _).symm.trans ((congrArg G.map (θ.hom_inv_id_app x)).trans (G.map_id _))
  refine { faithful := ⟨fun {G G'} α α' e ↦ ?_⟩, full := ⟨fun {G G'} τ ↦ ?_⟩,
           essSurj := ⟨fun F ↦ ?_⟩ }
  · -- faithful
    have e' (m : M) (n : N) : α.hom.app ((H.obj m).obj n) = α'.hom.app ((H.obj m).obj n) :=
      congr_app (congr_app (congrArg (fun s ↦ BalancedTransformation.toNatTrans s.hom) e) m) n
    obtain ⟨_, _, _⟩ := G.property
    obtain ⟨_, _, _⟩ := G'.property
    obtain ⟨_, _, _⟩ := hQ
    have hQG : IsCocontinuousLinear k (Q ⋙ G.obj) := ⟨inferInstance, inferInstance, inferInstance⟩
    have hQG' : IsCocontinuousLinear k (Q ⋙ G'.obj) :=
      ⟨inferInstance, inferInstance, inferInstance⟩
    let X₁ : CocontinuousLinearFunctor k P₀ L := ⟨Q ⋙ G.obj, hQG⟩
    let Y₁ : CocontinuousLinearFunctor k P₀ L := ⟨Q ⋙ G'.obj, hQG'⟩
    let a : X₁ ⟶ Y₁ := ObjectProperty.homMk (Functor.whiskerLeft Q α.hom)
    let a' : X₁ ⟶ Y₁ := ObjectProperty.homMk (Functor.whiskerLeft Q α'.hom)
    have e'' : (hB.postcomp k L).map a = (hB.postcomp k L).map a' :=
      ObjectProperty.hom_ext _ (NatTrans.ext (funext fun m ↦ NatTrans.ext (funext (e' m))))
    have e₀ : Functor.whiskerLeft Q α.hom = Functor.whiskerLeft Q α'.hom :=
      congrArg (fun s : X₁ ⟶ Y₁ ↦ s.hom) ((hB.postcomp k L).map_injective e'')
    have := key G.property
    refine ObjectProperty.hom_ext _ ((whiskerLeft_bijective_of_linearNerve (k := k) (y := y)
      (G := G.obj) G'.obj).1 (NatTrans.ext (funext fun z ↦ ?_)))
    obtain ⟨⟨⟨x⟩⟩⟩ := z
    have h := congr_app e₀ (D.obj B x)
    change α.hom.app (y.obj ((D.incl B).obj x)) = α'.hom.app (y.obj ((D.incl B).obj x))
    have := IsIso.id (G.obj.obj (y.obj ((D.incl B).obj x)))
    have : Epi (G.obj.map (θ.hom.app x)) := inferInstance
    rw [← cancel_epi (G.obj.map (θ.hom.app x))]
    exact (α.hom.naturality _).trans ((congrArg (· ≫ _) h).trans (α'.hom.naturality _).symm)
  · -- full
    obtain ⟨_, _, _⟩ := G.property
    obtain ⟨_, _, _⟩ := G'.property
    obtain ⟨_, _, _⟩ := hQ
    have hQG : IsCocontinuousLinear k (Q ⋙ G.obj) := ⟨inferInstance, inferInstance, inferInstance⟩
    have hQG' : IsCocontinuousLinear k (Q ⋙ G'.obj) :=
      ⟨inferInstance, inferInstance, inferInstance⟩
    let X₁ : CocontinuousLinearFunctor k P₀ L := ⟨Q ⋙ G.obj, hQG⟩
    let Y₁ : CocontinuousLinearFunctor k P₀ L := ⟨Q ⋙ G'.obj, hQG'⟩
    let τ₁ : (hB.postcomp k L).obj X₁ ⟶ (hB.postcomp k L).obj Y₁ :=
      ObjectProperty.homMk
        { app := fun m ↦
            { app := fun n ↦ (τ.hom.toNatTrans.app m).app n
              naturality := fun _ _ g ↦ (τ.hom.toNatTrans.app m).naturality g }
          naturality := fun _ _ f ↦ NatTrans.ext (funext fun n ↦
            congr_app (τ.hom.toNatTrans.naturality f) n) }
    obtain ⟨σ, hσ⟩ := (hB.postcomp k L).map_surjective τ₁
    have hσ' (m : M) (n : N) :
        σ.hom.app ((B.obj m).obj n) = (τ.hom.toNatTrans.app m).app n :=
      congr_app (congr_app (congrArg (fun s ↦ s.hom) hσ) m) n
    let g (x : D.Base B) :
        G.obj.obj (y.obj ((D.incl B).obj x)) ⟶ G'.obj.obj (y.obj ((D.incl B).obj x)) :=
      G.obj.map (θ.inv.app x) ≫ σ.hom.app (D.obj B x) ≫ G'.obj.map (θ.hom.app x)
    have hg {x x' : D.Base B} (f : (D.incl B).obj x ⟶ (D.incl B).obj x')
        (h : G.obj.map (c f) ≫ σ.hom.app (D.obj B x') = σ.hom.app (D.obj B x) ≫ G'.obj.map (c f)) :
        G.obj.map (y.map f) ≫ g x' = g x ≫ G'.obj.map (y.map f) := by
      have h₁ : y.map f = θ.inv.app x ≫ c f ≫ θ.hom.app x' := by simp [c]
      simp only [g, h₁, Functor.map_comp, Category.assoc]
      rw [reassoc_of% (hθ' G.obj x'), reassoc_of% (hθ' G'.obj x)]
      erw [Category.id_comp, Category.id_comp, reassoc_of% h]
    have hnatg : ∀ {z z' : D.Presented B} (f : z ⟶ z'),
        (y ⋙ G.obj).map f ≫ g z'.as.as.as = g z.as.as.as ≫ (y ⋙ G'.obj).map f :=
      naturality_of_generators (G := y ⋙ G.obj) (G' := y ⋙ G'.obj) g
        (fun {x x'} f ↦ hg _ (by
          rw [show f = InducedCategory.homMk f.hom from rfl, hold]
          exact σ.hom.naturality f.hom))
        (fun t ↦ hg _ (by
          have h := τ.hom.comm (D.mObj t.1) (D.aObj t.2.1) (D.nObj t.2.2)
          change G.obj.map (ψ t).hom ≫ σ.hom.app _ = σ.hom.app _ ≫ G'.obj.map (ψ t).hom
          rw [← hbal]
          exact (congrArg (_ ≫ ·) (hσ' _ _)).trans
            (h.trans (congrArg (· ≫ _) (hσ' _ _).symm))))
    have := key G.property
    obtain ⟨β, hβ⟩ := (whiskerLeft_bijective_of_linearNerve (k := k) (y := y) (G := G.obj)
      G'.obj).2 { app := fun z ↦ g z.as.as.as, naturality := fun _ _ f ↦ hnatg f }
    refine ⟨ObjectProperty.homMk β, ObjectProperty.hom_ext _ (BalancedFunctor.hom_ext ?_)⟩
    have := key G'.property
    have := key G.property
    have e : Functor.whiskerLeft Q β = σ.hom :=
      (whiskerLeft_bijective_of_linearNerve (k := k) (y := jK) (G := Q ⋙ G.obj)
        (Q ⋙ G'.obj)).1 (NatTrans.ext (funext fun x ↦ by
          change β.app (Q.obj (D.obj B x)) = σ.hom.app (D.obj B x)
          have : Mono (G'.obj.map (θ.hom.app x)) := inferInstance
          rw [← cancel_mono (G'.obj.map (θ.hom.app x))]
          refine (β.naturality _).symm.trans
            ((congrArg (G.obj.map (θ.hom.app x) ≫ ·) (congr_app hβ ⟨⟨⟨x⟩⟩⟩)).trans ?_)
          change G.obj.map (θ.hom.app x) ≫ G.obj.map (θ.inv.app x) ≫ _ = _
          erw [reassoc_of% (hθ' G.obj x), Category.id_comp]))
    exact NatTrans.ext (funext fun m ↦ NatTrans.ext (funext fun n ↦
      (congr_app e ((B.obj m).obj n)).trans (hσ' m n)))
  · -- essentially surjective
    obtain ⟨⟨G₀, hG₀⟩, ⟨e₀⟩⟩ := Functor.EssSurj.mem_essImage (F := hB.postcomp k L)
      ⟨F.obj.toFunctor, F.property⟩
    let eB (m : M) (n : N) : G₀.obj ((B.obj m).obj n) ≅ (F.obj.toFunctor.obj m).obj n :=
      (((ObjectProperty.ι _).mapIso e₀).app m).app n
    have he₁ {m m' : M} (f : m ⟶ m') (n : N) : G₀.map ((B.map f).app n) ≫ (eB m' n).hom =
        (eB m n).hom ≫ (F.obj.toFunctor.map f).app n :=
      congr_app (((ObjectProperty.ι _).mapIso e₀).hom.naturality f) n
    have he₂ (m : M) {n n' : N} (g : n ⟶ n') : G₀.map ((B.obj m).map g) ≫ (eB m n').hom =
        (eB m n).hom ≫ (F.obj.toFunctor.obj m).map g :=
      (((ObjectProperty.ι _).mapIso e₀).hom.app m).naturality g
    let F₀ : D.Base B ⥤ L := jK ⋙ G₀
    let φ' (m : M) (a : A) (n : N) :
        G₀.obj ((B.obj (m ⊙ᵣ a)).obj n) ≅ G₀.obj ((B.obj m).obj (a ⊙ₗ n)) :=
      eB (m ⊙ᵣ a) n ≪≫ F.obj.balance m a n ≪≫ (eB m (a ⊙ₗ n)).symm
    have hφ₁ (m : M) (a b : A) (n : N) :
        (φ' m (a ⊗ b) n).hom ≫ G₀.map ((B.obj m).map (αₗ a b n).hom) =
          G₀.map ((B.map (αᵣ m a b).hom).app n) ≫
            (φ' (m ⊙ᵣ a) b n).hom ≫ (φ' m a (b ⊙ₗ n)).hom := by
      rw [← cancel_mono (eB m (a ⊙ₗ b ⊙ₗ n)).hom]
      simp [φ', he₂, reassoc_of% he₁, F.obj.pentagon]
    have hφ₂ (m : M) (n : N) :
        (φ' m (𝟙_ A) n).hom ≫ G₀.map ((B.obj m).map (λₗ n).hom) =
          G₀.map ((B.map (ρᵣ m).hom).app n) := by
      rw [← cancel_mono (eB m n).hom]
      simp [φ', he₁, he₂, F.obj.triangle]
    have hφ₃ (m : M) (a : A) (n : N) : (φ' m a n).hom ≫ (eB m (a ⊙ₗ n)).hom =
        (eB (m ⊙ᵣ a) n).hom ≫ (F.obj.balance m a n).hom := by
      simp [φ']
    let φ (t : D.Triple) : F₀.obj (D.src B t) ≅ F₀.obj (D.tgt B t) :=
      φ' (D.mObj t.1) (D.aObj t.2.1) (D.nObj t.2.2)
    have hφ : ∀ ⦃x x'⦄ (f g : x ⟶ x'), D.Rel B f g →
        (liftFree F₀ φ).map f = (liftFree F₀ φ).map g := by
      have lold {x x' : D.Base B} (g : D.obj B x ⟶ D.obj B x') :
          (liftFree F₀ φ).map (old g) = G₀.map g :=
        Adjoin.lift_map_incl _ _ _
      have lfwd (t : D.Triple) : (liftFree F₀ φ).map (fwd t) = (φ t).hom :=
        Adjoin.lift_map_new _ _ (Sum.inl t)
      have lbwd (t : D.Triple) : (liftFree F₀ φ).map (bwd t) = (φ t).inv :=
        Adjoin.lift_map_new _ _ (Sum.inr t)
      have sq {t t' : D.Triple} (g : D.obj B (D.src B t) ⟶ D.obj B (D.src B t'))
          (g' : D.obj B (D.tgt B t) ⟶ D.obj B (D.tgt B t'))
          (h : G₀.map g ≫ (φ t').hom = (φ t).hom ≫ G₀.map g') :
          (liftFree F₀ φ).map (old g ≫ fwd t') = (liftFree F₀ φ).map (fwd t ≫ old g') :=
        ((Functor.map_comp _ _ _).trans (congr_arg₂ (· ≫ ·) (lold g) (lfwd t'))).trans
          (h.trans ((Functor.map_comp _ _ _).trans (congr_arg₂ (· ≫ ·) (lfwd t) (lold g'))).symm)
      have conj_sq {a a' b b' x x' y y' : L} {g : a ⟶ a'} {g' : b ⟶ b'} {gF : x ⟶ x'}
          {gF' : y ⟶ y'} {e₁ : a ≅ x} {e₁' : a' ≅ x'} {e₂ : b ≅ y} {e₂' : b' ≅ y'} {β : x ≅ y}
          {β' : x' ≅ y'} (h₁ : g ≫ e₁'.hom = e₁.hom ≫ gF) (h₂ : g' ≫ e₂'.hom = e₂.hom ≫ gF')
          (hF : gF ≫ β'.hom = β.hom ≫ gF') :
          g ≫ (e₁' ≪≫ β' ≪≫ e₂'.symm).hom = (e₁ ≪≫ β ≪≫ e₂.symm).hom ≫ g' := by
        rw [← cancel_mono e₂'.hom]
        simp [reassoc_of% h₁, h₂, hF]
      intro x x' f g r
      cases r with
      | hom_inv t =>
        exact ((Functor.map_comp _ _ _).trans (congr_arg₂ (· ≫ ·) (lfwd t) (lbwd t))).trans
          ((φ t).hom_inv_id.trans
            ((liftFree F₀ φ).map_id ((Adjoin.incl _ _).obj (D.src B t))).symm)
      | inv_hom t =>
        exact ((Functor.map_comp _ _ _).trans (congr_arg₂ (· ≫ ·) (lbwd t) (lfwd t))).trans
          ((φ t).inv_hom_id.trans
            ((liftFree F₀ φ).map_id ((Adjoin.incl _ _).obj (D.tgt B t))).symm)
      | natural₁ f a n =>
        exact sq _ _ (conj_sq (he₁ _ _) (he₁ _ _) (F.obj.balance_naturality_left f _ _))
      | natural₂ m g n =>
        exact sq _ _ (conj_sq (he₁ _ _) (he₂ _ _) (F.obj.balance_naturality_middle _ g _))
      | natural₃ m a h =>
        exact sq _ _ (conj_sq (he₂ _ _) (he₂ _ _) (F.obj.balance_naturality_right _ _ h))
      | pentagon x y' z' w =>
        let t₁ : D.Triple := (.inl x, .inr (.inl (y', z')), .inl w)
        let t₂ : D.Triple := (.inr (x, y'), .inl z', .inl w)
        let t₃ : D.Triple := (.inl x, .inl y', .inr (z', w))
        have key : (φ t₁).hom ≫ G₀.map ((B.obj (D.X x)).map (αₗ (D.Y y') (D.Y z') (D.Z w)).hom) =
            G₀.map ((B.map (αᵣ (D.X x) (D.Y y') (D.Y z')).hom).app (D.Z w)) ≫
              (φ t₂).hom ≫ (φ t₃).hom :=
          hφ₁ _ _ _ _
        rw [Functor.map_comp, Functor.map_comp, Functor.map_comp, Functor.map_comp]
        exact (congr_arg₂ (· ≫ ·) (lfwd t₁) (lold _)).trans (key.trans (congr_arg₂ (· ≫ ·)
          (lold (x := D.src B t₁) (x' := D.src B t₂) _).symm
          (congr_arg₂ (· ≫ ·) (lfwd t₂).symm ((Category.id_comp (φ t₃).hom).symm.trans
            (congr_arg₂ (· ≫ ·) ((lold (x := D.tgt B t₂) (x' := D.src B t₃) (𝟙 _)).trans
              (G₀.map_id _)).symm (lfwd t₃).symm)))))
      | triangle m n =>
        have key : (φ (m, .inr (.inr PUnit.unit), n)).hom ≫
            G₀.map ((B.obj (D.mObj m)).map (λₗ (D.nObj n)).hom) =
            G₀.map ((B.map (ρᵣ (D.mObj m)).hom).app (D.nObj n)) :=
          hφ₂ _ _
        rw [Functor.map_comp]
        exact (congr_arg₂ (· ≫ ·) (lfwd _) (lold _)).trans (key.trans
          (lold (x := D.src B (m, .inr (.inr PUnit.unit), n)) (x' := D.pair B (m, n)) _).symm)
    let Φ : D.Presented B ⥤ L := lift F₀ φ hφ
    have hG₀l : G₀.IsLeftAdjoint := by
      obtain ⟨κ, _, _, 𝒬, _, jP, _, _, _, -⟩ := exists_dense_generator P₀
      have := hG₀.preservesColimits
      exact isLeftAdjoint_of_isDense jP G₀
    obtain ⟨_, _, _⟩ := hG₀
    obtain ⟨G, hG, hGl, ⟨ε⟩⟩ := exists_linearExtension (k := k) (y := y) Φ fun l ↦ (hy _).2
      ⟨_, ⟨(linearNerveCompIso (y := jK) (Adjunction.ofIsLeftAdjoint G₀) l).symm ≪≫
        Functor.isoWhiskerRight (NatIso.op (inclCompLiftIso F₀ φ hφ)) ((linearYoneda k L).obj l)⟩⟩
    obtain ⟨_, _, _⟩ := hG
    obtain ⟨_, _, _⟩ := hQ
    let r : jK ⋙ Q ⋙ G ≅ jK ⋙ G₀ :=
      (Functor.associator _ _ _).symm ≪≫ Functor.isoWhiskerRight θ G ≪≫
        Functor.associator _ _ _ ≪≫ Functor.isoWhiskerLeft (D.incl B) ε ≪≫
          inclCompLiftIso F₀ φ hφ
    obtain ⟨ζ, hζ⟩ := (whiskerLeft_bijective_of_linearNerve (k := k) (y := jK) (G := Q ⋙ G)
      G₀).2 r.hom
    obtain ⟨ζ', hζ'⟩ := (whiskerLeft_bijective_of_linearNerve (k := k) (y := jK) (G := G₀)
      (Q ⋙ G)).2 r.inv
    replace hζ : Functor.whiskerLeft jK ζ = r.hom := hζ
    replace hζ' : Functor.whiskerLeft jK ζ' = r.inv := hζ'
    let z : Q ⋙ G ≅ G₀ :=
      ⟨ζ, ζ', (whiskerLeft_bijective_of_linearNerve (k := k) (y := jK) (G := Q ⋙ G) _).1
          ((Functor.whiskerLeft_comp _ _ _).trans (by rw [hζ, hζ']; simp)),
        (whiskerLeft_bijective_of_linearNerve (k := k) (y := jK) (G := G₀) _).1
          ((Functor.whiskerLeft_comp _ _ _).trans (by rw [hζ, hζ']; simp))⟩
    let X : CocontinuousLinearFunctor k P L := ⟨G, ⟨inferInstance, inferInstance, inferInstance⟩⟩
    let iφ : ((BalancedFunctor.cocontinuousPostcomp
        (B := T) hH L).obj X).obj.toFunctor ≅ F.obj.toFunctor :=
      NatIso.ofComponents (fun m ↦ NatIso.ofComponents
        (fun n ↦ (z.app ((B.obj m).obj n) :) ≪≫ eB m n)
        (fun {n n'} g ↦ by
          change G.map (Q.map ((B.obj m).map g)) ≫ ζ.app _ ≫ _ = (ζ.app _ ≫ _) ≫ _
          rw [reassoc_of% ζ.naturality, he₂, Category.assoc]))
        (fun {m m'} f ↦ NatTrans.ext (funext fun n ↦ by
          change G.map (Q.map ((B.map f).app n)) ≫ ζ.app _ ≫ _ = (ζ.app _ ≫ _) ≫ _
          rw [reassoc_of% ζ.naturality, he₁, Category.assoc]))
    let F' := ((BalancedFunctor.cocontinuousPostcomp (B := T) hH L).obj X).obj
    have hF' : IsCocontinuousBilinear k F'.toFunctor :=
      ((BalancedFunctor.cocontinuousPostcomp (B := T) hH L).obj X).property
    have (m : M) : PreservesColimitsOfSize.{v, v} (F'.toFunctor.obj m) :=
      (hF'.cocontinuousLinear_left m).preservesColimits
    have (n : N) : PreservesColimitsOfSize.{v, v} (F'.toFunctor.flip.obj n) :=
      (hF'.cocontinuousLinear_right n).preservesColimits
    let tri (W : BalancedFunctor k A M N L) :
        balanceSource A W.toFunctor ⟶ balanceTarget A W.toFunctor :=
      { app := fun m ↦
          { app := fun a ↦
              { app := fun n ↦ (W.balance m a n).hom
                naturality := fun _ _ h ↦ W.balance_naturality_right m a h }
            naturality := fun _ _ g ↦
              NatTrans.ext (funext fun n ↦ W.balance_naturality_middle m g n) }
        naturality := fun _ _ f ↦ NatTrans.ext (funext fun a ↦
          NatTrans.ext (funext fun n ↦ W.balance_naturality_left f a n)) }
    have hζx (x : D.Base B) :
        ζ.app (D.obj B x) = G.map (θ.hom.app x) ≫ ε.hom.app ((D.incl B).obj x) := by
      refine (congr_app hζ x).trans ?_
      simp [r, inclCompLiftIso, Adjoin.inclCompLiftIso]
      exact congrArg (_ ≫ ·) (Category.comp_id _)
    have hΦ (t : D.Triple) : Φ.map (D.balanceIso B t).hom = (φ t).hom :=
      Adjoin.lift_map_new F₀ _ (Sum.inl t)
    have small (t : D.Triple) :
        G.map (ψ t).hom ≫ ζ.app (D.obj B (D.tgt B t)) ≫
            (eB (D.mObj t.1) (D.aObj t.2.1 ⊙ₗ D.nObj t.2.2)).hom =
          ζ.app (D.obj B (D.src B t)) ≫ (eB (D.mObj t.1 ⊙ᵣ D.aObj t.2.1) (D.nObj t.2.2)).hom ≫
            (F.obj.balance (D.mObj t.1) (D.aObj t.2.1) (D.nObj t.2.2)).hom := by
      have h₁ : G.map (y.map (D.balanceIso B t).hom) ≫ ε.hom.app ((D.incl B).obj (D.tgt B t)) =
          ε.hom.app ((D.incl B).obj (D.src B t)) ≫ (φ t).hom :=
        (ε.hom.naturality _).trans (congrArg (_ ≫ ·) (hΦ t))
      have h₂ : G.map (θ.inv.app (D.tgt B t)) ≫ G.map (θ.hom.app (D.tgt B t)) = 𝟙 _ :=
        hθ G (D.tgt B t)
      have h₃ : (φ t).hom ≫ (eB (D.mObj t.1) (D.aObj t.2.1 ⊙ₗ D.nObj t.2.2)).hom =
          (eB (D.mObj t.1 ⊙ᵣ D.aObj t.2.1) (D.nObj t.2.2)).hom ≫
            (F.obj.balance (D.mObj t.1) (D.aObj t.2.1) (D.nObj t.2.2)).hom :=
        hφ₃ _ _ _
      have aux {a b b' c c' d a' e : L} {p : a ⟶ b} {yb : b ⟶ b'} {qi : b' ⟶ a'} {qh : a' ⟶ b'}
          {εs : b ⟶ c} {εt : b' ⟶ c'} {ph : c ⟶ c'} {eT : c' ⟶ d} {eS : c ⟶ e} {bl : e ⟶ d}
          (k₂ : qi ≫ qh = 𝟙 b') (k₁ : yb ≫ εt = εs ≫ ph) (k₃ : ph ≫ eT = eS ≫ bl) :
          (p ≫ yb ≫ qi) ≫ (qh ≫ εt) ≫ eT = (p ≫ εs) ≫ eS ≫ bl := by
        simp only [Category.assoc]
        rw [reassoc_of% k₂, reassoc_of% k₁, k₃]
      rw [hζx, hζx]
      change G.map (θ.hom.app _ ≫ y.map (D.balanceIso B t).hom ≫ θ.inv.app _) ≫ _ = _
      rw [Functor.map_comp, Functor.map_comp]
      exact aux h₂ h₁ h₃
    have hcomm (m : M) (a : A) (n : N) :
        (F'.balance m a n).hom ≫ (iφ.hom.app m).app (a ⊙ₗ n) =
          (iφ.hom.app (m ⊙ᵣ a)).app n ≫ (F.obj.balance m a n).hom :=
      balance_comm_of_dense F'.toFunctor (inducedFunctor D.mObj) (inducedFunctor D.aObj)
        (inducedFunctor D.nObj) (tri F') (tri F.obj) iφ.hom (fun a b c ↦ by
          change G.map (bal _ _ _).hom ≫ ζ.app _ ≫ _ = (ζ.app _ ≫ _) ≫ _
          exact (congrArg (fun u ↦ G.map u ≫ _) (hbal (a, b, c))).trans
            ((small (a, b, c)).trans (Category.assoc _ _ _).symm)) m a n
    exact ⟨X, ⟨ObjectProperty.isoMk _
      { hom := { toNatTrans := iφ.hom, comm := hcomm }
        inv :=
          { toNatTrans := iφ.inv
            comm := fun m a n ↦ (isoSquare_inv ((iφ.app (m ⊙ᵣ a)).app n)
              ((iφ.app m).app (a ⊙ₗ n)) _ _ (hcomm m a n)) }
        hom_inv_id := BalancedFunctor.hom_ext iφ.hom_inv_id
        inv_hom_id := BalancedFunctor.hom_ext iφ.inv_hom_id }⟩⟩

end BalancingFamilies

end Canon
