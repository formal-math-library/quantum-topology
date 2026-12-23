import Canon.Other.Proofs.Lemmas.HigherCategory.TensorMorita.BalancedPullback
import Canon.Other.Proofs.Lemmas.HigherCategory.TensorMorita.Model.BalancedRestriction

/-!
# Balanced functors up to equivalence

The category of balanced functors out of two module categories is unchanged, up to equivalence,
when the category acting is replaced by a monoidally equivalent one, the two module categories by
linearly equivalent ones, or the target by a linearly equivalent one.

## Main definitions

* `Canon.BalancedFunctor.restrictFunctor`: balanced functors seen over a category mapping
  monoidally to the one acting;
* `Canon.BalancedFunctor.pullbackFunctor`: pullback along two linear functors;
* `Canon.BalancedFunctor.postcompFunctor`: composition with a functor out of the target.

See more: Douglas, Schommer-Pries, Snyder, *Dualizable tensor categories*, Definition 2.2.16.
-/

open CategoryTheory Limits MonoidalCategory
open MonoidalLeftAction MonoidalRightAction
open Functor.LaxLeftLinear Functor.LaxRightLinear Functor.OplaxRightLinear
open Functor.OplaxMonoidal

namespace Canon.BalancedFunctor

universe w v₁ v₂ v₃ v₄ v₅ v₆ v₇ v₈ u₁ u₂ u₃ u₄ u₅ u₆ u₇ u₈

variable {k : Type w} [CommRing k]
  {D : Type u₁} [Category.{v₁} D] [MonoidalCategory D]
  {M : Type u₂} [Category.{v₂} M] [Preadditive M] [Linear k M] [MonoidalRightAction D M]
  {N : Type u₃} [Category.{v₃} N] [Preadditive N] [Linear k N] [MonoidalLeftAction D N]
  {L : Type u₄} [Category.{v₄} L] [Preadditive L] [Linear k L]

section Restrict

variable {D' : Type u₅} [Category.{v₅} D'] [MonoidalCategory D'] (J : D' ⥤ D) [J.Monoidal]

/-- Restriction of scalars, functorially in the balanced functor. -/
def restrictFunctor :
    letI := restrictRightAction J M
    letI := restrictLeftAction J N
    BalancedFunctor k D M N L ⥤ BalancedFunctor k D' M N L :=
  letI := restrictRightAction J M
  letI := restrictLeftAction J N
  { obj := BalancedFunctor.restrict J
    map := fun η ↦ { toNatTrans := η.toNatTrans, comm := fun m x n ↦ η.comm m (J.obj x) n }
    map_id := fun _ ↦ rfl
    map_comp := fun _ _ ↦ rfl }

/-- Balanced functors over monoidally equivalent categories agree. -/
theorem isEquivalence_restrictFunctor [J.IsEquivalence] :
    letI := restrictRightAction J M
    letI := restrictLeftAction J N
    (restrictFunctor J :
      BalancedFunctor k D M N L ⥤ BalancedFunctor k D' M N L).IsEquivalence := by
  let _ := restrictRightAction J M
  let _ := restrictLeftAction J N
  let R : BalancedFunctor k D M N L ⥤ BalancedFunctor k D' M N L := restrictFunctor J
  let φ := J.objObjPreimageIso
  have : R.Faithful := ⟨fun {_ _} η θ h ↦
    BalancedFunctor.hom_ext (congrArg (fun t ↦ BalancedTransformation.toNatTrans t) h :)⟩
  have : R.Full := by
    refine ⟨fun {B C} θ ↦ ⟨{ toNatTrans := θ.toNatTrans, comm := fun m d n ↦ ?_ }, rfl⟩⟩
    let t : B.toFunctor ⟶ C.toFunctor := θ.toNatTrans
    have hθ : ∀ (m : M) (x : D') (n : N), (B.balance m (J.obj x) n).hom ≫
        (t.app m).app (J.obj x ⊙ₗ n) = (t.app (m ⊙ᵣ J.obj x)).app n ≫
          (C.balance m (J.obj x) n).hom := θ.comm
    change (B.balance m d n).hom ≫ (t.app m).app (d ⊙ₗ n) = (t.app (m ⊙ᵣ d)).app n ≫ _
    have ht : (B.toFunctor.map (m ⊴ᵣ (φ d).hom)).app n ≫ (t.app (m ⊙ᵣ d)).app n =
        (t.app _).app n ≫ (C.toFunctor.map (m ⊴ᵣ (φ d).hom)).app n :=
      NatTrans.congr_app (t.naturality (m ⊴ᵣ (φ d).hom)) n
    rw [← cancel_epi ((B.toFunctor.map (m ⊴ᵣ (φ d).hom)).app n),
      reassoc_of% (B.balance_naturality_middle m (φ d).hom n), (t.app m).naturality,
      reassoc_of% hθ, reassoc_of% ht, C.balance_naturality_middle]
  have : R.EssSurj := by
    refine ⟨fun B ↦ ?_⟩
    let b (m : M) (d : D) (n : N) : (B.toFunctor.obj (m ⊙ᵣ d)).obj n ≅
        (B.toFunctor.obj m).obj (d ⊙ₗ n) :=
      (B.toFunctor.mapIso ((MonoidalRightAction.curriedAction D M).mapIso (φ d).symm |>.app m)).app
          n ≪≫ B.balance m (J.objPreimage d) n ≪≫
        (B.toFunctor.obj m).mapIso
          ((MonoidalLeftAction.curriedAction D N).mapIso (φ d) |>.app n)
    have key : ∀ (m : M) (d : D) (n : N) (x : D') (ψ : J.obj x ⟶ d),
        (B.toFunctor.map (m ⊴ᵣ ψ)).app n ≫ (b m d n).hom =
          (B.balance m x n).hom ≫ (B.toFunctor.obj m).map (ψ ⊵ₗ n) := by
      intro m d n x ψ
      obtain ⟨g, hg⟩ := J.map_surjective (ψ ≫ (φ d).inv)
      have hψ : ψ = J.map g ≫ (φ d).hom := by rw [hg]; simp
      change (B.toFunctor.map (m ⊴ᵣ ψ)).app n ≫ (B.toFunctor.map (m ⊴ᵣ (φ d).inv)).app n ≫
          (B.balance m (J.objPreimage d) n).hom ≫ (B.toFunctor.obj m).map ((φ d).hom ⊵ₗ n) = _
      rw [← NatTrans.comp_app_assoc, ← Functor.map_comp,
        ← MonoidalRightAction.actionHomRight_comp, ← hg, hψ,
        MonoidalLeftAction.comp_actionHomLeft, Functor.map_comp (B.toFunctor.obj m)]
      exact (reassoc_of% B.balance_naturality_middle m g n) _
    let G : BalancedFunctor k D M N L :=
      { toFunctor := B.toFunctor
        rightExactLinear_left := B.rightExactLinear_left
        rightExactLinear_right := B.rightExactLinear_right
        balance := b
        balance_naturality_left := fun {m m'} f d n ↦ by
          rw [← cancel_epi ((B.toFunctor.map (m ⊴ᵣ (φ d).hom)).app n), reassoc_of% key,
            ← NatTrans.comp_app_assoc, ← Functor.map_comp,
            MonoidalRightAction.action_exchange, Functor.map_comp, NatTrans.comp_app,
            Category.assoc, key, NatTrans.naturality]
          exact (reassoc_of% B.balance_naturality_left f (J.objPreimage d) n) _
        balance_naturality_middle := fun m {d e} g n ↦ by
          rw [← cancel_epi ((B.toFunctor.map (m ⊴ᵣ (φ d).hom)).app n), reassoc_of% key,
            ← NatTrans.comp_app_assoc, ← Functor.map_comp,
            ← MonoidalRightAction.actionHomRight_comp, key, ← Functor.map_comp,
            ← MonoidalLeftAction.comp_actionHomLeft]
        balance_naturality_right := fun m d {n n'} h ↦ by
          rw [← cancel_epi ((B.toFunctor.map (m ⊴ᵣ (φ d).hom)).app n), reassoc_of% key,
            ← NatTrans.naturality_assoc, key, ← Functor.map_comp,
            ← MonoidalLeftAction.action_exchange, Functor.map_comp]
          exact (reassoc_of% B.balance_naturality_right m (J.objPreimage d) h) _
        pentagon := fun m d e n ↦ by
          let x := J.objPreimage d
          let y := J.objPreimage e
          let ψ : J.obj (x ⊗ y) ≅ d ⊗ e := (Functor.Monoidal.μIso J x y).symm ≪≫ (φ d ⊗ᵢ φ e)
          have : IsIso (m ⊴ᵣ ψ.hom) :=
            ((MonoidalRightAction.curriedAction D M).mapIso ψ |>.app m).isIso_hom
          rw [← cancel_epi ((B.toFunctor.map (m ⊴ᵣ ψ.hom)).app n), reassoc_of% key]
          have hl : ψ.hom ⊵ₗ n ≫ (αₗ d e n).hom =
              (δ J x y ⊵ₗ n ≫ (αₗ (J.obj x) (J.obj y) n).hom) ≫
                (φ d).hom ⊵ₗ (J.obj y ⊙ₗ n) ≫ d ⊴ₗ ((φ e).hom ⊵ₗ n) := by
            simp [ψ, x, y, MonoidalCategory.tensorHom_def]
          have hr : m ⊴ᵣ ψ.hom ≫ (αᵣ m d e).hom =
              (m ⊴ᵣ δ J x y ≫ (αᵣ m (J.obj x) (J.obj y)).hom) ≫
                (m ⊙ᵣ J.obj x) ⊴ᵣ (φ e).hom ≫ (m ⊴ᵣ (φ d).hom) ⊵ᵣ e := by
            simp [ψ, x, y, MonoidalCategory.tensorHom_def']
          have hB : (B.balance m (x ⊗ y) n).hom ≫ (B.toFunctor.obj m).map
                (δ J x y ⊵ₗ n ≫ (αₗ (J.obj x) (J.obj y) n).hom) =
              (B.toFunctor.map (m ⊴ᵣ δ J x y ≫ (αᵣ m (J.obj x) (J.obj y)).hom)).app n ≫
                (B.balance (m ⊙ᵣ J.obj x) y n).hom ≫ (B.balance m x (J.obj y ⊙ₗ n)).hom :=
            B.pentagon m x y n
          rw [← Functor.map_comp (B.toFunctor.obj m), hl, ← NatTrans.comp_app_assoc,
            ← Functor.map_comp B.toFunctor, hr,
            Functor.map_comp (B.toFunctor.obj m) (δ J x y ⊵ₗ n ≫ _), reassoc_of% hB,
            Functor.map_comp B.toFunctor (m ⊴ᵣ δ J x y ≫ _)]
          simp only [Functor.map_comp, NatTrans.comp_app, Category.assoc]
          congr 1
          congr 1
          have hnat : ∀ {m₁ m₂ : M} (f : m₁ ⟶ m₂),
              (B.toFunctor.map (f ⊵ᵣ e)).app n ≫ (b m₂ e n).hom =
                (b m₁ e n).hom ≫ (B.toFunctor.map f).app (e ⊙ₗ n) := by
            intro m₁ m₂ f
            rw [← cancel_epi ((B.toFunctor.map (m₁ ⊴ᵣ (φ e).hom)).app n), reassoc_of% key,
              ← NatTrans.comp_app_assoc, ← Functor.map_comp,
              MonoidalRightAction.action_exchange, Functor.map_comp, NatTrans.comp_app,
              Category.assoc, key, NatTrans.naturality]
            exact (reassoc_of% B.balance_naturality_left f (J.objPreimage e) n) _
          have hn : (B.toFunctor.obj (m ⊙ᵣ J.obj x)).map ((φ e).hom ⊵ₗ n) ≫
              (B.balance m x (e ⊙ₗ n)).hom = (B.balance m x (J.obj y ⊙ₗ n)).hom ≫
                (B.toFunctor.obj m).map (J.obj x ⊴ₗ (φ e).hom ⊵ₗ n) :=
            B.balance_naturality_right m x ((φ e).hom ⊵ₗ n)
          rw [reassoc_of% hnat, reassoc_of% key, key, reassoc_of% hn, ← Functor.map_comp,
            ← Functor.map_comp, MonoidalLeftAction.action_exchange]
        triangle := fun m n ↦ by
          let e : J.obj (𝟙_ D') ≅ 𝟙_ D := (Functor.Monoidal.εIso J).symm
          have : IsIso (m ⊴ᵣ e.hom) :=
            ((MonoidalRightAction.curriedAction D M).mapIso e |>.app m).isIso_hom
          have hB : (B.balance m (𝟙_ D') n).hom ≫
              (B.toFunctor.obj m).map (e.hom ⊵ₗ n ≫ (λₗ n).hom) =
                (B.toFunctor.map (m ⊴ᵣ e.hom ≫ (ρᵣ m).hom)).app n := B.triangle m n
          rw [← cancel_epi ((B.toFunctor.map (m ⊴ᵣ e.hom)).app n), reassoc_of% key,
            ← Functor.map_comp, hB, Functor.map_comp, NatTrans.comp_app] }
    have hG : ∀ (m : M) (x : D') (n : N),
        (b m (J.obj x) n).hom = (B.balance m x n).hom := fun m x n ↦ by
      have h := key m (J.obj x) n x (𝟙 _)
      simp only [MonoidalRightAction.actionHomRight_id, MonoidalLeftAction.id_actionHomLeft] at h
      erw [B.toFunctor.map_id, (B.toFunctor.obj m).map_id, Category.id_comp,
        Category.comp_id] at h
      exact h
    let f : R.obj G ⟶ B :=
      { toNatTrans := 𝟙 B.toFunctor
        comm := fun m x n ↦
          ((Category.comp_id _).trans (hG m x n)).trans (Category.id_comp _).symm }
    let g : B ⟶ R.obj G :=
      { toNatTrans := 𝟙 B.toFunctor
        comm := fun m x n ↦
          ((Category.comp_id _).trans (hG m x n).symm).trans (Category.id_comp _).symm }
    exact ⟨G, ⟨⟨f, g, BalancedFunctor.hom_ext (Category.id_comp (𝟙 B.toFunctor) :),
      BalancedFunctor.hom_ext (Category.id_comp (𝟙 B.toFunctor) :)⟩⟩⟩
  exact { }

end Restrict

section Pullback

variable {M' : Type u₅} [Category.{v₅} M'] [Preadditive M'] [Linear k M'] [MonoidalRightAction D M']
  {N' : Type u₆} [Category.{v₆} N'] [Preadditive N'] [Linear k N'] [MonoidalLeftAction D N']

/-- Pullback along two linear functors, functorially in the balanced functor. -/
def pullbackFunctor (F : M' ⥤ M) [F.RightLinear D] (G : N' ⥤ N) [G.LeftLinear D]
    (hF : IsRightExactLinear k F) (hG : IsRightExactLinear k G) :
    BalancedFunctor k D M N L ⥤ BalancedFunctor k D M' N' L where
  obj B := B.pullback F G hF hG
  map {B C} η :=
    { toNatTrans := Functor.whiskerLeft F
        (Functor.whiskerRight η.toNatTrans ((Functor.whiskeringLeft N' N L).obj G))
      comm := fun m d n ↦ by
        change ((B.toFunctor.map (δᵣ F m d)).app _ ≫ (B.balance _ d _).hom ≫
              (B.toFunctor.obj _).map (μₗ G d n)) ≫
            (η.toNatTrans.app (F.obj m)).app (G.obj (d ⊙ₗ n)) =
          (η.toNatTrans.app (F.obj (m ⊙ᵣ d))).app (G.obj n) ≫
            (C.toFunctor.map (δᵣ F m d)).app _ ≫ (C.balance _ d _).hom ≫
              (C.toFunctor.obj _).map (μₗ G d n)
        simp only [Category.assoc]
        have ht : (B.toFunctor.map (δᵣ F m d)).app (G.obj n) ≫ (η.toNatTrans.app _).app (G.obj n) =
            (η.toNatTrans.app _).app (G.obj n) ≫ (C.toFunctor.map (δᵣ F m d)).app (G.obj n) :=
          NatTrans.congr_app (η.toNatTrans.naturality (δᵣ F m d)) (G.obj n)
        rw [(η.toNatTrans.app _).naturality, reassoc_of% η.comm, reassoc_of% ht] }
  map_id B := by apply BalancedFunctor.hom_ext; ext m n; rfl
  map_comp η θ := by apply BalancedFunctor.hom_ext; ext m n; rfl

/-- Pullback along two pairs of linear functors inverse to each other by linear isomorphisms is
isomorphic to the identity. -/
theorem nonempty_pullbackFunctor_iso
    (F : M' ⥤ M) [F.RightLinear D] (Q : M ⥤ M') [Q.RightLinear D]
    (G : N' ⥤ N) [G.LeftLinear D] (R : N ⥤ N') [R.LeftLinear D]
    (hF : IsRightExactLinear k F) (hQ : IsRightExactLinear k Q)
    (hG : IsRightExactLinear k G) (hR : IsRightExactLinear k R)
    (τ : F ⋙ Q ≅ 𝟭 M') (σ : G ⋙ R ≅ 𝟭 N')
    (hτ : ∀ m (d : D),
      μᵣ Q (F.obj m) d ≫ Q.map (μᵣ F m d) ≫ τ.hom.app (m ⊙ᵣ d) = τ.hom.app m ⊵ᵣ d)
    (hσ : ∀ (d : D) n,
      μₗ R d (G.obj n) ≫ R.map (μₗ G d n) ≫ σ.hom.app (d ⊙ₗ n) = d ⊴ₗ σ.hom.app n) :
    Nonempty ((pullbackFunctor Q R hQ hR : BalancedFunctor k D M' N' L ⥤ _) ⋙
      pullbackFunctor F G hF hG ≅ 𝟭 _) := by
  let P := (pullbackFunctor Q R hQ hR : BalancedFunctor k D M' N' L ⥤ _) ⋙
    pullbackFunctor F G hF hG
  let t : ∀ m, Q.obj (F.obj m) ≅ m := τ.app
  let s : ∀ n, R.obj (G.obj n) ≅ n := σ.app
  have ht : ∀ {m m' : M'} (f : m ⟶ m'), Q.map (F.map f) ≫ (t m').hom = (t m).hom ≫ f :=
    fun f ↦ τ.hom.naturality f
  have hs : ∀ {n n' : N'} (g : n ⟶ n'), R.map (G.map g) ≫ (s n').hom = (s n).hom ≫ g :=
    fun g ↦ σ.hom.naturality g
  let c (B : BalancedFunctor k D M' N' L) (m : M') (n : N') :
      ((P.obj B).toFunctor.obj m).obj n ≅ (B.toFunctor.obj m).obj n :=
    (B.toFunctor.mapIso (t m)).app (R.obj (G.obj n)) ≪≫ (B.toFunctor.obj m).mapIso (s n)
  let T (B : BalancedFunctor k D M' N' L) : (P.obj B).toFunctor ≅ B.toFunctor :=
    NatIso.ofComponents (fun m ↦ NatIso.ofComponents (c B m) (fun {n n'} g ↦ by
        change (B.toFunctor.obj (Q.obj (F.obj m))).map (R.map (G.map g)) ≫
            (B.toFunctor.map ((t m).hom)).app _ ≫ (B.toFunctor.obj m).map ((s n').hom) =
          ((B.toFunctor.map ((t m).hom)).app _ ≫ (B.toFunctor.obj m).map ((s n).hom)) ≫
            (B.toFunctor.obj m).map g
        rw [NatTrans.naturality_assoc, Category.assoc, ← Functor.map_comp, ← Functor.map_comp]
        rw [hs]))
      fun {m m'} f ↦ by
        ext n
        change (B.toFunctor.map (Q.map (F.map f))).app _ ≫
            (B.toFunctor.map ((t m').hom)).app _ ≫ (B.toFunctor.obj m').map ((s n).hom) =
          ((B.toFunctor.map ((t m).hom)).app _ ≫ (B.toFunctor.obj m).map ((s n).hom)) ≫
            (B.toFunctor.map f).app n
        rw [← NatTrans.comp_app_assoc, ← Functor.map_comp, ht, Category.assoc,
          NatTrans.naturality, Functor.map_comp, NatTrans.comp_app, Category.assoc]
  have hT : ∀ (B : BalancedFunctor k D M' N' L) (m : M') (d : D) (n : N'),
      ((P.obj B).balance m d n).hom ≫ (c B m (d ⊙ₗ n)).hom =
        (c B (m ⊙ᵣ d) n).hom ≫ (B.balance m d n).hom := fun B m d n ↦ by
    change ((B.toFunctor.map (Q.map (δᵣ F m d))).app _ ≫
        ((B.toFunctor.map (δᵣ Q (F.obj m) d)).app _ ≫ (B.balance _ d _).hom ≫
          (B.toFunctor.obj _).map (μₗ R d (G.obj n))) ≫
          (B.toFunctor.obj _).map (R.map (μₗ G d n))) ≫
        (B.toFunctor.map ((t m).hom)).app _ ≫ (B.toFunctor.obj m).map ((s (d ⊙ₗ n)).hom) =
      ((B.toFunctor.map ((t (m ⊙ᵣ d)).hom)).app _ ≫
        (B.toFunctor.obj _).map ((s n).hom)) ≫ (B.balance m d n).hom
    have hσ' : μₗ R d (G.obj n) ≫ R.map (μₗ G d n) ≫ (s (d ⊙ₗ n)).hom = d ⊴ₗ (s n).hom := hσ d n
    simp only [Category.assoc]
    rw [NatTrans.naturality_assoc, NatTrans.naturality_assoc, ← Functor.map_comp,
      ← Functor.map_comp, hσ', ← reassoc_of% (B.balance_naturality_left ((t m).hom)),
      ← B.balance_naturality_right]
    have hτ' : Q.map (δᵣ F m d) ≫ δᵣ Q (F.obj m) d ≫ (t m).hom ⊵ᵣ d =
        (t (m ⊙ᵣ d)).hom := by
      have : μᵣ Q (F.obj m) d ≫ Q.map (μᵣ F m d) ≫ (t (m ⊙ᵣ d)).hom = (t m).hom ⊵ᵣ d := hτ m d
      rw [← this]
      simp [← Functor.map_comp_assoc]
    simp only [← NatTrans.comp_app_assoc, ← Functor.map_comp, hτ']
  refine ⟨NatIso.ofComponents (fun B ↦
    { hom := { toNatTrans := (T B).hom, comm := hT B }
      inv := { toNatTrans := (T B).inv, comm := fun m d n ↦ ?_ }
      hom_inv_id := by apply BalancedFunctor.hom_ext; exact (T B).hom_inv_id
      inv_hom_id := by apply BalancedFunctor.hom_ext; exact (T B).inv_hom_id }) fun {B C} η ↦ ?_⟩
  · change (B.balance m d n).hom ≫ (c B m (d ⊙ₗ n)).inv =
      (c B (m ⊙ᵣ d) n).inv ≫ ((P.obj B).balance m d n).hom
    rw [Iso.comp_inv_eq, Category.assoc, hT, Iso.inv_hom_id_assoc]
  · apply BalancedFunctor.hom_ext
    ext m n
    change (η.toNatTrans.app (Q.obj (F.obj m))).app (R.obj (G.obj n)) ≫
        (C.toFunctor.map ((t m).hom)).app _ ≫ (C.toFunctor.obj m).map ((s n).hom) =
      ((B.toFunctor.map ((t m).hom)).app _ ≫ (B.toFunctor.obj m).map ((s n).hom)) ≫
        (η.toNatTrans.app m).app n
    have he : (B.toFunctor.map (t m).hom).app (R.obj (G.obj n)) ≫ (η.toNatTrans.app m).app _ =
        (η.toNatTrans.app _).app _ ≫ (C.toFunctor.map (t m).hom).app (R.obj (G.obj n)) :=
      NatTrans.congr_app (η.toNatTrans.naturality (t m).hom) _
    rw [Category.assoc, (η.toNatTrans.app m).naturality, reassoc_of% he]

end Pullback

section Postcomp

variable {L' : Type u₅} [Category.{v₅} L'] [Preadditive L'] [Linear k L']

/-- Composition with a right exact linear functor out of the target, functorially in the balanced
functor. -/
def postcompFunctor (G : RightExactLinearFunctor k L L') :
    BalancedFunctor k D M N L ⥤ BalancedFunctor k D M N L' where
  obj B := B.postcompObj G
  map {B C} η :=
    { toNatTrans := Functor.whiskerRight η.toNatTrans ((Functor.whiskeringRight N L L').obj G.obj)
      comm := fun m d n ↦ by
        change G.obj.map (B.balance m d n).hom ≫ G.obj.map _ = G.obj.map _ ≫ G.obj.map _
        rw [← Functor.map_comp, η.comm, Functor.map_comp] }
  map_id B := by apply BalancedFunctor.hom_ext; ext m n; exact G.obj.map_id _
  map_comp η θ := by apply BalancedFunctor.hom_ext; ext m n; exact G.obj.map_comp _ _

/-- Composition with a faithful functor is faithful on balanced functors. -/
instance postcompFunctor_faithful (G : RightExactLinearFunctor k L L') [G.obj.Faithful] :
    (postcompFunctor (D := D) (M := M) (N := N) G).Faithful :=
  ⟨fun {_ _} _ _ h ↦ BalancedFunctor.hom_ext (NatTrans.ext (funext fun m ↦ NatTrans.ext
    (funext fun n ↦ G.obj.map_injective
      (congrArg (fun t ↦ ((BalancedTransformation.toNatTrans t).app m).app n) h :))))⟩

/-- Composition with a fully faithful functor is full on balanced functors. -/
instance postcompFunctor_full (G : RightExactLinearFunctor k L L') [G.obj.Faithful] [G.obj.Full] :
    (postcompFunctor (D := D) (M := M) (N := N) G).Full := by
  refine ⟨fun {B C} θ ↦ ?_⟩
  let t : ∀ m n, (B.toFunctor.obj m).obj n ⟶ (C.toFunctor.obj m).obj n := fun m n ↦
    G.obj.preimage ((θ.toNatTrans.app m).app n)
  have ht : ∀ m n, G.obj.map (t m n) = (θ.toNatTrans.app m).app n :=
    fun m n ↦ G.obj.map_preimage _
  refine ⟨{ toNatTrans :=
      { app := fun m ↦ { app := t m, naturality := fun _ _ g ↦ ?_ }
        naturality := fun m m' f ↦ ?_ }
            comm := fun m d n ↦ ?_ }, ?_⟩
  · refine G.obj.map_injective ?_
    rw [Functor.map_comp, Functor.map_comp, ht, ht]
    exact (θ.toNatTrans.app m).naturality g
  · ext n
    refine G.obj.map_injective ?_
    change G.obj.map (_ ≫ _) = G.obj.map (_ ≫ _)
    rw [Functor.map_comp, Functor.map_comp, ht, ht]
    exact NatTrans.congr_app (θ.toNatTrans.naturality f) n
  · refine G.obj.map_injective ?_
    rw [Functor.map_comp, Functor.map_comp, ht, ht]
    exact θ.comm m d n
  · exact BalancedFunctor.hom_ext (NatTrans.ext (funext fun m ↦ NatTrans.ext
      (funext fun n ↦ ht m n)))

end Postcomp

end Canon.BalancedFunctor
