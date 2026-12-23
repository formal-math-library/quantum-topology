import Canon.Other.Proofs.HigherCategory.TensorMorita.Composition
import Canon.Other.Proofs.Lemmas.Category.Linear.LeftLinearOfIso
import Canon.Other.Proofs.Lemmas.HigherCategory.TensorMorita.DeligneTransport
import Canon.Other.Proofs.Lemmas.HigherCategory.TensorMorita.UniversalExtension

/-!
# Bimodule functors out of a composite of bimodule categories

A balanced functor compatible with the outer actions, out of the factors of a composite of
bimodule categories, extends to a bimodule functor on the composite. The argument works for any
class of functors out of the composite that is determined on the products of objects and stable
under the outer actions.

See more: Douglas, Schommer-Pries, Snyder, *Dualizable tensor categories*, Definition 2.2.16.
-/

open CategoryTheory Limits MonoidalCategory
open MonoidalLeftAction MonoidalRightAction
open Functor.LaxLeftLinear Functor.LaxRightLinear

namespace Canon

universe w v u v' u' v₁ v₂ v₃ v₄ v₅ u₁ u₂ u₃ u₄ u₅

variable {k : Type w} [CommRing k]
  {C : Type u₁} [Category.{v₁} C] [MonoidalCategory C] [Preadditive C] [Linear k C]
  {D : Type u₂} [Category.{v₂} D] [MonoidalCategory D] [Preadditive D] [Linear k D]
  {E : Type u₃} [Category.{v₃} E] [MonoidalCategory E] [Preadditive E] [Linear k E]
  {M : Type u₄} [Category.{v₄} M] [Preadditive M] [Linear k M]
  [MonoidalLeftAction C M] [MonoidalRightAction D M] [BimoduleCategory k C D M]
  {N : Type u₅} [Category.{v₅} N] [Preadditive N] [Linear k N]
  [MonoidalLeftAction D N] [MonoidalRightAction E N] [BimoduleCategory k D E N]
  {P : Type u} [Category.{v} P] [Preadditive P] [Linear k P]
  [MonoidalLeftAction C P] [MonoidalRightAction E P] [BimoduleCategory k C E P]
  {L : Type u'} [Category.{v'} L] [Preadditive L] [Linear k L]
  [MonoidalLeftAction C L] [MonoidalRightAction E L] [BimoduleCategory k C E L]
  (B : BimoduleBalancedFunctor k C D E M N P) (F : BimoduleBalancedFunctor k C D E M N L)

/-- An extension of `F` along `B`: a bimodule functor `G` with a natural isomorphism between
`G (B m n)` and `F m n` commuting with the balancings and with both outer actions. -/
structure BimoduleExtension where
  /-- The bimodule functor on the composite. -/
  G : BimoduleFunctor k C E P L
  /-- Its value on a product of objects. -/
  iso (m : M) (n : N) : G.toFunctor.obj ((B.toFunctor.obj m).obj n) ≅ (F.toFunctor.obj m).obj n
  iso_naturality_left {m m' : M} (f : m ⟶ m') (n : N) :
    G.toFunctor.map ((B.toFunctor.map f).app n) ≫ (iso m' n).hom =
      (iso m n).hom ≫ (F.toFunctor.map f).app n
  iso_naturality_right (m : M) {n n' : N} (g : n ⟶ n') :
    G.toFunctor.map ((B.toFunctor.obj m).map g) ≫ (iso m n').hom =
      (iso m n).hom ≫ (F.toFunctor.obj m).map g
  iso_balance (m : M) (d : D) (n : N) :
    G.toFunctor.map (B.balance m d n).hom ≫ (iso m (d ⊙ₗ n)).hom =
      (iso (m ⊙ᵣ d) n).hom ≫ (F.balance m d n).hom
  iso_leftAction (c : C) (m : M) (n : N) :
    μₗ G.toFunctor c ((B.toFunctor.obj m).obj n) ≫ G.toFunctor.map (B.leftIso c m n).hom ≫
        (iso (c ⊙ₗ m) n).hom = c ⊴ₗ (iso m n).hom ≫ (F.leftIso c m n).hom
  iso_rightAction (m : M) (n : N) (e : E) :
    μᵣ G.toFunctor ((B.toFunctor.obj m).obj n) e ≫ G.toFunctor.map (B.rightIso m n e).hom ≫
        (iso m (n ⊙ᵣ e)).hom = (iso m n).hom ⊵ᵣ e ≫ (F.rightIso m n e).hom

/-- A class `S` of functors out of the target of `B` is determined by `B` when natural families
on the products of objects extend uniquely to transformations of functors in `S`; it is stable
under composition with the outer actions and consists of right exact linear functors. -/
structure BimoduleBalancedFunctor.Determines (S : ObjectProperty (P ⥤ L)) : Prop where
  hom_ext {G G' : P ⥤ L} (hG : S G) (hG' : S G') (f g : ∀ p, G.obj p ⟶ G'.obj p)
    (hf : ∀ {p p'} (u : p ⟶ p'), G.map u ≫ f p' = f p ≫ G'.map u)
    (hg : ∀ {p p'} (u : p ⟶ p'), G.map u ≫ g p' = g p ≫ G'.map u)
    (h : ∀ m n, f ((B.toFunctor.obj m).obj n) = g ((B.toFunctor.obj m).obj n)) (p : P) :
    f p = g p
  exists_natIso {G G' : P ⥤ L} (hG : S G) (hG' : S G')
    (φ : ∀ m n, G.obj ((B.toFunctor.obj m).obj n) ⟶ G'.obj ((B.toFunctor.obj m).obj n))
    (h₁ : ∀ {m m' : M} (f : m ⟶ m') (n : N), G.map ((B.toFunctor.map f).app n) ≫ φ m' n =
      φ m n ≫ G'.map ((B.toFunctor.map f).app n))
    (h₂ : ∀ (m : M) {n n' : N} (g : n ⟶ n'), G.map ((B.toFunctor.obj m).map g) ≫ φ m n' =
      φ m n ≫ G'.map ((B.toFunctor.obj m).map g))
    (h₃ : ∀ m d n, G.map (B.balance m d n).hom ≫ φ m (d ⊙ₗ n) =
      φ (m ⊙ᵣ d) n ≫ G'.map (B.balance m d n).hom)
    (hφ : ∀ m n, IsIso (φ m n)) :
    ∃ α : G ≅ G', ∀ m n, α.hom.app ((B.toFunctor.obj m).obj n) = φ m n
  isRightExactLinear {G : P ⥤ L} : S G → IsRightExactLinear k G
  comp_actionLeft (c : C) {G : P ⥤ L} : S G → S (G ⋙ actionLeft L c)
  actionLeft_comp (c : C) {G : P ⥤ L} : S G → S (actionLeft P c ⋙ G)
  comp_actionRight (e : E) {G : P ⥤ L} : S G → S (G ⋙ MonoidalRightAction.actionRight L e)
  actionRight_comp (e : E) {G : P ⥤ L} : S G → S (MonoidalRightAction.actionRight P e ⋙ G)

section Extension

variable {B} {F} {S : ObjectProperty (P ⥤ L)} {G : P ⥤ L} (hG : S G)
  (i : ∀ m n, G.obj ((B.toFunctor.obj m).obj n) ≅ (F.toFunctor.obj m).obj n)
  (i_left : ∀ {m m' : M} (f : m ⟶ m') (n : N),
    G.map ((B.toFunctor.map f).app n) ≫ (i m' n).hom = (i m n).hom ≫ (F.toFunctor.map f).app n)
  (i_right : ∀ (m : M) {n n' : N} (g : n ⟶ n'),
    G.map ((B.toFunctor.obj m).map g) ≫ (i m n').hom = (i m n).hom ≫ (F.toFunctor.obj m).map g)
  (i_balance : ∀ (m : M) (d : D) (n : N),
    G.map (B.balance m d n).hom ≫ (i m (d ⊙ₗ n)).hom = (i (m ⊙ᵣ d) n).hom ≫ (F.balance m d n).hom)
  (hB : B.Determines S)

include hG i_left i_right i_balance hB

/-- The comparison of an extension with the left action. -/
theorem exists_leftComparison (c : C) :
    ∃ J : G ⋙ actionLeft L c ≅ actionLeft P c ⋙ G, ∀ m n,
      J.hom.app ((B.toFunctor.obj m).obj n) ≫ G.map (B.leftIso c m n).hom ≫
        (i (c ⊙ₗ m) n).hom = c ⊴ₗ (i m n).hom ≫ (F.leftIso c m n).hom := by
  let φ : ∀ m n, c ⊙ₗ G.obj ((B.toFunctor.obj m).obj n) ⟶
      G.obj (c ⊙ₗ (B.toFunctor.obj m).obj n) := fun m n =>
    c ⊴ₗ (i m n).hom ≫ (F.leftIso c m n).hom ≫ (i (c ⊙ₗ m) n).inv ≫
      G.map (B.leftIso c m n).inv
  have key : ∀ m n, φ m n ≫ G.map (B.leftIso c m n).hom ≫ (i (c ⊙ₗ m) n).hom =
      c ⊴ₗ (i m n).hom ≫ (F.leftIso c m n).hom := fun m n => by
    simp [φ]
  have hφ : ∀ m n, IsIso (φ m n) := fun m n => by
    change IsIso (_ ≫ _ ≫ _ ≫ _)
    infer_instance
  obtain ⟨J, hJ⟩ := hB.exists_natIso (hB.comp_actionLeft c hG) (hB.actionLeft_comp c hG) φ
    (fun {m m'} f n => by
      change c ⊴ₗ G.map _ ≫ φ m' n = φ m n ≫ G.map (c ⊴ₗ _)
      rw [← cancel_mono (G.map (B.leftIso c m' n).hom ≫ (i (c ⊙ₗ m') n).hom), Category.assoc,
        key, Category.assoc, ← G.map_comp_assoc, B.leftIso_naturality_middle,
        G.map_comp_assoc, i_left, reassoc_of% (key m n), ← Category.assoc,
        ← MonoidalLeftAction.actionHomRight_comp, i_left,
        MonoidalLeftAction.actionHomRight_comp, Category.assoc, F.leftIso_naturality_middle])
    (fun m {n n'} g => by
      change c ⊴ₗ G.map _ ≫ φ m n' = φ m n ≫ G.map (c ⊴ₗ _)
      rw [← cancel_mono (G.map (B.leftIso c m n').hom ≫ (i (c ⊙ₗ m) n').hom), Category.assoc,
        key, Category.assoc, ← G.map_comp_assoc, B.leftIso_naturality_right,
        G.map_comp_assoc, i_right, reassoc_of% (key m n), ← Category.assoc,
        ← MonoidalLeftAction.actionHomRight_comp, i_right,
        MonoidalLeftAction.actionHomRight_comp, Category.assoc, F.leftIso_naturality_right])
    (fun m d n => by
      change c ⊴ₗ G.map _ ≫ φ m (d ⊙ₗ n) = φ (m ⊙ᵣ d) n ≫ G.map (c ⊴ₗ _)
      rw [← cancel_mono (G.map (B.leftIso c m (d ⊙ₗ n)).hom ≫ (i (c ⊙ₗ m) (d ⊙ₗ n)).hom),
        Category.assoc, key, Category.assoc, ← G.map_comp_assoc, B.leftIso_balance,
        G.map_comp_assoc, G.map_comp_assoc, i_balance, reassoc_of% i_left,
        reassoc_of% (key (m ⊙ᵣ d) n), ← Category.assoc,
        ← MonoidalLeftAction.actionHomRight_comp, i_balance,
        MonoidalLeftAction.actionHomRight_comp, Category.assoc, F.leftIso_balance])
    hφ
  exact ⟨J, fun m n => by rw [hJ]; exact key m n⟩

/-- The comparison of an extension with the right action. -/
theorem exists_rightComparison (e : E) :
    ∃ J : G ⋙ MonoidalRightAction.actionRight L e ≅ MonoidalRightAction.actionRight P e ⋙ G,
      ∀ m n, J.hom.app ((B.toFunctor.obj m).obj n) ≫ G.map (B.rightIso m n e).hom ≫
        (i m (n ⊙ᵣ e)).hom = (i m n).hom ⊵ᵣ e ≫ (F.rightIso m n e).hom := by
  let φ : ∀ m n, G.obj ((B.toFunctor.obj m).obj n) ⊙ᵣ e ⟶
      G.obj ((B.toFunctor.obj m).obj n ⊙ᵣ e) := fun m n =>
    (i m n).hom ⊵ᵣ e ≫ (F.rightIso m n e).hom ≫ (i m (n ⊙ᵣ e)).inv ≫
      G.map (B.rightIso m n e).inv
  have key : ∀ m n, φ m n ≫ G.map (B.rightIso m n e).hom ≫ (i m (n ⊙ᵣ e)).hom =
      (i m n).hom ⊵ᵣ e ≫ (F.rightIso m n e).hom := fun m n => by
    simp [φ]
  have hφ : ∀ m n, IsIso (φ m n) := fun m n => by
    change IsIso (_ ≫ _ ≫ _ ≫ _)
    infer_instance
  obtain ⟨J, hJ⟩ := hB.exists_natIso (hB.comp_actionRight e hG) (hB.actionRight_comp e hG) φ
    (fun {m m'} f n => by
      change G.map _ ⊵ᵣ e ≫ φ m' n = φ m n ≫ G.map (_ ⊵ᵣ e)
      rw [← cancel_mono (G.map (B.rightIso m' n e).hom ≫ (i m' (n ⊙ᵣ e)).hom), Category.assoc,
        key, Category.assoc, ← G.map_comp_assoc, B.rightIso_naturality_left,
        G.map_comp_assoc, i_left, reassoc_of% (key m n), ← Category.assoc,
        ← MonoidalRightAction.comp_actionHomLeft, i_left,
        MonoidalRightAction.comp_actionHomLeft, Category.assoc, F.rightIso_naturality_left])
    (fun m {n n'} g => by
      change G.map _ ⊵ᵣ e ≫ φ m n' = φ m n ≫ G.map (_ ⊵ᵣ e)
      rw [← cancel_mono (G.map (B.rightIso m n' e).hom ≫ (i m (n' ⊙ᵣ e)).hom), Category.assoc,
        key, Category.assoc, ← G.map_comp_assoc, B.rightIso_naturality_middle,
        G.map_comp_assoc, i_right, reassoc_of% (key m n), ← Category.assoc,
        ← MonoidalRightAction.comp_actionHomLeft, i_right,
        MonoidalRightAction.comp_actionHomLeft, Category.assoc, F.rightIso_naturality_middle])
    (fun m d n => by
      change G.map _ ⊵ᵣ e ≫ φ m (d ⊙ₗ n) = φ (m ⊙ᵣ d) n ≫ G.map (_ ⊵ᵣ e)
      rw [← cancel_mono (G.map (B.rightIso m (d ⊙ₗ n) e).hom ≫ (i m ((d ⊙ₗ n) ⊙ᵣ e)).hom),
        Category.assoc, key, Category.assoc, ← G.map_comp_assoc, B.rightIso_balance,
        G.map_comp_assoc, G.map_comp_assoc, i_right, reassoc_of% i_balance,
        reassoc_of% (key (m ⊙ᵣ d) n), ← Category.assoc,
        ← MonoidalRightAction.comp_actionHomLeft, i_balance,
        MonoidalRightAction.comp_actionHomLeft, Category.assoc, F.rightIso_balance])
    hφ
  exact ⟨J, fun m n => by rw [hJ]; exact key m n⟩

variable (B F) in
/-- An extension of the balanced functor, in a class of functors determined by `B`, is a bimodule
functor compatibly with the outer actions. -/
theorem exists_bimoduleExtension_of_determines :
    ∃ X : BimoduleExtension B F, X.G.toFunctor = G := by
  choose J hJ using exists_leftComparison hG i i_left i_right i_balance hB
  choose K hK using exists_rightComparison hG i i_left i_right i_balance hB
  let μ : ∀ (c : C) (p : P), c ⊙ₗ G.obj p ≅ G.obj (c ⊙ₗ p) := fun c p => (J c).app p
  let ν : ∀ (p : P) (e : E), G.obj p ⊙ᵣ e ≅ G.obj (p ⊙ᵣ e) := fun p e => (K e).app p
  have hμ : ∀ c m n, (μ c ((B.toFunctor.obj m).obj n)).hom ≫ G.map (B.leftIso c m n).hom ≫
      (i (c ⊙ₗ m) n).hom = c ⊴ₗ (i m n).hom ≫ (F.leftIso c m n).hom := hJ
  have hν : ∀ m n e, (ν ((B.toFunctor.obj m).obj n) e).hom ≫ G.map (B.rightIso m n e).hom ≫
      (i m (n ⊙ᵣ e)).hom = (i m n).hom ⊵ᵣ e ≫ (F.rightIso m n e).hom := fun m n e => hK e m n
  have μ_nat : ∀ (c : C) {p p' : P} (u : p ⟶ p'),
      c ⊴ₗ G.map u ≫ (μ c p').hom = (μ c p).hom ≫ G.map (c ⊴ₗ u) :=
    fun c _ _ u => (J c).hom.naturality u
  have ν_nat : ∀ {p p' : P} (u : p ⟶ p') (e : E),
      G.map u ⊵ᵣ e ≫ (ν p' e).hom = (ν p e).hom ≫ G.map (u ⊵ᵣ e) :=
    fun u e => (K e).hom.naturality u
  refine ⟨⟨⟨G, hB.isRightExactLinear hG, leftLinearOfIso μ ?_ μ_nat ?_ ?_,
    rightLinearOfIso ν ?_ ν_nat ?_ ?_, ?_⟩, i, i_left, i_right, i_balance, hμ, hν⟩, rfl⟩
  · intro c c' f p
    refine hB.hom_ext (hB.comp_actionLeft c hG) (hB.actionLeft_comp c' hG)
      (fun q => (f ⊵ₗ G.obj q ≫ (μ c' q).hom : c ⊙ₗ G.obj q ⟶ G.obj (c' ⊙ₗ q)))
      (fun q => ((μ c q).hom ≫ G.map (f ⊵ₗ q) : c ⊙ₗ G.obj q ⟶ G.obj (c' ⊙ₗ q)))
      (fun {q q'} u => ?_) (fun {q q'} u => ?_) (fun m n => ?_) p
    · change c ⊴ₗ G.map u ≫ f ⊵ₗ G.obj q' ≫ (μ c' q').hom =
        (f ⊵ₗ G.obj q ≫ (μ c' q).hom) ≫ G.map (c' ⊴ₗ u)
      rw [MonoidalLeftAction.action_exchange_assoc, μ_nat, Category.assoc]
    · change c ⊴ₗ G.map u ≫ (μ c q').hom ≫ G.map (f ⊵ₗ q') =
        ((μ c q).hom ≫ G.map (f ⊵ₗ q)) ≫ G.map (c' ⊴ₗ u)
      rw [reassoc_of% (μ_nat c u), ← G.map_comp, MonoidalLeftAction.action_exchange,
        G.map_comp, Category.assoc]
    · change (_ : c ⊙ₗ G.obj _ ⟶ G.obj (c' ⊙ₗ _)) = _
      rw [← cancel_mono (G.map (B.leftIso c' m n).hom ≫ (i (c' ⊙ₗ m) n).hom)]
      simp only [Category.assoc]
      rw [hμ, ← G.map_comp_assoc, B.leftIso_naturality_left, G.map_comp_assoc, i_left,
        reassoc_of% (hμ c m n), ← MonoidalLeftAction.action_exchange_assoc,
        F.leftIso_naturality_left]
  · intro c c' p
    refine hB.hom_ext (hB.comp_actionLeft (c ⊗ c') hG)
        (hB.actionLeft_comp c' (hB.actionLeft_comp c hG))
      (fun q => ((μ (c ⊗ c') q).hom ≫ G.map (αₗ c c' q).hom :
        (c ⊗ c') ⊙ₗ G.obj q ⟶ G.obj (c ⊙ₗ c' ⊙ₗ q)))
      (fun q => ((αₗ c c' (G.obj q)).hom ≫ c ⊴ₗ (μ c' q).hom ≫ (μ c (c' ⊙ₗ q)).hom :
        (c ⊗ c') ⊙ₗ G.obj q ⟶ G.obj (c ⊙ₗ c' ⊙ₗ q)))
      (fun {q q'} u => ?_) (fun {q q'} u => ?_) (fun m n => ?_) p
    · change (c ⊗ c') ⊴ₗ G.map u ≫ (μ _ q').hom ≫ G.map (αₗ c c' q').hom =
        ((μ _ q).hom ≫ G.map (αₗ c c' q).hom) ≫ G.map (c ⊴ₗ c' ⊴ₗ u)
      rw [reassoc_of% (μ_nat (c ⊗ c') u), Category.assoc, ← G.map_comp, ← G.map_comp]
      simp
    · change (c ⊗ c') ⊴ₗ G.map u ≫ (αₗ c c' (G.obj q')).hom ≫ c ⊴ₗ (μ c' q').hom ≫
          (μ c (c' ⊙ₗ q')).hom =
        ((αₗ c c' (G.obj q)).hom ≫ c ⊴ₗ (μ c' q).hom ≫ (μ c (c' ⊙ₗ q)).hom) ≫
          G.map (c ⊴ₗ c' ⊴ₗ u)
      simp only [Category.assoc]
      rw [← μ_nat, ← MonoidalLeftAction.actionHomRight_comp_assoc c, ← μ_nat]
      simp
    · change (_ : (c ⊗ c') ⊙ₗ G.obj _ ⟶ G.obj (c ⊙ₗ c' ⊙ₗ _)) = _
      rw [← cancel_mono (G.map (c ⊴ₗ (B.leftIso c' m n).hom) ≫
        G.map (B.leftIso c (c' ⊙ₗ m) n).hom ≫ (i (c ⊙ₗ c' ⊙ₗ m) n).hom)]
      simp only [Category.assoc]
      rw [← G.map_comp_assoc, ← G.map_comp_assoc, Category.assoc, ← B.leftIso_assoc,
          G.map_comp_assoc, i_left,
        reassoc_of% (hμ (c ⊗ c') m n), F.leftIso_assoc, ← reassoc_of% (μ_nat c), hμ,
        ← MonoidalLeftAction.actionHomRight_comp_assoc c,
        ← MonoidalLeftAction.actionHomRight_comp_assoc c, Category.assoc, hμ]
      simp
  · intro p
    refine hB.hom_ext (hB.comp_actionLeft (𝟙_ C) hG) hG
      (fun q => ((λₗ (G.obj q)).hom : 𝟙_ C ⊙ₗ G.obj q ⟶ G.obj q))
      (fun q => ((μ (𝟙_ C) q).hom ≫ G.map (λₗ q).hom : 𝟙_ C ⊙ₗ G.obj q ⟶ G.obj q))
      (fun {q q'} u => ?_) (fun {q q'} u => ?_) (fun m n => ?_) p
    · exact (MonoidalLeftAction.actionUnitIso_hom_naturality (G.map u)).symm
    · change 𝟙_ C ⊴ₗ G.map u ≫ (μ _ q').hom ≫ G.map (λₗ q').hom =
        ((μ _ q).hom ≫ G.map (λₗ q).hom) ≫ G.map u
      rw [reassoc_of% (μ_nat (𝟙_ C) u), Category.assoc, ← G.map_comp, ← G.map_comp,
        MonoidalLeftAction.actionUnitIso_hom_naturality]
    · change (_ : 𝟙_ C ⊙ₗ G.obj _ ⟶ G.obj _) = _
      rw [← cancel_mono (i m n).hom, Category.assoc, ← B.leftIso_unit, G.map_comp_assoc, i_left,
        reassoc_of% (hμ (𝟙_ C) m n), F.leftIso_unit,
        MonoidalLeftAction.actionUnitIso_hom_naturality]
  · intro p e e' f
    refine hB.hom_ext (hB.comp_actionRight e hG) (hB.actionRight_comp e' hG)
      (fun q => (G.obj q ⊴ᵣ f ≫ (ν q e').hom : G.obj q ⊙ᵣ e ⟶ G.obj (q ⊙ᵣ e')))
      (fun q => ((ν q e).hom ≫ G.map (q ⊴ᵣ f) : G.obj q ⊙ᵣ e ⟶ G.obj (q ⊙ᵣ e')))
      (fun {q q'} u => ?_) (fun {q q'} u => ?_) (fun m n => ?_) p
    · change G.map u ⊵ᵣ e ≫ G.obj q' ⊴ᵣ f ≫ (ν q' e').hom =
        (G.obj q ⊴ᵣ f ≫ (ν q e').hom) ≫ G.map (u ⊵ᵣ e')
      rw [← MonoidalRightAction.action_exchange_assoc, ν_nat, Category.assoc]
    · change G.map u ⊵ᵣ e ≫ (ν q' e).hom ≫ G.map (q' ⊴ᵣ f) =
        ((ν q e).hom ≫ G.map (q ⊴ᵣ f)) ≫ G.map (u ⊵ᵣ e')
      rw [reassoc_of% (ν_nat u e), ← G.map_comp, ← MonoidalRightAction.action_exchange,
        G.map_comp, Category.assoc]
    · change (_ : G.obj _ ⊙ᵣ e ⟶ G.obj (_ ⊙ᵣ e')) = _
      rw [← cancel_mono (G.map (B.rightIso m n e').hom ≫ (i m (n ⊙ᵣ e')).hom)]
      simp only [Category.assoc]
      rw [hν, ← G.map_comp_assoc, B.rightIso_naturality_right, G.map_comp_assoc, i_right,
        reassoc_of% (hν m n e), MonoidalRightAction.action_exchange_assoc,
        F.rightIso_naturality_right]
  · intro p e e'
    refine hB.hom_ext (hB.comp_actionRight (e ⊗ e') hG)
        (hB.actionRight_comp e (hB.actionRight_comp e' hG))
      (fun q => ((ν q (e ⊗ e')).hom ≫ G.map (αᵣ q e e').hom :
        G.obj q ⊙ᵣ (e ⊗ e') ⟶ G.obj ((q ⊙ᵣ e) ⊙ᵣ e')))
      (fun q => ((αᵣ (G.obj q) e e').hom ≫ (ν q e).hom ⊵ᵣ e' ≫ (ν (q ⊙ᵣ e) e').hom :
        G.obj q ⊙ᵣ (e ⊗ e') ⟶ G.obj ((q ⊙ᵣ e) ⊙ᵣ e')))
      (fun {q q'} u => ?_) (fun {q q'} u => ?_) (fun m n => ?_) p
    · change G.map u ⊵ᵣ (e ⊗ e') ≫ (ν q' _).hom ≫ G.map (αᵣ q' e e').hom =
        ((ν q _).hom ≫ G.map (αᵣ q e e').hom) ≫ G.map ((u ⊵ᵣ e) ⊵ᵣ e')
      rw [reassoc_of% (ν_nat u (e ⊗ e')), Category.assoc, ← G.map_comp, ← G.map_comp]
      simp
    · change G.map u ⊵ᵣ (e ⊗ e') ≫ (αᵣ (G.obj q') e e').hom ≫ (ν q' e).hom ⊵ᵣ e' ≫
          (ν (q' ⊙ᵣ e) e').hom =
        ((αᵣ (G.obj q) e e').hom ≫ (ν q e).hom ⊵ᵣ e' ≫ (ν (q ⊙ᵣ e) e').hom) ≫
          G.map ((u ⊵ᵣ e) ⊵ᵣ e')
      simp only [Category.assoc]
      rw [← ν_nat, ← MonoidalRightAction.comp_actionHomLeft_assoc, ← ν_nat]
      simp
    · change (_ : G.obj _ ⊙ᵣ (e ⊗ e') ⟶ G.obj ((_ ⊙ᵣ e) ⊙ᵣ e')) = _
      rw [← cancel_mono (G.map ((B.rightIso m n e).hom ⊵ᵣ e') ≫
        G.map (B.rightIso m (n ⊙ᵣ e) e').hom ≫ (i m ((n ⊙ᵣ e) ⊙ᵣ e')).hom)]
      simp only [Category.assoc]
      rw [← G.map_comp_assoc, ← G.map_comp_assoc, Category.assoc, ← B.rightIso_assoc,
          G.map_comp_assoc, i_right,
        reassoc_of% (hν m n (e ⊗ e')), F.rightIso_assoc, ← reassoc_of% ν_nat, hν,
        ← MonoidalRightAction.comp_actionHomLeft_assoc,
        ← MonoidalRightAction.comp_actionHomLeft_assoc, Category.assoc, hν]
      simp
  · intro p
    refine hB.hom_ext (hB.comp_actionRight (𝟙_ E) hG) hG
      (fun q => ((ρᵣ (G.obj q)).hom : G.obj q ⊙ᵣ 𝟙_ E ⟶ G.obj q))
      (fun q => ((ν q (𝟙_ E)).hom ≫ G.map (ρᵣ q).hom : G.obj q ⊙ᵣ 𝟙_ E ⟶ G.obj q))
      (fun {q q'} u => ?_) (fun {q q'} u => ?_) (fun m n => ?_) p
    · exact (MonoidalRightAction.actionUnitIso_hom_naturality (G.map u)).symm
    · change G.map u ⊵ᵣ 𝟙_ E ≫ (ν q' _).hom ≫ G.map (ρᵣ q').hom =
        ((ν q _).hom ≫ G.map (ρᵣ q).hom) ≫ G.map u
      rw [reassoc_of% (ν_nat u (𝟙_ E)), Category.assoc, ← G.map_comp, ← G.map_comp,
        MonoidalRightAction.actionUnitIso_hom_naturality]
    · change (_ : G.obj _ ⊙ᵣ 𝟙_ E ⟶ G.obj _) = _
      rw [← cancel_mono (i m n).hom, Category.assoc, ← B.rightIso_unit, G.map_comp_assoc,
        i_right, reassoc_of% (hν m n (𝟙_ E)), F.rightIso_unit,
        MonoidalRightAction.actionUnitIso_hom_naturality]
  · intro c p e
    change (μ c p).hom ⊵ᵣ e ≫ (ν (c ⊙ₗ p) e).hom ≫
        G.map (BimoduleCategory.middle k c p e).hom =
      (BimoduleCategory.middle k c (G.obj p) e).hom ≫
        c ⊴ₗ (ν p e).hom ≫ (μ c (p ⊙ᵣ e)).hom
    refine hB.hom_ext (hB.comp_actionRight e (hB.comp_actionLeft c hG))
      (hB.actionRight_comp e (hB.actionLeft_comp c hG))
      (fun q => ((μ c q).hom ⊵ᵣ e ≫ (ν (c ⊙ₗ q) e).hom ≫
        G.map (BimoduleCategory.middle k c q e).hom :
          (c ⊙ₗ G.obj q) ⊙ᵣ e ⟶ G.obj (c ⊙ₗ (q ⊙ᵣ e))))
      (fun q => ((BimoduleCategory.middle k c (G.obj q) e).hom ≫
        c ⊴ₗ (ν q e).hom ≫ (μ c (q ⊙ᵣ e)).hom :
          (c ⊙ₗ G.obj q) ⊙ᵣ e ⟶ G.obj (c ⊙ₗ (q ⊙ᵣ e))))
      (fun {q q'} u => ?_) (fun {q q'} u => ?_) (fun m n => ?_) p
    · change (c ⊴ₗ G.map u) ⊵ᵣ e ≫ (μ c q').hom ⊵ᵣ e ≫ _ = (_ ≫ _) ≫ G.map (c ⊴ₗ (u ⊵ᵣ e))
      rw [← MonoidalRightAction.comp_actionHomLeft_assoc, μ_nat,
        MonoidalRightAction.comp_actionHomLeft_assoc, reassoc_of% ν_nat, Category.assoc,
        Category.assoc, ← G.map_comp, ← G.map_comp, BimoduleCategory.middle_naturality]
    · change (c ⊴ₗ G.map u) ⊵ᵣ e ≫ _ ≫ _ = (_ ≫ _) ≫ G.map (c ⊴ₗ (u ⊵ᵣ e))
      rw [reassoc_of% (BimoduleCategory.middle_naturality (k := k) c (G.map u) e),
        ← MonoidalLeftAction.actionHomRight_comp_assoc c, ν_nat,
        MonoidalLeftAction.actionHomRight_comp_assoc, μ_nat]
      simp
    · change (_ : (c ⊙ₗ G.obj _) ⊙ᵣ e ⟶ G.obj (c ⊙ₗ (_ ⊙ᵣ e))) = _
      rw [← cancel_mono (G.map (c ⊴ₗ (B.rightIso m n e).hom) ≫
        G.map (B.leftIso c m (n ⊙ᵣ e)).hom ≫ (i (c ⊙ₗ m) (n ⊙ᵣ e)).hom)]
      simp only [Category.assoc]
      rw [← G.map_comp_assoc, ← G.map_comp_assoc, Category.assoc, ← B.leftIso_rightIso,
          G.map_comp_assoc,
        ← reassoc_of% ν_nat, hν, ← MonoidalRightAction.comp_actionHomLeft_assoc,
        ← MonoidalRightAction.comp_actionHomLeft_assoc, Category.assoc, hμ,
        MonoidalRightAction.comp_actionHomLeft_assoc, F.leftIso_rightIso,
        ← reassoc_of% (μ_nat c), hμ, ← MonoidalLeftAction.actionHomRight_comp_assoc c,
        ← MonoidalLeftAction.actionHomRight_comp_assoc c, Category.assoc, hν,
        reassoc_of% (BimoduleCategory.middle_naturality (k := k) c (i m n).hom e)]
      simp

end Extension

section RelativeTensor

variable {P : Type u} [Category.{v} P] [Abelian P] [Linear k P]
  [MonoidalLeftAction C P] [MonoidalRightAction E P] [BimoduleCategory k C E P]
  {L : Type u} [Category.{v} L] [Abelian L] [Linear k L]
  [MonoidalLeftAction C L] [MonoidalRightAction E L] [BimoduleCategory k C E L]
  (B : BimoduleBalancedFunctor k C D E M N P) (F : BimoduleBalancedFunctor k C D E M N L)

/-- A relative tensor product determines right exact linear functors. -/
theorem BimoduleBalancedFunctor.determines_of_isRelativeTensor
    (hB : B.toBalancedFunctor.IsRelativeTensor) :
    B.Determines (fun G : P ⥤ L => IsRightExactLinear k G) where
  hom_ext hG hG' := hB.hom_ext hG hG'
  exists_natIso hG hG' := hB.exists_natIso hG hG'
  isRightExactLinear hG := hG
  comp_actionLeft c _ hG := hG.comp (BimoduleCategory.left_actionLeft (D := E) c)
  actionLeft_comp c _ hG := (BimoduleCategory.left_actionLeft (D := E) c).comp hG
  comp_actionRight e _ hG := hG.comp (BimoduleCategory.right_actionRight (C := C) e)
  actionRight_comp e _ hG := (BimoduleCategory.right_actionRight (C := C) e).comp hG

/-- A balanced functor compatible with the outer actions extends to a bimodule functor on any
composite of bimodule categories. -/
theorem nonempty_bimoduleExtension (hB : B.toBalancedFunctor.IsRelativeTensor) :
    Nonempty (BimoduleExtension B F) := by
  obtain ⟨⟨G, hG⟩, ι⟩ : ∃ G : RightExactLinearFunctor k P L,
      Nonempty (B.toBalancedFunctor.postcompObj G ≅ F.toBalancedFunctor) :=
    ⟨_, ⟨hB.liftIso F.toBalancedFunctor⟩⟩
  obtain ⟨ι⟩ := ι
  obtain ⟨i, i_left, i_right, i_balance⟩ :
      ∃ i : ∀ m n, G.obj ((B.toFunctor.obj m).obj n) ≅ (F.toFunctor.obj m).obj n,
        (∀ {m m' : M} (f : m ⟶ m') (n : N), G.map ((B.toFunctor.map f).app n) ≫ (i m' n).hom =
          (i m n).hom ≫ (F.toFunctor.map f).app n) ∧
        (∀ (m : M) {n n' : N} (g : n ⟶ n'), G.map ((B.toFunctor.obj m).map g) ≫ (i m n').hom =
          (i m n).hom ≫ (F.toFunctor.obj m).map g) ∧
        ∀ (m : M) (d : D) (n : N), G.map (B.balance m d n).hom ≫ (i m (d ⊙ₗ n)).hom =
          (i (m ⊙ᵣ d) n).hom ≫ (F.balance m d n).hom :=
    ⟨fun m n =>
      { hom := ((BalancedTransformation.toNatTrans ι.hom).app m).app n
        inv := ((BalancedTransformation.toNatTrans ι.inv).app m).app n
        hom_inv_id :=
          congrArg (fun t => ((BalancedTransformation.toNatTrans t).app m).app n) ι.hom_inv_id
        inv_hom_id :=
          congrArg (fun t => ((BalancedTransformation.toNatTrans t).app m).app n) ι.inv_hom_id },
      fun f n => congr_app ((BalancedTransformation.toNatTrans ι.hom).naturality f) n,
      fun m _ _ g => ((BalancedTransformation.toNatTrans ι.hom).app m).naturality g,
      ι.hom.comm⟩
  obtain ⟨X, -⟩ := exists_bimoduleExtension_of_determines B F hG i i_left i_right i_balance
    (B.determines_of_isRelativeTensor hB)
  exact ⟨X⟩

end RelativeTensor

end Canon
