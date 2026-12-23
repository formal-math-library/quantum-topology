import Canon.Lemmas.SatakeTheory.Existence.OneLabel.Duality.DualProducts
import Canon.Lemmas.SatakeTheory.Existence.OneLabel.Duality.LinearFamilies
import Canon.Lemmas.SatakeTheory.Existence.OneLabel.Duality.ProductClasses

/-!
# Products of maps of stable systems as classes of least degree

Let `O` be a monoidal category of stable systems and let each system have values over pairs of
levels.  Suppose that the product of two systems comes with classes from the inverse image of its
values to the products of the values, natural for all compatible families of maps, and associative.
If the chosen systems have self-dual simple values and maps out of products of them have transposes,
then each map from a product of two chosen systems to a third has a class from the product of the
values to the inverse image of the value, in least degree; it is linear in the map, and compatible
with associativity up to a constant that depends on the levels alone.

## Main results

* `SatakeTheory.ProductDuality.nonempty_dualProductClasses`
-/

noncomputable section

universe t t₁ w v v' u u'

open CategoryTheory Limits Abelian LanglandsSatake MonoidalCategory Filter StableSystem

variable {V : Type u'} [Category.{v'} V] {M : V → Type u} [∀ P, Category.{v} (M P)]
  [∀ P, Abelian (M P)] [∀ P, HasExt.{w} (M P)] {Φ : PullbackSystem M} {E : ExternalSystem Φ}

namespace SatakeTheory.ProductDuality

open AssociatorSystem

variable {k : Type t} [Field k] [∀ P, Linear k (M P)]
  [∀ {P Q : V} (A : M P), ((E.ext P Q).obj A).Linear k]
  [∀ {P Q : V} (B : M Q), ((E.ext P Q).flip.obj B).Linear k]
  [∀ {P Q : V} (f : P ⟶ Q), (Φ.pull f).Linear k] [∀ P, EnoughInjectives (M P)]
  [∀ {Q P W : V} (g : Q ⟶ P) (f : P ⟶ W) (h : Q ⟶ W) (e : g ≫ f = h) (K : M W),
    IsIso ((Φ.compMap g f h e).app K)]
  [∀ (P : V) (K : M P), IsIso ((Φ.idMap P).app K)]
  [∀ {P U Q W : V} (f : P ⟶ U) (g : Q ⟶ W) (A : M U) (B : M W), IsIso (E.theta f g A B)]
  (N : AssociatorSystem E) [∀ {P Q R : V} (A : M P) (B : M Q) (C : M R), IsIso (N.assocM A B C)]
  (D : ProductDuality.{t, t₁} E k)

variable {C : ℕ → Type*} [∀ n, Category (C n)] [∀ n, Preadditive (C n)] [∀ n, Linear k (C n)]
  {T : ∀ n, C n ⥤ C (n + 1)} [∀ n, (T n).Additive] [∀ n, (T n).Linear k]
  {O : ObjectProperty (StableSystemCat k T)} [MonoidalCategory O.FullSubcategory]
  [∀ A B : O.FullSubcategory, Module.Finite k (A.obj ⟶ B.obj)] {I : Type*}
  {s : I → O.FullSubcategory} {Y : ℕ → ℕ → V}
  {μ : ∀ {a b c}, a ≤ b → b ≤ c → ((E.tensor.obj (Y b c)).obj (Y a b) ⟶ Y a c)}
  {hμ : ∀ {a b c e} (hab : a ≤ b) (hbc : b ≤ c) (hce : c ≤ e),
    N.assocV (Y c e) (Y b c) (Y a b) ≫ E.tmap (𝟙 _) (μ hab hbc) ≫ μ (hab.trans hbc) hce =
      E.tmap (μ hbc hce) (𝟙 _) ≫ μ hab (hbc.trans hce)}
  {L : ∀ a b, C b ⥤ M (Y a b)} [∀ a b, (L a b).Additive] [∀ a b, (L a b).Linear k]
  {d : ℕ → ℕ → ℕ → ℕ}

/-- **Classes of the maps out of products of stable systems**, from classes of the products. -/
theorem nonempty_dualProductClasses (Ψ : ProductClasses N hμ d O L)
    (hY : ∀ {a b}, a ≤ b → D.good (Y a b))
    (hs : ∀ i, ∃ n, ∀ a b, a + n ≤ b → D.cell ((L a b).obj (StableSystem.obj (s i).obj b)))
    (hq : ∀ i j l, ∃ n, ∀ a b c (hab : a + n ≤ b) (hbc : b + n ≤ c), ∀ q < d a b c,
      Subsingleton (Ext (((E.ext _ _).obj ((L b c).obj (StableSystem.obj (s i).obj c))).obj
        ((L a b).obj (StableSystem.obj (s j).obj b)))
          ((Φ.pull (μ (by omega : a ≤ b) (by omega : b ≤ c))).obj
            ((L a c).obj (StableSystem.obj (s l).obj c))) q))
    (hH : HasTransposedHoms k s) : Nonempty (DualProductClasses k N hμ d s fun i a b =>
      (L a b).obj (StableSystem.obj (s i).obj b)) := by
  choose rep hrep m₀ hinj using fun A B : O.FullSubcategory =>
    StableSystemCat.exists_linear_family T A.obj B.obj
  let F (A B : O.FullSubcategory) (a b : ℕ) : (A ⟶ B) →ₗ[k]
      ((L a b).obj (StableSystem.obj A.obj b) ⟶ (L a b).obj (StableSystem.obj B.obj b)) :=
    (L a b).mapLinearMap k ∘ₗ LinearMap.proj b ∘ₗ Submodule.subtype _ ∘ₗ rep A B ∘ₗ
      O.ι.mapLinearMap k
  have hF {A B C : O.FullSubcategory} (f : A ⟶ B) (g : B ⟶ C) : ∀ᶠ n in atTop, ∀ a b, a + n ≤ b →
      F _ _ a b (f ≫ g) = F _ _ a b f ≫ F _ _ a b g := by
    obtain ⟨n, hn⟩ := Hom.mk_eq_mk.1 (((hrep _ _ (f ≫ g).hom).trans (congrArg₂ Hom.comp
      (hrep _ _ f.hom).symm (hrep _ _ g.hom).symm)) :
        Hom.mk (rep A C (f ≫ g).hom) = Hom.mk (compFamily (rep A B f.hom) (rep B C g.hom)))
    exact eventually_atTop.2 ⟨n, fun m hm a b hab =>
      (congrArg (L a b).map (hn b (by omega))).trans ((L a b).map_comp _ _)⟩
  have hr {A A' : O.FullSubcategory} (f : A ⟶ A') (B : O.FullSubcategory) : ∀ᶠ n in atTop,
      ∀ a b c (hab : a + n ≤ b) (hbc : b + n ≤ c),
        (Ext.mk₀ ((Φ.pull _).map (F _ _ a c (f ▷ B)))).comp
            (Ψ.toExt A' B (by omega : a ≤ b) (by omega : b ≤ c)) (zero_add _) =
          (Ψ.toExt A B _ _).comp (Ext.mk₀ (((E.ext _ _).map (F _ _ b c f)).app _)) (add_zero _) := by
    obtain ⟨n, hn⟩ := Ψ.natural f (𝟙 B) (rep _ _ f.hom) ⟨fun n => 𝟙 _, 0, fun n _ hA _ => by simp⟩
      (rep _ _ (f ▷ B).hom) (hrep _ _ _) rfl ((hrep _ _ _).trans (by simp))
    refine eventually_atTop.2 ⟨n, fun m hm a b c hab hbc => (hn a b c (by omega) (by omega)).trans
      (congrArg (fun g => (Ψ.toExt A B _ _).comp (Ext.mk₀ g) _) ?_)⟩
    simp only [ExternalSystem.emap, CategoryTheory.Functor.map_id, Category.comp_id]
    rfl
  have hl (A : O.FullSubcategory) {B B' : O.FullSubcategory} (f : B ⟶ B') : ∀ᶠ n in atTop,
      ∀ a b c (hab : a + n ≤ b) (hbc : b + n ≤ c),
        (Ext.mk₀ ((Φ.pull _).map (F _ _ a c (A ◁ f)))).comp
            (Ψ.toExt A B' (by omega : a ≤ b) (by omega : b ≤ c)) (zero_add _) =
          (Ψ.toExt A B _ _).comp (Ext.mk₀ (((E.ext _ _).obj _).map (F _ _ a b f))) (add_zero _) := by
    obtain ⟨n, hn⟩ := Ψ.natural (𝟙 A) f ⟨fun n => 𝟙 _, 0, fun n _ hA _ => by simp⟩ (rep _ _ f.hom)
      (rep _ _ (A ◁ f).hom) rfl (hrep _ _ _) ((hrep _ _ _).trans (by simp))
    refine eventually_atTop.2 ⟨n, fun m hm a b c hab hbc => (hn a b c (by omega) (by omega)).trans
      (congrArg (fun g => (Ψ.toExt A B _ _).comp (Ext.mk₀ g) _) ?_)⟩
    simp only [ExternalSystem.emap, CategoryTheory.Functor.map_id, NatTrans.id_app,
      Category.id_comp]
    rfl
  have hi' (i j l : I) : ∀ᶠ n in atTop, ∀ a b c (hab : a + n ≤ b) (hbc : b + n ≤ c),
      Function.Injective fun g : s l ⟶ s i ⊗ s j => (Ext.mk₀ ((Φ.pull _).map (F _ _ a c g))).comp
        (Ψ.toExt (s i) (s j) (by omega : a ≤ b) (by omega : b ≤ c)) (zero_add _) := by
    obtain ⟨n, hn⟩ := Ψ.injective (s i) (s j) (s l)
    exact eventually_atTop.2 ⟨max n (m₀ (s l) (s i ⊗ s j)), fun m hm a b c hab hbc g g' h =>
      ObjectProperty.hom_ext _ (hinj _ _ c (by omega) (hn a b c (by omega) (by omega) h))⟩
  obtain ⟨χ, r, h₁, h₂⟩ := exists_dualProducts N D μ hμ
    (fun A a b => (L a b).obj (StableSystem.obj A.obj b)) F d Ψ.toExt (s := s) hY hF hr hl
    (fun A B C => by
      obtain ⟨n, hn⟩ := Ψ.assoc A B C (rep _ _ (α_ A B C).hom.hom) (hrep _ _ _)
      exact eventually_atTop.2 ⟨n, fun m hm a b c e hab hbc hce =>
        hn a b c e (by omega) (by omega) (by omega)⟩)
    (fun i => by
      obtain ⟨n, hn⟩ := hs i
      exact eventually_atTop.2 ⟨n, fun m hm a b hab => hn a b (by omega)⟩)
    (fun i j l => by
      obtain ⟨n, hn⟩ := hq i j l
      obtain ⟨ni, hni⟩ := hs i
      obtain ⟨nj, hnj⟩ := hs j
      obtain ⟨nl, hnl⟩ := hs l
      refine eventually_atTop.2 ⟨max n (max ni (max nj nl)), fun m hm a b c hab hbc => ?_⟩
      have hi := hni b c (by omega)
      have hj := hnj a b (by omega)
      have h₁ := hY (by omega : b ≤ c)
      have h₂ := hY (by omega : a ≤ b)
      exact (D.trans _).subsingleton_ext_comm
        (prodDual h₁ h₂ hi hj (D.nonempty_dual h₁ hi).some (D.nonempty_dual h₂ hj).some)
        ((D.lift (D.good_tensor h₁ h₂) _).dual
          (D.nonempty_dual (hY (by omega)) (hnl a c (by omega))).some)
        (hn a b c (by omega) (by omega)))
    hi' hH
  exact ⟨χ, r, fun i j l => (h₁ i j l).exists, fun m p q m' p' q' h =>
    (h₂ m p q m' p' q' h).exists⟩

end SatakeTheory.ProductDuality
