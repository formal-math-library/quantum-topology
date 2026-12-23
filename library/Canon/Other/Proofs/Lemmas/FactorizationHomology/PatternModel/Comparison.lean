import Canon.Other.Proofs.Lemmas.FactorizationHomology.GluingPatternFrontDiscs
import Canon.Other.Proofs.Lemmas.FactorizationHomology.GluingPatternStraightHom
import Canon.Other.Proofs.Lemmas.FactorizationHomology.Universal.DiscModels.Pattern.Extension

/-!
# The comparison of two cocones along straight classes

A transformation at the front disc of the values of two cocones on the surface of a gluing pattern
extends to the standard families, and along straight classes and renumberings to all families of
discs. The extension commutes with renumberings and with isotopies of straight shadow. The classes
of paths of points under which it is natural form a property closed under composition and inverses.

See more: Ben-Zvi, Brochier, Jordan, *Integrating quantum groups over surfaces*, Section 5.2.

## Main definitions

* `Canon.GluingPattern.comparison`: the extension to all families of discs.
* `Canon.GluingPattern.preserved`: the classes of paths of points which preserve it.

## Main results

* `Canon.GluingPattern.comparableRelabel_comparison`,
  `Canon.GluingPattern.comparablePaths_of_straight`: its naturality in renumberings and straight
  isotopies.
* `Canon.GluingPattern.preserved_of_lift`, `Canon.GluingPattern.preserved_of_subfamily`: one lift
  decides, and so does one numbering.
-/

open CategoryTheory MonoidalCategory

noncomputable section

namespace Canon

universe w v u uE

namespace DiscValue.IsIsotopyNatural

variable {A : Type u} [Category.{v} A] {E : Type uE} [Category.{v} E]
  {M : Type*} [TopologicalSpace M] {o : SurfaceOrientation M} {V : DiscValue A E o} {r s t : ℕ}
  {f : C(DiscEmbeddings o r, DiscEmbeddings o s)} {g : C(DiscEmbeddings o r, DiscEmbeddings o t)}
  {X : Fin s → A} {Y : Fin t → A} {α : ∀ e, V.obj (f e) X ≅ V.obj (g e) Y}

/-- The inverses of a natural family are natural. -/
theorem symm (hα : IsIsotopyNatural f g α) : IsIsotopyNatural g f fun e => (α e).symm :=
  fun e e' p => by
    simp only [Iso.symm_hom, Iso.eq_inv_comp]
    rw [← Category.assoc, ← hα p, Category.assoc, Iso.hom_inv_id, Category.comp_id]

end DiscValue.IsIsotopyNatural

namespace GluingPattern

open DiscCocone (comparablePaths ComparableRelabel Comparable)
open ModuleCocone (standard)

variable {n : ℕ} {P : GluingPattern n} {k : Type w} [CommRing k] {A : Type u} [Category.{v} A]
  [MonoidalCategory A] [BraidedCategory A] [BalancedBraided A] [Preadditive A] [Linear k A]
  {E : Type uE} [Category.{v} E] [Preadditive E] [Linear k E]
  {σ σ' : DiscCocone k A E P.orientation}
  (η : σ.oneDisc P.frontDisc ⟶ σ'.oneDisc P.frontDisc) {r : ℕ}

/-- The class of the shadow of a class of isotopies. -/
def shadowClass {x y : FundamentalGroupoid (DiscEmbeddings P.orientation r)} (p : x ⟶ y) :
    (FundamentalGroupoid.mk (P.shadow r x.as) : FundamentalGroupoid (P.PointFamily r)) ⟶
      ⟨P.shadow r y.as⟩ :=
  (FundamentalGroupoid.map (P.shadow r)).map p

/-- The renumbered class of paths of points. -/
def renumberClass (τ : Equiv.Perm (Fin r)) {c c' : FundamentalGroupoid (P.PointFamily r)}
    (g : c ⟶ c') :
    (FundamentalGroupoid.mk (P.subfamily τ τ.injective c.as) :
        FundamentalGroupoid (P.PointFamily r)) ⟶ ⟨P.subfamily τ τ.injective c'.as⟩ :=
  (FundamentalGroupoid.map (P.subfamily τ τ.injective)).map g

@[simp]
theorem renumberClass_comp (τ : Equiv.Perm (Fin r))
    {c c' c'' : FundamentalGroupoid (P.PointFamily r)} (g : c ⟶ c') (g' : c' ⟶ c'') :
    renumberClass τ (g ≫ g') = renumberClass τ g ≫ renumberClass τ g' :=
  Functor.map_comp _ _ _

@[simp]
theorem renumberClass_straightHom (τ : Equiv.Perm (Fin r)) (c c' : P.PointFamily r)
    (h : P.order c = P.order c') :
    renumberClass τ (P.straightHom c c' h) =
      P.straightHom (P.subfamily τ τ.injective c) (P.subfamily τ τ.injective c')
        (by rw [order_subfamily, order_subfamily, h]) :=
  map_subfamily_straightHom τ c c' h

section ShadowClass

variable {x y z : FundamentalGroupoid (DiscEmbeddings P.orientation r)}

@[simp]
theorem shadowClass_id : shadowClass (𝟙 x) = 𝟙 _ :=
  (FundamentalGroupoid.map (P.shadow r)).map_id x

@[simp]
theorem shadowClass_comp (p : x ⟶ y) (q : y ⟶ z) :
    shadowClass (p ≫ q) = shadowClass p ≫ shadowClass q :=
  Functor.map_comp _ _ _

@[simp]
theorem shadowClass_inv (p : x ⟶ y) : shadowClass (inv p) = inv (shadowClass p) :=
  Functor.map_inv _ _

theorem shadowClass_injective {p q : x ⟶ y} (h : shadowClass p = shadowClass q) : p = q :=
  (FundamentalGroupoid.map (P.shadow r)).map_injective h

/-- Every class between shadows is the shadow of a class of isotopies. -/
theorem exists_shadowClass_eq
    (g : (FundamentalGroupoid.mk (P.shadow r x.as) : FundamentalGroupoid (P.PointFamily r)) ⟶
      ⟨P.shadow r y.as⟩) :
    ∃ p : x ⟶ y, shadowClass p = g :=
  (FundamentalGroupoid.map (P.shadow r)).map_surjective g

/-- The shadow of a renumbered class is the renumbered shadow. -/
theorem shadowClass_relabel (τ : Equiv.Perm (Fin r)) (p : x ⟶ y) :
    shadowClass ((FundamentalGroupoid.map (DiscConfiguration.relabel τ).precomp).map p) =
      P.straightHom (P.shadow r ((DiscConfiguration.relabel τ).precomp x.as))
          (P.subfamily τ τ.injective (P.shadow r x.as))
          (by rw [P.shadow_relabel_precomp]) ≫
        renumberClass τ (shadowClass p) ≫
        P.straightHom (P.subfamily τ τ.injective (P.shadow r y.as))
          (P.shadow r ((DiscConfiguration.relabel τ).precomp y.as))
          (by rw [P.shadow_relabel_precomp]) := by
  induction p using Path.Homotopic.Quotient.ind with
  | mk γ =>
    have h := pathHom_cast ((γ.map (P.shadow r).continuous).map
      (P.subfamily τ τ.injective).continuous) (P.shadow_relabel_precomp τ _)
      (P.shadow_relabel_precomp τ _)
    rw [← straightHom_of_eq (P.shadow_relabel_precomp τ _),
      ← straightHom_of_eq (P.shadow_relabel_precomp τ _).symm] at h
    exact (congrArg pathHom (Path.ext (funext fun t => P.shadow_relabel_precomp τ (γ t)))).trans h

end ShadowClass

variable (P) in
/-- The straight class of isotopies to the standard family from discs in its order. -/
def toStandard {x : DiscEmbeddings P.orientation r} (h : P.order (P.shadow r x) = 1) :
    FundamentalGroupoid.mk x ⟶ standard P.frontDisc r :=
  (FundamentalGroupoid.map (P.shadow r)).preimage
    (P.straightHom _ (P.shadow r (standard P.frontDisc r).as)
      (h.trans (P.order_shadow_standard r).symm))

/-- The extension at discs in the order of their numbers. -/
def comparisonInOrder {x : DiscEmbeddings P.orientation r} (h : P.order (P.shadow r x) = 1) :
    (σ.value r).obj ⟨x⟩ ⟶ (σ'.value r).obj ⟨x⟩ :=
  (σ.value r).map (P.toStandard h) ≫ DiscCocone.standardExtension σ σ' η r ≫
    inv ((σ'.value r).map (P.toStandard h))

theorem order_shadow_relabel_precomp (τ : Equiv.Perm (Fin r))
    (x : DiscEmbeddings P.orientation r) :
    P.order (P.shadow r ((DiscConfiguration.relabel τ).precomp x)) =
      τ⁻¹ * P.order (P.shadow r x) := by
  rw [shadow_relabel_precomp, order_subfamily]

/-- The extension at any family, through the numbering in its order. -/
def comparison (r : ℕ) (x : FundamentalGroupoid (DiscEmbeddings P.orientation r)) :
    (σ.value r).obj x ⟶ (σ'.value r).obj x :=
  ((σ.relabel (P.order (P.shadow r x.as))).app x).inv ≫
    Functor.whiskerLeft (DiscTuple.relabel A (P.order (P.shadow r x.as)))
      (comparisonInOrder η
        ((order_shadow_relabel_precomp _ x.as).trans (inv_mul_cancel _))) ≫
    ((σ'.relabel (P.order (P.shadow r x.as))).app x).hom

theorem shadowClass_toStandard {x : DiscEmbeddings P.orientation r}
    (h : P.order (P.shadow r x) = 1) :
    shadowClass (P.toStandard h) = P.straightHom _ (P.shadow r (standard P.frontDisc r).as)
      (h.trans (P.order_shadow_standard r).symm) :=
  Functor.map_preimage (FundamentalGroupoid.map (P.shadow r)) _

theorem comparisonInOrder_cast {x y : DiscEmbeddings P.orientation r} (e : y = x)
    (h : P.order (P.shadow r x) = 1) (h' : P.order (P.shadow r y) = 1) (X : Fin r → A) :
    (σ.value.cast e rfl).hom ≫ (comparisonInOrder η h).app X =
      (comparisonInOrder η h').app X ≫ (σ'.value.cast e rfl).hom := by
  subst e
  simp [DiscValue.cast]

/-- In the order of the numbers there is nothing to renumber. -/
theorem comparison_of_order_eq_one {x : DiscEmbeddings P.orientation r}
    (h : P.order (P.shadow r x) = 1) : comparison η r ⟨x⟩ = comparisonInOrder η h := by
  refine NatTrans.ext (funext fun X => ?_)
  suffices ∀ (ν : Equiv.Perm (Fin r))
      (hν : P.order (P.shadow r ((DiscConfiguration.relabel ν).precomp x)) = 1), ν = 1 →
      (DiscValue.relabelAt (σ.relabel ν) x X).inv ≫ (comparisonInOrder η hν).app (X ∘ ν) ≫
        (DiscValue.relabelAt (σ'.relabel ν) x X).hom = (comparisonInOrder η h).app X from
    this _ _ h
  rintro ν hν rfl
  rw [σ.relabel_one, σ'.relabel_one]
  exact (Iso.inv_comp_eq _).2
    (comparisonInOrder_cast η (DiscConfiguration.relabel_one_precomp x) h hν X).symm

/-- At the standard families it is the extension. -/
theorem comparison_standard (r : ℕ) :
    comparison η r (standard P.frontDisc r) = DiscCocone.standardExtension σ σ' η r := by
  refine (comparison_of_order_eq_one η (P.order_shadow_standard r)).trans ?_
  have : P.toStandard (P.order_shadow_standard r) = 𝟙 _ :=
    shadowClass_injective (by
      rw [shadowClass_toStandard, shadowClass_id]
      exact straightHom_self _ _)
  simp [comparisonInOrder, this]

/-- The comparison commutes with the renumbering into the order. -/
theorem comparableRelabel_order (x : DiscEmbeddings P.orientation r) :
    ComparableRelabel (comparison η) (P.order (P.shadow r x)) x := fun X => by
  show _ ≫ _ = _ ≫ _
  rw [comparison_of_order_eq_one η
    ((order_shadow_relabel_precomp _ x).trans (inv_mul_cancel _))]
  show (DiscValue.relabelAt (σ.relabel _) x X).hom ≫
    (DiscValue.relabelAt (σ.relabel _) x X).inv ≫ (comparisonInOrder η _).app (X ∘ _) ≫
      (DiscValue.relabelAt (σ'.relabel _) x X).hom = _
  rw [Iso.hom_inv_id_assoc]

/-- The comparison commutes with every renumbering. -/
theorem comparableRelabel_comparison (τ : Equiv.Perm (Fin r))
    (x : DiscEmbeddings P.orientation r) : ComparableRelabel (comparison η) τ x := fun X => by
  have h₂ := comparableRelabel_order η ((DiscConfiguration.relabel τ).precomp x)
  rw [order_shadow_relabel_precomp] at h₂
  have h : ComparableRelabel (comparison η) (τ * (τ⁻¹ * P.order (P.shadow r x))) x := by
    rw [mul_inv_cancel_left]
    exact comparableRelabel_order η x
  have h := h X
  rw [σ.relabel_mul, σ'.relabel_mul] at h
  exact (h.of_trans_left (DiscCocone.comparable_cast _ _)).of_trans_left (h₂ _)

variable {η}

/-- An isotopy is comparable if it is after a renumbering. -/
theorem comparablePaths_of_relabel (τ : Equiv.Perm (Fin r))
    {x y : FundamentalGroupoid (DiscEmbeddings P.orientation r)} (p : x ⟶ y)
    (hp : comparablePaths (comparison η) r
      ((FundamentalGroupoid.map (DiscConfiguration.relabel τ).precomp).map p)) :
    comparablePaths (comparison η) r p := by
  induction p using Path.Homotopic.Quotient.ind with
  | mk γ =>
    refine (DiscCocone.comparablePaths_iff γ).2 fun X => ?_
    have h := (DiscCocone.comparablePaths_iff (γ.map
      (DiscConfiguration.relabel τ).precomp.continuous)).1
        (by rwa [Path.Homotopic.Quotient.mk_map]) (X ∘ τ)
    have h' := Comparable.map (DiscValue.isIsotopyNatural_relabelAt (σ.relabel τ) X).symm
      (DiscValue.isIsotopyNatural_relabelAt (σ'.relabel τ) X).symm γ
      (comparableRelabel_comparison η τ _ X).symm (comparableRelabel_comparison η τ _ X).symm h
    rwa [show γ.map (ContinuousMap.id (DiscEmbeddings P.orientation r)).continuous = γ from
      Path.ext rfl] at h'

/-- An isotopy of straight shadow is comparable. -/
theorem comparablePaths_of_straight
    {x y : FundamentalGroupoid (DiscEmbeddings P.orientation r)} (p : x ⟶ y)
    (h : P.order (P.shadow r x.as) = P.order (P.shadow r y.as))
    (hp : shadowClass p = P.straightHom _ _ h) :
    comparablePaths (comparison η) r p := by
  let ν := P.order (P.shadow r x.as)
  refine comparablePaths_of_relabel ν p ?_
  have hx : P.order (P.shadow r ((DiscConfiguration.relabel ν).precomp x.as)) = 1 :=
    (order_shadow_relabel_precomp ν x.as).trans (inv_mul_cancel _)
  have hy : P.order (P.shadow r ((DiscConfiguration.relabel ν).precomp y.as)) = 1 :=
    (order_shadow_relabel_precomp ν y.as).trans (by rw [← h]; exact inv_mul_cancel _)
  have e : ((FundamentalGroupoid.map (DiscConfiguration.relabel ν).precomp).map p :
      FundamentalGroupoid.mk ((DiscConfiguration.relabel ν).precomp x.as) ⟶
        ⟨(DiscConfiguration.relabel ν).precomp y.as⟩) =
      P.toStandard hx ≫ inv (P.toStandard hy) := by
    refine shadowClass_injective ?_
    refine (shadowClass_relabel ν p).trans (Eq.trans ?_ ((shadowClass_comp (P.toStandard hx)
      (inv (P.toStandard hy))).trans (congrArg (_ ≫ ·) (shadowClass_inv _))).symm)
    simp only [shadowClass_toStandard, hp, renumberClass_straightHom, inv_straightHom]
    erw [straightHom_trans, straightHom_trans, straightHom_trans]
  show (σ.value r).map _ ≫ comparison η r ⟨(DiscConfiguration.relabel ν).precomp y.as⟩ =
    comparison η r ⟨(DiscConfiguration.relabel ν).precomp x.as⟩ ≫ (σ'.value r).map _
  rw [comparison_of_order_eq_one η hx, comparison_of_order_eq_one η hy, comparisonInOrder,
    comparisonInOrder, e]
  simp

variable (η) in
/-- The classes of paths of points whose lifts, between straight classes, are comparable. -/
def preserved (r : ℕ) : MorphismProperty (FundamentalGroupoid (P.PointFamily r)) :=
  fun c c' g => ∀ ⦃x y : FundamentalGroupoid (DiscEmbeddings P.orientation r)⦄ (p : x ⟶ y)
    (hx : P.order (P.shadow r x.as) = P.order c.as)
    (hy : P.order c'.as = P.order (P.shadow r y.as)),
    shadowClass p =
      P.straightHom (P.shadow r x.as) c.as hx ≫ g ≫ P.straightHom c'.as (P.shadow r y.as) hy →
    comparablePaths (comparison η) r p

/-- One comparable lift is enough. -/
theorem preserved_of_lift {c c' : FundamentalGroupoid (P.PointFamily r)} {g : c ⟶ c'}
    {x y : FundamentalGroupoid (DiscEmbeddings P.orientation r)} (p : x ⟶ y)
    (hx : P.order (P.shadow r x.as) = P.order c.as)
    (hy : P.order c'.as = P.order (P.shadow r y.as))
    (hp : shadowClass p =
      P.straightHom (P.shadow r x.as) c.as hx ≫ g ≫ P.straightHom c'.as (P.shadow r y.as) hy)
    (h : comparablePaths (comparison η) r p) : preserved η r g := fun x' y' p' hx' hy' hp' => by
  obtain ⟨a, ha⟩ := exists_shadowClass_eq (x := x') (y := x)
    (P.straightHom (P.shadow r x'.as) (P.shadow r x.as) (hx'.trans hx.symm))
  obtain ⟨b, hb⟩ := exists_shadowClass_eq (x := y) (y := y')
    (P.straightHom (P.shadow r y.as) (P.shadow r y'.as) (hy.symm.trans hy'))
  have e : p' = a ≫ p ≫ b := shadowClass_injective (by
    rw [hp', shadowClass_comp, shadowClass_comp, ha, hb, hp]
    simp only [Category.assoc, straightHom_trans]
    rw [← Category.assoc (P.straightHom _ (P.shadow r x.as) _), straightHom_trans])
  rw [e]
  exact MorphismProperty.comp_mem _ _ _ (comparablePaths_of_straight a _ ha)
    (MorphismProperty.comp_mem _ _ _ h (comparablePaths_of_straight b _ hb))

/-- Straight classes are preserved. -/
theorem preserved_straightHom (c c' : P.PointFamily r) (h : P.order c = P.order c') :
    preserved η r (P.straightHom c c' h) := fun x y p hx hy hp =>
  comparablePaths_of_straight p ((hx.trans h).trans hy) (by
    rw [hp, straightHom_trans, straightHom_trans])

variable (P) in
/-- Discs over every order. -/
theorem exists_order_shadow_eq (ν : Equiv.Perm (Fin r)) :
    ∃ z : FundamentalGroupoid (DiscEmbeddings P.orientation r),
      P.order (P.shadow r z.as) = ν :=
  ⟨⟨(DiscConfiguration.relabel ν⁻¹).precomp (standard P.frontDisc r).as⟩, by
    rw [order_shadow_relabel_precomp, order_shadow_standard, inv_inv, mul_one]⟩

instance (r : ℕ) : (preserved η r).IsMultiplicative where
  id_mem c := by
    have := preserved_straightHom (η := η) c.as c.as rfl
    rwa [straightHom_self] at this
  comp_mem {c₁ c₂ c₃} g g' hg hg' := fun x y p hx hy hp => by
    obtain ⟨z, hz⟩ := P.exists_order_shadow_eq (P.order c₂.as)
    obtain ⟨a, ha⟩ := exists_shadowClass_eq (x := x) (y := z)
      (P.straightHom _ c₁.as hx ≫ g ≫ P.straightHom c₂.as _ hz.symm)
    obtain ⟨b, hb⟩ := exists_shadowClass_eq (x := z) (y := y)
      (P.straightHom _ c₂.as hz ≫ g' ≫ P.straightHom c₃.as _ hy)
    have e : p = a ≫ b := shadowClass_injective (by
      rw [hp, shadowClass_comp, ha, hb]
      simp only [Category.assoc]
      rw [reassoc_of% straightHom_trans (P := P) hz.symm hz, straightHom_self, Category.id_comp])
    rw [e]
    exact MorphismProperty.comp_mem _ _ _ (hg a hx hz.symm ha) (hg' b hz hy hb)

/-- Inverses of preserved classes are preserved. -/
theorem preserved_inv {c c' : FundamentalGroupoid (P.PointFamily r)} (g : c ⟶ c')
    (h : preserved η r g) : preserved η r (Groupoid.inv g) := fun x y p hx hy hp => by
  have := h (inv p) hy.symm hx.symm (by
    rw [shadowClass_inv]
    simp only [hp, Groupoid.inv_eq_inv, IsIso.inv_comp, IsIso.inv_inv, inv_straightHom,
      Category.assoc])
  simpa [Groupoid.inv_eq_inv] using DiscCocone.comparablePaths_inv _ _ this

/-- A class is preserved if it is after a renumbering. -/
theorem preserved_of_subfamily (τ : Equiv.Perm (Fin r))
    {c c' : FundamentalGroupoid (P.PointFamily r)} (g : c ⟶ c')
    (h : preserved η r (renumberClass τ g)) : preserved η r g := fun x y p hx hy hp =>
  comparablePaths_of_relabel τ p (h
    ((FundamentalGroupoid.map (DiscConfiguration.relabel τ).precomp).map p)
    (by
      show P.order (P.shadow r ((DiscConfiguration.relabel τ).precomp x.as)) =
        P.order (P.subfamily τ τ.injective c.as)
      rw [order_shadow_relabel_precomp, order_subfamily, hx])
    (by
      show P.order (P.subfamily τ τ.injective c'.as) =
        P.order (P.shadow r ((DiscConfiguration.relabel τ).precomp y.as))
      rw [order_shadow_relabel_precomp, order_subfamily, hy])
    (by
      rw [shadowClass_relabel, hp]
      simp only [renumberClass_comp, renumberClass_straightHom, Category.assoc, straightHom_trans]
      rw [← Category.assoc (P.straightHom _ (P.subfamily τ τ.injective (P.shadow r x.as)) _)]
      erw [straightHom_trans]
      rfl))

end GluingPattern

end Canon

end
