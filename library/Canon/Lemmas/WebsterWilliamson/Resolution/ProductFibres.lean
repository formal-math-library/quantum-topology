import Canon.Lemmas.WebsterWilliamson.Resolution.Acyclic
import Canon.Lemmas.WebsterWilliamson.Resolution.DerivedVanishing
import Canon.Lemmas.WebsterWilliamson.Resolution.YonedaSection
import Mathlib.CategoryTheory.Sites.CoverLifting

/-!
# Functors of sites with product fibres

A functor `ω` of sites has the fibre `G`, if over every object `q` of its target there is a
universal object of its source and the image of this object is the product of `q` and `G`. Then a
sheaf without higher cohomology along `G` is the direct image of its inverse image, and this inverse
image has no higher direct images.

## Main definitions

* `WebsterWilliamson.Resolution.HasProductFibres ω G`

## Main results

* `WebsterWilliamson.Resolution.isSeparating_freeSheaf`: the free sheaves separate all sheaves.
* `WebsterWilliamson.Resolution.HasProductFibres.surjective_mapExactFunctor`: inverse images of
  classes.
* `WebsterWilliamson.Resolution.HasProductFibres.isIso_unit_and_isZero_derivedFunctor`: direct
  images of inverse images.
-/

open CategoryTheory Limits Opposite Abelian DerivedCategory
open ComplementaryLemmas.CohomologicalFunctor (derivedFunctor)

noncomputable section

universe w w'

namespace WebsterWilliamson.Resolution

variable {C D : Type 1} [Category.{0} C] [Category.{0} D] {J : GrothendieckTopology C}
  {K : GrothendieckTopology D} {R : Type} [CommRing R] [HasSheafify J (ModuleCat.{0} R)]

variable (J R) in
/-- The free sheaves of the objects of a site separate the sheaves of modules. -/
theorem isSeparating_freeSheaf :
    (ObjectProperty.ofObj fun q : C ↦ (freeSheaf J R).obj (yoneda.obj q)).IsSeparating := by
  intro V W f g h
  ext q x
  obtain ⟨a, rfl⟩ := (bijective_app_yonedaSection q.unop V).2 x
  exact congr(($(h _ (.mk q.unop) a)).hom.app q (yonedaSection J R q.unop))

variable (ω : D ⥤ C)

/-- Over every object `q` of the target of a functor there is a universal object of the source, and
its image is the product of `q` and `G`. -/
def HasProductFibres (G : Cᵒᵖ ⥤ Type) : Prop :=
  ∀ q : C, ∃ (p : D) (ε : ω.obj p ⟶ q)
    (e : yoneda.obj (ω.obj p) ≅ FunctorToTypes.prod (yoneda.obj q) G),
    (∀ r, Function.Bijective fun f : r ⟶ p ↦ ω.map f ≫ ε) ∧
      e.hom ≫ FunctorToTypes.prod.fst = yoneda.map ε

variable {ω} [ω.IsContinuous K J]

/-- Inverse images of sheaves are faithful on the maps from the free sheaf of an object `q`, if a
map to `q` from the image of an object has a section. -/
theorem injective_map_sheafPushforwardContinuous {p : D} {q : C} {ε : ω.obj p ⟶ q} {σ : q ⟶ ω.obj p}
    (hσ : σ ≫ ε = 𝟙 q) (V : Sheaf J (ModuleCat.{0} R)) :
    Function.Injective fun f : (freeSheaf J R).obj (yoneda.obj q) ⟶ V ↦
      (ω.sheafPushforwardContinuous (ModuleCat.{0} R) K J).map f := by
  let E := ω.sheafPushforwardContinuous (ModuleCat.{0} R) K J
  let s := ((freeSheaf J R).obj (yoneda.obj q)).obj.map ε.op (yonedaSection J R q)
  intro f g h
  have key (f : (freeSheaf J R).obj (yoneda.obj q) ⟶ V) : (E.map f).hom.app (op p) s =
      V.obj.map ε.op (f.hom.app (op q) (yonedaSection J R q)) :=
    NatTrans.naturality_apply f.hom ε.op (yonedaSection J R q)
  have hε (x : V.obj.obj (op q)) : V.obj.map σ.op (V.obj.map ε.op x) = x :=
    congr($((V.obj.map_comp ε.op σ.op).symm.trans ((congrArg (V.obj.map ·.op) hσ).trans
      (V.obj.map_id (op q)))) x)
  have h' := congrArg (fun f : E.obj ((freeSheaf J R).obj (yoneda.obj q)) ⟶ E.obj V ↦
    f.hom.app (op p) s) h
  exact (bijective_app_yonedaSection q V).1 ((hε _).symm.trans
    ((congrArg (V.obj.map σ.op) ((key f).symm.trans (h'.trans (key g)))).trans (hε _)))

variable [HasSheafify K (ModuleCat.{0} R)]

/-- The universal section of the free sheaf of an object `p` and that of its image have the same
universal property among the sheaves on the target. -/
theorem bijective_comp_map_sheafPushforwardContinuous {p : D}
    {t : (freeSheaf K R).obj (yoneda.obj p) ⟶
      (ω.sheafPushforwardContinuous (ModuleCat.{0} R) K J).obj
        ((freeSheaf J R).obj (yoneda.obj (ω.obj p)))}
    (ht : t.hom.app (op p) (yonedaSection K R p) = yonedaSection J R (ω.obj p))
    (V : Sheaf J (ModuleCat.{0} R)) : Function.Bijective
      fun g : (freeSheaf J R).obj (yoneda.obj (ω.obj p)) ⟶ V ↦
        t ≫ (ω.sheafPushforwardContinuous (ModuleCat.{0} R) K J).map g := by
  let E := ω.sheafPushforwardContinuous (ModuleCat.{0} R) K J
  have h := bijective_app_yonedaSection (ω.obj p) V
  have key (g : (freeSheaf J R).obj (yoneda.obj (ω.obj p)) ⟶ V) :
      (t ≫ E.map g).hom.app (op p) (yonedaSection K R p) =
        g.hom.app (op (ω.obj p)) (yonedaSection J R (ω.obj p)) :=
    congrArg (g.hom.app (op (ω.obj p))) ht
  refine ⟨fun g g' hg ↦ h.1 ((key g).symm.trans ((congrArg (fun g ↦
    g.hom.app (op p) (yonedaSection K R p)) hg).trans (key g'))), fun g ↦ ?_⟩
  obtain ⟨g', hg'⟩ := h.2 (g.hom.app (op p) (yonedaSection K R p))
  exact ⟨g', (bijective_app_yonedaSection p (E.obj V)).1 ((key g').trans hg')⟩

variable [ω.IsCocontinuous K J]
  [∀ X : Dᵒᵖ ⥤ ModuleCat.{0} R, ω.op.HasPointwiseRightKanExtension X]

/-- The free sheaf of a universal object over `q` is the inverse image of the free sheaf of `q`. -/
theorem isIso_of_universal {p : D} {q : C} {ε : ω.obj p ⟶ q}
    (hε : ∀ r, Function.Bijective fun f : r ⟶ p ↦ ω.map f ≫ ε)
    {s : (freeSheaf K R).obj (yoneda.obj p) ⟶
      (ω.sheafPushforwardContinuous (ModuleCat.{0} R) K J).obj
        ((freeSheaf J R).obj (yoneda.obj q))}
    (hs : s.hom.app (op p) (yonedaSection K R p) =
      ((freeSheaf J R).obj (yoneda.obj q)).obj.map ε.op (yonedaSection J R q)) : IsIso s := by
  let i : yoneda.obj p ≅ ω.op ⋙ yoneda.obj q := NatIso.ofComponents
    (fun r ↦ (Equiv.ofBijective _ (hε r.unop)).toIso) fun f ↦ by
      ext g
      exact (congrArg (· ≫ ε) (ω.map_comp _ _)).trans (Category.assoc _ _ _)
  let P := yoneda.obj q ⋙ ModuleCat.free R
  let c := (ω.pushforwardContinuousSheafificationCompatibility (ModuleCat.{0} R) K J).app P
  have h₁ : ((freeSheaf K R).map i.hom).hom.app (op p) (yonedaSection K R p) =
      (toSheafify K (ω.op ⋙ P)).app (op p) (ModuleCat.freeMk ε) := by
    refine congr(($((sheafificationAdjunction K (ModuleCat.{0} R)).unit.naturality
      (Functor.whiskerRight i.hom (ModuleCat.free R)))).app (op p)
        (ModuleCat.freeMk (𝟙 p))).symm.trans ?_
    refine congrArg ((toSheafify K (ω.op ⋙ P)).app (op p)) ((ModuleCat.free_map_apply _ _).trans
      (congrArg ModuleCat.freeMk ?_))
    exact (congrArg (· ≫ ε) (ω.map_id p)).trans (Category.id_comp ε)
  have h₂ : c.hom.hom.app (op p) ((toSheafify K (ω.op ⋙ P)).app (op p) (ModuleCat.freeMk ε)) =
      (toSheafify J P).app (op (ω.obj p)) (ModuleCat.freeMk ε) :=
    congr(($(ω.toSheafify_pullbackSheafificationCompatibility (ModuleCat.{0} R) K J P)).app (op p)
      (ModuleCat.freeMk ε))
  have h₃ : (toSheafify J P).app (op (ω.obj p)) (ModuleCat.freeMk ε) =
      ((freeSheaf J R).obj (yoneda.obj q)).obj.map ε.op (yonedaSection J R q) := by
    refine Eq.trans (congrArg ((toSheafify J P).app (op (ω.obj p))) ?_)
      (NatTrans.naturality_apply (toSheafify J P) ε.op (ModuleCat.freeMk (𝟙 q)))
    exact (congrArg ModuleCat.freeMk (Category.comp_id ε)).symm.trans
      (ModuleCat.free_map_apply ((yoneda.obj q).map ε.op) (𝟙 q)).symm
  have h : s = ((freeSheaf K R).mapIso i ≪≫ c).hom := (bijective_app_yonedaSection p _).1
    (hs.trans ((h₃.symm.trans h₂.symm).trans (congrArg (c.hom.hom.app (op p)) h₁.symm)))
  rw [h]
  infer_instance

variable [HasExt.{w} (Sheaf J (ModuleCat.{0} R))] [HasExt.{w'} (Sheaf K (ModuleCat.{0} R))]
  [EnoughInjectives (Sheaf J (ModuleCat.{0} R))]
  [(ω.sheafPushforwardContinuous (ModuleCat.{0} R) K J).Additive]
  [PreservesFiniteLimits (ω.sheafPushforwardContinuous (ModuleCat.{0} R) K J)]
  [PreservesFiniteColimits (ω.sheafPushforwardContinuous (ModuleCat.{0} R) K J)]

/-- Let `ω` have the fibre `G` and let `V` have no higher cohomology along `G`. Then every class on
the inverse image of `q` with values in the inverse image of `V` is an inverse image. -/
theorem HasProductFibres.surjective_mapExactFunctor {G : Cᵒᵖ ⥤ Type} (hG : HasProductFibres ω G)
    (hI : ∀ (I : Sheaf J (ModuleCat.{0} R)) [Injective I] (p : D) (n : ℕ)
      (x : Ext ((freeSheaf K R).obj (yoneda.obj p))
        ((ω.sheafPushforwardContinuous (ModuleCat.{0} R) K J).obj I) (n + 1)), x = 0)
    {V : Sheaf J (ModuleCat.{0} R)} {𝒵 : ObjectProperty (Cᵒᵖ ⥤ Type)}
    (h𝒵 : ∀ q, 𝒵 (yoneda.obj q)) {M : ℕ∞} (hV : IsAcyclicBelow (freeSheaf J R) V 𝒵 M G) {n : ℕ}
    (hn : n < M) (q : C) :
    Function.Surjective fun x : Ext ((freeSheaf J R).obj (yoneda.obj q)) V n ↦
      x.mapExactFunctor (ω.sheafPushforwardContinuous (ModuleCat.{0} R) K J) := by
  let E := ω.sheafPushforwardContinuous (ModuleCat.{0} R) K J
  obtain ⟨p, ε, e, hε, he⟩ := hG q
  obtain ⟨t, ht⟩ := (bijective_app_yonedaSection (J := K) p
    (E.obj ((freeSheaf J R).obj (yoneda.obj (ω.obj p))))).2 (yonedaSection J R (ω.obj p))
  refine exists_mapExactFunctor_eq (isIso_of_universal hε ((congrArg
    (((freeSheaf J R).map (yoneda.map ε)).hom.app (op (ω.obj p))) ht).trans (map_yonedaSection ε)))
    (bijective_comp_map_sheafPushforwardContinuous ht) (fun I _ ↦ hI I p) fun x ↦ ?_
  obtain ⟨y, hy⟩ := hV _ (h𝒵 q) n hn (pullClass (freeSheaf J R) e.inv x)
  refine ⟨y, ?_⟩
  have h := congrArg (pullClass (freeSheaf J R) e.hom) hy
  rwa [pullClass_pullClass, he, pullClass_pullClass, e.hom_inv_id, pullClass_id] at h

variable [EnoughInjectives (Sheaf K (ModuleCat.{0} R))]
  [HasDerivedCategory (Sheaf J (ModuleCat.{0} R))] [HasDerivedCategory (Sheaf K (ModuleCat.{0} R))]
  {Φ : Sheaf K (ModuleCat.{0} R) ⥤ Sheaf J (ModuleCat.{0} R)} [Φ.Additive]

/-- Let `ω` have a fibre `G` with points and let `V` have no higher cohomology along `G` up to
degree `N`. Then `V` is the direct image of its inverse image, and the higher direct images of this
inverse image vanish up to degree `N`. -/
theorem HasProductFibres.isIso_unit_and_isZero_derivedFunctor {G : Cᵒᵖ ⥤ Type}
    (hG : HasProductFibres ω G) (hG' : ∀ q, Nonempty (G.obj (op q)))
    (adj : ω.sheafPushforwardContinuous (ModuleCat.{0} R) K J ⊣ Φ)
    (hI : ∀ (I : Sheaf J (ModuleCat.{0} R)) [Injective I] (p : D) (n : ℕ)
      (x : Ext ((freeSheaf K R).obj (yoneda.obj p))
        ((ω.sheafPushforwardContinuous (ModuleCat.{0} R) K J).obj I) (n + 1)), x = 0)
    {V : Sheaf J (ModuleCat.{0} R)} {𝒵 : ObjectProperty (Cᵒᵖ ⥤ Type)}
    (h𝒵 : ∀ q, 𝒵 (yoneda.obj q)) {N : ℕ} (hV : IsAcyclicBelow (freeSheaf J R) V 𝒵 (N + 1 : ℕ) G) :
    IsIso (adj.unit.app V) ∧ ∀ j : ℤ, 0 < j → j ≤ N → IsZero ((derivedFunctor Φ j).obj
      ((ω.sheafPushforwardContinuous (ModuleCat.{0} R) K J).obj V)) := by
  have := adj.rightAdjoint_preservesLimits
  have h {n : ℕ} (hn : n ≤ N) := hG.surjective_mapExactFunctor hI h𝒵 hV (n := n)
    (by exact_mod_cast Nat.lt_succ_of_le hn)
  refine ⟨isIso_unit_app adj (isSeparating_freeSheaf J R) ?_, fun j hj hj' ↦ ?_⟩
  · rintro _ ⟨q⟩
    refine ⟨?_, fun f ↦ ?_⟩
    · obtain ⟨p, ε, e, -, he⟩ := hG q
      obtain ⟨x⟩ := hG' q
      refine injective_map_sheafPushforwardContinuous (p := p) (ε := ε)
        (σ := e.inv.app (op q) (𝟙 q, x)) ?_ V
      refine congr(($he).app (op q) (e.inv.app (op q) (𝟙 q, x))).symm.trans ?_
      exact congrArg Prod.fst (congr(($(e.inv_hom_id)).app (op q) (𝟙 q, x)))
    · obtain ⟨x, hx⟩ := h N.zero_le q (.mk₀ f)
      obtain ⟨g, rfl⟩ := (Ext.mk₀_bijective _ _).2 x
      exact ⟨g, (Ext.mk₀_bijective _ _).1 ((Ext.mapExactFunctor_mk₀ _ _).symm.trans hx)⟩
  · obtain ⟨n, rfl⟩ : ∃ n : ℕ, j = (n + 1 : ℕ) := ⟨(j - 1).toNat, by lia⟩
    refine isZero_derivedFunctor_map adj (isSeparating_freeSheaf J R) ?_
    rintro _ ⟨q⟩
    exact h (by lia) q

end WebsterWilliamson.Resolution
