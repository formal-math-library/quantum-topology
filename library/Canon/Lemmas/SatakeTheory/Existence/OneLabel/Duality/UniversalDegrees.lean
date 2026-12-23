import Canon.Lemmas.SatakeTheory.Existence.OneLabel.Duality.LowLoopClasses
import Canon.Lemmas.SatakeTheory.Existence.OneLabel.Duality.RestrictedClasses

/-!
# Universal classes on smooth spaces

A family of classes on smooth spaces that is universal among the classes of a codimension, with
values in a module that lives where the map has one relative dimension, has one degree and is
universal there.  Inverse images to open-closed parts are bijective on the classes into modules that
live on these parts, also for products of two parts and products of two modules.

## Main results

* `SatakeTheory.isUniversalInDegree_of_bijOn`
* `SatakeTheory.bijective_mapExactFunctor_pull_tmap`
-/

noncomputable section

universe w u

open CategoryTheory Limits Abelian TopologicalSpace AlgebraicGeometry DerivedGeometry
  ClassicalLanglands LanglandsSatake LanglandsStatement

namespace SatakeTheory

/-- Bijectivity on classes passes to isomorphic functors. -/
theorem bijective_mapExactFunctor_of_iso {C D : Type*} [Category* C] [Category* D] [Abelian C]
    [Abelian D] [HasExt.{w} C] [HasExt.{w} D] [EnoughInjectives C] {F G : C ⥤ D} [F.Additive]
    [PreservesFiniteLimits F] [PreservesFiniteColimits F] [G.Additive] [PreservesFiniteLimits G]
    [PreservesFiniteColimits G] (e : F ≅ G) {A B : C} {n : ℕ}
    (h : Function.Bijective fun x : Ext A B n => x.mapExactFunctor G) :
    Function.Bijective fun x : Ext A B n => x.mapExactFunctor F := by
  have h' := (bijective_mk₀_comp_comp_mk₀ (e.app A).hom (e.app B).inv n).comp h
  refine (congrArg Function.Bijective (funext fun x => ?_)).mpr h'
  have h := ExtExternal.mapExactFunctor_naturality e.hom x
  dsimp only [Function.comp_apply]
  rw [← Ext.comp_assoc_of_third_deg_zero, Iso.app_hom, ← h, Ext.comp_assoc_of_third_deg_zero,
    Ext.mk₀_comp_mk₀, Iso.app_inv, e.hom_inv_id_app, Ext.comp_mk₀_id]

section Degrees

variable {k : Type u} [Field k] {X Y : Over (Spec (CommRingCat.of k))}
  [Smooth X.hom] [Smooth Y.hom] [HasExt.{w} (SheafOfModules.{u} (differentialOperatorSheaf X))]
  {f : X ⟶ Y} {δ d : ℕ} {M : SheafOfModules.{u} (differentialOperatorSheaf Y)}
  {N : SheafOfModules.{u} (differentialOperatorSheaf X)}

/-- **A universal family of classes into a module living on the part of one relative dimension** has
one degree, and the maps are the classes of this degree. -/
theorem isUniversalInDegree_of_bijOn
    (hN : IsZeroOn N ⟨(codimensionLocus f δ d : Set X.left)ᶜ,
      (isClosed_codimensionLocus f δ d).isOpen_compl⟩) {C : Type*} [Category* C]
    (L : C ⥤ SheafOfModules.{u} (differentialOperatorSheaf Y)) {T : C}
    {z : ∀ n, Ext ((transferBimodule f).sheafTensorOnSheaves.obj (L.obj T)) N n} {p : C → Prop}
    (hT : p T) (h : ∀ S, p S → Set.BijOn
      (fun g : S ⟶ T => gradedPre ((transferBimodule f).sheafTensorOnSheaves.map (L.map g)) z)
      Set.univ (codimensionClasses f δ (L.obj S) N)) :
    IsUniversalInDegree (L ⋙ (transferBimodule f).sheafTensorOnSheaves) z d p := by
  classical
  have hm {M} {x : ∀ n, Ext ((transferBimodule f).sheafTensorOnSheaves.obj M) N n} :=
    mem_codimensionClasses_iff_of_isZeroOn (x := x) d hN
  refine ⟨fun i hi => ?_, fun S hS => ⟨fun s t e => (h S hS).injOn trivial trivial
    (funext fun n => ?_), fun y => ?_⟩⟩
  · have h0 := hm.1 ((h T hT).mapsTo (Set.mem_univ (𝟙 T))) i hi
    dsimp only [gradedPre] at h0
    rwa [L.map_id, CategoryTheory.Functor.map_id, Ext.mk₀_id_comp] at h0
  · by_cases hn : n = d
    · subst hn
      exact e
    · rw [hm.1 ((h S hS).mapsTo trivial) n hn, hm.1 ((h S hS).mapsTo trivial) n hn]
  · obtain ⟨t, -, ht⟩ := (h S hS).surjOn (hm.2 fun n hn => Pi.single_eq_of_ne hn y)
    exact ⟨t, (congrFun ht d).trans (Pi.single_eq_same d y)⟩

end Degrees

attribute [local instance] SheafOfModules.hasExt

section

variable {k : Type u} [Field k] [CharZero k]

/-- **Inverse images to an open-closed part are bijective on the classes into modules living
there.** -/
theorem bijective_mapExactFunctor_pull_of_isClosed {P W : SmoothSpace k} (j : P ⟶ W)
    [IsOpenImmersion j.map.left] (hj : IsClosed (Set.range j.map.left)) {A B : W.Modules}
    (hB : isQuasicoherentDModule W.toOver B)
    (hB₀ : IsZeroOn B ⟨(Set.range j.map.left)ᶜ, hj.isOpen_compl⟩) (n : ℕ) :
    Function.Bijective fun x : Ext A B n =>
      x.mapExactFunctor ((smoothPullbackSystem k).pull j) := by
  have h := bijective_mapExactFunctor_restrictDModules_of_isClosed j.map hj (A := A) hB hB₀ n
  have := SheafOfModules.isGrothendieckAbelian (differentialOperatorSheaf W.toOver)
  exact bijective_mapExactFunctor_of_iso (F := (smoothPullbackSystem k).pull j)
    (sheafTensorTransferIso j.map) h

/-- **Inverse images to a pair of open-closed parts** are bijective on the classes into products of
holonomic modules living there. -/
theorem bijective_mapExactFunctor_pull_tmap {S T S' T' : SmoothSpace k} (p : S' ⟶ S) (q : T' ⟶ T)
    [IsOpenImmersion p.map.left] [IsOpenImmersion q.map.left] (hp : IsClosed (Set.range p.map.left))
    (hq : IsClosed (Set.range q.map.left)) {A : S.Modules} {B : T.Modules}
    (hA : IsHolonomicDModule A) (hB : IsHolonomicDModule B)
    (hA₀ : ∀ V : S.toOver.left.Opens, Disjoint (V : Set S.toOver.left) (Set.range p.map.left) →
      IsZeroOn A V)
    (hB₀ : ∀ V : T.toOver.left.Opens, Disjoint (V : Set T.toOver.left) (Set.range q.map.left) →
      IsZeroOn B V) (K : (((smoothExternalSystem k).tensor.obj S).obj T).Modules) (n : ℕ) :
    Function.Bijective fun x : Ext K ((((smoothExternalSystem k).ext S T).obj A).obj B) n =>
      x.mapExactFunctor ((smoothPullbackSystem k).pull ((smoothExternalSystem k).tmap p q)) := by
  have h₁ := isOpenImmersion_tmap p q
  have hr : Set.range ((smoothExternalSystem k).tmap p q).map.left =
      (prod.fst : S.toOver ⨯ T.toOver ⟶ _).left ⁻¹' Set.range p.map.left ∩
        (prod.snd : S.toOver ⨯ T.toOver ⟶ _).left ⁻¹' Set.range q.map.left :=
    (congrArg (fun f => Set.range f.left) (map_tmap p q)).trans (range_prod_map_left p.map q.map)
  have hc : IsClosed (Set.range ((smoothExternalSystem k).tmap p q).map.left) :=
    hr ▸ (hp.preimage (Scheme.Hom.continuous _)).inter (hq.preimage (Scheme.Hom.continuous _))
  refine bijective_mapExactFunctor_pull_of_isClosed ((smoothExternalSystem k).tmap p q) hc ?_ ?_ n
  · exact (isHolonomicDModule_externalProduct (S.prod T).smooth hA hB).1.1
  · exact isZeroOn_externalProduct hp hq hA₀ hB₀ _ (Set.disjoint_left.2 fun x hx hx' =>
      hx (hr.ge hx'))

end

end SatakeTheory
