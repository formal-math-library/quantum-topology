/-
Equivalences of operadic nerves from deformations of spaces of morphisms.
-/
import Canon.Lemmas.Checks.FactorizationHomology.CubesAndDisks.Deformation
import Canon.Lemmas.FactorizationHomology.SurfaceExcision.IsotopyEquivalence

/-!
# Equivalences of operadic nerves from deformations of spaces of morphisms

Let `G` be a functor of topological categories that is onto a deformation retract on every space of
morphisms, where the deformation keeps the underlying maps.  If every object is equivalent to a
value of `G`, then `G` gives an equivalence of operadic nerves.

## Main definitions and results

* `Supplements.OverLink.deformFamily`: the deformation of the spaces of morphisms of families.
* `Supplements.OverLink.exists_isInvertibleEdge`: equivalences of families, member by member.
* `Supplements.OverLink.isEquivalence_operadicNerveMap`: the equivalence of operadic nerves.
-/

universe u

open CategoryTheory Simplicial Topology SSet InfinityCat InfinityCat.OperadicNerve
open ChainFactorization Checks.CubesAndDisks
open scoped unitInterval

noncomputable section

namespace Supplements.OverLink

variable {C : Type (u + 1)} [Category.{u} C] [∀ X Y : C, TopologicalSpace (X ⟶ Y)]
  {C' : Type (u + 1)} [Category.{u} C'] [∀ X Y : C', TopologicalSpace (X ⟶ Y)]
  {U : C' ⥤ Type u} {hC : ∀ X Y Z : C, Continuous fun p : (X ⟶ Y) × (Y ⟶ Z) => p.1 ≫ p.2}
  {hC' : ∀ X Y Z : C', Continuous fun p : (X ⟶ Y) × (Y ⟶ Z) => p.1 ≫ p.2} {G : C ⥤ C'}

/-- A member that is kept after a change of the morphisms was kept before. -/
theorem exists_of_sumMap_eq_inr {ι : Type*} {A B : ι → Type*} {φ : ∀ j, A j → B j}
    {c : PUnit ⊕ Σ j, A j} {j : ι} {b : B j}
    (h : Sum.map id (Sigma.map id φ) c = Sum.inr ⟨j, b⟩) : ∃ a, c = Sum.inr ⟨j, a⟩ ∧ φ j a = b := by
  rcases c with c | ⟨j', a⟩
  · exact absurd h Sum.inl_ne_inr
  · obtain ⟨rfl, hb⟩ := Sigma.mk.inj (Sum.inr.inj h)
    exact ⟨a, rfl, eq_of_heq hb⟩

/-- Two changes of the morphisms, one after the other. -/
theorem sumMap_sumMap {ι : Type*} {A B D : ι → Type*} {φ : ∀ j, A j → B j} {ψ : ∀ j, B j → D j}
    {χ : ∀ j, A j → D j} (h : ∀ j a, ψ j (φ j a) = χ j a) (c : PUnit ⊕ Σ j, A j) :
    Sum.map id (Sigma.map id ψ) (Sum.map id (Sigma.map id φ) c) =
      Sum.map id (Sigma.map id χ) c := by
  rcases c with c | ⟨j, a⟩
  · rfl
  · exact congrArg (fun b => (Sum.inr ⟨j, b⟩ : PUnit ⊕ Σ j, D j)) (h j a)

/-- The spaces of morphisms of families are deformed member by member. -/
def deformFamily (K : ∀ X Y : C, C(I × (G.obj X ⟶ G.obj Y), G.obj X ⟶ G.obj Y))
    (hK : ∀ X Y q, U.map (K X Y q) = U.map q.2) (X Y : Fam (G ⋙ U) hC) :
    C(I × (familyObj (U' := U) (hC' := hC') G X ⟶ familyObj G Y),
      familyObj (U' := U) (hC' := hC') G X ⟶ familyObj G Y) where
  toFun q := ⟨fun i => Sum.map id (Sigma.map id fun j f => K (X.2 i) (Y.2 j) (q.1, f)) (q.2.1 i),
    fun i j f h => by
      obtain ⟨f', hf, rfl⟩ := exists_of_sumMap_eq_inr h
      exact hK _ _ _ ▸ q.2.2.1 i j f' hf,
    fun i i' j f g hii' h h' => by
      obtain ⟨f', hf, rfl⟩ := exists_of_sumMap_eq_inr h
      obtain ⟨g', hg, rfl⟩ := exists_of_sumMap_eq_inr h'
      exact (q.2.2.2 i i' j f' g' hii' hf hg).mono
        (congrArg (fun m : U.obj _ ⟶ U.obj _ => Set.range m) (hK _ _ (q.1, f'))).le
        (congrArg (fun m : U.obj _ ⟶ U.obj _ => Set.range m) (hK _ _ (q.1, g'))).le⟩
  continuous_toFun := by
    refine Continuous.subtype_mk (continuous_pi fun i => ?_) _
    have h : Continuous fun p : I × Fam.Component (familyObj (U' := U) (hC' := hC') G X)
        (familyObj G Y) i => (Sum.map id (Sigma.map id fun j f => K (X.2 i) (Y.2 j) (p.1, f)) p.2 :
          Fam.Component (familyObj (U' := U) (hC' := hC') G X) (familyObj G Y) i) := by
      refine ProdSumDom.continuous_prod_sum (continuous_inl.comp continuous_snd) ?_
      refine ProdSumDom.continuous_prod_sigma fun j => ?_
      exact continuous_inr.comp (continuous_sigmaMk.comp (K (X.2 i) (Y.2 j)).continuous)
    exact h.comp (continuous_fst.prodMk ((continuous_apply i).comp
      (continuous_subtype_val.comp continuous_snd)))

/-- Morphisms of the members with inverses up to paths make an invertible edge. -/
theorem exists_isInvertibleEdge (hU : ∀ {X Y : C'} (f : X ⟶ Y), Function.Injective (U.map f))
    {k : ℕ} {x y : Fin k → C'} (f : ∀ i, x i ⟶ y i) (g : ∀ i, y i ⟶ x i)
    (hfg : ∀ i, Joined (f i ≫ g i) (𝟙 _)) (hgf : ∀ i, Joined (g i ≫ f i) (𝟙 _)) :
    ∃ e : Edge (vertex (U := U) (hC := hC') ⟨k, x⟩) (vertex ⟨k, y⟩), IsInvertibleEdge e := by
  let F (x : Fin k → C') : Fam U hC' := ⟨k, x⟩
  have hd {x y : Fin k → C'} (f : ∀ i, x i ⟶ y i) (i i' : Fin k) (h : i < i') (a : U.obj (x i))
      (b : U.obj (x i')) : (⟨i, U.map (f i) a⟩ : Σ j, U.obj (y j)) ≠ ⟨i', U.map (f i') b⟩ :=
    Fam.sigma_mk_ne_of_fst h.ne _ _
  let m {x y : Fin k → C'} (f : ∀ i, x i ⟶ y i) : F x ⟶ F y :=
    Fam.Hom.ofIndexed (X := F x) (Y := F y) id f (fun i => hU (f i)) (hd f)
  have hj {x y : Fin k → C'} (f : ∀ i, x i ⟶ y i) (g : ∀ i, y i ⟶ x i)
      (h : ∀ i, Joined (f i ≫ g i) (𝟙 _)) : Joined (m f ≫ m g) (𝟙 (F x)) :=
    ⟨⟨⟨fun t => m fun i => (h i).somePath t, Fam.Hom.continuous_ofIndexed (X := F x) (Y := F x)
      id _ _ _ fun i => (h i).somePath.continuous⟩,
        congrArg m (funext fun i => (h i).somePath.source),
          congrArg m (funext fun i => (h i).somePath.target)⟩⟩
  exact ⟨_, isInvertibleEdge_of_joined (m f) (m g) (hj f g hfg) (hj g f hgf)⟩

/-- A functor that is onto a deformation retract on every space of morphisms, by a deformation that
keeps the underlying maps, gives an equivalence of operadic nerves if every object is equivalent to
a value. -/
theorem isEquivalence_operadicNerveMap {U' : C ⥤ Type u} (hG : KeepsDisjoint U' U G)
    (hU' : G ⋙ U = U') (hU : ∀ {X Y : C'} (f : X ⟶ Y), Function.Injective (U.map f))
    (h : ∀ X Y : C, IsEmbedding fun f : X ⟶ Y => G.map f)
    (K : ∀ X Y : C, C(I × (G.obj X ⟶ G.obj Y), G.obj X ⟶ G.obj Y))
    (hK : ∀ X Y q, U.map (K X Y q) = U.map q.2) (hK₀ : ∀ X Y f, K X Y (0, f) = f)
    (hK₁ : ∀ X Y f, ∃ e, G.map e = K X Y (1, f)) (hKG : ∀ X Y e, K X Y (1, G.map e) = G.map e)
    (hobj : ∀ Y : C', ∃ (X : C) (f : G.obj X ⟶ Y) (g : Y ⟶ G.obj X),
      Joined (f ≫ g) (𝟙 _) ∧ Joined (g ≫ f) (𝟙 _)) :
    IsEquivalence (operadicNerveMap (hC := hC) (hC' := hC') hG fun X Y => (h X Y).continuous) := by
  subst hU'
  choose e he using hK₁
  refine isEquivalence_operadicNerveMap_of_edges hG h (fun y => ?_) fun X Y =>
    ⟨deformFamily K hK X Y, fun F => Subtype.ext (funext fun i => ?_), fun F =>
      ⟨⟨fun i => Sum.map id (Sigma.map id fun j f => e (X.2 i) (Y.2 j) f) (F.1 i), ?_, ?_⟩,
        Subtype.ext (funext fun i => ?_)⟩, fun E => Subtype.ext (funext fun i => ?_)⟩
  · obtain ⟨Y, rfl⟩ : ∃ Y, vertex Y = y := ⟨_, vertex_family y⟩
    choose o f g hfg hgf using fun i => hobj (Y.2 i)
    exact ⟨_, ⟨⟨_, o⟩, rfl⟩, exists_isInvertibleEdge hU f g hfg hgf⟩
  · change Sum.map id (Sigma.map id fun j f => K _ _ (0, f)) (F.1 i) = F.1 i
    simp_rw [hK₀]
    rcases F.1 i with c | c <;> rfl
  · intro i j f hf
    obtain ⟨f', hf', rfl⟩ := exists_of_sumMap_eq_inr hf
    exact hU _
  · intro i i' j f g hii' h h'
    obtain ⟨f', hf, rfl⟩ := exists_of_sumMap_eq_inr h
    obtain ⟨g', hg, rfl⟩ := exists_of_sumMap_eq_inr h'
    refine (F.2.2 i i' j f' g' hii' hf hg).mono (congrArg (fun m : U.obj _ ⟶ U.obj _ =>
      Set.range m) ?_).le (congrArg (fun m : U.obj _ ⟶ U.obj _ => Set.range m) ?_).le
    exacts [(congrArg U.map (he _ _ f')).trans (hK _ _ _),
      (congrArg U.map (he _ _ g')).trans (hK _ _ _)]
  · exact sumMap_sumMap (fun j f => he _ _ f) (F.1 i)
  · exact sumMap_sumMap (φ := fun j f => G.map f) (ψ := fun j f => K (X.2 i) (Y.2 j) (1, f))
      (fun j f => hKG _ _ f) (E.1 i)

end Supplements.OverLink
