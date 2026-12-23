import Canon.Lemmas.Checks.Supergeometry.OddFamilies
import Canon.Lemmas.Supergeometry.EmptyManifold
import Canon.Lemmas.Supergeometry.OddCopies
import Canon.Lemmas.Supergeometry.OddLocal
import Canon.Lemmas.Supergeometry.OpenEmbeddings
import Mathlib.CategoryTheory.Iso

/-!
# The groupoid of bordisms of dimension `0|1`, and their disjoint unions

## Main results

* Morphisms of bordisms over the identity of the parameters are isomorphisms.
* `Supermanifold.EuclideanBordism.exists_isUnion`: any two bordisms have a disjoint union.
* `Supermanifold.EuclideanBordism.IsUnion.existsUnique_isometry`: its universal property.
-/

open TopologicalSpace Set Topology CategoryTheory
open scoped Manifold ContDiff

noncomputable section

universe u

namespace Supermanifold

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type*} [TopologicalSpace H] {X : Type u} [TopologicalSpace X] [ChartedSpace H X]
  {I : ModelWithCorners ℝ E H} [IsManifold I ∞ X] {A M N S T : Supermanifold.{u}}

/-- A supermanifold that has dimension `p|q` near each point, with this dimension. -/
def redim (M : Supermanifold.{u}) (p q : ℕ) (h : ∀ x : M.space, ∃ (P : Supermanifold.{u})
    (g : Hom P M), P.evenDim = p ∧ P.oddDim = q ∧ g.IsOpenEmbeddingOn ⊤ ∧ x ∈ range g) :
    Supermanifold.{u} where
  space := M.space
  evenDim := p
  oddDim := q
  functions := M.functions
  constants := Algebra.ofId ℝ _
  restrict := M.restrict
  restrict_refl := M.restrict_refl
  restrict_restrict := M.restrict_restrict
  glue := M.glue
  locallyTrivial x := by
    obtain ⟨P, g, hp, hq, hg, y, rfl⟩ := h x
    exact exists_chart_of_isOpenEmbedding M.restrict hg.isOpenEmbedding g.pullback
      (fun V hV => hg.bijective_pullback hV) g.pullback_restrict hp hq y

/-- The identity as a morphism between the two. -/
def toRedim {p q : ℕ} (h) : Hom M (M.redim p q h) where
  toContinuousMap := .id M.space
  pullback V := .id (M.functions V)
  pullback_restrict _ _ := rfl

/-- The identity as a morphism between the two. -/
def ofRedim {p q : ℕ} (h) : Hom (M.redim p q h) M where
  toContinuousMap := .id M.space
  pullback V := .id (M.functions V)
  pullback_restrict _ _ := rfl

namespace OddFamily

/-- Near each point a family has one odd dimension more than the parameters. -/
theorem exists_isOpenEmbeddingOn (Y : OddFamily S) (y : Y.total.space) :
    ∃ (P : Supermanifold.{u}) (g : Hom P Y.total), P.evenDim = S.evenDim ∧
      P.oddDim = S.oddDim + 1 ∧ g.IsOpenEmbeddingOn ⊤ ∧ y ∈ range g := by
  obtain ⟨c, hc, hy⟩ := Y.exists_chart y
  have hc' := Y.isOpenEmbedding c hc
  let V : Opens S.space := ⟨Y.proj '' c.domain, by
    have := hc'.1.isOpen_range
    rwa [range_comp', Subtype.range_coe] at this⟩
  obtain ⟨g, f, η, -, -, h, h'⟩ := Checks.exists_iso hc' (le_refl c.domain) (V := V) rfl
  refine ⟨oddLine (S.sub V), (Y.total.incl c.domain).comp g, rfl, rfl,
    (isOpenEmbeddingOn_incl _).comp (Hom.isOpenEmbeddingOn_of_inverse h h'),
    toOddLine f η ⟨y, hy⟩, ?_⟩
  exact congrArg (fun k : Hom _ _ => (k ⟨y, hy⟩).1) h

variable {ι : Type} [Countable ι] (Y : ι → OddFamily S)

/-- The total space of the disjoint union. -/
abbrev unionTotal : Supermanifold.{u} :=
  Supermanifold.disjointUnion
    (fun i => (Y i).total.redim S.evenDim (S.oddDim + 1) (Y i).exists_isOpenEmbeddingOn)
    (fun _ => rfl) fun _ => rfl

/-- The disjoint union of families over the same supermanifold. -/
def union : OddFamily S :=
  ofParts Y (M := unionTotal Y)
    (Supermanifold.disjointUnionDesc fun i => (Y i).proj.comp (ofRedim _))
    (fun i => (Supermanifold.disjointUnionIncl i).comp (toRedim _))
    (fun i => (isOpenEmbeddingOn_disjointUnionIncl i).comp
      (Hom.isOpenEmbeddingOn_of_inverse (k := ofRedim _) rfl rfl))
    (fun _ => rfl) Function.bijective_id

/-- The inclusion of a summand. -/
def unionIncl (i : ι) : Isometry (.id S) (Y i) (union Y) :=
  ofPartsIncl i

variable {Y' A : OddFamily S}

/-- A morphism that is an isometry on an open subset is one near the points of this subset. -/
theorem isometricAt_of_comp (i : Isometry (.id S) A Y') (hi : Function.Injective i.map)
    {Z : OddFamily T} {f : Hom S T} (e : Isometry f A Z) {g : Hom Y'.total Z.total}
    (h : g.comp i.map = e.map)
    {c' : OddChart Y'.total} (hc' : c' ∈ Y'.atlas) {c : OddChart Z.total} (hc : c ∈ Z.atlas)
    {x : A.total.space} (hx : i.map x ∈ c'.domain) (hx' : g (i.map x) ∈ c.domain) :
    c'.IsometricAt Y'.proj (c.pullback g) (i.map x) := by
  obtain ⟨d, hd, hxd⟩ := A.exists_chart x
  have hx'' : e.map x ∈ c.domain :=
    (congrArg (fun k : Hom A.total Z.total => k x ∈ c.domain) h).mp hx'
  have k := ((i.isometricAt d hd c' hc' x hxd hx).symm).trans (e.isometricAt d hd c hc x hxd hx'')
  refine OddChart.isometricAt_of_pullback (i.isOpenEmbeddingOn (isOpenEmbeddingOn_id ⊤) hi) ?_
  have k' := (congrArg (fun m => (c'.pullback i.map).IsometricAt A.proj (c.pullback m) x) h).mpr k
  exact (congrArg (fun p => OddChart.IsometricAt p (c'.pullback i.map)
    ((c.pullback g).pullback i.map) x) i.proj_comp).mpr k'

end OddFamily

/-- Maps to `X` are equal if they are equal on open subsets that cover the supermanifold. -/
theorem SheafMap.ext_of_cover {ι : Type*} {A : ι → Supermanifold.{u}} {a : ∀ i, Hom (A i) M}
    (ha : ∀ i, (a i).IsOpenEmbeddingOn ⊤) (hc : ∀ x, ∃ i, x ∈ range (a i)) {F G : SheafMap I X M}
    (h : ∀ i, F.comp (a i) = G.comp (a i)) : F = G := by
  have hFG : F.toContinuousMap = G.toContinuousMap := ContinuousMap.ext fun x => by
    obtain ⟨i, x, rfl⟩ := hc x
    exact congrArg (fun k : SheafMap I X (A i) => k.toContinuousMap x) (h i)
  refine SheafMap.ext_of_pullback hFG fun V b => eq_of_locally_eq fun x hx => ?_
  obtain ⟨i, x, rfl⟩ := hc x
  let W : Opens M.space := ⟨range (a i), (ha i).isOpenEmbedding.isOpen_range⟩ ⊓
    Opens.comap F.toContinuousMap V
  have hW : (W : Set M.space) ⊆ range (a i) := fun _ h => h.1
  refine ⟨W, inf_le_right, ⟨⟨x, rfl⟩, hx⟩, ((ha i).bijective_pullback hW).1 ?_⟩
  refine ((a i).pullback_restrict _ _).trans (Eq.trans ?_ ((congrArg ((a i).pullback W)
    (M.restrict_restrict _ _ _)).trans ((a i).pullback_restrict (fun _ h => hFG ▸ h.2) _)).symm)
  exact (congrArg ((A i).restrict _) (SheafMap.pullback_congr (h i) V b)).trans
    ((A i).restrict_restrict _ _ _)

namespace EuclideanBordism

variable {ι : Type} [Finite ι] (B : ι → EuclideanBordism I X S)

/-- The disjoint union of finitely many bordisms. -/
def union : EuclideanBordism I X S where
  toOddFamily := .union fun i => (B i).toOddFamily
  isProperMap := isProperMap_sigma fun i => (B i).isProperMap
  toTarget := .disjointUnionDesc (M := fun i => (B i).total.redim S.evenDim (S.oddDim + 1)
    (B i).exists_isOpenEmbeddingOn) (hp := fun _ => rfl) (hq := fun _ => rfl)
      fun i => (B i).toTarget.comp (ofRedim _)

/-- Any two bordisms have a disjoint union. -/
theorem exists_isUnion (B₁ B₂ : EuclideanBordism I X S) : ∃ (B : EuclideanBordism I X S)
    (i₁ : OddFamily.Isometry (.id S) B₁.toOddFamily B.toOddFamily)
    (i₂ : OddFamily.Isometry (.id S) B₂.toOddFamily B.toOddFamily), IsUnion i₁ i₂ := by
  let B (b : Bool) : EuclideanBordism I X S := cond b B₁ B₂
  let i₁ : OddFamily.Isometry (.id S) B₁.toOddFamily (union B).toOddFamily :=
    OddFamily.unionIncl (fun b => (B b).toOddFamily) true
  let i₂ : OddFamily.Isometry (.id S) B₂.toOddFamily (union B).toOddFamily :=
    OddFamily.unionIncl (fun b => (B b).toOddFamily) false
  refine ⟨union B, i₁, i₂, ⟨?_, ?_⟩, rfl, rfl⟩
  · rintro (x | x) (y | y) e
    · exact congrArg Sum.inl (eq_of_heq (Sigma.mk.inj_iff.1 e).2)
    · exact (Bool.true_eq_false_eq_False (Sigma.mk.inj_iff.1 e).1).elim
    · exact (Bool.false_eq_true_eq_False (Sigma.mk.inj_iff.1 e).1).elim
    · exact congrArg Sum.inr (eq_of_heq (Sigma.mk.inj_iff.1 e).2)
  · rintro ⟨_ | _, x⟩
    exacts [⟨.inr x, rfl⟩, ⟨.inl x, rfl⟩]

theorem Hom.bijective {B B' : EuclideanBordism I X S} (h : B ⟶ B') : Function.Bijective h.map := by
  have hp (x : B.total.space) : B'.proj (h.map x) = B.proj x :=
    congrArg (fun k : Supermanifold.Hom B.total S => k x) h.proj_comp
  refine ⟨fun x y e => ?_, fun y => ?_⟩
  · exact (h.existsUnique _ _ (hp y)).unique
      ⟨(hp x).symm.trans ((congrArg B'.proj e).trans (hp y)), e⟩ ⟨rfl, rfl⟩
  · obtain ⟨x, hx, -⟩ := h.existsUnique _ y rfl
    exact ⟨x, hx.2⟩

/-- Morphisms of bordisms over the identity of the parameters are isomorphisms. -/
instance {B B' : EuclideanBordism I X S} (h : B ⟶ B') : IsIso h := by
  obtain ⟨e, he, he'⟩ := h.toIsometry.exists_inverse h.bijective
  have hb : Function.Bijective e.map := Function.bijective_iff_has_inverse.2 ⟨h.map,
    fun y => congrArg (fun k : Supermanifold.Hom B'.total B'.total => k y) he,
    fun x => congrArg (fun k : Supermanifold.Hom B.total B.total => k x) he'⟩
  have hp (y : B'.total.space) : B.proj (e.map y) = B'.proj y :=
    congrArg (fun k : Supermanifold.Hom B'.total S => k y) e.proj_comp
  let k : B' ⟶ B :=
    { toIsometry := e
      existsUnique := fun t x hx => by
        obtain ⟨y, rfl⟩ := hb.2 x
        exact ⟨y, ⟨(hp y).symm.trans hx, rfl⟩, fun z hz => hb.1 hz.2⟩
      toTarget_comp := (congrArg (SheafMap.comp · e.map) h.toTarget_comp).symm.trans
        (congrArg B'.toTarget.comp he) }
  exact ⟨k, Hom.ext he', Hom.ext he⟩

namespace IsUnion

variable {B₁ B₂ B : EuclideanBordism I X S}
  {i₁ : OddFamily.Isometry (.id S) B₁.toOddFamily B.toOddFamily}
  {i₂ : OddFamily.Isometry (.id S) B₂.toOddFamily B.toOddFamily} (h : IsUnion i₁ i₂)

include h

/-- Morphisms on the two parts come from exactly one morphism on the disjoint union. -/
theorem existsUnique_hom {N : Supermanifold.{u}} (f : Supermanifold.Hom B₁.total N)
    (g : Supermanifold.Hom B₂.total N) :
    ∃! k : Supermanifold.Hom B.total N, k.comp i₁.map = f ∧ k.comp i₂.map = g := by
  have h₁ : Function.Injective i₁.map := h.1.1.comp Sum.inl_injective
  have h₂ : Function.Injective i₂.map := h.1.1.comp Sum.inr_injective
  have hU : Supermanifold.IsUnion i₁.map i₂.map (B₁.total.incl ⊥) default :=
    { comm := Subsingleton.elim _ _
      left := i₁.isOpenEmbeddingOn (isOpenEmbeddingOn_id ⊤) h₁
      right := i₂.isOpenEmbeddingOn (isOpenEmbeddingOn_id ⊤) h₂
      inter := isOpenEmbeddingOn_incl ⊥
      cover := (Sum.elim_range _ _).symm.trans h.1.2.range_eq
      inter_subset := by
        rintro _ ⟨⟨x, rfl⟩, y, e⟩
        exact (Sum.inl_ne_inr (h.1.1 (a₁ := .inl x) (a₂ := .inr y) e.symm)).elim }
  exact hU.existsUnique_hom (Subsingleton.elim _ _)

theorem sheafMap_ext {F G : SheafMap I X B.total} (h₁ : F.comp i₁.map = G.comp i₁.map)
    (h₂ : F.comp i₂.map = G.comp i₂.map) : F = G := by
  refine SheafMap.ext_of_cover (ι := Bool) (A := fun b => cond b B₁.total B₂.total)
    (a := fun b => match b with | true => i₁.map | false => i₂.map) (fun b => ?_) (fun y => ?_)
    fun b => ?_
  · cases b
    exacts [i₂.isOpenEmbeddingOn (isOpenEmbeddingOn_id ⊤) (h.1.1.comp Sum.inr_injective),
      i₁.isOpenEmbeddingOn (isOpenEmbeddingOn_id ⊤) (h.1.1.comp Sum.inl_injective)]
  · obtain ⟨x | x, rfl⟩ := h.1.2 y
    exacts [⟨true, x, rfl⟩, ⟨false, x, rfl⟩]
  · cases b
    exacts [h₂, h₁]

/-- Isometries on the two parts come from exactly one isometry on the disjoint union. -/
theorem existsUnique_isometry {f : Supermanifold.Hom S T} {Z : OddFamily T}
    (e₁ : OddFamily.Isometry f B₁.toOddFamily Z) (e₂ : OddFamily.Isometry f B₂.toOddFamily Z) :
    ∃! e : OddFamily.Isometry f B.toOddFamily Z,
      e.map.comp i₁.map = e₁.map ∧ e.map.comp i₂.map = e₂.map := by
  obtain ⟨k, ⟨h₁, h₂⟩, hu⟩ := h.existsUnique_hom e₁.map e₂.map
  refine ⟨⟨k, ?_, fun c' hc' c hc y hy hy' => ?_⟩, ⟨h₁, h₂⟩, fun e he =>
    OddFamily.Isometry.ext (hu e.map he)⟩
  · refine (h.existsUnique_hom (Z.proj.comp e₁.map) (Z.proj.comp e₂.map)).unique
      ⟨congrArg Z.proj.comp h₁, congrArg Z.proj.comp h₂⟩ ⟨?_, ?_⟩
    · exact (congrArg f.comp i₁.proj_comp).trans e₁.proj_comp.symm
    · exact (congrArg f.comp i₂.proj_comp).trans e₂.proj_comp.symm
  · obtain ⟨x | x, rfl⟩ := h.1.2 y
    · exact OddFamily.isometricAt_of_comp i₁ (h.1.1.comp Sum.inl_injective) e₁ h₁ hc' hc hy
        hy'
    · exact OddFamily.isometricAt_of_comp i₂ (h.1.1.comp Sum.inr_injective) e₂ h₂ hc' hc hy
        hy'

/-- The disjoint union of two bordisms is unique up to exactly one isomorphism. -/
theorem existsUnique_map {B' : EuclideanBordism I X S}
    {j₁ : OddFamily.Isometry (.id S) B₁.toOddFamily B'.toOddFamily}
    {j₂ : OddFamily.Isometry (.id S) B₂.toOddFamily B'.toOddFamily} (h' : IsUnion j₁ j₂) :
    ∃! k : B ⟶ B', k.map.comp i₁.map = j₁.map ∧ k.map.comp i₂.map = j₂.map := by
  obtain ⟨e, ⟨h₁, h₂⟩, hu⟩ := h.existsUnique_isometry j₁ j₂
  have hb : Function.Bijective e.map := by
    have he : e.map ∘ Sum.elim i₁.map i₂.map = Sum.elim j₁.map j₂.map := by
      refine funext fun x => ?_
      rcases x with x | x
      exacts [congrArg (fun k : Supermanifold.Hom B₁.total B'.total => k x) h₁,
        congrArg (fun k : Supermanifold.Hom B₂.total B'.total => k x) h₂]
    exact (Function.Bijective.of_comp_iff _ h.1).1 (he ▸ h'.1)
  have hp (x : B.total.space) : B'.proj (e.map x) = B.proj x :=
    congrArg (fun k : Supermanifold.Hom B.total S => k x) e.proj_comp
  refine ⟨⟨e, fun t y hy => ?_, ?_⟩, ⟨h₁, h₂⟩, fun k hk => Hom.ext ?_⟩
  · obtain ⟨x, rfl⟩ := hb.2 y
    exact ⟨x, ⟨(hp x).symm.trans hy, rfl⟩, fun z hz => hb.1 hz.2⟩
  · exact h.sheafMap_ext ((congrArg B'.toTarget.comp h₁).trans
      (h'.2.1.trans h.2.1.symm)) ((congrArg B'.toTarget.comp h₂).trans
        (h'.2.2.trans h.2.2.symm))
  · exact congrArg OddFamily.Isometry.map (hu k.toIsometry hk)

end IsUnion

end EuclideanBordism

end Supermanifold

end
