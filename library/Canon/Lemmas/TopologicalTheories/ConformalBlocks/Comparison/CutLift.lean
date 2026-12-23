/-
Cuts carried through a glueing, and cuts of a disjoint union.
-/
import Canon.Lemmas.TopologicalTheories.ConformalBlocks.Comparison.Transport

/-!
# Cuts carried through a glueing

When the surface `U` is glued from `X` at two points away from a cut of `X`, the cut gives one of
`U`, and a component of the transported map of `U` is the transported map of `X`.  A cut of a
surface gives one of its disjoint union with another surface, whose transported map is the one of
the cut tensored with the map of the other surface.

## Main results

* `FarTopology.ConformalBlocks.SurfaceCut.pullback`: a cut carried along a diffeomorphism.
* `FarTopology.ConformalBlocks.IsLinked`: two cuts along disjoint curves into spheres.
* `FarTopology.ConformalBlocks.CutLift`: a cut carried through a glueing;
  `FarTopology.ConformalBlocks.CutLift.glueIso_cutTransport`: its transported map.
* `FarTopology.ConformalBlocks.SumCut`: a cut beside another surface;
  `FarTopology.ConformalBlocks.SumCut.unionIso_cutTransport`: its transported map.
-/

noncomputable section

open CategoryTheory BordismB BordismB.MarkedSurface
open ModularFunctor (LabelSet)
open scoped TensorProduct DirectSum Manifold ContDiff

namespace FarTopology.ConformalBlocks

/-- The identity of a marked surface as a diffeomorphism of marked surfaces. -/
def idDiffeo (S : MarkedSurface) : Morphism.MarkedDiffeo S S :=
  ⟨Diffeomorph.refl (𝓡 2) S.surface.carrier ∞, Morphism.isMarkedDiffeo_refl S⟩

/-- The inverse of a diffeomorphism of marked surfaces. -/
def symmDiffeo {S T : MarkedSurface} (e : Morphism.MarkedDiffeo S T) :
    Morphism.MarkedDiffeo T S :=
  ⟨e.1.symm, e.2.symm⟩

/-- A cut carried back along a diffeomorphism. -/
def SurfaceCut.pullback {Y U : MarkedSurface} (E : SurfaceCut U)
    (e : Morphism.MarkedDiffeo Y U) : SurfaceCut Y :=
  { E with diffeo := e.trans E.diffeo }

/-- Two cuts into surfaces whose components are spheres, along disjoint curves. -/
def IsLinked {Y : MarkedSurface} (E E' : SurfaceCut Y) : Prop :=
  HasRankLE 0 E.source ∧ HasRankLE 0 E'.source ∧ Disjoint E.curve E'.curve

/-- A cut of `X` carried through a glueing `L` of `X` onto `U`: the glueing of the cut at the
points over those of `L` has the same surface as the glueing of `X` cut at those points. -/
structure CutLift {X U : MarkedSurface} (D : SurfaceCut X) {u w : X.points}
    {c : Module.RaySpace (TangentSpace (𝓡 2) (u : X.surface.carrier)) →
      Module.RaySpace (TangentSpace (𝓡 2) (w : X.surface.carrier))}
    (L : X.Glueing u w c U) where
  /-- The glued surface. -/
  target : MarkedSurface
  /-- The cut surface. -/
  source : MarkedSurface
  /-- The first point of the glueing carried to the glued surface of the cut. -/
  left : D.target.points
  /-- The second point of the glueing carried to the glued surface of the cut. -/
  right : D.target.points
  /-- The glueing map there. -/
  targetMap : Module.RaySpace (TangentSpace (𝓡 2) (left : D.target.surface.carrier)) →
    Module.RaySpace (TangentSpace (𝓡 2) (right : D.target.surface.carrier))
  /-- The glueing of the glued surface of the cut. -/
  glueTarget : D.target.Glueing left right targetMap target
  /-- The first point of the glueing on the cut surface. -/
  sourceLeft : D.source.points
  /-- The second point of the glueing on the cut surface. -/
  sourceRight : D.source.points
  /-- The glueing map there. -/
  sourceMap : Module.RaySpace (TangentSpace (𝓡 2) (sourceLeft : D.source.surface.carrier)) →
    Module.RaySpace (TangentSpace (𝓡 2) (sourceRight : D.source.surface.carrier))
  /-- The glueing of the cut surface. -/
  glueSource : D.source.Glueing sourceLeft sourceRight sourceMap source
  /-- The first point of the cut on the new cut surface. -/
  fst : source.points
  /-- The second point of the cut on the new cut surface. -/
  snd : source.points
  /-- The glueing map of the new cut. -/
  glueingMap : Module.RaySpace (TangentSpace (𝓡 2) (fst : source.surface.carrier)) →
    Module.RaySpace (TangentSpace (𝓡 2) (snd : source.surface.carrier))
  /-- The glueing of the new cut. -/
  glueing : source.Glueing fst snd glueingMap target
  /-- The diffeomorphism of the new cut. -/
  diffeo : Morphism.MarkedDiffeo U target
  /-- It is glued from the diffeomorphism of the cut. -/
  isGlued : L.IsGluedMorphism glueTarget ⟨Quot.mk _ D.diffeo, 0⟩ ⟨Quot.mk _ diffeo, 0⟩
  /-- The first new point lies over the first point of the cut. -/
  collapse_fst : glueSource.collapse fst = D.fst
  /-- The second new point lies over the second point of the cut. -/
  collapse_snd : glueSource.collapse snd = D.snd
  /-- The first carried point lies over the first point of the glueing. -/
  collapse_left : D.glueing.collapse left = sourceLeft
  /-- The second carried point lies over the second point of the glueing. -/
  collapse_right : D.glueing.collapse right = sourceRight
  /-- The two orders of collapsing agree off the seams. -/
  collapse_comm : ∀ y ∉ Set.range glueing.seam, glueing.collapse y ∉ Set.range glueSource.seam →
    glueSource.collapse (glueing.collapse y) = D.glueing.collapse (glueTarget.collapse y)
  /-- The new cut surface has spheres for components. -/
  hasRankLE_source : HasRankLE 0 source

/-- The cut of the glued surface. -/
def CutLift.cut {X U : MarkedSurface} {D : SurfaceCut X} {u w : X.points}
    {c : Module.RaySpace (TangentSpace (𝓡 2) (u : X.surface.carrier)) →
      Module.RaySpace (TangentSpace (𝓡 2) (w : X.surface.carrier))}
    {L : X.Glueing u w c U} (M : CutLift D L) : SurfaceCut U :=
  ⟨M.source, M.target, M.fst, M.snd, M.glueingMap, M.glueing, M.diffeo⟩

/-- A cut beside another surface: the glueing of the disjoint union which is that of the cut on
the one surface and the identity on the other. -/
structure SumCut {Y : MarkedSurface} (D : SurfaceCut Y) (T : MarkedSurface) where
  /-- The glueing map. -/
  glueingMap : Module.RaySpace (TangentSpace (𝓡 2)
      (D.source.sumInl T D.fst : (D.source.union T).surface.carrier)) →
    Module.RaySpace (TangentSpace (𝓡 2)
      (D.source.sumInl T D.snd : (D.source.union T).surface.carrier))
  /-- The glueing. -/
  glueing : (D.source.union T).Glueing (D.source.sumInl T D.fst) (D.source.sumInl T D.snd)
    glueingMap (D.target.union T)
  /-- It is the glueing of the cut on the one surface and the identity on the other. -/
  collapse_eq : ∀ y, glueing.collapse y = Sum.map D.glueing.collapse id y
  /-- The cut surface has spheres for components. -/
  hasRankLE_source : HasRankLE 0 (D.source.union T)

/-- The cut of the disjoint union. -/
def SumCut.cut {Y T : MarkedSurface} {D : SurfaceCut Y} (Q : SumCut D T) :
    SurfaceCut (Y.union T) :=
  ⟨D.source.union T, D.target.union T, _, _, Q.glueingMap, Q.glueing, D.diffeo.sum (idDiffeo T)⟩

variable {Λ : Type} [LabelSet Λ] [Finite Λ]

/-- The labelling of a disjoint union by labellings of the two surfaces. -/
def sumLabels {S T : MarkedSurface} (l : S.points → Λ) (m : T.points → Λ) :
    (S.union T).points → Λ :=
  ((Labeled.mk S l).sum (Labeled.mk T m)).label

omit [LabelSet Λ] [Finite Λ] in
/-- A labelling of a disjoint union is made of its restrictions. -/
theorem sumLabels_restrict {S T : MarkedSurface} (l : (S.union T).points → Λ) :
    sumLabels (fun x => l (S.sumInl T x)) (fun x => l (S.sumInr T x)) = l := by
  funext x
  rcases x with ⟨a | b, h⟩ <;> rfl

variable {V W : BordismB.ModularFunctor Λ} {I : ∀ A : Labeled Λ, V.obj A →ₗ[ℂ] W.obj A}

/-- A comparison commutes with the morphisms of one surface with spheres for components. -/
theorem IsComparisonOn.natural_self {k : ℕ} (hI : IsComparisonOn V W (HasRankLE k) I)
    {S : MarkedSurface} (hS : HasRankLE k S) (m m₂ : S.points → Λ)
    (g : Labeled.mk S m ⟶ Labeled.mk S m₂) (x : V.obj (Labeled.mk S m)) :
    I _ (V.map g x) = W.map g (I _ x) :=
  hI.natural _ _ g hS hS x

/-- Transport of bijective maps is bijective. -/
theorem glueTransport_bijective {S S' : MarkedSurface} {p q : S.points}
    {c : Module.RaySpace (TangentSpace (𝓡 2) (p : S.surface.carrier)) →
      Module.RaySpace (TangentSpace (𝓡 2) (q : S.surface.carrier))}
    (G : S.Glueing p q c S') (l : S'.points → Λ)
    (hI : ∀ μ, Function.Bijective (I (Labeled.mk S (G.label l μ)))) :
    Function.Bijective (glueTransport V W I G l) := by
  have h : Function.Bijective (DirectSum.lmap fun μ => I (Labeled.mk S (G.label l μ))) :=
    ⟨(DirectSum.lmap_injective _).2 fun μ => (hI μ).1,
      (DirectSum.lmap_surjective _).2 fun μ => (hI μ).2⟩
  rw [glueTransport, LinearMap.coe_comp, LinearMap.coe_comp]
  exact (W.glueIso G l).symm.bijective.comp (h.comp (V.glueIso G l).bijective)

/-- The transported map of a cut into spheres is bijective. -/
theorem cutTransport_bijective (hI : IsComparisonOn V W (HasRankLE 0) I) {Y : MarkedSurface}
    (D : SurfaceCut Y) (hD : HasRankLE 0 D.source) (l : Y.points → Λ) :
    Function.Bijective (cutTransport V W I D l) := by
  rw [cutTransport, LinearMap.coe_comp, LinearMap.coe_comp]
  exact (LinearEquiv.bijective _).comp
    ((glueTransport_bijective D.glueing _ fun μ =>
      hI.bijective (Labeled.mk D.source (D.glueing.label _ μ)) hD).comp (bijective_map V _))

/-- The transported map of a cut carried back along a diffeomorphism, through any morphism over
it. -/
theorem map_cutTransport_pullback (hI : IsComparisonOn V W (HasRankLE 0) I) {Y U : MarkedSurface}
    (E : SurfaceCut U) (hE : HasRankLE 0 E.source) (e : Morphism.MarkedDiffeo Y U)
    {l : Y.points → Λ} {l' : U.points → Λ} (f : Labeled.mk Y l ⟶ Labeled.mk U l')
    (hf : f.toMorphism.isotopyClass = Quot.mk _ e) (x : V.obj (Labeled.mk Y l)) :
    W.map f (cutTransport V W I (E.pullback e) l x) = cutTransport V W I E l' (V.map f x) := by
  set g := pushHom E.diffeo l' 0
  have hfg : (f ≫ g).toMorphism.isotopyClass = Quot.mk _ (E.pullback e).diffeo := by
    change Morphism.compClass (Quot.mk _ E.diffeo) f.toMorphism.isotopyClass = _
    rw [hf]
    rfl
  have h₁ : W.map (f ≫ g) (cutTransport V W I (E.pullback e) l x) =
      glueTransport V W I E.glueing _ (V.map (f ≫ g) x) :=
    map_cutTransport I (E.pullback e) (hI.natural_self hE) (f ≫ g) hfg x
  have h₂ := map_cutTransport I E (hI.natural_self hE) g rfl (V.map f x)
  exact (bijective_map W g).injective ((map_comp_apply W f g _).symm.trans
    (h₁.trans ((congrArg _ (map_comp_apply V f g x)).trans h₂.symm)))

/-- Chains of linked cuts transport alike when linked cuts do. -/
theorem cutTransport_eq_of_reflTransGen {Y : MarkedSurface} {l : Y.points → Λ}
    (hlink : ∀ E E' : SurfaceCut Y, IsLinked E E' →
      cutTransport V W I E l = cutTransport V W I E' l)
    {E E' : SurfaceCut Y} (h : Relation.ReflTransGen IsLinked E E') :
    cutTransport V W I E l = cutTransport V W I E' l := by
  induction h with
  | refl => rfl
  | tail _ h ih => exact ih.trans (hlink _ _ h)

section Square

variable {S S₁ S₂ S₁₂ : MarkedSurface} {p q a b : S.points} {a₁ b₁ : S₁.points} {p₂ q₂ : S₂.points}
  {c : Module.RaySpace (TangentSpace (𝓡 2) (p : S.surface.carrier)) →
    Module.RaySpace (TangentSpace (𝓡 2) (q : S.surface.carrier))}
  {d : Module.RaySpace (TangentSpace (𝓡 2) (a : S.surface.carrier)) →
    Module.RaySpace (TangentSpace (𝓡 2) (b : S.surface.carrier))}
  {d₁ : Module.RaySpace (TangentSpace (𝓡 2) (a₁ : S₁.surface.carrier)) →
    Module.RaySpace (TangentSpace (𝓡 2) (b₁ : S₁.surface.carrier))}
  {c₂ : Module.RaySpace (TangentSpace (𝓡 2) (p₂ : S₂.surface.carrier)) →
    Module.RaySpace (TangentSpace (𝓡 2) (q₂ : S₂.surface.carrier))}

/-- A component along the one glueing of a map transported along the other is the transported
map. -/
theorem glueIso_glueTransport_of_doubleCut (G₁ : S.Glueing p q c S₁)
    (G₁₂ : S₁.Glueing a₁ b₁ d₁ S₁₂) (G₂ : S.Glueing a b d S₂)
    (G₂₁ : S₂.Glueing p₂ q₂ c₂ S₁₂) (ha : G₁.collapse a₁ = a) (hb : G₁.collapse b₁ = b)
    (hp : G₂.collapse p₂ = p) (hq : G₂.collapse q₂ = q)
    (hG : ∀ y ∉ Set.range G₁₂.seam, G₁₂.collapse y ∉ Set.range G₁.seam →
      G₁.collapse (G₁₂.collapse y) = G₂.collapse (G₂₁.collapse y))
    (hS : ∀ (l l' : S.points → Λ) (f : Labeled.mk S l ⟶ Labeled.mk S l'),
      ∀ x, I _ (V.map f x) = W.map f (I _ x))
    (h₁ : ∀ l, I (Labeled.mk S₁ l) = glueTransport V W I G₁ l) (l : S₁₂.points → Λ)
    (x : V.obj (Labeled.mk S₁₂ l)) (μ : Λ) :
    W.glueIso G₂₁ l (glueTransport V W I G₁₂ l x) μ =
      glueTransport V W I G₂ (G₂₁.label l μ) (V.glueIso G₂₁ l x μ) := by
  have hlab := label_label_eq_of_doubleCut G₁ G₁₂ G₂ G₂₁ ha hb hp hq hG l
  let ι : ∀ μ ν, Labeled.mk S (G₁.label (G₁₂.label l ν) μ) ⟶
      Labeled.mk S (G₂.label (G₂₁.label l μ) ν) := fun μ ν =>
    ⟨Morphism.id S, Morphism.preservesLabels_of_mk
      ⟨Diffeomorph.refl (𝓡 2) S.surface.carrier ∞, Morphism.isMarkedDiffeo_refl S⟩ rfl
      fun x => (hlab μ ν x).symm⟩
  refine (W.glueIso G₂ (G₂₁.label l μ)).injective (DFinsupp.ext fun ν => ?_)
  rw [← W.glueIso_comm G₁ G₁₂ G₂ G₂₁ l ι (fun _ _ => rfl) ha hb hp hq hG _ μ ν,
    glueIso_glueTransport_apply, h₁, glueIso_glueTransport_apply, ← hS,
    V.glueIso_comm G₁ G₁₂ G₂ G₂₁ l ι (fun _ _ => rfl) ha hb hp hq hG x μ ν,
    glueIso_glueTransport_apply]

end Square

/-- A component of the transported map of a lifted cut is the transported map of the cut. -/
theorem CutLift.glueIso_cutTransport (hI : IsComparisonOn V W (HasRankLE 0) I)
    {X U : MarkedSurface} {D : SurfaceCut X} {u w : X.points}
    {c : Module.RaySpace (TangentSpace (𝓡 2) (u : X.surface.carrier)) →
      Module.RaySpace (TangentSpace (𝓡 2) (w : X.surface.carrier))}
    {L : X.Glueing u w c U} (M : CutLift D L) (hD : HasRankLE 0 D.source) (l : U.points → Λ)
    (z : V.obj (Labeled.mk U l)) (μ : Λ) :
    W.glueIso L l (cutTransport V W I M.cut l z) μ =
      cutTransport V W I D (L.label l μ) (V.glueIso L l z μ) := by
  set e := pushHom M.diffeo l 0
  let f : ∀ μ, Labeled.mk X (L.label l μ) ⟶
      Labeled.mk D.target (M.glueTarget.label (pushLabel M.diffeo l) μ) := fun μ =>
    ⟨⟨Quot.mk _ D.diffeo, 0⟩, preservesLabels_of_isGluedMorphism M.isGlued e.preservesLabels μ⟩
  refine (bijective_map W (f μ)).injective ?_
  rw [← W.glueIso_map L M.glueTarget l _ e f (fun _ => M.isGlued),
    map_cutTransport I D (hI.natural_self hD) (f μ) rfl,
    ← V.glueIso_map L M.glueTarget l _ e f (fun _ => M.isGlued)]
  refine Eq.trans ?_ (glueIso_glueTransport_of_doubleCut M.glueSource M.glueing D.glueing
    M.glueTarget M.collapse_fst M.collapse_snd M.collapse_left M.collapse_right M.collapse_comm
    (hI.natural_self hD) (fun m => hI.glue M.glueSource m hD M.hasRankLE_source) _ _ μ)
  exact congrArg (fun y => W.glueIso M.glueTarget _ y μ)
    (map_cutTransport I M.cut (hI.natural_self M.hasRankLE_source) e rfl z)

namespace SumCut

variable {Y T : MarkedSurface} {D : SurfaceCut Y}

omit [Finite Λ] in
/-- The labels which the glueing of the union gives to the cut surface. -/
theorem label_eq (Q : SumCut D T) (l : D.target.points → Λ) (m : T.points → Λ) (μ : Λ) :
    Q.glueing.label (sumLabels l m) μ = sumLabels (D.glueing.label l μ) m := by
  funext x
  rcases x with ⟨a | b, h⟩
  · let a' : D.source.points := ⟨a, Finset.inl_mem_disjSum.1 h⟩
    change Q.glueing.label (sumLabels l m) μ (D.source.sumInl T a') = D.glueing.label l μ a'
    by_cases h1 : a' = D.fst
    · rw [h1, Q.glueing.label_left, D.glueing.label_left]
    by_cases h2 : a' = D.snd
    · rw [h2, Q.glueing.label_right, D.glueing.label_right]
    obtain ⟨y, hy, -⟩ := D.glueing.existsUnique_collapse_eq a' h1 h2
    rw [D.glueing.label_collapse l μ y a' hy,
      Q.glueing.label_collapse _ μ (D.target.sumInl T y) (D.source.sumInl T a')
        ((Q.collapse_eq _).trans (congrArg Sum.inl hy))]
    rfl
  · let b' : T.points := ⟨b, Finset.inr_mem_disjSum.1 h⟩
    change Q.glueing.label (sumLabels l m) μ (D.source.sumInr T b') = m b'
    rw [Q.glueing.label_collapse _ μ (D.target.sumInr T b') (D.source.sumInr T b')
        (Q.collapse_eq _)]
    rfl

/-- The transported map of a cut beside another surface is that of the cut tensored with the
map of the other surface. -/
theorem unionIso_cutTransport (hI : IsComparisonOn V W (HasRankLE 0) I) (Q : SumCut D T)
    (hD : HasRankLE 0 D.source) (hT : HasRankLE 0 T) (l : Y.points → Λ) (m : T.points → Λ)
    (z : V.obj (Labeled.mk (Y.union T) (sumLabels l m))) :
    W.unionIso (Labeled.mk Y l) (Labeled.mk T m) (cutTransport V W I Q.cut _ z) =
      TensorProduct.map (cutTransport V W I D l) (I (Labeled.mk T m))
        (V.unionIso (Labeled.mk Y l) (Labeled.mk T m) z) := by
  set lT := pushLabel D.diffeo l
  set f := pushHom D.diffeo l 0
  let g : (Labeled.mk Y l).sum (Labeled.mk T m) ⟶ (Labeled.mk D.target lT).sum (Labeled.mk T m) :=
    ⟨⟨Quot.mk _ (D.diffeo.sum (idDiffeo T)), 0⟩, Morphism.preservesLabels_of_mk
      (D.diffeo.sum (idDiffeo T)) rfl (by
        rintro ⟨a | b, h⟩
        · exact f.preservesLabels D.diffeo rfl ⟨a, Finset.inl_mem_disjSum.1 h⟩
        · rfl)⟩
  have hg : g.toMorphism = Morphism.sum f.toMorphism
      (Labeled.Hom.toMorphism (𝟙 (Labeled.mk T m))) := rfl
  have hA := hI.natural_self Q.hasRankLE_source
  have hrhs : W.unionIso _ _ (W.map g (cutTransport V W I Q.cut _ z)) =
      TensorProduct.map (glueTransport V W I D.glueing lT) (I (Labeled.mk T m))
        (V.unionIso _ _ (V.map g z)) := by
    rw [show W.map g (cutTransport V W I Q.cut _ z) =
      glueTransport V W I Q.glueing (sumLabels lT m) (V.map g z) from
        map_cutTransport I Q.cut hA (l' := sumLabels lT m) g rfl z]
    generalize V.map g z = y
    let ι : ∀ μ, Labeled.mk (D.source.union T) (Q.glueing.label (sumLabels lT m) μ) ⟶
        (Labeled.mk D.source (D.glueing.label lT μ)).sum (Labeled.mk T m) := fun μ =>
      ⟨Morphism.id _, Morphism.preservesLabels_of_mk (idDiffeo _) rfl fun x =>
        (congrFun (Q.label_eq lT m μ) x).symm⟩
    have hι : ∀ μ, (ι μ).toMorphism = Morphism.id (D.source.union T) := fun _ => rfl
    refine (LinearEquiv.eq_symm_apply _).1 ((W.glueIso Q.glueing _).injective
      (DFinsupp.ext fun μ => (bijective_map W (ι μ)).injective
        ((W.unionIso _ _).injective ?_)))
    refine Eq.trans ?_ (W.glueIso_sum_left D.glueing Q.glueing lT m ι hι Q.collapse_eq _ μ).symm
    rw [LinearEquiv.apply_symm_apply]
    refine (congrArg (fun v => W.unionIso (Labeled.mk D.source (D.glueing.label lT μ))
      (Labeled.mk T m) (W.map (ι μ) v)) (glueIso_glueTransport_apply I Q.glueing _ y μ)).trans ?_
    refine (congrArg (W.unionIso _ _)
      (hI.natural _ _ (ι μ) Q.hasRankLE_source Q.hasRankLE_source _).symm).trans ?_
    refine (hI.union (Labeled.mk D.source (D.glueing.label lT μ)) (Labeled.mk T m) hD hT _).trans ?_
    refine (congrArg _
      (V.glueIso_sum_left D.glueing Q.glueing lT m ι hι Q.collapse_eq y μ)).trans ?_
    rw [← LinearMap.comp_apply, ← LinearMap.comp_apply, ← TensorProduct.map_comp,
      ← TensorProduct.map_comp]
    congr 2
    refine LinearMap.ext fun v => ?_
    exact (glueIso_glueTransport_apply I D.glueing lT v μ).symm
  have hcomp : ∀ (U : BordismB.ModularFunctor Λ) (t), U.unionIso _ _ (U.map g t) =
      TensorProduct.map (U.map f).hom.hom LinearMap.id
        (U.unionIso (Labeled.mk Y l) (Labeled.mk T m) t) := fun U t => by
    rw [U.unionIso_map f (𝟙 (Labeled.mk T m)) g hg, U.map_id]
    rfl
  have hinj : Function.Injective (TensorProduct.map (W.map f).hom.hom
      (LinearMap.id : W.obj (Labeled.mk T m) →ₗ[ℂ] W.obj (Labeled.mk T m))) := by
    let e := LinearEquiv.ofBijective (W.map f).hom.hom (bijective_map W f)
    exact (TensorProduct.congr e (LinearEquiv.refl ℂ _)).injective
  refine hinj ((hcomp W _).symm.trans (hrhs.trans ((congrArg _ (hcomp V z)).trans ?_)))
  rw [← LinearMap.comp_apply, ← LinearMap.comp_apply, ← TensorProduct.map_comp,
    ← TensorProduct.map_comp]
  congr 2
  exact LinearMap.ext fun v => (map_cutTransport I D (hI.natural_self hD) f rfl v).symm

end SumCut

end FarTopology.ConformalBlocks
