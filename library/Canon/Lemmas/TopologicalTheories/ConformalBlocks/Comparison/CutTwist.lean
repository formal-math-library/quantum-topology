/-
Mapping classes glued from a cut surface, and the components of a cut.
-/
import Canon.Lemmas.TopologicalTheories.ConformalBlocks.Comparison.TorusFrames
import Canon.Lemmas.TopologicalTheories.ConformalBlocks.Comparison.UnitLabel

/-!
# Mapping classes glued along a cut

A mapping class glued from the cut surface of a cut commutes with the transported map of the cut,
and acts on each component of the cut as the mapping class it is glued from.  For a twist, glued
from a turn of a disc round the first new point, that is a scalar of the label.

## Main results

* `FarTopology.ConformalBlocks.cutComponent`: the component of a label along a cut.
* `FarTopology.ConformalBlocks.cutTransport_conjHom`: glued classes commute with transport.
* `FarTopology.ConformalBlocks.TwistFrame.exists_cutComponent_eq_smul`: the twist along a cut is
  a scalar on each component.
-/

noncomputable section

open CategoryTheory BordismB BordismB.MarkedSurface
open ModularFunctor (LabelSet)
open scoped TensorProduct DirectSum Manifold ContDiff

namespace FarTopology.ConformalBlocks

variable {Λ : Type} [LabelSet Λ] [Finite Λ]

/-- The morphism of a diffeomorphism which fixes the marked points. -/
def fixHom {S : MarkedSurface} (e : Morphism.MarkedDiffeo S S) (he : ∀ x : S.points, e.1 x = x)
    (l : S.points → Λ) : Labeled.mk S l ⟶ Labeled.mk S l :=
  ⟨⟨Quot.mk _ e, 0⟩,
    Morphism.preservesLabels_of_mk e rfl fun x => congrArg l (Subtype.ext (he x))⟩

omit [LabelSet Λ] [Finite Λ] in
/-- Its isotopy class and integer. -/
theorem fixHom_toMorphism {S : MarkedSurface} (e : Morphism.MarkedDiffeo S S)
    (he : ∀ x : S.points, e.1 x = x) (l : S.points → Λ) :
    (fixHom e he l).toMorphism = ⟨Quot.mk _ e, 0⟩ :=
  rfl

/-- A class glued from one which fixes the marked points fixes them. -/
theorem apply_eq_self_of_isGluedMorphism {S S' : MarkedSurface} {p q : S.points}
    {c : Module.RaySpace (TangentSpace (𝓡 2) (p : S.surface.carrier)) →
      Module.RaySpace (TangentSpace (𝓡 2) (q : S.surface.carrier))}
    {G : S.Glueing p q c S'} {e : Morphism.MarkedDiffeo S S} {e' : Morphism.MarkedDiffeo S' S'}
    (hg : G.IsGluedMorphism G ⟨Quot.mk _ e, 0⟩ ⟨Quot.mk _ e', 0⟩)
    (he : ∀ x : S.points, e.1 x = x) (y : S'.points) : e'.1 y = y := by
  obtain ⟨-, h, h', hh, hh', -, -, hoff⟩ := hg
  rw [← (Morphism.mk_eq_mk_iff.1 hh').apply_eq y.2]
  obtain ⟨hy, hyS⟩ := (G.mem_points_iff y).1 y.2
  refine G.bijOn_collapse.injOn
    ((G.mem_points_iff _).1 ((h'.2.apply_mem_points_iff y).2 y.2)).1 hy ?_
  rw [hoff y hy, (Morphism.mk_eq_mk_iff.1 hh).apply_eq hyS]
  exact he ⟨_, hyS⟩

/-- The identity beside a map fixing the marked points fixes them. -/
theorem sum_apply_eq_self {R T : MarkedSurface} {e : Morphism.MarkedDiffeo T T}
    (he : ∀ x : T.points, e.1 x = x) (x : (R.union T).points) :
    ((idDiffeo R).sum e).1 x = x := by
  rcases x with ⟨a | b, h⟩
  · rfl
  · exact congrArg Sum.inr (he ⟨b, Finset.inr_mem_disjSum.1 h⟩)

omit [Finite Λ] in
/-- The labels which a glueing beside another surface gives. -/
theorem label_sumLabels_right {R S S' : MarkedSurface} {p q : S.points}
    {c : Module.RaySpace (TangentSpace (𝓡 2) (p : S.surface.carrier)) →
      Module.RaySpace (TangentSpace (𝓡 2) (q : S.surface.carrier))}
    {c' : Module.RaySpace (TangentSpace (𝓡 2) (R.sumInr S p : (R.union S).surface.carrier)) →
      Module.RaySpace (TangentSpace (𝓡 2) (R.sumInr S q : (R.union S).surface.carrier))}
    (G : S.Glueing p q c S')
    (G' : (R.union S).Glueing (R.sumInr S p) (R.sumInr S q) c' (R.union S'))
    (hG : ∀ y, G'.collapse y = Sum.map id G.collapse y) (a : R.points → Λ) (l : S'.points → Λ)
    (μ : Λ) : G'.label (sumLabels a l) μ = sumLabels a (G.label l μ) := by
  funext x
  rcases x with ⟨x | x, h⟩
  · let x' : R.points := ⟨x, Finset.inl_mem_disjSum.1 h⟩
    change G'.label (sumLabels a l) μ (R.sumInl S x') = a x'
    rw [G'.label_collapse _ μ (R.sumInl S' x') (R.sumInl S x') (hG _)]
    rfl
  · let x' : S.points := ⟨x, Finset.inr_mem_disjSum.1 h⟩
    change G'.label (sumLabels a l) μ (R.sumInr S x') = G.label l μ x'
    by_cases h1 : x' = p
    · rw [h1, G'.label_left, G.label_left]
    by_cases h2 : x' = q
    · rw [h2, G'.label_right, G.label_right]
    obtain ⟨y, hy, -⟩ := G.existsUnique_collapse_eq x' h1 h2
    rw [G.label_collapse l μ y x' hy, G'.label_collapse _ μ (R.sumInr S' y) (R.sumInr S x')
      ((hG _).trans (congrArg Sum.inr hy))]
    rfl

/-- The morphism back along a diffeomorphism. -/
def backHom {X T : MarkedSurface} (d : Morphism.MarkedDiffeo X T) (l : X.points → Λ) :
    Labeled.mk T (pushLabel d l) ⟶ Labeled.mk X l :=
  ⟨(pushHom d l 0).toMorphism.inv, Morphism.preservesLabels_inv (pushHom d l 0).preservesLabels⟩

/-- A class fixing the marked points of the target of `d`, seen on its source. -/
def conjHom {X T : MarkedSurface} (d : Morphism.MarkedDiffeo X T)
    (e : Morphism.MarkedDiffeo T T) (he : ∀ x : T.points, e.1 x = x) (l : X.points → Λ) :
    Labeled.mk X l ⟶ Labeled.mk X l :=
  (pushHom d l 0 ≫ fixHom e he (pushLabel d l)) ≫ backHom d l

omit [LabelSet Λ] [Finite Λ] in
/-- Its isotopy class. -/
theorem conjHom_isotopyClass {X T : MarkedSurface} (d : Morphism.MarkedDiffeo X T)
    (e : Morphism.MarkedDiffeo T T) (he : ∀ x : T.points, e.1 x = x) (l : X.points → Λ) :
    (conjHom d e he l).toMorphism.isotopyClass = Quot.mk _ (conjDiffeo d e) :=
  rfl

variable {V W : BordismB.ModularFunctor Λ} {I : ∀ A : Labeled Λ, V.obj A →ₗ[ℂ] W.obj A}

/-- The class seen on the target again. -/
theorem map_pushHom_conjHom (U : BordismB.ModularFunctor Λ) {X T : MarkedSurface}
    (d : Morphism.MarkedDiffeo X T) (e : Morphism.MarkedDiffeo T T)
    (he : ∀ x : T.points, e.1 x = x) (l : X.points → Λ) (x : U.obj (Labeled.mk X l)) :
    U.map (pushHom d l 0) (U.map (conjHom d e he l) x) =
      U.map (fixHom e he _) (U.map (pushHom d l 0) x) := by
  have h : backHom d l ≫ pushHom d l 0 = 𝟙 _ := Labeled.Hom.ext (Morphism.comp_inv _)
  rw [← map_comp_apply, conjHom, Category.assoc, h, Category.comp_id, map_comp_apply]

/-- Transport along a cut is natural in equal labellings. -/
theorem cutTransport_idHom {X : MarkedSurface} (D : SurfaceCut X) {l l' : X.points → Λ}
    (h : l = l') (x : V.obj (Labeled.mk X l)) :
    cutTransport V W I D l' (V.map (idHom h) x) = W.map (idHom h) (cutTransport V W I D l x) := by
  subst h
  have h1 : (idHom rfl : Labeled.mk X l ⟶ Labeled.mk X l) = 𝟙 _ := rfl
  rw [h1, V.map_id, W.map_id]
  rfl

/-- Glued classes commute with the transported map of the cut. -/
theorem cutTransport_conjHom (hI : IsComparisonOn V W (HasRankLE 0) I) {X : MarkedSurface}
    (D : SurfaceCut X) (hD : HasRankLE 0 D.source) {lower : Morphism.MarkedDiffeo D.source D.source}
    {upper : Morphism.MarkedDiffeo D.target D.target}
    (hg : D.glueing.IsGluedMorphism D.glueing ⟨Quot.mk _ lower, 0⟩ ⟨Quot.mk _ upper, 0⟩)
    (hu : ∀ x : D.target.points, upper.1 x = x) (l : X.points → Λ)
    (x : V.obj (Labeled.mk X l)) :
    cutTransport V W I D l (V.map (conjHom D.diffeo upper hu l) x) =
      W.map (conjHom D.diffeo upper hu l) (cutTransport V W I D l x) := by
  have hn := hI.natural_self hD
  refine (bijective_map W (pushHom D.diffeo l 0)).injective ?_
  rw [map_cutTransport I D hn _ rfl, map_pushHom_conjHom, map_pushHom_conjHom,
    map_cutTransport I D hn _ rfl,
    glueTransport_natural I D.glueing D.glueing (fixHom upper hu _) ⟨Quot.mk _ lower, 0⟩ hg hn]

/-- The component of a label along a cut. -/
def cutComponent (V : BordismB.ModularFunctor Λ) {X : MarkedSurface} (D : SurfaceCut X)
    (l : X.points → Λ) (μ : Λ) :
    V.obj (Labeled.mk X l) →ₗ[ℂ]
      V.obj (Labeled.mk D.source (D.glueing.label (pushLabel D.diffeo l) μ)) :=
  DirectSum.component ℂ Λ
      (fun μ => V.obj (Labeled.mk D.source (D.glueing.label (pushLabel D.diffeo l) μ))) μ ∘ₗ
    (V.glueIso D.glueing (pushLabel D.diffeo l)).toLinearMap ∘ₗ
      (V.map (pushHom D.diffeo l 0)).hom.hom

/-- The components decide a vector. -/
theorem cutComponent_ext {X : MarkedSurface} {D : SurfaceCut X} {l : X.points → Λ}
    {x y : V.obj (Labeled.mk X l)} (h : ∀ μ, cutComponent V D l μ x = cutComponent V D l μ y) :
    x = y :=
  (bijective_map V (pushHom D.diffeo l 0)).injective
    ((V.glueIso D.glueing _).injective (DFinsupp.ext h))

/-- A glued class acts on a component as the class it is glued from. -/
theorem cutComponent_conjHom {X : MarkedSurface} (D : SurfaceCut X)
    {lower : Morphism.MarkedDiffeo D.source D.source}
    {upper : Morphism.MarkedDiffeo D.target D.target}
    (hg : D.glueing.IsGluedMorphism D.glueing ⟨Quot.mk _ lower, 0⟩ ⟨Quot.mk _ upper, 0⟩)
    (hl : ∀ x : D.source.points, lower.1 x = x) (hu : ∀ x : D.target.points, upper.1 x = x)
    (l : X.points → Λ) (μ : Λ) (x : V.obj (Labeled.mk X l)) :
    cutComponent V D l μ (V.map (conjHom D.diffeo upper hu l) x) =
      V.map (fixHom lower hl _) (cutComponent V D l μ x) := by
  change V.glueIso D.glueing _
    (V.map (pushHom D.diffeo l 0) (V.map (conjHom D.diffeo upper hu l) x)) μ = _
  rw [map_pushHom_conjHom]
  exact V.glueIso_map D.glueing D.glueing _ _ (fixHom upper hu _) (fun ν => fixHom lower hl _)
    (fun _ => hg) _ μ

/-- A space of dimension one has a vector and a functional taking the value one on it, and
every tensor with it is a multiple of that vector. -/
theorem exists_line {M : Type*} [AddCommGroup M] [Module ℂ M] [FiniteDimensional ℂ M]
    (h : Module.finrank ℂ M = 1) :
    ∃ (v : M) (coord : M →ₗ[ℂ] ℂ), coord v = 1 ∧ ∀ w, w = coord w • v := by
  let e : M ≃ₗ[ℂ] ℂ := LinearEquiv.ofFinrankEq M ℂ (h.trans (Module.finrank_self ℂ).symm)
  refine ⟨e.symm 1, e.toLinearMap, e.apply_symm_apply 1, fun w => e.injective ?_⟩
  simp

namespace TwistFrame

variable {Y : MarkedSurface} {A B : SurfaceCut Y}

/-- The twist of the first cut fixes the marked points of its target. -/
theorem upperA_apply (T : TwistFrame A B) (x : A.target.points) : T.upperA.1 x = x :=
  apply_eq_self_of_isGluedMorphism T.isGluedA T.lowerA_apply x

/-- The turn of the disc fixes the marked points. -/
theorem sum_turn_apply (T : TwistFrame A B) (x : (T.rest.union (standardSphere 2)).points) :
    ((idDiffeo T.rest).sum T.turn).1 x = x :=
  sum_apply_eq_self (fun z => by
    obtain ⟨j, rfl⟩ := (standardNumbering 2).surjective z
    exact T.turn_apply j) x

/-- The twist of the second cut fixes the marked points of its source. -/
theorem lowerB_apply (T : TwistFrame A B) (x : B.source.points) : T.lowerB.1 x = x :=
  apply_eq_self_of_isGluedMorphism T.isGluedTurn T.sum_turn_apply x

/-- The twist of the second cut fixes the marked points of its target. -/
theorem upperB_apply (T : TwistFrame A B) (x : B.target.points) : T.upperB.1 x = x :=
  apply_eq_self_of_isGluedMorphism T.isGluedB T.lowerB_apply x

/-- The twist of the second cut is a scalar of the label on each component. -/
theorem exists_cutComponent_eq_smul (T : TwistFrame A B) (l : Y.points → Λ) :
    ∃ θ : Λ → ℂ, ∀ μ (x : V.obj (Labeled.mk Y l)),
      cutComponent V B l μ (V.map (conjHom B.diffeo T.upperB T.upperB_apply l) x) =
        θ μ • cutComponent V B l μ x := by
  suffices h : ∀ μ, ∃ θ : ℂ, ∀ (x : V.obj (Labeled.mk Y l)),
      cutComponent V B l μ (V.map (conjHom B.diffeo T.upperB T.upperB_apply l) x) =
        θ • cutComponent V B l μ x by
    choose θ hθ using h
    exact ⟨θ, hθ⟩
  intro μ
  set lB := B.glueing.label (pushLabel B.diffeo l) μ
  let lD : (standardSphere 2).points → Λ := (standardLabeled ![LabelSet.dual μ, μ]).label
  have hdim : Module.finrank ℂ (V.obj (Labeled.mk (standardSphere 2) lD)) = 1 :=
    (finrank_annulus lD).1 (by simp [lD, standardLabeled_label])
  have hturn : ∀ z : (standardSphere 2).points, T.turn.1 z = z := fun z => by
    obtain ⟨j, rfl⟩ := (standardNumbering 2).surjective z
    exact T.turn_apply j
  obtain ⟨v, coord, hcoord_v, hcoord⟩ := exists_line hdim
  refine ⟨coord (V.map (fixHom T.turn hturn lD) v), fun x => ?_⟩
  have hθ : ∀ w, V.map (fixHom T.turn hturn lD) w =
      coord (V.map (fixHom T.turn hturn lD) v) • w := fun w => by
    conv_lhs => rw [hcoord w]
    refine ((V.map (fixHom T.turn hturn lD)).hom.hom.map_smul (coord w) v).trans ?_
    refine (congrArg (coord w • ·) (hcoord _)).trans ?_
    refine (smul_comm (coord w) _ v).trans ?_
    rw [← hcoord w]
    rfl
  generalize coord (V.map (fixHom T.turn hturn lD) v) = θ at hθ ⊢
  rw [cutComponent_conjHom B T.isGluedB T.lowerB_apply]
  generalize cutComponent V B l μ x = w
  refine (V.glueIso T.disc lB).injective (DFinsupp.ext fun ν => ?_)
  rw [map_smul, DirectSum.smul_apply,
    V.glueIso_map T.disc T.disc lB lB (fixHom T.lowerB T.lowerB_apply lB)
      (fun ν => fixHom ((idDiffeo T.rest).sum T.turn) T.sum_turn_apply _)
      (fun _ => T.isGluedTurn)]
  generalize V.glueIso T.disc lB w ν = u
  have h1 : T.disc.label lB ν (T.rest.sumInr (standardSphere 2) (standardNumbering 2 1)) = μ :=
    (T.disc.label_collapse lB ν B.fst _ T.collapse_fst).trans (B.glueing.label_left _ _)
  have h0 : T.disc.label lB ν (T.rest.sumInr (standardSphere 2) (standardNumbering 2 0)) =
      LabelSet.dual ν := T.disc.label_right _ _
  have hsplit : ∀ m, T.disc.label lB ν = m → ∀ u : V.obj (Labeled.mk _ m),
      V.map (fixHom ((idDiffeo T.rest).sum T.turn) T.sum_turn_apply m) u = θ • u := by
    intro m hm
    subst hm
    rw [← sumLabels_restrict (T.disc.label lB ν)]
    set a := fun z => T.disc.label lB ν (T.rest.sumInl (standardSphere 2) z)
    set d := fun z => T.disc.label lB ν (T.rest.sumInr (standardSphere 2) z) with hd
    intro u
    refine (V.unionIso (Labeled.mk T.rest a) (Labeled.mk (standardSphere 2) d)).injective ?_
    refine Eq.trans ?_
      ((V.unionIso (Labeled.mk T.rest a) (Labeled.mk (standardSphere 2) d)).map_smul θ u).symm
    refine (V.unionIso_map (𝟙 (Labeled.mk T.rest a)) (fixHom T.turn hturn d)
      (fixHom ((idDiffeo T.rest).sum T.turn) T.sum_turn_apply _ :
        (Labeled.mk T.rest a).sum (Labeled.mk (standardSphere 2) d) ⟶
          (Labeled.mk T.rest a).sum (Labeled.mk (standardSphere 2) d)) rfl u).trans ?_
    generalize V.unionIso (Labeled.mk T.rest a) (Labeled.mk (standardSphere 2) d) u = t
    by_cases hν : ν = μ
    · have hdD : d = lD := by
        funext z
        obtain ⟨j, rfl⟩ := (standardNumbering 2).surjective z
        revert j
        refine Fin.forall_fin_two.2 ⟨?_, ?_⟩
        · exact (h0.trans (congrArg LabelSet.dual hν)).trans
            (standardLabeled_label ![LabelSet.dual μ, μ] 0).symm
        · exact h1.trans (standardLabeled_label ![LabelSet.dual μ, μ] 1).symm
      have hθd : ∀ d', d' = lD → ∀ s, V.map (fixHom T.turn hturn d') s = θ • s := by
        rintro d' rfl
        exact hθ
      induction t using TensorProduct.induction_on with
      | zero => simp
      | tmul r s =>
        rw [TensorProduct.map_tmul, show (V.map (fixHom T.turn hturn d)).hom.hom s = θ • s from
          hθd d hdD s, V.map_id, TensorProduct.tmul_smul]
        rfl
      | add r s hr hs => simp only [map_add, hr, hs, smul_add]
    · have : Subsingleton (V.obj (Labeled.mk (standardSphere 2) d)) :=
        Module.finrank_zero_iff.1 ((finrank_annulus d).2 fun h => hν (by
          rw [hd] at h
          simp only [h0, h1] at h
          rw [← LabelSet.dual_dual ν, h, LabelSet.dual_dual]))
      induction t using TensorProduct.induction_on with
      | zero => simp
      | tmul r s => simp [Subsingleton.elim s 0]
      | add r s hr hs => simp only [map_add, hr, hs, smul_add]
  exact hsplit _ rfl u

end TwistFrame

end FarTopology.ConformalBlocks
