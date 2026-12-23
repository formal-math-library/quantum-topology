/-
Isotopies and bends of the sides with handles, read on based surfaces.
-/
import Canon.Lemmas.RefinedNotions.TurnedTwoHandle.Proofs.BendData
import Canon.Lemmas.FurtherProofs.FloerNaturality.ChainSteps.Proofs.StabilisationSystem
import Canon.Lemmas.FurtherProofs.FloerNaturality.Sides.Proofs.LowerLoops
import Canon.Lemmas.FurtherProofs.FloerNaturality.Sides.Proofs.MovedPairs

/-!
# Steps between sides with handles

The boundary of a side of a based manifold is a sphere or has handles. In a theory of bends the
sides with handles have pairs of handlebodies, and isotopies and bends give steps between the
objects of the pairs. The vertices of a Floer complex are read in this way, and then the steps are
naturality maps, in the three-sphere too.

## Main definitions

* `RefinedNotions.StepReading`: sides with handles and their steps, read in a theory of bends.
* `RefinedNotions.StepReading.IsStrong`: all circles that describe a bend give its step.
* `RefinedNotions.vertexSteps`: the vertices of the Floer complexes.

## Main results

* `RefinedNotions.isStrong_vertexSteps`: the vertices of positive genus are a strong reading.
-/

noncomputable section

open CategoryTheory Set Function Metric Canon FloerAnalysis HeegaardFloer StatementNotions
open FurtherTheory.FloerNaturality FurtherProofs.FloerNaturality BasedSurface
open scoped Manifold ContDiff Topology

universe u v w

namespace RefinedNotions

private abbrev E3 := EuclideanSpace ℝ (Fin 3)

/-- Sides of a based manifold, read in a theory of bends: isotopies act by their restrictions to the
boundaries, and bends by circles that bound discs in their balls. -/
structure StepReading (X : BasedThreeManifold) {C : Type u} [Category.{v} C]
    (T : BendTheory C) where
  /-- The records of the sides. -/
  Index : Type w
  /-- The side. -/
  side : Index → BasedSide X
  /-- The boundary of the side. -/
  surface : Index → BasedSurface
  /-- The inclusion of the boundary. -/
  incl (i : Index) : C(surface i, X.carrier)
  injective_incl (i : Index) : Injective (incl i)
  /-- The pair of handlebodies. -/
  pair (i : Index) : T.Pair (surface i)
  /-- The isomorphisms of composites of steps. -/
  IsStep {i j : Index} : (T.obj (pair i) ≅ T.obj (pair j)) → Prop
  isStep_refl (i : Index) : IsStep (Iso.refl (T.obj (pair i)))
  isStep_symm {i j : Index} {c : T.obj (pair i) ≅ T.obj (pair j)} : IsStep c → IsStep c.symm
  isStep_trans {i j k : Index} {c : T.obj (pair i) ≅ T.obj (pair j)}
    {c' : T.obj (pair j) ≅ T.obj (pair k)} : IsStep c → IsStep c' → IsStep (c ≪≫ c')
  exists_carry {i j : Index} {d : BasedDiffeomorphism X X} (hd : d.IsIsotopicToId)
    (h : d.toDiffeomorph '' (side i).carrier = (side j).carrier) :
    ∃ (g : Diffeo (surface i) (surface j)) (hg : T.move g (pair i) = pair j),
      (∀ x, incl j (g x) = d (incl i x)) ∧ IsStep (T.map g hg)
  exists_bend {i j : Index} {ψ : OpenPartialHomeomorph X.carrier E3}
    (hψ : IsBendIn ψ (side i).carrier (side j).carrier) (hw : X.basepoint ∉ ψ.source) :
    ∃ (K : Cut (surface j)) (e : K.Dual) (h : Diffeo (surface i) K.base)
      (hP : T.bend K e (T.move h (pair i)) = pair j),
      IsBendDatum ψ (side j).carrier (incl i) (incl j) e h ∧
      IsStep (T.map h rfl ≪≫ T.bendIso K e (T.move h (pair i)) ≪≫ eqToIso (congrArg T.obj hP))

/-- A reading is *strong* when all circles that describe a bend give a step. -/
def StepReading.IsStrong {X : BasedThreeManifold} {C : Type u} [Category.{v} C] {T : BendTheory C}
    (R : StepReading.{u, v, w} X T) : Prop :=
  ∀ {i j : R.Index} {ψ : OpenPartialHomeomorph X.carrier E3},
    IsBendIn ψ (R.side i).carrier (R.side j).carrier → X.basepoint ∉ ψ.source →
    ∀ {K : Cut (R.surface j)} {e : K.Dual} {h : Diffeo (R.surface i) K.base},
      IsBendDatum ψ (R.side j).carrier (R.incl i) (R.incl j) e h →
      ∃ hP : T.bend K e (T.move h (R.pair i)) = R.pair j, R.IsStep (T.map h rfl ≪≫
        T.bendIso K e (T.move h (R.pair i)) ≪≫ eqToIso (congrArg T.obj hP))

variable {X : BasedThreeManifold} {f : Flavour} {s : X.SpinClass} {n n' n'' : FloerVertex X f s}

/-- The isomorphisms of naturality maps. -/
def IsNaturalityIso (n n' : FloerVertex X f s) (b : vertexComplex n ≅ vertexComplex n') : Prop :=
  ∃ φ h, IsNaturalityMap n n' φ ∧
    b.hom = VariableComplex.homMk (C := vertexComplex n) (C' := vertexComplex n') φ h

namespace IsNaturalityIso

variable {b : vertexComplex n ≅ vertexComplex n'} {b' : vertexComplex n' ≅ vertexComplex n''}

variable (n) in
theorem refl : IsNaturalityIso n n (Iso.refl _) := ⟨_, .id, .refl n, rfl⟩

theorem symm (h : IsNaturalityIso n n' b) : IsNaturalityIso n' n b.symm := by
  obtain ⟨φ, hφ, hc, e⟩ := h
  obtain ⟨ψ, hψ, e'⟩ := exists_eq_homMk b.inv
  exact ⟨ψ, hψ, hc.symm ψ (isEquivariantHomotopyInverse_of_iso b e e'), e'⟩

theorem trans (h : IsNaturalityIso n n' b) (h' : IsNaturalityIso n' n'' b') :
    IsNaturalityIso n n'' (b ≪≫ b') := by
  obtain ⟨φ, hφ, hc, e⟩ := h
  obtain ⟨φ', hφ', hc', e'⟩ := h'
  refine ⟨φ' ∘ₗ φ, hφ'.comp hφ, hc.trans hc', ?_⟩
  rw [Iso.trans_hom, e, e']
  rfl

end IsNaturalityIso

variable {M : ModelTheory bodyPairs (VariableComplex.{0, 0} (ZMod 2))} (R : ComplexReading f s M)

/-- The isomorphism is read as that of a naturality map. -/
def IsVertexStep (i j : Σ n : FloerVertex X f s, VertexReading n)
    (c : M.toBendTheory.obj i.2.pair ≅ M.toBendTheory.obj j.2.pair) : Prop :=
  ∃ b, IsNaturalityIso i.1 j.1 b ∧
    b.hom ≫ R.homAll j.2.isDiagramPair = R.homAll i.2.isDiagramPair ≫ c.hom

/-- **Vertices over one side** are joined by naturality maps that are read as the identity. -/
theorem exists_isNaturalityIso_homAll {F : BasedSurface} {P : BodyPair F}
    {d : n.diagram.Surface ≃ₘ^∞⟮𝓘(ℝ, ℂ), 𝓡 2⟯ F} {d' : n'.diagram.Surface ≃ₘ^∞⟮𝓘(ℝ, ℂ), 𝓡 2⟯ F}
    (h : IsDiagramPair s n.diagram d P) (h' : IsDiagramPair s n'.diagram d' P)
    (hd : n'.diagram.inclusion ∘ d'.symm = n.diagram.inclusion ∘ d.symm)
    (hl : n.diagram.lowerBody = n'.diagram.lowerBody) :
    ∃ b, IsNaturalityIso n n' b ∧ b.hom ≫ R.homAll h' = R.homAll h := by
  obtain ⟨φ, ψ, hφ, hψ⟩ := areSurfaceLinked_of_lowerBody_eq h.genus_pos hl
  exact ⟨VariableComplex.isoMk hψ, ⟨φ, _, hφ.isNaturalityMap, rfl⟩,
    R.surface_hom hφ hψ.1 (h.map (M.chart F)) (h'.map (M.chart F))
      (congrArg (· ∘ (M.chart F).symm) hd)⟩

variable {R} (hne : ∀ n : FloerVertex X f s, (n.diagram.spinGenerators s).Nonempty)
include hne

/-- **Isotopies** are read as their restrictions. -/
theorem exists_isVertexStep_carry {i j : Σ n : FloerVertex X f s, VertexReading n}
    {δ : BasedDiffeomorphism X X} (hδ : δ.IsIsotopicToId)
    (h : δ.toDiffeomorph '' i.1.side.carrier = j.1.side.carrier) :
    ∃ (g : Diffeo i.2.surface j.2.surface) (hg : BodyPair.move g i.2.pair = j.2.pair),
      (∀ x, j.2.incl (g x) = δ (i.2.incl x)) ∧ IsVertexStep R i j (M.toBendTheory.map g hg) := by
  have hs := pushesForward_of_isIsotopicToId hδ s
  have hl : δ.toDiffeomorph '' i.1.diagram.lowerBody = j.1.diagram.lowerBody := by
    rw [← closure_side, ← closure_side, ← h]
    exact δ.toDiffeomorph.toHomeomorph.image_closure _
  have hb : j.1.diagram.inclusion j.1.diagram.basepoint =
      δ (i.1.diagram.inclusion i.1.diagram.basepoint) := by
    rw [j.1.inclusion_basepoint, i.1.inclusion_basepoint]
    exact δ.map_basepoint.symm
  obtain ⟨g, hg⟩ := i.2.isDiagramPair.exists_diffeo j.2.isDiagramPair hl hb
  have hm := i.2.isDiagramPair.move_eq j.2.isDiagramPair (hne _) (hne _) hs hl hb hg
  have h1 : IsDiagramPair s i.1.diagram _ j.2.pair := hm ▸ i.2.isDiagramPair.map g
  obtain ⟨b, hb, hb'⟩ := exists_isNaturalityIso_homAll R (n := i.1.push δ hs) (n' := j.1)
    (h1.carried hs) j.2.isDiagramPair (funext fun y => by
      have h2 := hg (g.symm y)
      rwa [show g (g.symm y) = y from g.toDiffeomorph.apply_symm_apply y] at h2) hl
  have hp : IsNaturalityIso i.1 (i.1.push δ hs) (pushComplex i.1 hs) := by
    obtain ⟨k, hk⟩ := i.1.isImage_push hs
    have h2 := isEquivariantChainMap_matchingMap (m := i.1.push δ hs) hs hk
    exact ⟨_, h2, .diffeomorphism δ hδ k hk _ h2.homotopic,
      (congrArg Iso.hom (pushComplex_eq hs)).trans (tautologicalIso_hom hs hk)⟩
  refine ⟨g, hm, hg, pushComplex i.1 hs ≪≫ b, hp.trans hb, ?_⟩
  rw [Iso.trans_hom, Category.assoc, hb', R.homAll_map g i.2.isDiagramPair hm h1]
  exact R.push_hom hs (h1.map (M.chart _)) ((h1.carried hs).map (M.chart _))

/-- **Bends** are read as those of circles in their balls. -/
theorem exists_isVertexStep_bend {i j : Σ n : FloerVertex X f s, VertexReading n}
    {ψ : OpenPartialHomeomorph X.carrier E3} (hψ : IsBendIn ψ i.1.side.carrier j.1.side.carrier)
    (hw : X.basepoint ∉ ψ.source) :
    ∃ (K : Cut j.2.surface) (e : K.Dual) (h : Diffeo i.2.surface K.base)
      (hP : BodyPair.bend K e (BodyPair.move h i.2.pair) = j.2.pair),
      IsBendDatum ψ j.1.side.carrier i.2.incl j.2.incl e h ∧
      IsVertexStep R i j (M.toBendTheory.map h rfl ≪≫
        M.toBendTheory.bendIso K e (M.toBendTheory.move h i.2.pair) ≪≫
          eqToIso (congrArg M.toBendTheory.obj hP)) := by
  obtain ⟨n, n', m, hn, hn', hm⟩ := exists_isPlacedIso_of_bend (f := f) (s := s) hψ hw
  have hid := BasedDiffeomorphism.pushesForward_id (X := X) s
  obtain ⟨K, e, h, hP, d, d', hd, hd', hK, he, hh, h₁, h₂, h₃⟩ := exists_placedBend R hne i.2 j.2 hψ
    hm hid (fun _ _ => .of_forall fun _ => rfl) hn (BasedSide.ext (hn' ▸ image_id _))
  obtain ⟨b, hb, hb'⟩ := exists_isNaturalityIso_homAll R i.2.isDiagramPair hd h₁
    (lowerBody_eq_of_side_eq hn.symm)
  obtain ⟨b', hb₁, hb₁'⟩ := exists_isNaturalityIso_homAll R hd' j.2.isDiagramPair h₂.symm
    (lowerBody_eq_of_side_eq hn')
  refine ⟨K, e, h, hP, ⟨hK, he, hh⟩, b ≪≫ m ≪≫ b', hb.trans (.trans ?_ hb₁), ?_⟩
  · obtain ⟨K, ε, J', φ, h, hsa, hgen, hlong, ⟨hg, hε, k, hp, -⟩, hφ, e⟩ := hm
    exact ⟨φ, h, .stabilisation K hsa hgen ε J' ⟨hg, hε, k, hp⟩ hlong φ hφ, e⟩
  · rw [Iso.trans_hom, Iso.trans_hom, Category.assoc, Category.assoc, hb₁', h₃, ← Category.assoc,
      hb']

/-- All circles that describe a bend give the same isomorphism between the pairs of two vertices. -/
theorem exists_bendIso_eq_of_vertexReading (R : ComplexReading f s M) (H : HasSurfaceSystem f s)
    (hT : M.toBendTheory.TowersAgree) {U V : BasedSide X} (hUV : U ≠ V)
    {u : VertexReading (vertexOver f s U)} {v : VertexReading (vertexOver f s V)}
    {ψ : OpenPartialHomeomorph X.carrier E3} (hψ : IsBendIn ψ U.carrier V.carrier)
    (hw : X.basepoint ∉ ψ.source) {K K' : Cut v.surface} {e : K.Dual} {e' : K'.Dual}
    {h : Diffeo u.surface K.base} {h' : Diffeo u.surface K'.base}
    (D : IsBendDatum ψ V.carrier u.incl v.incl e h)
    (D' : IsBendDatum ψ V.carrier u.incl v.incl e' h')
    (hP : BodyPair.bend K e (BodyPair.move h u.pair) = v.pair) :
    ∃ hP' : BodyPair.bend K' e' (BodyPair.move h' u.pair) = v.pair,
      M.toBendTheory.map h rfl ≪≫ M.toBendTheory.bendIso K e (M.toBendTheory.move h u.pair) ≪≫
          eqToIso (congrArg M.toBendTheory.obj hP) =
        M.toBendTheory.map h' rfl ≪≫
          M.toBendTheory.bendIso K' e' (M.toBendTheory.move h' u.pair) ≪≫
            eqToIso (congrArg M.toBendTheory.obj hP') := by
  classical
  obtain ⟨r, rfl, rfl⟩ : ∃ r : ∀ W, VertexReading (vertexOver f s W), r U = u ∧ r V = v :=
    ⟨update (update (fun W => (nonempty_vertexReading (H.genus_pos _) (hne _)).some) V v) U u,
      update_self .., (update_of_ne hUV.symm ..).trans (update_self ..)⟩
  exact IsBendDatum.exists_bendIso_eq (R := R.sideReading H hne r) hT hψ hw D D' hP

variable (R) in
/-- **The vertices of the Floer complexes**, read in a theory of bends. -/
def vertexSteps : StepReading X M.toBendTheory where
  Index := Σ n : FloerVertex X f s, VertexReading n
  side i := i.1.side
  surface i := i.2.surface
  incl i := i.2.incl
  injective_incl i := i.2.isSmoothEmbedding_incl.isEmbedding.injective
  pair i := i.2.pair
  IsStep {i j} := IsVertexStep R i j
  isStep_refl i := ⟨Iso.refl _, .refl _, by simp⟩
  isStep_symm := fun ⟨b, hb, h⟩ => ⟨b.symm, hb.symm, by
    rw [Iso.symm_hom, Iso.inv_comp_eq, reassoc_of% h, Iso.symm_hom, Iso.hom_inv_id,
      Category.comp_id]⟩
  isStep_trans := fun ⟨b, hb, h⟩ ⟨b', hb', h'⟩ => ⟨b ≪≫ b', hb.trans hb', by
    rw [Iso.trans_hom, Category.assoc, h', reassoc_of% h, Iso.trans_hom]⟩
  exists_carry := exists_isVertexStep_carry hne
  exists_bend := exists_isVertexStep_bend hne

omit hne in
/-- Vertices over one side have readings on one surface. -/
theorem exists_vertexReading_incl_eq (v : VertexReading n)
    (hs : (n.diagram.spinGenerators s).Nonempty) (h : n'.side = n.side) :
    ∃ (d : n'.diagram.Surface ≃ₘ^∞⟮𝓘(ℝ, ℂ), 𝓡 2⟯ v.surface)
      (hd : IsDiagramPair s n'.diagram d v.pair),
      VertexReading.incl ⟨v.surface, d, v.pair, hd⟩ = v.incl := by
  have hl := lowerBody_eq_of_side_eq h
  obtain ⟨d, hd⟩ := v.isDiagramPair.exists_reading hl
  exact ⟨d, v.isDiagramPair.of_lowerBody_eq hs hl
    (n'.inclusion_basepoint.trans n.inclusion_basepoint.symm) hd, ContinuousMap.ext (congrFun hd)⟩

/-- **The vertices are a strong reading** when all of them have positive genus and towers agree. -/
theorem isStrong_vertexSteps (H : HasSurfaceSystem f s) (hT : M.toBendTheory.TowersAgree) :
    (vertexSteps R hne).IsStrong := by
  intro i j ψ hψ hw K e h (D : IsBendDatum ψ j.1.side.carrier i.2.incl j.2.incl e h)
  obtain ⟨K', e', h', hP, D', hc⟩ := exists_isVertexStep_bend (R := R) hne hψ hw
  have hij : i.1.side ≠ j.1.side := fun hij => by
    obtain ⟨g, -, -, -⟩ := exists_isVertexStep_carry (R := R) hne
      (BasedDiffeomorphism.isIsotopicToId_id X) ((image_id _).trans (congrArg _ hij))
    obtain ⟨m, f, k, -⟩ := M.exists_isChart K' e'
    have := M.eq_of_diffeo (f.symm.trans (g.symm.trans (h'.trans k)))
    omega
  obtain ⟨d, hd, hu⟩ := exists_vertexReading_incl_eq i.2 (hne _) (side_vertexOver i.1.side)
  obtain ⟨d', hd', hv⟩ := exists_vertexReading_incl_eq j.2 (hne _) (side_vertexOver j.1.side)
  obtain ⟨hP', e⟩ := exists_bendIso_eq_of_vertexReading hne R H hT hij
    (u := ⟨_, d, _, hd⟩) (v := ⟨_, d', _, hd'⟩) hψ hw (hu.symm ▸ hv.symm ▸ D')
    (hu.symm ▸ hv.symm ▸ D) hP
  exact ⟨hP', e ▸ hc⟩

end RefinedNotions

end
