/-
Prespectra whose spaces have the topologies induced from their loop spaces.
-/
import Canon.Lemmas.Spectrum.LoopColimit
import Mathlib.Order.FixedPoints

/-!
# Prespectra with induced topologies

The spaces of a prespectrum `E` have a finest family of coarser topologies for which all adjoint
structure maps `E V → Ω^{W − V} (E W)` are inducing.  With these topologies, `E` is the
prespectrum `E.saturation`.  A map of `E` to a spectrum is also continuous for them.

## Main definitions and results

* `CoordinateFree.Prespectrum.saturation`: the prespectrum with the new topologies.
* `CoordinateFree.Prespectrum.isInducing_saturation`: its adjoint structure maps are inducing.
* `CoordinateFree.Prespectrum.continuous_re_iff`: maps to spectra are continuous.
* `CoordinateFree.Prespectrum.isClosed_saturation`: a way to find closed sets.
-/

universe u

open CategoryTheory OnePoint Topology Set

noncomputable section

/-- A set is closed for the finest coarser topology if it is so for both topologies. -/
theorem isClosed_sup_iff {X : Type*} {t₁ t₂ : TopologicalSpace X} {s : Set X} :
    IsClosed[t₁ ⊔ t₂] s ↔ IsClosed[t₁] s ∧ IsClosed[t₂] s := by
  rw [← @isOpen_compl_iff _ _ (t₁ ⊔ t₂), ← @isOpen_compl_iff _ _ t₁, ← @isOpen_compl_iff _ _ t₂]
  exact isOpen_sup

namespace CoordinateFree.Prespectrum

variable {U : Type u} [NormedAddCommGroup U] [InnerProductSpace ℝ U] {A : IndexingSet U}
  (E : Prespectrum.{u, u} A)

/-- Families of topologies on the spaces of a prespectrum. -/
def Topologies : Type u := ∀ V : A, TopologicalSpace (E.space V)

instance : CompleteLattice E.Topologies :=
  inferInstanceAs (CompleteLattice (∀ V : A, TopologicalSpace (E.space V)))

variable (t : E.Topologies)

/-- The points of `E V`, with the finest topology that is coarser than that of `E V` and than
`t V`. -/
def Re (_ : E.Topologies) (V : A) : Type u := E.space V

instance (V : A) : TopologicalSpace (E.Re t V) := E.topologicalSpace V ⊔ t V

/-- The identity of `E V`, as a map to the space with the coarser topology. -/
def toRe (V : A) : C(E.space V, E.Re t V) :=
  ⟨id, continuous_id_iff_le.2 (le_sup_left : _ ≤ E.topologicalSpace V ⊔ t V)⟩

/-- The identity, as a map to a coarser topology. -/
def reMap {t t' : E.Topologies} (h : t ≤ t') (V : A) : C(E.Re t V, E.Re t' V) :=
  ⟨id, continuous_id_iff_le.2 (sup_le_sup_left (h V) _)⟩

/-- Loops on `E W` for the coarser topology. -/
abbrev ReLoop (V : Submodule ℝ U) (W : A) : Type u :=
  ContinuousMap.BasedMap (∞ : OnePoint ↥(W.1 ⊓ Vᗮ)) (E.toRe t W (E.base W))

/-- The adjoint structure map, with values in loops for the coarser topology. -/
def loops {V W : A} (h : V.1 ≤ W.1) (x : E.space V) : E.ReLoop t V.1 W :=
  ContinuousMap.BasedMap.postcomp (y := E.base W) (E.toRe t W) rfl (E.adjoint V W h x)

/-- The coarsening of the topologies in one step. -/
def step : E.Topologies →o E.Topologies where
  toFun t V := E.topologicalSpace V ⊔ ⨆ W : Above A V.1, .induced (E.loops t W.2) inferInstance
  monotone' t t' h V := by
    refine sup_le_sup_left (iSup_mono fun W => ?_) _
    let j : C(E.ReLoop t V.1 W.1, E.ReLoop t' V.1 W.1) :=
      ContinuousMap.BasedMap.postcomp (E.reMap h W.1) rfl
    have e : E.loops t' W.2 = j ∘ E.loops t W.2 := rfl
    rw [e, ← induced_compose]
    exact induced_mono (continuous_iff_le_induced.1 j.continuous)

/-- The adjoint structure maps are continuous for the coarser topologies. -/
def IsStable : Prop :=
  ∀ ⦃V W : A⦄ (h : V.1 ≤ W.1), Continuous fun x : E.Re t V => E.loops t h x

/-- A map is continuous for the coarser topology if it is so for the given ones. -/
theorem continuous_re_iff {Z : Type*} [TopologicalSpace Z] {V : A} {f : E.Re t V → Z} :
    Continuous f ↔ Continuous (fun x : E.space V => f x) ∧
      Continuous[t V, _] fun x : E.space V => f x :=
  continuous_sup_dom (t₁ := E.topologicalSpace V) (t₂ := t V) (f := fun x : E.space V => f x)

theorem isClosed_re_iff {V : A} {C : Set (E.space V)} :
    IsClosed (E.toRe t V '' C) ↔ IsClosed C ∧ IsClosed[t V] C := by
  change IsClosed[E.topologicalSpace V ⊔ t V] (id '' C) ↔ _
  rw [image_id]
  exact isClosed_sup_iff

theorem continuous_loops {V W : A} (h : V.1 ≤ W.1) : Continuous (E.loops t h) :=
  (ContinuousMap.continuous _).comp (E.adjoint V W h).continuous

variable {E t}

theorem isStable_sSup {S : Set E.Topologies} (hS : ∀ t ∈ S, E.IsStable t) :
    E.IsStable (sSup S) := by
  intro V W h
  refine (E.continuous_re_iff _).2 ⟨E.continuous_loops _ h, ?_⟩
  have e : (sSup S) V = ⨆ t : S, t.1 V := sSup_apply
  rw [e]
  refine continuous_iSup_dom.2 fun t => ?_
  let j : C(E.ReLoop t.1 V.1 W, E.ReLoop (sSup S) V.1 W) :=
    ContinuousMap.BasedMap.postcomp (E.reMap (le_sSup t.2) W) rfl
  exact ((E.continuous_re_iff _).1 (j.continuous.comp (hS t t.2 h))).2

/-- The prespectrum with the coarser topologies. -/
def IsStable.prespectrum (ht : E.IsStable t) : Prespectrum.{u, u} A where
  space := E.Re t
  base V := E.toRe t V (E.base V)
  structureMap V W h := ⟨fun p => E.toRe t W (E.structureMap V W h p),
    ContinuousMap.continuous_uncurry_of_continuous
      ⟨fun x : E.Re t V => (E.loops t h x).1, continuous_subtype_val.comp (ht h)⟩⟩
  structureMap_base := E.structureMap_base
  structureMap_infty := E.structureMap_infty
  structureMap_self := E.structureMap_self
  structureMap_trans := E.structureMap_trans

/-- The points of `E W`, with the topology induced from the loops on `E Y`. -/
def Coarse (_ : E.Topologies) {W Y : A} (_ : W.1 ≤ Y.1) : Type u := E.space W

instance {W Y : A} (h : W.1 ≤ Y.1) : TopologicalSpace (E.Coarse t h) :=
  .induced (E.loops t h) inferInstance

theorem IsStable.step (ht : E.IsStable t) : E.IsStable (E.step t) := by
  intro V W h
  refine (E.continuous_re_iff _).2 ⟨E.continuous_loops _ h, continuous_sup_dom.2
    ⟨E.continuous_loops _ h, continuous_iSup_dom.2 fun X => ?_⟩⟩
  obtain ⟨Y, hY⟩ := exists_above X.1 W
  let G := ht.prespectrum
  let q : C(E.Coarse t Y.2, E.ReLoop t W.1 Y.1) := ⟨E.loops t Y.2, continuous_induced_dom⟩
  let r : C(E.Re t W, E.Coarse t Y.2) := ⟨id, continuous_induced_rng.2 (ht Y.2)⟩
  let s : C(E.Coarse t Y.2, E.Re (E.step t) W) := ⟨id, continuous_id_iff_le.2 <|
    (le_iSup (fun Y : Above A W.1 =>
      TopologicalSpace.induced (E.loops t Y.2) inferInstance) Y).trans
      (le_sup_right.trans le_sup_right)⟩
  let f (x : E.space V) :
      ContinuousMap.BasedMap (∞ : OnePoint ↥(W.1 ⊓ V.1ᗮ)) (r (E.toRe t W (E.base W))) :=
    ContinuousMap.BasedMap.postcomp r rfl (E.loops t h x)
  have hq : q (r (E.toRe t W (E.base W))) = G.constLoop W.1 Y.1 := G.adjoint_base W Y.1 Y.2
  have key (x : E.space V) : ContinuousMap.BasedMap.postcomp q hq (f x) =
      G.cut h Y (G.push X (Y.restrict h) hY (E.loops t X.2 x)) := by
    have e : G.push X (Y.restrict h) hY (E.loops t X.2 x) = E.loops t (Y.restrict h).2 x :=
      G.push_adjoint X (Y.restrict h) hY x
    rw [e]
    exact Subtype.ext (ContinuousMap.ext fun a => Subtype.ext (ContinuousMap.ext fun b =>
      E.structureMap_join V W Y.1 h Y.2 x a b))
  have hf : Continuous fun x : E.Coarse t X.2 => f x := by
    refine (ContinuousMap.BasedMap.isInducing_postcomp hq ⟨rfl⟩).continuous_iff.2 ?_
    exact ((G.cut h Y).continuous.comp ((G.push X (Y.restrict h) hY).continuous.comp
      continuous_induced_dom)).congr fun x => (key x).symm
  exact (ContinuousMap.BasedMap.postcomp s rfl).continuous.comp hf

/-- Sets that are closed for the topology induced from the loops at a higher level are so for the
one at a lower level. -/
theorem IsStable.isClosed_induced (ht : E.IsStable t) {V W Y : A} (h : V.1 ≤ W.1) (h' : W.1 ≤ Y.1)
    {C : Set (E.space V)} (hC : IsClosed[.induced (E.loops t (h.trans h')) inferInstance] C) :
    IsClosed[.induced (E.loops t h) inferInstance] C := by
  obtain ⟨T, hT, rfl⟩ := isClosed_induced_iff.1 hC
  refine isClosed_induced_iff.2 ⟨ht.prespectrum.push ⟨W, h⟩ ⟨Y, h.trans h'⟩ h' ⁻¹' T,
    hT.preimage (ContinuousMap.continuous _), ?_⟩
  ext x
  exact (congrArg (· ∈ T) (ht.prespectrum.push_adjoint ⟨W, h⟩ ⟨Y, h.trans h'⟩ h' x)).to_iff

variable (E)

theorem isStable_lfp : E.IsStable E.step.lfp :=
  E.step.lfp_induction (fun _ ht _ => ht.step) fun _ => isStable_sSup

/-- The prespectrum `E` with the finest coarser topologies for which the adjoint structure maps are
inducing. -/
def saturation : Prespectrum.{u, u} A := E.isStable_lfp.prespectrum

theorem isInducing_saturation (V W : A) (h : V.1 ≤ W.1) :
    IsInducing (E.saturation.adjointStructureMap V W h) := by
  refine ⟨le_antisymm (continuous_iff_le_induced.1 (E.isStable_lfp h)) ?_⟩
  have e : E.step E.step.lfp V = E.step.lfp V := congrFun E.step.map_lfp V
  exact (le_iSup (fun X : Above A V.1 =>
    TopologicalSpace.induced (E.loops E.step.lfp X.2) inferInstance) ⟨W, h⟩).trans
      (le_sup_right.trans (e.le.trans le_sup_right))

/-- The map to the prespectrum with the coarser topologies. -/
def toSaturation : E ⟶ E.saturation where
  map := E.toRe _
  map_base _ := rfl
  map_structureMap _ _ _ _ := rfl

variable {E}

/-- A map to a prespectrum with inducing adjoint structure maps is continuous for the coarser
topologies. -/
def saturationDesc {Z : Prespectrum.{u, u} A}
    (hZ : ∀ V W h, IsInducing (Z.adjointStructureMap V W h)) (g : E ⟶ Z) : E.saturation ⟶ Z where
  map V := ⟨fun x : E.space V => g.map V x, by
    let t : E.Topologies := fun V => .induced (g.map V) inferInstance
    have hE (V : A) : E.topologicalSpace V ≤ t V := continuous_iff_le_induced.1 (g.map V).continuous
    let r (V : A) : C(E.Re t V, Z.space V) := ⟨g.map V, (E.continuous_re_iff t).2
      ⟨(g.map V).continuous, continuous_induced_dom⟩⟩
    have ht : E.step t ≤ t := fun V => sup_le (hE V) <| iSup_le fun X => by
      have hc : Continuous fun x : E.Coarse t X.2 => g.map V x :=
        (hZ V X.1 X.2).continuous_iff.2 <|
          ((ContinuousMap.BasedMap.postcomp (r X.1) (g.map_base X.1)).continuous.comp
            continuous_induced_dom).congr fun x => Subtype.ext <| ContinuousMap.ext fun a =>
              g.map_structureMap V X.1 X.2 (x, a)
      exact continuous_iff_le_induced.1 hc
    exact (E.continuous_re_iff _).2 ⟨(g.map V).continuous,
      continuous_iff_le_induced.2 (E.step.lfp_le ht V)⟩⟩
  map_base := g.map_base
  map_structureMap := g.map_structureMap

@[reassoc (attr := simp)]
theorem toSaturation_desc {Z : Prespectrum.{u, u} A}
    (hZ : ∀ V W h, IsInducing (Z.adjointStructureMap V W h)) (g : E ⟶ Z) :
    E.toSaturation ≫ saturationDesc hZ g = g := rfl

/-- Sets are closed for the coarser topologies if they are closed in `E` and if, for all coarser
topologies in which they are closed, they are closed for the topologies induced from the loop
spaces. -/
theorem isClosed_saturation {𝒞 : ∀ V : A, Set (Set (E.space V))}
    (h₀ : ∀ V, ∀ C ∈ 𝒞 V, IsClosed C)
    (h₁ : ∀ t : E.Topologies, E.IsStable t →
      (∀ V, ∀ C ∈ 𝒞 V, IsClosed (E.toRe t V '' C)) →
      ∀ {V W : A} (h : V.1 ≤ W.1), ∀ C ∈ 𝒞 V, IsClosed[.induced (E.loops t h) inferInstance] C)
    {V : A} {C : Set (E.space V)} (hC : C ∈ 𝒞 V) : IsClosed (E.toSaturation.map V '' C) := by
  have key : E.IsStable E.step.lfp ∧
      ∀ V, ∀ C ∈ 𝒞 V, IsClosed (E.toRe E.step.lfp V '' C) := by
    refine E.step.lfp_induction (p := fun t => E.IsStable t ∧
      ∀ V, ∀ C ∈ 𝒞 V, IsClosed (E.toRe t V '' C)) (fun t ht _ => ⟨ht.1.step, fun V C hC => ?_⟩)
      fun S hS => ⟨isStable_sSup fun t ht => (hS t ht).1, fun V C hC => ?_⟩
    · exact (E.isClosed_re_iff _).2 ⟨h₀ V C hC, isClosed_sup_iff.2 ⟨h₀ V C hC,
        isClosed_iSup_iff.2 fun X => h₁ t ht.1 ht.2 X.2 C hC⟩⟩
    · have e : (sSup S) V = ⨆ t : S, t.1 V := sSup_apply
      refine (E.isClosed_re_iff _).2 ⟨h₀ V C hC, ?_⟩
      rw [e]
      exact isClosed_iSup_iff.2 fun t => ((E.isClosed_re_iff _).1 ((hS t t.2).2 V C hC)).2
  exact key.2 V C hC

end CoordinateFree.Prespectrum
