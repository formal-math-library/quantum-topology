import Canon.Other.Proofs.FiniteType.HomologySphere.FramedSurgery
import Canon.Other.Proofs.Lemmas.Manifold.FlatTorus.FirstCohomology
import Canon.Other.Proofs.Lemmas.Manifold.Loop.CycleClass
import Canon.Other.Proofs.Lemmas.Manifold.Surgery.FramedSurgerySublink

/-!
# The values of classes on the meridians and longitudes of tubes

Finitely many disjoint open tubes in a space put a torus into the complement of their cores, one
for each tube, and a first real cohomology class of the complement has a value on the meridian and
one on the longitude of each. Classes of the whole space have none on the meridians, and surgery
along the tubes exchanges the two.

## Main definitions

* `Canon.coresExterior`: the complement of the cores;
* `Canon.IsEmbeddedTubeFamily.values`: the values on the meridians and on the longitudes.

## Main results

* `Canon.IsEmbeddedTubeFamily.values_map_subtypeInclusion`: classes of the space vanish on
  meridians;
* `Canon.IsFramedSurgeryGluing.values_map_exteriorMap`: surgery exchanges the values.
-/

noncomputable section

open Set Topology
open scoped Manifold ContDiff

namespace Canon

variable {ι : Type*} {Z Z' : Type} [TopologicalSpace Z] [TopologicalSpace Z']

/-- The complement of the cores of a family of tubes. -/
abbrev coresExterior {Z : Type} (τ : ι → Circle × ℂ → Z) : Set Z := (⋃ i, coreCircle (τ i))ᶜ

/-- A family of open tubes with disjoint images. -/
structure IsEmbeddedTubeFamily (τ : ι → Circle × ℂ → Z) : Prop where
  /-- Each map is an open embedding. -/
  isOpenEmbedding : ∀ i, IsOpenEmbedding (τ i)
  /-- The images are disjoint. -/
  disjoint : Pairwise fun i j => Disjoint (range (τ i)) (range (τ j))

namespace IsEmbeddedTubeFamily

variable {τ : ι → Circle × ℂ → Z} {τ' : ι → Circle × ℂ → Z'} (hτ : IsEmbeddedTubeFamily τ)
  (hτ' : IsEmbeddedTubeFamily τ')

include hτ in
/-- A point of a tube is off the cores just when it is off its own core. -/
theorem mem_coresExterior_iff {i : ι} {p : Circle × ℂ} :
    τ i p ∈ coresExterior τ ↔ p.2 ≠ 0 := by
  refine ⟨fun h h0 => h (mem_iUnion.2 ⟨i, p.1, congrArg (τ i) (Prod.ext rfl h0.symm)⟩),
    fun h hc => ?_⟩
  obtain ⟨j, z, hz⟩ := mem_iUnion.1 hc
  obtain rfl : j = i := by
    by_contra hji
    exact disjoint_left.1 (hτ.disjoint hji) ⟨(z, 0), rfl⟩ ⟨p, hz.symm⟩
  exact h (congrArg Prod.snd ((hτ.isOpenEmbedding j).injective hz)).symm

include hτ in
/-- The complement of finitely many cores is open. -/
theorem isOpen_coresExterior [T2Space Z] [Finite ι] : IsOpen (coresExterior τ) :=
  (isCompact_iUnion fun i => isCompact_range
    ((hτ.isOpenEmbedding i).continuous.comp (by fun_prop))).isClosed.isOpen_compl

/-- The torus about a core at distance one, the meridian coordinate first. -/
def torus (i : ι) : C(FlatTorus.Space 2, coresExterior τ) :=
  ⟨fun p => ⟨τ i (AddCircle.toCircle (p 1), (AddCircle.toCircle (p 0) : ℂ)),
      hτ.mem_coresExterior_iff.2 (Circle.coe_ne_zero _)⟩, by
    have := (hτ.isOpenEmbedding i).continuous
    have := AddCircle.continuous_toCircle (T := (1 : ℝ))
    fun_prop⟩

theorem coe_torus_apply (i : ι) (p : FlatTorus.Space 2) :
    (hτ.torus i p : Z) = τ i (AddCircle.toCircle (p 1), (AddCircle.toCircle (p 0) : ℂ)) := rfl

/-- The class of the meridian of one tube, off all the cores. -/
def meridianClass (i : ι) : singularHomology 1 (coresExterior τ) :=
  singularHomologyMap 1 (hτ.torus i) (FlatTorus.straightClass (Pi.single 0 1))

/-- The class of the longitude of one tube, off all the cores. -/
def longitudeClass (i : ι) : singularHomology 1 (coresExterior τ) :=
  singularHomologyMap 1 (hτ.torus i) (FlatTorus.straightClass (Pi.single 1 1))

/-- The values of a class of the complement of the cores on the meridians and on the longitudes. -/
def values : RealFirstCohomology (coresExterior τ) →ₗ[ℝ] (ι → ℝ) × (ι → ℝ) where
  toFun u := (fun i => u (hτ.meridianClass i), fun i => u (hτ.longitudeClass i))
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

@[simp] theorem values_apply_fst (u : RealFirstCohomology (coresExterior τ)) (i : ι) :
    (hτ.values u).1 i = u (hτ.meridianClass i) := rfl

@[simp] theorem values_apply_snd (u : RealFirstCohomology (coresExterior τ)) (i : ι) :
    (hτ.values u).2 i = u (hτ.longitudeClass i) := rfl

/-- The loop of a meridian class runs once round the core in the disc over `1`. -/
theorem coe_torus_straightLoop_zero (i : ι) (t : unitInterval) :
    (hτ.torus i (FlatTorus.straightLoop (Pi.single 0 1) t) : Z) =
      τ i (1, (AddCircle.toCircle ((t : ℝ) : UnitAddCircle) : ℂ)) := by
  show τ i (AddCircle.toCircle
      ((((t : ℝ) * ((Pi.single 0 1 : Fin 2 → ℤ) 1 : ℤ) : ℝ)) : UnitAddCircle), (AddCircle.toCircle
      ((((t : ℝ) * ((Pi.single 0 1 : Fin 2 → ℤ) 0 : ℤ) : ℝ)) : UnitAddCircle) : ℂ)) = _
  simp

/-- A map of the exteriors that respects the tori respects the values. -/
theorem values_map (g : C(coresExterior τ, coresExterior τ'))
    (hg : ∀ i p, g (hτ.torus i p) = hτ'.torus i p) (u : RealFirstCohomology (coresExterior τ')) :
    hτ.values (RealFirstCohomology.map g u) = hτ'.values u := by
  have e : ∀ i (x : singularHomology 1 (FlatTorus.Space 2)),
      singularHomologyMap 1 g (singularHomologyMap 1 (hτ.torus i) x) =
        singularHomologyMap 1 (hτ'.torus i) x := fun i x => by
    rw [← singularHomologyMap_comp,
      show g.comp (hτ.torus i) = hτ'.torus i from ContinuousMap.ext (hg i)]
  exact Prod.ext (funext fun i => congrArg u (e i _)) (funext fun i => congrArg u (e i _))

/-- The meridian bounds a disc of its tube in the whole space. -/
theorem map_subtypeInclusion_meridianClass (i : ι) :
    singularHomologyMap 1 (subtypeInclusion (coresExterior τ)) (hτ.meridianClass i) = 0 := by
  rw [meridianClass, ← singularHomologyMap_comp]
  show singularHomologyMap 1 _ (loopCycleClass (FlatTorus.straightLoop _)) = 0
  rw [singularHomologyMap_loopCycleClass, ← loopCycleClass_refl
    (((subtypeInclusion (coresExterior τ)).comp (hτ.torus i)) FlatTorus.origin)]
  refine loopCycleClass_homotopic ⟨{
    toFun := fun q => τ i (1, (q.1 : ℂ) + (1 - (q.1 : ℂ)) *
      (AddCircle.toCircle (((q.2 : ℝ)) : UnitAddCircle) : ℂ))
    continuous_toFun := ?_
    map_zero_left := fun t => ?_
    map_one_left := fun t => ?_
    prop' := fun s t ht => ?_ }⟩
  · have := (hτ.isOpenEmbedding i).continuous
    have := AddCircle.continuous_toCircle (T := (1 : ℝ))
    have := AddCircle.continuous_mk' (1 : ℝ)
    fun_prop
  · exact (congrArg (τ i) (by simp)).trans (hτ.coe_torus_straightLoop_zero i t).symm
  · simp [subtypeInclusion, coe_torus_apply, FlatTorus.origin]
  · have h0 : AddCircle.toCircle (((t : ℝ)) : UnitAddCircle) = 1 := by
      rcases ht with rfl | rfl
      · simp
      · show AddCircle.toCircle (((1 : ℝ)) : UnitAddCircle) = 1
        rw [AddCircle.coe_period, AddCircle.toCircle_zero]
    exact (congrArg (τ i) (by simp [h0])).trans (hτ.coe_torus_straightLoop_zero i t).symm

/-- A class of the whole space has no values on the meridians. -/
theorem values_map_subtypeInclusion (u : RealFirstCohomology Z) :
    (hτ.values (RealFirstCohomology.map (subtypeInclusion (coresExterior τ)) u)).1 = 0 :=
  funext fun i => (congrArg u (hτ.map_subtypeInclusion_meridianClass i)).trans (map_zero u)

end IsEmbeddedTubeFamily

section Surgery

variable {E H : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace H] {J : ModelWithCorners ℝ E H} [ChartedSpace H Z] [IsManifold J ∞ Z]
  {E' H' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E'] [FiniteDimensional ℝ E']
  [TopologicalSpace H'] {J' : ModelWithCorners ℝ E' H'} [ChartedSpace H' Z'] [IsManifold J' ∞ Z']
  {o : ManifoldOrientation J Z} {o' : ManifoldOrientation J' Z'}
  {τ : ι → Circle × ℂ → Z} {σ : ι → Circle × ℂ → Z'} {ψ : Z → Z'}

/-- The tubes of a framed link form a tube system. -/
theorem IsFramedLinkTubes.isEmbeddedTubeFamily (h : IsFramedLinkTubes o τ) :
    IsEmbeddedTubeFamily τ :=
  ⟨fun i => (h.tube i).isOpenEmbedding, h.disjoint⟩

namespace IsFramedSurgeryGluing

variable (g : IsFramedSurgeryGluing o o' τ σ ψ)
include g

/-- Off its core a new tube is the image of the old one. -/
theorem newTube_eq_map (i : ι) {p : Circle × ℂ} (hp : p.2 ≠ 0) :
    σ i p = ψ (τ i (exchangeCircles p)) := by
  have hp' : (exchangeCircles p).2 ≠ 0 := exchangeCircles_snd_ne_zero hp
  exact (congrArg (σ i) (exchangeCircles_exchangeCircles hp).symm).trans
    (g.gluing i _ _ hp').symm

/-- The new tubes of a surgery form a tube system. -/
theorem isEmbeddedTubeFamily_newTube : IsEmbeddedTubeFamily σ := by
  refine ⟨g.newTube_isOpenEmbedding, fun i j hij => disjoint_left.2 ?_⟩
  rintro _ ⟨p, rfl⟩ ⟨q, hq⟩
  have hpunct : ∀ k (r : Circle × ℂ), r.2 ≠ 0 → σ k r ∈ coresExterior σ := fun k r hr => by
    rw [g.newTube_eq_map k hr, coresExterior, ← g.image_compl]
    exact mem_image_of_mem ψ (g.link.isEmbeddedTubeFamily.mem_coresExterior_iff.2
      (exchangeCircles_snd_ne_zero hr))
  by_cases hp : p.2 = 0
  · have hm : σ i p ∈ coreCircle (σ i) := ⟨p.1, congrArg (σ i) (Prod.ext rfl hp.symm)⟩
    by_cases hq0 : q.2 = 0
    · exact disjoint_left.1 (g.newTube_disjoint hij) hm
        ⟨q.1, (congrArg (σ j) (show (q.1, (0 : ℂ)) = q from Prod.ext rfl hq0.symm)).trans hq⟩
    · exact hpunct j q hq0 (hq ▸ mem_iUnion.2 ⟨i, hm⟩)
  · by_cases hq0 : q.2 = 0
    · exact hpunct i p hp (mem_iUnion.2
        ⟨j, q.1, (congrArg (σ j) (show (q.1, (0 : ℂ)) = q from Prod.ext rfl hq0.symm)).trans hq⟩)
    · rw [g.newTube_eq_map i hp, g.newTube_eq_map j hq0] at hq
      have he := g.injOn (g.link.isEmbeddedTubeFamily.mem_coresExterior_iff.2
        (exchangeCircles_snd_ne_zero hq0)) (g.link.isEmbeddedTubeFamily.mem_coresExterior_iff.2
        (exchangeCircles_snd_ne_zero hp)) hq
      exact disjoint_left.1 (g.link.disjoint hij) ⟨_, rfl⟩ ⟨_, he⟩

/-- The identification of the exteriors of a surgery. -/
def exteriorMap : C(coresExterior τ, coresExterior σ) :=
  ⟨fun p => ⟨ψ p, g.image_compl.le (mem_image_of_mem ψ p.2)⟩,
    (continuousOn_iff_continuous_domRestrict.1 g.contMDiffOn.continuousOn).subtype_mk _⟩

/-- The identification of the exteriors carries the tori to the tori, exchanging coordinates. -/
theorem exteriorMap_torus (i : ι) (p : FlatTorus.Space 2) :
    g.exteriorMap (g.link.isEmbeddedTubeFamily.torus i p) =
      g.isEmbeddedTubeFamily_newTube.torus i fun j => p j.rev := by
  refine Subtype.ext ((g.gluing i _ _ (Circle.coe_ne_zero _)).trans ?_)
  show σ i _ = σ i (AddCircle.toCircle (p (1 : Fin 2).rev),
    (AddCircle.toCircle (p (0 : Fin 2).rev) : ℂ))
  simp [exchangeCircles, Circle.exp_arg, Circle.norm_coe]

/-- Surgery exchanges the values on meridians and longitudes. -/
theorem values_map_exteriorMap (u : RealFirstCohomology (coresExterior σ)) :
    g.link.isEmbeddedTubeFamily.values (RealFirstCohomology.map g.exteriorMap u) =
      (g.isEmbeddedTubeFamily_newTube.values u).swap := by
  let r : C(FlatTorus.Space 2, FlatTorus.Space 2) := ⟨fun p j => p j.rev, by fun_prop⟩
  have hr : ∀ k : Fin 2, singularHomologyMap 1 r (FlatTorus.straightClass (Pi.single k 1)) =
      FlatTorus.straightClass (Pi.single k.rev 1) := fun k => by
    show singularHomologyMap 1 r (loopCycleClass _) = loopCycleClass _
    rw [singularHomologyMap_loopCycleClass]
    refine congrArg loopCycleClass (Path.ext (funext fun t => funext fun j => ?_))
    fin_cases j <;> fin_cases k <;> rfl
  have e : ∀ i (k : Fin 2), singularHomologyMap 1 g.exteriorMap
      (singularHomologyMap 1 (g.link.isEmbeddedTubeFamily.torus i)
        (FlatTorus.straightClass (Pi.single k 1))) =
      singularHomologyMap 1 (g.isEmbeddedTubeFamily_newTube.torus i)
        (FlatTorus.straightClass (Pi.single k.rev 1)) := fun i k => by
    rw [← singularHomologyMap_comp, ← hr, ← singularHomologyMap_comp,
      show g.exteriorMap.comp (g.link.isEmbeddedTubeFamily.torus i) =
        (g.isEmbeddedTubeFamily_newTube.torus i).comp r from
          ContinuousMap.ext (g.exteriorMap_torus i)]
  exact Prod.ext (funext fun i => congrArg u (e i 0)) (funext fun i => congrArg u (e i 1))

end IsFramedSurgeryGluing

end Surgery

end Canon

end
