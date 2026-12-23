import Canon.AlgebraicTopology.StableHomotopy.SuspensionSpectrum
import Canon.Lemmas.StableHomotopy.FundamentalLoops

/-!
# The sphere spectrum: `π_0` is not trivial, and `[S, X] ≃ π_0 X`

The loops `u ↦ [u, z]` in the spaces `S^n ∧ Z` of a suspension spectrum are compatible with
suspension.  For the sphere spectrum the loop `u ↦ [u, true]` collapses exactly the boundary of
the cube onto the Hausdorff space `S^n ∧ S⁰`, so these loops are a family of fundamental loops.
Hence `π_0` of the sphere spectrum is not trivial, the map from the sphere spectrum to the point
spectrum is not a weak equivalence, the two are not isomorphic in the homotopy category, and the
sphere spectrum corepresents `π_0` on the homotopy category (Freed–Hopkins, Example 6.3, `k = 0`).

## Main results

* `SequentialSpectrum.SmashSphere.mk_eq_mk_iff`: when two points of `I^n × Z` have the same class
  in `S^n ∧ Z`.
* `SequentialSpectrum.SmashSphere.loop`: the loop `u ↦ [u, z]` in `S^n ∧ Z`.
* `SequentialSpectrum.sphereLoop_not_homotopic_const`: the loop `u ↦ [u, true]` of the `n`-th space
  of the sphere spectrum, `n ≥ 1`, is not null-homotopic.
* `SequentialSpectrum.sphereFundamentalLoops`: the fundamental loops of the sphere spectrum.
* `SequentialSpectrum.sphereUnit_ne_one`: the fundamental class in `π_0` of the sphere spectrum is
  not trivial.
* `SequentialSpectrum.sphereHomotopyClassesEquiv`: the bijection `[S, X] ≃ π_0 X`, natural in `X`.
* `SequentialSpectrum.not_weakEquivalences_sphereSpectrum_pointSpectrum`: no map from the sphere
  spectrum to the point spectrum is a weak equivalence.
* `SequentialSpectrum.isEmpty_iso_sphereSpectrum_pointSpectrum`: the sphere spectrum and the point
  spectrum are not isomorphic in the homotopy category of spectra.
-/

universe u

open CategoryTheory Set Metric
open scoped unitInterval Topology

namespace SequentialSpectrum

section SmashSphere

variable {n : ℕ} {Z : Type u} [TopologicalSpace Z] {z₀ : Z}

omit [TopologicalSpace Z] in
/-- Two points of `I^n × Z` have the same class in `S^n ∧ Z` exactly when they are equal or both
are collapsed: each has its cube coordinate on the boundary or its `Z`-coordinate at the base
point. -/
theorem SmashSphere.mk_eq_mk_iff {u u' : Fin n → I} {z z' : Z} :
    (SmashSphere.mk u z : SmashSphere n Z z₀) = SmashSphere.mk u' z' ↔
      (u = u' ∧ z = z') ∨ ((u ∈ Cube.boundary (Fin n) ∨ z = z₀) ∧
        (u' ∈ Cube.boundary (Fin n) ∨ z' = z₀)) := by
  constructor
  · intro h
    rcases Quotient.exact h with e | e
    · exact Or.inl ⟨congrArg Prod.fst e, congrArg Prod.snd e⟩
    · exact Or.inr e
  · rintro (⟨rfl, rfl⟩ | e)
    · rfl
    · exact Quotient.sound (Or.inr e)

omit [TopologicalSpace Z] in
/-- A point of `I^n × Z` represents the base point of `S^n ∧ Z` exactly when its cube coordinate
lies on the boundary or its `Z`-coordinate is the base point. -/
theorem SmashSphere.mk_eq_base_iff {u : Fin n → I} {z : Z} :
    (SmashSphere.mk u z : SmashSphere n Z z₀) = SmashSphere.base n Z z₀ ↔
      u ∈ Cube.boundary (Fin n) ∨ z = z₀ := by
  constructor
  · intro h
    rcases SmashSphere.mk_eq_mk_iff.1 h with ⟨-, e⟩ | ⟨e, -⟩
    · exact Or.inr e
    · exact e
  · intro h
    exact SmashSphere.mk_eq_mk_iff.2 (Or.inr ⟨h, Or.inr rfl⟩)

omit [TopologicalSpace Z] in
/-- Every point of `S^n ∧ Z` is the class of a point of `I^n × Z`. -/
theorem SmashSphere.exists_mk_eq (x : SmashSphere n Z z₀) :
    ∃ (u : Fin n → I) (z : Z), SmashSphere.mk u z = x := by
  induction x using Quotient.inductionOn with
  | _ p => exact ⟨p.1, p.2, rfl⟩

variable (n z₀)

/-- The loop `u ↦ [u, z]` in `S^n ∧ Z` of a point `z` of `Z`. -/
def SmashSphere.loop (z : Z) :
    GenLoop (Fin n) (SmashSphere n Z z₀) (SmashSphere.base n Z z₀) :=
  ⟨⟨fun u => SmashSphere.mk u z,
      continuous_quotient_mk'.comp (continuous_id.prodMk continuous_const)⟩,
    fun _ hu => SmashSphere.mk_eq_base_iff.2 (Or.inl hu)⟩

@[simp]
theorem SmashSphere.loop_apply (z : Z) (v : Fin n → I) :
    SmashSphere.loop n z₀ z v = SmashSphere.mk v z :=
  rfl

/-- The suspension in the suspension spectrum of the loop `u ↦ [u, z]` of `S^n ∧ Z` is the loop
`u ↦ [u, z]` of `S^(n+1) ∧ Z`. -/
theorem suspendLoop_loop (z : Z) :
    (suspensionSpectrum Z z₀).suspendLoop n n (SmashSphere.loop n z₀ z) =
      SmashSphere.loop (n + 1) z₀ z :=
  GenLoop.ext _ _ fun y =>
    congrArg (fun v : Fin (n + 1) → I => (SmashSphere.mk v z : SmashSphere (n + 1) Z z₀))
      (Fin.cons_self_tail y)

end SmashSphere

section Sphere

open SphereCollapse

/-- The spaces `S^n ∧ S⁰`, `n ≥ 1`, of the sphere spectrum are Hausdorff: the collapse map of the
cube onto the round sphere induces a continuous injection of `S^n ∧ S⁰` into the round sphere. -/
theorem SmashSphere.t2Space_bool {n : ℕ} (hn : 0 < n) :
    T2Space (SmashSphere n (ULift.{u} Bool) ⟨false⟩) := by
  have : Nonempty (Fin n) := ⟨⟨0, hn⟩⟩
  let g : (Fin n → I) × ULift.{u} Bool → sphere (0 : EuclideanSpace ℝ (Fin (n + 1))) 1 :=
    fun p => if p.2.down = true then collapse n p.1 else northPole n
  have hg : Continuous g := by
    refine continuous_prod_of_discrete_right.2 fun b => ?_
    rcases b with ⟨_ | _⟩
    · exact continuous_const
    · exact (collapse n).1.continuous
  have hpole : ∀ u : Fin n → I, collapse n u = northPole n → u ∈ Cube.boundary (Fin n) := by
    intro u hu
    have h0 : collapse n (fun _ => 0) = northPole n := (collapse n).2 _ Cube.zero_mem_boundary
    rcases eq_of_collapse_eq (hu.trans h0.symm) with ⟨h, -⟩ | rfl
    · exact h
    · exact Cube.zero_mem_boundary
  have hgb : ∀ p : (Fin n → I) × ULift.{u} Bool,
      p ∈ smashSphereCollapsed n (ULift.{u} Bool) ⟨false⟩ → g p = northPole n := by
    rintro ⟨u, ⟨_ | _⟩⟩ hp
    · rfl
    · rcases hp with hu | hz
      · exact (collapse n).2 u hu
      · exact absurd (show true = false from congrArg ULift.down hz) (by decide)
  have hresp : ∀ p q : (Fin n → I) × ULift.{u} Bool,
      (smashSphereSetoid n (ULift.{u} Bool) ⟨false⟩) p q → g p = g q := by
    rintro p q (rfl | ⟨hp, hq⟩)
    · rfl
    · rw [hgb p hp, hgb q hq]
  refine T2Space.of_injective_continuous (f := Quotient.lift g hresp) ?_ (hg.quotient_lift hresp)
  intro x x' h
  induction x using Quotient.inductionOn with
  | _ p =>
    induction x' using Quotient.inductionOn with
    | _ q =>
      change g p = g q at h
      obtain ⟨u, ⟨b⟩⟩ := p
      obtain ⟨u', ⟨b'⟩⟩ := q
      cases b <;> cases b'
      · exact Quotient.sound (Or.inr ⟨Or.inr rfl, Or.inr rfl⟩)
      · exact Quotient.sound (Or.inr ⟨Or.inr rfl, Or.inl (hpole u' h.symm)⟩)
      · exact Quotient.sound (Or.inr ⟨Or.inl (hpole u h), Or.inr rfl⟩)
      · rcases eq_of_collapse_eq h with ⟨hu, hu'⟩ | rfl
        · exact Quotient.sound (Or.inr ⟨Or.inl hu, Or.inl hu'⟩)
        · rfl

/-- The fundamental loop of the `n`-th space `S^n ∧ S⁰` of the sphere spectrum: `u ↦ [u, true]`,
the collapse of the boundary of the cube. -/
def sphereLoop (n : ℕ) :
    GenLoop (Fin n) (sphereSpectrum.{u}.space n) (sphereSpectrum.{u}.base n) :=
  SmashSphere.loop (Z := ULift.{u} Bool) n ⟨false⟩ ⟨true⟩

@[simp]
theorem sphereLoop_apply (n : ℕ) (v : Fin n → I) :
    sphereLoop.{u} n v = (SmashSphere.mk v ⟨true⟩ : SmashSphere n (ULift.{u} Bool) ⟨false⟩) :=
  rfl

/-- The fundamental loop of the `n`-th space of the sphere spectrum, `n ≥ 1`, is onto. -/
theorem sphereLoop_surjective {n : ℕ} (hn : 0 < n) :
    Function.Surjective (sphereLoop.{u} n) := by
  have : Nonempty (Fin n) := ⟨⟨0, hn⟩⟩
  intro x
  obtain ⟨v, ⟨b⟩, rfl⟩ := SmashSphere.exists_mk_eq x
  cases b
  · refine ⟨fun _ => 0, ?_⟩
    rw [sphereLoop_apply]
    exact SmashSphere.mk_eq_mk_iff.2 (Or.inr ⟨Or.inl Cube.zero_mem_boundary, Or.inr rfl⟩)
  · exact ⟨v, rfl⟩

/-- The fundamental loop of the `n`-th space of the sphere spectrum identifies two points of the
cube only if both lie on the boundary. -/
theorem eq_of_sphereLoop_eq {n : ℕ} {v v' : Fin n → I}
    (h : sphereLoop.{u} n v = sphereLoop.{u} n v') :
    (v ∈ Cube.boundary (Fin n) ∧ v' ∈ Cube.boundary (Fin n)) ∨ v = v' := by
  have hne : (ULift.up true : ULift.{u} Bool) ≠ ULift.up false := fun e =>
    absurd (show true = false from congrArg ULift.down e) (by decide)
  rw [sphereLoop_apply, sphereLoop_apply] at h
  rcases SmashSphere.mk_eq_mk_iff.1 h with ⟨e, -⟩ | ⟨e, e'⟩
  · exact Or.inr e
  · exact Or.inl ⟨e.resolve_right hne, e'.resolve_right hne⟩

/-- The fundamental loop of the `n`-th space of the sphere spectrum, `n ≥ 1`, is not homotopic to
the constant loop. -/
theorem sphereLoop_not_homotopic_const {n : ℕ} (hn : 0 < n) :
    ¬ GenLoop.Homotopic (sphereLoop.{u} n) GenLoop.const := by
  have : T2Space (sphereSpectrum.{u}.space n) := SmashSphere.t2Space_bool hn
  exact GenLoop.not_homotopic_const_of_collapse hn (sphereLoop n) (sphereLoop_surjective hn)
    fun _ _ h => eq_of_sphereLoop_eq h

/-- The fundamental loops of the sphere spectrum: the loops `u ↦ [u, true]`, which present its
`n`-th space as the cube `I^n` with its boundary collapsed. -/
def sphereFundamentalLoops : FundamentalLoops sphereSpectrum.{u} where
  loop := sphereLoop
  suspendLoop_loop n := suspendLoop_loop (Z := ULift.{u} Bool) n ⟨false⟩ ⟨true⟩
  t2Space _ hn := SmashSphere.t2Space_bool hn
  surjective _ hn := sphereLoop_surjective hn
  eq_of_loop_eq _ _ _ h := eq_of_sphereLoop_eq h

/-- The fundamental class in `π_0` of the sphere spectrum: the class of the fundamental loop of
its second space. -/
noncomputable def sphereUnit : sphereSpectrum.{u}.homotopyGroup 0 :=
  sphereFundamentalLoops.unit

/-- The fundamental class in `π_0` of the sphere spectrum is not trivial. -/
theorem sphereUnit_ne_one : sphereUnit.{u} ≠ 1 :=
  sphereFundamentalLoops.unit_ne_one

/-- The group `π_0` of the sphere spectrum is not trivial. -/
instance : Nontrivial (sphereSpectrum.{u}.homotopyGroup 0) :=
  sphereFundamentalLoops.nontrivial_homotopyGroup

/-- The bijection `[S, X] ≃ π_0 X` for the sphere spectrum `S`: a morphism `φ` of the homotopy
category of spectra goes to the image of the fundamental class under `π_0 φ`. -/
noncomputable def sphereHomotopyClassesEquiv (X : SequentialSpectrum.{u}) :
    HomotopyClasses sphereSpectrum.{u} X ≃ X.homotopyGroup 0 :=
  sphereFundamentalLoops.homotopyClassesEquiv X

theorem sphereHomotopyClassesEquiv_apply {X : SequentialSpectrum.{u}}
    (φ : HomotopyClasses sphereSpectrum.{u} X) :
    sphereHomotopyClassesEquiv X φ = (hoHomotopyGroup 0).map φ sphereUnit :=
  sphereFundamentalLoops.homotopyClassesEquiv_apply φ

/-- The bijection `[S, X] ≃ π_0 X` sends the class of a map of spectra `g : S → X` to the image
of the fundamental class under `π_0 g`. -/
theorem sphereHomotopyClassesEquiv_map {X : SequentialSpectrum.{u}} (g : sphereSpectrum.{u} ⟶ X) :
    sphereHomotopyClassesEquiv X (toHomotopyCategory.map g) = g.homotopyGroupMap 0 sphereUnit :=
  sphereFundamentalLoops.homotopyClassesEquiv_map g

/-- The bijection `[S, X] ≃ π_0 X` is natural in `X`. -/
theorem sphereHomotopyClassesEquiv_comp {X Y : SequentialSpectrum.{u}}
    (φ : HomotopyClasses sphereSpectrum.{u} X) (f : X ⟶ Y) :
    sphereHomotopyClassesEquiv Y (φ ≫ toHomotopyCategory.map f) =
      f.homotopyGroupMap 0 (sphereHomotopyClassesEquiv X φ) :=
  sphereFundamentalLoops.homotopyClassesEquiv_comp φ f

/-- The identity of the sphere spectrum corresponds to the fundamental class. -/
theorem sphereHomotopyClassesEquiv_id :
    sphereHomotopyClassesEquiv sphereSpectrum.{u} (𝟙 _) = sphereUnit := by
  rw [sphereHomotopyClassesEquiv_apply]
  exact Functor.map_id_apply (hoHomotopyGroup 0) (toHomotopyCategory.obj sphereSpectrum.{u})
    sphereUnit

end Sphere

section Point

/-- The point spectrum: every space is one point. -/
def pointSpectrum : SequentialSpectrum.{u} where
  space _ := PUnit
  base _ := PUnit.unit
  structMap _ := ContinuousMap.const _ PUnit.unit
  structMap_zero _ _ := rfl
  structMap_one _ _ := rfl
  structMap_base _ _ := rfl

/-- The unique map from a spectrum to the point spectrum. -/
def toPointSpectrum (X : SequentialSpectrum.{u}) : X ⟶ pointSpectrum.{u} where
  app _ := ContinuousMap.const _ PUnit.unit
  app_base _ := rfl
  app_structMap _ _ _ := rfl

/-- The homotopy groups of the point spectrum are trivial. -/
instance (n : ℤ) : Subsingleton (pointSpectrum.{u}.homotopyGroup n) := by
  have h : ∀ z : pointSpectrum.{u}.homotopyGroup n, z = 1 := by
    intro z
    obtain ⟨j, x, rfl⟩ := exists_homotopyGroupOf n z
    have hx : x = 1 := by
      rw [HomotopyGroup.one_def]
      induction x using Quotient.inductionOn with
      | _ p => exact congrArg (Quotient.mk _) (GenLoop.ext _ _ fun _ => rfl)
    rw [hx, map_one]
  exact ⟨fun z w => (h z).trans (h w).symm⟩

/-- No map from the sphere spectrum to the point spectrum is a weak equivalence. -/
theorem not_weakEquivalences_sphereSpectrum_pointSpectrum
    (f : sphereSpectrum.{u} ⟶ pointSpectrum.{u}) : ¬ weakEquivalences f := fun h =>
  not_subsingleton (sphereSpectrum.{u}.homotopyGroup 0) (h 0).1.subsingleton

/-- The sphere spectrum and the point spectrum are not isomorphic in the homotopy category of
spectra. -/
theorem isEmpty_iso_sphereSpectrum_pointSpectrum :
    IsEmpty (toHomotopyCategory.obj sphereSpectrum.{u} ≅ toHomotopyCategory.obj pointSpectrum.{u}) :=
  ⟨fun e => not_subsingleton (sphereSpectrum.{u}.homotopyGroup 0)
    (homotopyGroupEquivOfIso e 0).subsingleton⟩

end Point

end SequentialSpectrum
