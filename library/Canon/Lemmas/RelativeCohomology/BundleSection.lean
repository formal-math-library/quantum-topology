/-
The zero section of a vector bundle and the cohomology of the total space.
-/
import Canon.Lemmas.RelativeCohomology.LineBundle

/-!
# The zero section and the cohomology of the total space

The fibrewise scalar multiplication of a real vector bundle is continuous on the total space, so
the total space deforms onto the zero section: the projection `π : E → B` and the zero section
`s : B → E` induce inverse isomorphisms between the cohomology of `B` and that of `E`.

* `Bundle.zeroSectionMap`: the zero section as a continuous map.
* `Bundle.continuous_fiberSMul`: the fibrewise scalar multiplication is continuous.
* `Bundle.map_projection_map_zeroSectionMap`: `π^* s^* c = c` for every class `c` of `E`.
* `Bundle.map_zeroSectionMap_map_projection`: `s^* π^* x = x` for every class `x` of `B`.
-/

universe u v w

open AlgebraicTopology

namespace Bundle

variable {B : Type u} (F : Type v) (E : B → Type u) [TopologicalSpace B] [NormedAddCommGroup F]
  [NormedSpace ℝ F] [∀ b, AddCommMonoid (E b)] [∀ b, Module ℝ (E b)]
  [TopologicalSpace (TotalSpace F E)] [∀ b, TopologicalSpace (E b)] [FiberBundle F E]
  [VectorBundle ℝ F E]

/-- The zero section of a real vector bundle, as a continuous map. -/
def zeroSectionMap : C(B, TotalSpace F E) :=
  ⟨zeroSection F E, Trivialization.continuous_zeroSection ℝ⟩

/-- The projection after the zero section is the identity of the base. -/
theorem projection_comp_zeroSectionMap :
    (projection F E).comp (zeroSectionMap F E) = ContinuousMap.id B :=
  ContinuousMap.ext fun _ => rfl

/-- The fibrewise scalar multiplication of a real vector bundle is continuous on the total
space. -/
theorem continuous_fiberSMul :
    Continuous fun p : ℝ × TotalSpace F E => (⟨p.2.1, p.1 • p.2.2⟩ : TotalSpace F E) := by
  refine continuous_iff_continuousAt.2 fun p₀ => ?_
  let e := trivializationAt F E p₀.2.1
  have hopen : IsOpen (Set.univ ×ˢ e.source : Set (ℝ × TotalSpace F E)) :=
    isOpen_univ.prod e.open_source
  have hmem : p₀ ∈ (Set.univ ×ˢ e.source : Set (ℝ × TotalSpace F E)) :=
    ⟨trivial, e.mem_source.2 (mem_baseSet_trivializationAt F E p₀.2.1)⟩
  refine ContinuousOn.continuousAt ?_ (hopen.mem_nhds hmem)
  have h1 : ContinuousOn (fun p : ℝ × TotalSpace F E => e p.2)
      (Set.univ ×ˢ e.source : Set (ℝ × TotalSpace F E)) :=
    e.continuousOn.comp continuous_snd.continuousOn fun p hp => hp.2
  have h2 : ContinuousOn (fun p : ℝ × TotalSpace F E => (p.2.1, p.1 • (e p.2).2))
      (Set.univ ×ˢ e.source : Set (ℝ × TotalSpace F E)) :=
    ((FiberBundle.continuous_proj F E).comp continuous_snd).continuousOn.prodMk
      (continuous_fst.continuousOn.smul (continuous_snd.comp_continuousOn h1))
  have h3 : ContinuousOn
      (fun p : ℝ × TotalSpace F E => e.toOpenPartialHomeomorph.symm (p.2.1, p.1 • (e p.2).2))
      (Set.univ ×ˢ e.source : Set (ℝ × TotalSpace F E)) := by
    refine e.toOpenPartialHomeomorph.continuousOn_symm.comp h2 fun p hp => ?_
    change (p.2.1, p.1 • (e p.2).2) ∈ e.target
    rw [e.target_eq]
    exact ⟨e.mem_source.1 hp.2, trivial⟩
  refine h3.congr fun p hp => ?_
  obtain ⟨t, b, z⟩ := p
  have hb : b ∈ e.baseSet := e.mem_source.1 hp.2
  change (⟨b, t • z⟩ : TotalSpace F E) =
    e.toOpenPartialHomeomorph.symm (b, t • (e ⟨b, z⟩).2)
  rw [e.apply_eq_prod_continuousLinearEquivAt ℝ b hb z, ← map_smul,
    e.symm_apply_eq_mk_continuousLinearEquivAt_symm (R := ℝ) b hb,
    ContinuousLinearEquiv.symm_apply_apply]

/-- The deformation of the total space of a real vector bundle onto the zero section:
`(t, v) ↦ t • v`. -/
def fiberScaling : C(unitInterval × TotalSpace F E, TotalSpace F E) :=
  ⟨fun p => ⟨p.2.1, (p.1 : ℝ) • p.2.2⟩,
    (continuous_fiberSMul F E).comp
      ((continuous_subtype_val.comp continuous_fst).prodMk continuous_snd)⟩

variable (R : Type w) [CommRing R]

/-- **The total space deforms onto the zero section**: for every class `c` of the total space,
`π^* s^* c = c`. -/
theorem map_projection_map_zeroSectionMap (n : ℕ)
    (c : relativeCohomology R (TotalSpace F E) R ∅ n) :
    relativeCohomology.map R R n (projection F E) (Set.mapsTo_empty _ _)
        (relativeCohomology.map R R n (zeroSectionMap F E) (Set.mapsTo_empty _ _) c) = c := by
  rw [relativeCohomology.map_map R R n _ _ _ _ c (Set.mapsTo_empty _ _)]
  have h := relativeCohomology.map_eq_of_homotopy R R n
    (f := (zeroSectionMap F E).comp (projection F E)) (g := ContinuousMap.id (TotalSpace F E))
    (S := ∅) (T := ∅) (Set.mapsTo_empty _ _) (Set.mapsTo_empty _ _) (fiberScaling F E)
    (fun v => by
      change (⟨v.1, ((0 : unitInterval) : ℝ) • v.2⟩ : TotalSpace F E) = ⟨v.1, 0⟩
      rw [Set.Icc.coe_zero, zero_smul])
    (fun v => by
      change (⟨v.1, ((1 : unitInterval) : ℝ) • v.2⟩ : TotalSpace F E) = v
      rw [Set.Icc.coe_one, one_smul])
    (fun _ _ hx => absurd hx (Set.notMem_empty _))
  rw [h, relativeCohomology.map_id, LinearMap.id_apply]

/-- For every class `x` of the base, `s^* π^* x = x`. -/
theorem map_zeroSectionMap_map_projection (n : ℕ) (x : relativeCohomology R B R ∅ n) :
    relativeCohomology.map R R n (zeroSectionMap F E) (Set.mapsTo_empty _ _)
        (relativeCohomology.map R R n (projection F E) (Set.mapsTo_empty _ _) x) = x := by
  rw [relativeCohomology.map_map R R n _ _ _ _ x (Set.mapsTo_empty _ _)]
  have h : relativeCohomology.map R R n ((projection F E).comp (zeroSectionMap F E))
      (Set.mapsTo_empty _ _ : Set.MapsTo _ (∅ : Set B) (∅ : Set B)) =
      relativeCohomology.map R R n (ContinuousMap.id B) (Set.mapsTo_empty _ _) := rfl
  rw [h, relativeCohomology.map_id, LinearMap.id_apply]

end Bundle
