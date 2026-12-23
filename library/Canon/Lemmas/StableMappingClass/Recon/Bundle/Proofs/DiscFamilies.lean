/-
Families of diffeomorphisms of a bordered surface extended over the disc of a filling.
-/
import Canon.Lemmas.StableMappingClass.Gluing.Composite
import Canon.Lemmas.StableMappingClass.Holed.Filling
import Canon.Lemmas.StableMappingClass.Recon.Structures.Proofs.Orbits

/-!
# Families of diffeomorphisms and fillings

A filling of one circle of a surface by a disc carries smooth families of diffeomorphisms that are
the identity near the boundary to such families of the filled surface.  On mapping classes this is
filling the hole.  If two cappings differ by the filling, then the families act alike on the
metrics of the closed surface.

## Main definitions

* `StableMappingClass.Recon.fillFamily Φ`: the extension of a family over the disc.

## Main results

* `StableMappingClass.Recon.familyClassHom_fillFamily`: its mapping class.
* `StableMappingClass.Recon.pullFamily_fillFamily`: its action on metrics.
-/

open Set Function Filter Topology HigherBord
open StableMappingClass.Classifying
open scoped Manifold ContDiff

noncomputable section

namespace StableMappingClass.Recon

variable {S₂ : Type} [TopologicalSpace S₂] [T2Space S₂] [CompactSpace S₂]
  [ChartedSpace (EuclideanHalfSpace 2) S₂] [IsManifold (𝓡∂ 2) ∞ S₂]
  {o₂ : Manifold.Orientation (𝓡∂ 2) S₂}
  {S : Type} [TopologicalSpace S] [T2Space S] [CompactSpace S]
  [ChartedSpace (EuclideanHalfSpace 2) S] [IsManifold (𝓡∂ 2) ∞ S]
  {o : Manifold.Orientation (𝓡∂ 2) S} (Φ : DiscFilling o₂ o) {l m : ℕ}

omit [CompactSpace S] in
/-- At the circles of the surface and off it the extended family is the identity, uniformly in the
parameter. -/
theorem eventually_extend_eq_self (a : diffeoFamilies o₂ l) {y : S}
    (hy : y ∈ Φ.map '' (𝓡∂ 2).boundary S₂ ∪ (range Φ.map)ᶜ) (s : ExtSimplex l) :
    ∀ᶠ w in 𝓝 (y, s), (Φ.extend (a.1 w.2) : S ≃ₜ S) w.1 = w.1 := by
  have hec := Φ.contMDiff_map.continuous
  rcases hy with ⟨x, hx, rfl⟩ | hy
  · obtain ⟨W, hW, O, hO, hWO⟩ := mem_nhds_prod_iff.1 (a.2.near x hx s)
    obtain ⟨W', hW'W, hW'o, hxW'⟩ := mem_nhds_iff.1 hW
    have hK : IsClosed (Φ.map '' W'ᶜ) := (hW'o.isClosed_compl.isCompact.image hec).isClosed
    have hb : Φ.map x ∉ Φ.map '' W'ᶜ := fun ⟨z, hz, h⟩ => hz (Φ.injective_map h ▸ hxW')
    filter_upwards [prod_mem_nhds (hK.isOpen_compl.mem_nhds hb) hO] with w hw
    obtain ⟨hw₁, hw₂⟩ := hw
    by_cases hr : w.1 ∈ range Φ.map
    · obtain ⟨x', hx'⟩ := hr
      have hin : x' ∈ W' := by_contra fun h => hw₁ ⟨x', h, hx'⟩
      rw [← hx', Φ.extend_map]
      exact congrArg Φ.map (hWO (show (x', w.2) ∈ W ×ˢ O from ⟨hW'W hin, hw₂⟩))
    · exact Φ.extend_of_notMem _ hr
  · filter_upwards [prod_mem_nhds ((isCompact_range hec).isClosed.isOpen_compl.mem_nhds hy)
      univ_mem] with w hw
    exact Φ.extend_of_notMem _ hw.1

omit [CompactSpace S] in
/-- The extensions of the members of a family form a smooth family. -/
theorem contMDiff_extend (a : diffeoFamilies o₂ l) :
    ContMDiff ((𝓡∂ 2).prod 𝓘(ℝ, Fin (l + 1) → ℝ)) (𝓡∂ 2) ∞
      fun w : S × (Fin (l + 1) → ℝ) => (Φ.extend (a.1 (simplexPoint w.2)) : S ≃ₜ S) w.1 := by
  rintro ⟨y, v⟩
  by_cases hy : y ∈ Φ.map '' (𝓡∂ 2).boundary S₂ ∪ (range Φ.map)ᶜ
  · refine contMDiffAt_fst.congr_of_eventuallyEq ?_
    have hc : Continuous fun w : S × (Fin (l + 1) → ℝ) => (w.1, simplexPoint w.2) :=
      continuous_fst.prodMk ((continuous_induced_rng.2 contDiff_simplexPoint.continuous).comp
        continuous_snd)
    exact (hc.continuousAt (x := (y, v))).eventually
      (eventually_extend_eq_self Φ a hy (simplexPoint v))
  · simp only [mem_union, mem_compl_iff, not_or, not_not] at hy
    obtain ⟨hyb, x, rfl⟩ := hy
    have hx : x ∉ (𝓡∂ 2).boundary S₂ := fun h => hyb ⟨x, h, rfl⟩
    rw [← (𝓡∂ 2).compl_interior, notMem_compl_iff] at hx
    have hloc := isLocalDiffeomorphAt_of_interior Φ.contMDiff_map Φ.bijective_mfderiv_map hx
    have h₁ : ContMDiffAt ((𝓡∂ 2).prod 𝓘(ℝ, Fin (l + 1) → ℝ))
        ((𝓡∂ 2).prod 𝓘(ℝ, Fin (l + 1) → ℝ)) ∞
        (fun w : S × (Fin (l + 1) → ℝ) => (hloc.localInverse w.1, w.2)) (Φ.map x, v) :=
      (hloc.localInverse_contMDiffAt.comp (f := Prod.fst) (Φ.map x, v)
        contMDiffAt_fst).prodMk contMDiffAt_snd
    refine ((Φ.contMDiff_map _).comp (Φ.map x, v)
      ((a.2.contMDiff _).comp (Φ.map x, v) h₁)).congr_of_eventuallyEq ?_
    filter_upwards [continuous_fst.continuousAt.preimage_mem_nhds
      (hloc.localInverse.open_source.mem_nhds hloc.localInverse_mem_source)] with w hw
    show (Φ.extend (a.1 (simplexPoint w.2)) : S ≃ₜ S) w.1 = _
    conv_lhs => rw [← hloc.localInverse_right_inv hw]
    rw [Φ.extend_map]
    rfl

omit [CompactSpace S] in
/-- The extensions of the members of a family are the identity near the boundary. -/
theorem extend_mem_nearFixing (a : diffeoFamilies o₂ l) (s : ExtSimplex l) :
    (Φ.extend (a.1 s) : S ≃ₜ S) ∈ nearFixing o :=
  ⟨(Φ.extend (a.1 s)).2, fun b hb =>
    ((continuous_id.prodMk continuous_const).continuousAt (x := b)).eventually
      (eventually_extend_eq_self Φ a (Or.inl (Φ.boundary_subset hb)) s)⟩

/-- **A family extended over the disc of a filling.** -/
def fillFamily : diffeoFamilies o₂ l →* diffeoFamilies o l where
  toFun a := ⟨fun s => ⟨Φ.extend (a.1 s), extend_mem_nearFixing Φ a s⟩,
    ⟨contMDiff_extend Φ a, fun _ hb s =>
      eventually_extend_eq_self Φ a (Or.inl (Φ.boundary_subset hb)) s⟩⟩
  map_one' := by
    ext s : 2
    exact Subtype.ext (congrArg Subtype.val (map_one Φ.extend) :)
  map_mul' a b := by
    ext s : 2
    exact Subtype.ext (congrArg Subtype.val (map_mul Φ.extend (a.1 s) (b.1 s)) :)

/-- **The mapping class of an extended family** is the class of the family with the hole
filled. -/
theorem familyClassHom_fillFamily (a : diffeoFamilies o₂ l) :
    familyClassHom o l (fillFamily Φ a) = Φ.fill (familyClassHom o₂ l a) :=
  (Φ.fill_mk (a.1 (ExtSimplex.vertex 0))).symm

variable {X : Type} [TopologicalSpace X] [ChartedSpace Plane X] {n n₂ : ℕ}
  {κ : QuantumRep.Capping S X n} {κ₂ : QuantumRep.Capping S₂ X n₂}

/-- An extended family and the family have the same extensions to a closed surface in which the
cappings differ by the filling. -/
theorem extendedFamily_fillFamily (h : κ₂.map = κ.map ∘ Φ.map) (a : diffeoFamilies o₂ l)
    (s : ExtSimplex l) : extendedFamily κ (fillFamily Φ a) s = extendedFamily κ₂ a s := by
  funext y
  show extendMap κ.map (extendMap Φ.map ⇑(a.1 s : S₂ ≃ₜ S₂)) y =
    extendMap κ₂.map ⇑(a.1 s : S₂ ≃ₜ S₂) y
  rw [h, extendMap_comp Φ.injective_map κ.injective_map]

/-- An extended family and the family act alike on metrics. -/
theorem pullFamily_fillFamily (h : κ₂.map = κ.map ∘ Φ.map) (g₀ : MetricField X)
    (a : diffeoFamilies o₂ l) (g : X → ExtSimplex l → PlaneForm) :
    pullFamily κ g₀ (fillFamily Φ a) g = pullFamily κ₂ g₀ a g := by
  funext x s
  rw [pullFamily, pullFamily, ← map_inv, extendedFamily_fillFamily Φ h]

end StableMappingClass.Recon
