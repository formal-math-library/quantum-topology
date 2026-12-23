import Canon.Lemmas.QuantumTeichmuller.Admissible.Stars
import Canon.Lemmas.SingularHomology.ContractibleSheets
import Canon.Lemmas.SingularHomology.DoubleMayerVietoris

/-!
# Homology of the open stars of a triangulation

The pieces of a union of stars are contractible, so it has no homology in positive degrees, and its
classes in degree zero are the finite combinations of the centres.

## Main results

* `QuantumTeichmuller.OrderedTriangulation.subsingleton_stars`: no homology in positive degrees.
* `QuantumTeichmuller.OrderedTriangulation.starsEquiv`: the homology in degree zero.
-/

noncomputable section

open Finset unitInterval Topology AlgebraicTopology SingularHomology

namespace QuantumTeichmuller.OrderedTriangulation

variable {X : OrderedTriangulation} {S S' : Finset ℕ}

variable (X) in
/-- The centres of the stars, a discrete space. -/
def Centre (hS : S.Nonempty) : Type :=
  Set.range fun z : X.stars S => X.slide hS z 1

instance (hS : S.Nonempty) : TopologicalSpace (X.Centre hS) :=
  ⊥

instance (hS : S.Nonempty) : DiscreteTopology (X.Centre hS) :=
  ⟨rfl⟩

/-- The centre of the star of a point. -/
def toCentre (hS : S.Nonempty) (z : X.stars S) : X.Centre hS :=
  ⟨X.slide hS z 1, z, rfl⟩

theorem toCentre_eq_iff (hS : S.Nonempty) {z z' : X.stars S} :
    toCentre hS z = toCentre hS z' ↔ X.slide hS z 1 = X.slide hS z' 1 :=
  Subtype.ext_iff

/-- The stars with a given centre are open. -/
theorem isOpen_slide_eq (hS : S.Nonempty) (c : X.space) :
    IsOpen {z | z ∈ X.stars S ∧ X.slide hS z 1 = c} := by
  refine isQuotientMap_toSpace.isOpen_preimage.1 (isOpen_sigma_iff.2 fun t => ?_)
  refine isOpen_iff_mem_nhds.2 fun x ⟨hx, hc⟩ => ?_
  filter_upwards [(continuous_subtype_val.tendsto x).eventually
    (eventually_starCentre_eq (toSpace_mem_stars_iff.1 hx))] with y ⟨hy, hy'⟩
  refine ⟨hy, ?_⟩
  rw [← hc, slide_toSpace hS hx, slide_toSpace hS hy]
  exact congrArg toSpace (Sigma.ext rfl (heq_of_eq (Subtype.ext (by simp [hy']))))

theorem continuous_toCentre (hS : S.Nonempty) : Continuous (toCentre hS : X.stars S → _) := by
  refine continuous_discrete_rng.2 fun c => ?_
  convert (isOpen_slide_eq hS c.1).preimage continuous_subtype_val
  ext z
  exact ⟨fun h => ⟨z.2, congrArg Subtype.val h⟩, fun h => Subtype.ext h.2⟩

/-- Every piece is contractible. -/
theorem contractibleSpace_toCentre (hS : S.Nonempty) (c : X.Centre hS) :
    ContractibleSpace (toCentre hS ⁻¹' {c} : Set (X.stars S)) := by
  let F := (toCentre hS ⁻¹' {c} : Set (X.stars S))
  have hc (z : F) : X.slide hS z.1 1 = c.1 := congrArg Subtype.val z.2
  have hmem (z : F) (r : I) : (⟨X.slide hS z.1 r, slide_mem_stars hS z.1.2 r⟩ : X.stars S) ∈ F :=
    Subtype.ext ((slide_slide hS hS subset_rfl z.1.2 r).trans (hc z))
  have hF : Continuous fun y : I × F => X.slide hS y.2.1 y.1 :=
    (continuous_eval.comp (((continuousOn_slide hS).domRestrict.comp continuous_subtype_val).prodMap
      continuous_id)).comp continuous_swap
  obtain ⟨z₀, hz₀⟩ : F.Nonempty := c.2.imp fun z hz => Subtype.ext hz
  refine (contractible_iff_id_nullhomotopic _).2 ⟨⟨_, hmem ⟨z₀, hz₀⟩ 1⟩, ⟨⟨⟨fun y =>
    ⟨_, hmem y.2 y.1⟩, (hF.subtype_mk _).subtype_mk _⟩, fun z => ?_, fun z => ?_⟩⟩⟩
  · exact Subtype.ext (Subtype.ext (slide_zero hS z.1.2))
  · exact Subtype.ext (Subtype.ext ((hc z).trans (hc ⟨z₀, hz₀⟩).symm))

/-- The union of the stars has no homology in positive degrees. -/
theorem subsingleton_stars (hS : S.Nonempty) {k : ℕ} (hk : k ≠ 0) :
    Subsingleton (subspaceHomology (ModuleCat.of ℤ ℤ) (X.stars S) k) :=
  subsingleton_singularHomology_of_contractibleSpace_fibres _ (continuous_toCentre hS)
    (contractibleSpace_toCentre hS) hk

/-- The homology of the union of the stars in degree zero. -/
def starsEquiv (hS : S.Nonempty) :
    subspaceHomology (ModuleCat.of ℤ ℤ) (X.stars S) 0 ≃ₗ[ℤ] (X.Centre hS →₀ ℤ) :=
  sheetEquiv (ModuleCat.of ℤ ℤ) (toCentre hS) (continuous_toCentre hS) fun c =>
    have := contractibleSpace_toCentre hS c
    inferInstance

/-- The centre of the larger star of a centre. -/
def Centre.map (hS : S.Nonempty) (hS' : S'.Nonempty) (h : S' ⊆ S) (c : X.Centre hS) :
    X.Centre hS' :=
  toCentre hS' ⟨c.1, by
    obtain ⟨_, z, rfl⟩ := c
    exact stars_anti h (slide_mem_stars hS z.2 1)⟩

theorem Centre.map_toCentre (hS : S.Nonempty) (hS' : S'.Nonempty) (h : S' ⊆ S) (z : X.stars S) :
    (toCentre hS z).map hS hS' h = toCentre hS' ⟨z, stars_anti h z.2⟩ :=
  Subtype.ext (slide_slide hS hS' h z.2 1)

/-- Inclusions of stars take centres to centres. -/
theorem starsEquiv_incl (hS : S.Nonempty) (hS' : S'.Nonempty) (h : S' ⊆ S)
    (z : subspaceHomology (ModuleCat.of ℤ ℤ) (X.stars S) 0) :
    starsEquiv hS' (subspaceHomologyIncl (ModuleCat.of ℤ ℤ) (stars_anti h) 0 z) =
      (starsEquiv hS z).mapDomain (Centre.map hS hS' h) :=
  sheetEquiv_map (ModuleCat.of ℤ ℤ) (toCentre hS) _ _ (toCentre hS') _ _
    (restrictPair (ContinuousMap.id X.space) (stars_anti h)) (Centre.map hS hS' h)
    (fun z => (Centre.map_toCentre hS hS' h z).symm) z

/-- The squares of the cover by stars. -/
theorem isCoverSquare_stars :
    IsCoverSquare (X.stars {1, 2}) (X.stars {1}) (X.stars {2}) (X.stars {1} ∪ X.stars {2}) ∧
      IsCoverSquare (X.stars {1, 2, 3}) (X.stars {1, 3}) (X.stars {2, 3})
        ((X.stars {1} ∪ X.stars {2}) ∩ X.stars {3}) ∧
      IsCoverSquare ((X.stars {1} ∪ X.stars {2}) ∩ X.stars {3}) (X.stars {1} ∪ X.stars {2})
        (X.stars {3}) X.verticesᶜ :=
  ⟨⟨isOpen_stars, isOpen_stars, stars_inter _ _, rfl⟩, ⟨isOpen_stars, isOpen_stars, stars_inter _ _,
    by rw [Set.union_inter_distrib_right, stars_inter, stars_inter]; rfl⟩,
    ⟨isOpen_stars.union isOpen_stars, isOpen_stars, rfl, stars_union⟩⟩

end QuantumTeichmuller.OrderedTriangulation

end
