/-
The star strata form a system of strata.
-/
import Canon.Lemmas.StableMappingClass.Recon.Cotangent.Discharge.SectionClass
import Canon.Lemmas.StableMappingClass.Recon.Detection.NodeChart
import Canon.Lemmas.StableMappingClass.Recon.Detection.StarGeometry
import Canon.Lemmas.StableMappingClass.Recon.Detection.StarGroup
import Canon.Lemmas.StableMappingClass.Recon.Detection.StrataInduction
import Canon.Lemmas.StableMappingClass.Recon.Givental.StrataDischarge

/-!
# The system of star strata

On Deligne–Mumford data the star strata with a given marked leg and least central genus, ranked by
the dimension of the centre, form a system of strata.  Their domains have no local cohomology and
their maps are proper over their images.

## Main results

* `StableMappingClass.Recon.isStrataSystem_starMap`: the system.
* `StableMappingClass.Recon.isAcyclicAt_starDomain`: no local cohomology.
* `StableMappingClass.Recon.exists_nhd_preimage_starMap_subset`: properness.
-/

open AlgebraicTopology Set Topology DirectSum ModuliIntersectionData StableMappingClass.Moduli

noncomputable section

namespace StableMappingClass.Recon

variable {M : ModuliIntersectionData.{1}}

/-- The spaces of Deligne–Mumford data are Hausdorff. -/
theorem t2Space_of_isDeligneMumford (hM : M.IsDeligneMumford) (g n : ℕ) :
    T2Space (M.space g n) := by
  obtain ⟨e, -⟩ := hM
  have := t2Space g n
  exact (e g n).symm.t2Space

/-- The spaces of Deligne–Mumford data are locally contractible. -/
theorem isLocallyContractibleAt_space (hM : M.IsDeligneMumford) {g n : ℕ} (x : M.space g n) :
    IsLocallyContractibleAt x := by
  obtain ⟨e, -⟩ := hM
  obtain ⟨w, ch, hat, -⟩ := exists_isOrbifoldAtlas_moduli
    (fun g n h C => (exists_orbifoldChart h C).imp fun _ hc =>
      ⟨hc.1, hc.2.1, hc.2.2.1, hc.2.2.2.1⟩) g n
  exact (hat.mapHomeomorph (e g n).symm).apply_zero x ▸ isLocallyContractibleAt_center _

variable {g n G : ℕ} {Γ : StableGraph g n} {q : Fin n}

/-- The domain of a star stratum is open among the curves at the vertices. -/
theorem isOpen_starDomain (hM : M.IsDeligneMumford) : IsOpen (starDomain M Γ q) :=
  (isClosed_boundary hM _ _).isOpen_compl.preimage (continuous_apply (Γ.legVertex q))

/-- The domains of the star strata have no local cohomology. -/
theorem isAcyclicAt_starDomain (hM : M.IsDeligneMumford) (y : starDomain M Γ q) : IsAcyclicAt y :=
  ((isLocallyContractibleAt_pi fun _ => isLocallyContractibleAt_space hM _).subtype
    (isOpen_starDomain hM)).isAcyclicAt

/-- **Properness over the stratum.** -/
theorem exists_nhd_preimage_starMap_subset (hM : M.IsDeligneMumford) (hΓ : IsStarGraph Γ G q)
    {x : M.space g n} (hx : x ∈ range (starMap M Γ q)) {U : Set (starDomain M Γ q)}
    (hU : IsOpen U) (hxU : starMap M Γ q ⁻¹' {x} ⊆ U) :
    ∃ N, IsOpen N ∧ x ∈ N ∧ starMap M Γ q ⁻¹' N ⊆ U := by
  have := fun g n => compactSpace_space hM g n
  have := t2Space_of_isDeligneMumford hM g n
  have hU' : IsOpen (Subtype.val '' U : Set (∀ v, M.space (Γ.genus v) (Γ.valence v))) :=
    (isOpen_starDomain hM).isOpenMap_subtype_val U hU
  refine ⟨(M.glueGraph Γ '' (Subtype.val '' U)ᶜ)ᶜ,
    (hU'.isClosed_compl.isCompact.image (M.glueGraph Γ).continuous).isClosed.isOpen_compl, ?_,
    fun y hy => ?_⟩
  · rintro ⟨z, hz, hzx⟩
    obtain ⟨y, rfl⟩ := hx
    have hzd : z ∈ starDomain M Γ q := (range_inter hM hΓ hΓ le_rfl hzx).2.2
    exact hz ⟨⟨z, hzd⟩, hxU hzx, rfl⟩
  · by_contra hyU
    exact hy ⟨y.1, fun ⟨y', hy', h⟩ => hyU (Subtype.ext h ▸ hy'), rfl⟩

/-- **The system of star strata** of central genus at least `G`. -/
theorem isStrataSystem_starMap (hM : M.IsDeligneMumford) (g n G : ℕ) (q : Fin n) :
    IsStrataSystem (fun Γ : {Γ : StableGraph g n // IsStarGraph Γ G q} => starMap M Γ.1 q)
      (fun Γ => starDim Γ.1 q) (fun Γ => Γ.1.numEdges)
      (fun Γ => range (M.glueGraph Γ.1)) (3 * g + n - 3) where
  range_subset Γ := range_subset_iff.2 fun y => ⟨y.1, rfl⟩
  exists_chart Γ x hx := by
    obtain ⟨c, ℓ, hc, hℓ, hv⟩ := exists_chart hM Γ.2 hx
    refine ⟨c, ℓ, hc, hℓ, fun v hvs => ⟨(hv v hvs).1, ?_⟩⟩
    by_cases h : ℓ v = 0
    · exact Or.inl ((hv v hvs).1.2 h)
    · obtain ⟨Γ', hΓ', hlt, hmem⟩ := (hv v hvs).2 h
      exact Or.inr ⟨⟨Γ', hΓ'⟩, hlt, hmem⟩
  range_eq Γ Γ' hle := by
    rintro ⟨_, ⟨x, rfl⟩, y, hy⟩
    exact (range_inter hM Γ.2 Γ'.2 hle hy.symm).2.1

end StableMappingClass.Recon
