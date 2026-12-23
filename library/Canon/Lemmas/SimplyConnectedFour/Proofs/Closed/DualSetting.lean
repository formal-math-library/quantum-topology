/-
The spheres of two surgeries of a closed four-manifold, seen in the complement of a point.
-/
import Canon.Lemmas.HandleCalculus.Proofs.Stable.SumSimplyConnected
import Canon.Lemmas.HandleCalculus.Proofs.Wall.Frames.Even
import Canon.Lemmas.SimplyConnectedFour.Proofs.Stabilisation.SimplyConnected
import Canon.Lemmas.SimplyConnectedFour.Proofs.Surgery.Glue
import Canon.Lemmas.SingularHomology.FirstHomologyUnion

/-!
# Surgery systems off a point

In a closed four-manifold which is the result of two simultaneous surgeries of simply connected
manifolds on circles, a point off all spheres has a complement in which the cores of either
family leave a simply connected set; the complement of one core has no first homology.

## Main results

* `SimplyConnectedFour.exists_point_off_systems`: the point.
* `SimplyConnectedFour.IsSurgerySystem.subsingleton_integralH1_compl_core`: one core.
-/

open Set Function Topology Metric
open HandleCalculus.Wall (CircleModel SphereModel ClosedFour sphereCore exists_positiveBall_subset)
open scoped Manifold ContDiff

noncomputable section

namespace SimplyConnectedFour

variable {n : ℕ} {X Y M : ClosedFour}

/-- The core of a tube is the image of the zero section. -/
private theorem sphereCore_eq_range (F : SphereModel → M.carrier) :
    sphereCore F = range fun p => F (p, (0 : EuclideanSpace ℝ (Fin 2))) := by
  ext y
  constructor
  · rintro ⟨⟨p, v⟩, (rfl : v = 0), rfl⟩
    exact ⟨p, rfl⟩
  · rintro ⟨p, rfl⟩
    exact ⟨(p, 0), rfl, rfl⟩

/-- The complement of one sphere of a surgery in a simply connected manifold has no first
homology. -/
theorem IsSurgerySystem.subsingleton_integralH1_compl_core [SimplyConnectedSpace X.carrier]
    {U : Fin n → CircleModel → X.carrier} {G : Fin n → SphereModel → M.carrier}
    {K : X.carrier → M.carrier} (h : IsSurgerySystem X M U G K) (i : Fin n) :
    Subsingleton (SingularHomology.integralH1 ↥(sphereCore (G i))ᶜ) := by
  have hs : IsSimplyConnected (sphereCore (G i))ᶜ := by
    rw [sphereCore_eq_range]
    exact h.isSimplyConnected_compl_core i
  have : SimplyConnectedSpace ↥(sphereCore (G i))ᶜ := hs
  exact Hurewicz.subsingleton_homology_one_of_simplyConnectedSpace ULift.moduleEquiv

/-- The spheres of a surgery form a closed set. -/
private theorem isClosed_sphereCores {G : Fin n → SphereModel → M.carrier}
    (hG : ∀ i, IsSphereTubeIn M (G i)) : IsClosed (sphereCores G) :=
  isClosed_iUnion_of_finite fun i => (isCompact_range ((hG i).isOpenEmbedding.continuous.comp
    (continuous_id.prodMk continuous_const))).isClosed

/-- A point off the spheres of a surgery of a simply connected manifold leaves the complement of
the spheres simply connected. -/
theorem IsSurgerySystem.isSimplyConnected_compl_point [SimplyConnectedSpace X.carrier]
    {U : Fin n → CircleModel → X.carrier} {G : Fin n → SphereModel → M.carrier}
    {K : X.carrier → M.carrier} (h : IsSurgerySystem X M U G K) {x : M.carrier}
    (hx : x ∉ sphereCores G) :
    IsSimplyConnected (({x}ᶜ : Set M.carrier) \ ⋃ j, sphereCore (G j)) := by
  have heq : (⋃ j, sphereCore (G j)) = sphereCores G := iUnion_congr fun j => sphereCore_eq_range _
  have hop := (isClosed_sphereCores h.sphereTube).isOpen_compl
  obtain ⟨i, hi, hinj, -, hix, hiS⟩ := exists_positiveBall_subset hop hx
  let S : Set M.carrier := (sphereCores G)ᶜ
  have : SimplyConnectedSpace ↥S := h.isSimplyConnected_compl_sphereCores
  let i' : EuclideanSpace ℝ (Fin 4) → ↥S := fun v => ⟨i v, hiS (mem_range_self v)⟩
  have hi' : IsOpenEmbedding i' :=
    IsOpenEmbedding.of_comp _ hop.isOpenEmbedding_subtypeVal
      (IsOpenEmbedding.of_continuous_injective_isOpenMap hi.contMDiff.continuous hinj hi.isOpenMap)
  have hsc := HandleCalculus.isSimplyConnected_compl_centre hi'
  rw [← IsEmbedding.subtypeVal.isSimplyConnected_image] at hsc
  have himg : Subtype.val '' ({i' 0}ᶜ : Set ↥S) =
      ({x}ᶜ : Set M.carrier) \ ⋃ j, sphereCore (G j) := by
    rw [heq, image_compl_eq_range_sdiff_image Subtype.val_injective, Subtype.range_coe,
      image_singleton, show ((i' 0 : ↥S) : M.carrier) = x from hix]
    simp only [S, sdiff_eq, inter_comm]
  rwa [himg] at hsc

/-- **A point off two systems**: its complement holds all cores, and in it the cores of either
family leave a simply connected set. -/
theorem exists_point_off_systems [SimplyConnectedSpace X.carrier] [SimplyConnectedSpace Y.carrier]
    {U : Fin n → CircleModel → X.carrier} {G : Fin n → SphereModel → M.carrier}
    {K : X.carrier → M.carrier} (h : IsSurgerySystem X M U G K)
    {U' : Fin n → CircleModel → Y.carrier} {G' : Fin n → SphereModel → M.carrier}
    {K' : Y.carrier → M.carrier} (h' : IsSurgerySystem Y M U' G' K') :
    ∃ x : M.carrier, (∀ j, sphereCore (G j) ⊆ ({x}ᶜ : Set M.carrier)) ∧
      (∀ j, sphereCore (G' j) ⊆ ({x}ᶜ : Set M.carrier)) ∧
      IsSimplyConnected (({x}ᶜ : Set M.carrier) \ ⋃ j, sphereCore (G j)) ∧
      IsSimplyConnected (({x}ᶜ : Set M.carrier) \ ⋃ j, sphereCore (G' j)) := by
  have hdense : ∀ {F : Fin n → SphereModel → M.carrier}, (∀ j, IsSphereTubeIn M (F j)) →
      Dense (sphereCores F)ᶜ := fun {F} hF =>
    TopManifold.SphereSurgery.spheres_eq_sphereCores F ▸
      TopManifold.SphereSurgery.dense_compl_spheres fun j => (hF j).isOpenEmbedding
  have := h.simplyConnectedSpace
  have : Nonempty M.carrier := SimplyConnectedSpace.instPathConnectedSpace.nonempty
  obtain ⟨x, hx, hx'⟩ : ((sphereCores G)ᶜ ∩ (sphereCores G')ᶜ).Nonempty :=
    ((hdense h.sphereTube).inter_of_isOpen_left (hdense h'.sphereTube)
      (isClosed_sphereCores h.sphereTube).isOpen_compl).nonempty
  refine ⟨x, fun j y hy (hy' : y = x) => hx (mem_iUnion.2 ⟨j, ?_⟩),
    fun j y hy (hy' : y = x) => hx' (mem_iUnion.2 ⟨j, ?_⟩),
    h.isSimplyConnected_compl_point hx, h'.isSimplyConnected_compl_point hx'⟩
  · rw [← sphereCore_eq_range, ← hy']
    exact hy
  · rw [← sphereCore_eq_range, ← hy']
    exact hy

end SimplyConnectedFour

end
