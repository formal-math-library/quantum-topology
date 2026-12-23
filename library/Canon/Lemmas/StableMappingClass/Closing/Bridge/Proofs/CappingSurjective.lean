/-
Extension along a disc glued on is surjective on mapping class groups.
-/
import Canon.Bridge.Proofs.Manifold.HomeomorphPreservesOrNeg
import Canon.Bridge.Proofs.Surface.BorderedFamily
import Canon.Bridge.Proofs.Surface.HomeoComparison
import Canon.Lemmas.StableMappingClass.Bridge.Proofs.CentredStraightening
import Canon.Lemmas.StableMappingClass.Closing.Bridge.Proofs.CappedModel
import Canon.Lemmas.StableMappingClass.Gluing.GluedCircle
import Canon.Lemmas.StableMappingClass.Gluing.InducedHom
import Canon.Lemmas.Surface.PointPush.Exists

/-!
# Filling the hole is onto

Every diffeomorphism of a closed surface is isotopic to one which is the identity on a given
disc, so every mapping class of the closed surface is extended from the surface less the disc.

Route: a homeomorphism to the capped model carries the question there; there the centre of the
disc is pushed back along a path, and the diffeomorphism is straightened at the centre.

## Main results

* `StableMappingClass.exists_diffeoGroup_eqOn_disc_isotopicThrough`.
* `StableMappingClass.surjective_of_isExtensionHom_disc`.
-/

open Set Function Filter Metric Module Topology
open scoped Manifold ContDiff unitInterval

noncomputable section

namespace StableMappingClass

/-- A homeomorphism preserving two orientations preserves the reversed ones. -/
private theorem homeomorphPreserves_neg_neg {M : Type*} [TopologicalSpace M]
    [ChartedSpace (EuclideanSpace ℝ (Fin 2)) M] [IsManifold (𝓡 2) ∞ M]
    {o o' : Manifold.Orientation (𝓡 2) M} {h : M ≃ₜ M} (hh : o.HomeomorphPreserves o' h) :
    (-o).HomeomorphPreserves (-o') h := by
  rw [Manifold.Orientation.homeomorphPreserves_iff_forall_exists_chart] at hh ⊢
  intro x hx
  obtain ⟨A, U, G, hA, hrest⟩ := hh x hx
  exact ⟨A, U, G, (Manifold.Orientation.reindex_map_neg A.finrank_eq A (o.toFun x)).trans
    (congrArg Neg.neg hA), hrest⟩

variable {X : Type} [TopologicalSpace X] [ChartedSpace (EuclideanSpace ℝ (Fin 2)) X]
  [IsManifold (𝓡 2) ∞ X]

omit [ChartedSpace (EuclideanSpace ℝ (Fin 2)) X] [IsManifold (𝓡 2) ∞ X] in
/-- The end of an isotopy which starts at the identity is isotopic to the identity. -/
private theorem isotopicThrough_one_of_family {F : ℝ → X ≃ₜ X}
    (hF : Continuous fun p : ℝ × X => F p.1 p.2) (h0 : ∀ x, F 0 x = x) :
    Homeomorph.IsotopicThrough ⊤ (F 1) 1 :=
  Homeomorph.isotopicThrough_iff.2
    ⟨⟨fun p => F (1 - (p.1 : ℝ)) p.2,
      hF.comp ((continuous_const.sub (continuous_subtype_val.comp continuous_fst)).prodMk
        continuous_snd)⟩,
      fun x => by simp, fun x => by simp [h0],
      fun t => ⟨F (1 - (t : ℝ)), trivial, fun _ => rfl⟩⟩

/-- **The disc theorem for one disc.**  A diffeomorphism of a connected surface without boundary
is isotopic to one which is the identity near the unit disc of a smoothly embedded plane. -/
theorem exists_diffeoGroup_eqOn_disc_isotopicThrough [T2Space X] [PathConnectedSpace X]
    (o : Manifold.Orientation (𝓡 2) X) {e : EuclideanSpace ℝ (Fin 2) → X}
    (he : ContMDiff 𝓘(ℝ, EuclideanSpace ℝ (Fin 2)) (𝓡 2) ∞ e) (hinj : Injective e)
    (hbij : ∀ z, Bijective (mfderiv 𝓘(ℝ, EuclideanSpace ℝ (Fin 2)) (𝓡 2) e z))
    {d₀ : X ≃ₜ X} (hd₀ : d₀ ∈ Surface.diffeoGroup o (∅ : Set X)) :
    ∃ F ∈ Surface.diffeoGroup o (∅ : Set X), ∃ U : Set X, IsOpen U ∧ e '' closedBall 0 1 ⊆ U ∧
      EqOn F id U ∧ Homeomorph.IsotopicThrough ⊤ F d₀ := by
  -- carry the centre back
  obtain ⟨P, p, hP, hPs, hP0, hp, -⟩ := Surface.exists_isotopy_tracking o
    (PathConnectedSpace.somePath (d₀ (e 0)) (e 0))
    fun _ => BoundarylessManifold.isInteriorPoint
  set d : X ≃ₜ X := P 1 * d₀ with hddef
  have hd : d ∈ Surface.diffeoGroup o (∅ : Set X) := mul_mem (hP 1) hd₀
  have hdx : d (e 0) = e 0 := ((hp 1).symm.trans p.target :)
  obtain ⟨F, hF, U, hU, hdU, hFU, hFd⟩ :=
    exists_diffeoGroup_eqOn_disc_isotopicThrough_fixing o he hinj hbij hd hdx
  have hFd' : Homeomorph.IsotopicThrough ⊤ F d :=
    hFd.map fun G => ⟨G.toHomotopy, fun t => (G.prop t).imp fun _ hk => ⟨trivial, hk.2⟩⟩
  refine ⟨F, hF, U, hU, hdU, hFU, hFd'.trans ?_⟩
  simpa [hddef] using (isotopicThrough_one_of_family hPs.continuous
    fun x => by rw [hP0]; rfl).mul (Homeomorph.IsotopicThrough.refl (Subgroup.mem_top d₀))

variable {S : Type} [TopologicalSpace S] [CompactSpace S]
  [ChartedSpace (EuclideanHalfSpace 2) S] [IsManifold (𝓡∂ 2) ∞ S]
  {S₀ : Type} [TopologicalSpace S₀] [ChartedSpace (EuclideanSpace ℝ (Fin 2)) S₀]
  [IsManifold (𝓡 2) ∞ S₀] {o : Manifold.Orientation (𝓡∂ 2) S}
  {o₀ : Manifold.Orientation (𝓡 2) S₀} {e : S → S₀} {g : ℕ}

/-- **Filling the hole is onto**: the homomorphism of mapping class groups induced by gluing a
disc on a surface with one boundary circle is surjective in positive genus. -/
theorem surjective_of_isExtensionHom_disc (hS₀ : Surface.IsOfType S₀ g 0 0) (hg : 1 ≤ g)
    (hge : IsGluingOn o o₀ e 0 1) (oX : Manifold.Orientation (𝓡 2) X) [T2Space X]
    (κ : QuantumRep.Capping S X 1) (hκ : o.Preserves oX κ.map)
    {φ : Surface.Mod o (∅ : Set S) →* Surface.Mod o₀ (∅ : Set S₀)}
    (hφ : IsExtensionHom o o₀ e φ) : Surjective φ := by
  have := hS₀.t2Space
  have := hS₀.compactSpace
  have := hS₀.connectedSpace
  obtain ⟨h, hh⟩ := exists_homeomorph_of_compl_disc hge.1 hge.isOfType κ
  have : ConnectedSpace X := h.symm.surjective.connectedSpace h.symm.continuous
  have : CompactSpace X := h.symm.compactSpace
  have : LocallyPathConnectedSpace X :=
    ChartedSpace.locallyPathConnectedSpace (EuclideanSpace ℝ (Fin 2)) X
  have : PathConnectedSpace X := pathConnectedSpace_iff_connectedSpace.2 inferInstance
  intro y
  obtain ⟨f, rfl⟩ := QuotientGroup.mk_surjective y
  -- the diffeomorphism in the model
  set g₀ : X ≃ₜ X := (h.trans (f : S₀ ≃ₜ S₀)).trans h.symm with hg₀
  have hint : ∀ {A B : Type} [TopologicalSpace A] [TopologicalSpace B]
      [ChartedSpace (EuclideanSpace ℝ (Fin 2)) A] [ChartedSpace (EuclideanSpace ℝ (Fin 2)) B]
      (k : A → B) (x : A), (𝓡 2).IsInteriorPoint x → (𝓡 2).IsInteriorPoint (k x) :=
    fun _ _ _ => BoundarylessManifold.isInteriorPoint
  have hg₀p : g₀ ∈ Surface.homeoGroup oX (∅ : Set X) := by
    have hf := (Surface.diffeoGroup_le_homeoGroup (∅ : Set S₀) f.2).1
    refine Surface.mem_homeoGroup_empty ?_
    rcases oX.homeomorphPreserves_or_neg o₀ h with hp | hp
    · exact (hp.trans_of_isInteriorPoint hf (hint _)).trans_of_isInteriorPoint
        (hp.symm_of_isInteriorPoint (hint _)) (hint _)
    · exact (hp.trans_of_isInteriorPoint (homeomorphPreserves_neg_neg hf)
        (hint _)).trans_of_isInteriorPoint (hp.symm_of_isInteriorPoint (hint _)) (hint _)
  obtain ⟨d, hd, hgd⟩ := Surface.exists_mem_diffeoGroup_isotopicThrough oX hg₀p
  obtain ⟨F, hF, U, hU, hdU, hFU, hFd⟩ :=
    exists_diffeoGroup_eqOn_disc_isotopicThrough oX (κ.contMDiff_disc 0) (κ.injective_disc 0)
      (κ.bijective_mfderiv_disc 0) hd
  have hV : ∀ i z, ‖z‖ ≤ 1 → κ.disc i z ∈ U := fun i z hz =>
    hdU ⟨z, by simpa using hz, by rw [Subsingleton.elim i 0]⟩
  obtain ⟨k, hk⟩ := κ.exists_diffeoGroup_map_eq hκ ⟨F, hF⟩ hU hV fun _ hy => hFU hy
  have hknear : (k : S ≃ₜ S) ∈ nearFixing o := by
    refine ⟨k.2, fun b hb => ?_⟩
    have hb' : κ.map b ∈ κ.map '' (𝓡∂ 2).boundary S := mem_image_of_mem _ hb
    rw [κ.image_boundary, mem_iUnion] at hb'
    obtain ⟨i, z, hz, hzb⟩ := hb'
    filter_upwards [(hU.preimage κ.contMDiff_map.continuous).mem_nhds (x := b)
      (hzb ▸ hV i z (mem_sphere_zero_iff_norm.1 hz).le : κ.map b ∈ U)] with x hx
    exact κ.injective_map ((hk x).trans (hFU hx))
  refine ⟨QuotientGroup.mk k, ?_⟩
  rw [show (QuotientGroup.mk k : Surface.Mod o (∅ : Set S)) =
      QuotientGroup.mk ⟨(⟨_, hknear⟩ : nearFixing o), nearFixing_le hknear⟩ from rfl,
    hφ.apply_mk hge.2.1 hge.1.injective hge.preserves]
  -- the extension is carried to `F`
  set f' := extendHom hge.2.1 hge.1.injective (bijective_mfderiv_of_preserves hge.preserves)
    hge.preserves (⟨_, hknear⟩ : nearFixing o) with hf'
  have hFh : ∀ x, (f' : S₀ ≃ₜ S₀) (h x) = h (F x) := fun x => by
    by_cases hx : x ∈ range κ.map
    · obtain ⟨s, rfl⟩ := hx
      rw [hh, show F (κ.map s) = κ.map ((k : S ≃ₜ S) s) from (hk s).symm, hh]
      exact extendMap_apply hge.1.injective (k : S ≃ₜ S) s
    · have hx' : h x ∉ range e := fun ⟨s, hs⟩ => hx ⟨s, h.injective ((hh s).trans hs)⟩
      rcases κ.exists_eq_map_or_disc x with hs | ⟨i, z, hz, hzx⟩
      · exact absurd hs hx
      · rw [show F x = x from hFU (hzx ▸ hV i z hz.le)]
        exact extendMap_of_notMem e _ hx'
  have hiso : Homeomorph.IsotopicThrough ⊤ (F⁻¹ * g₀) 1 := by
    have h1 : Homeomorph.IsotopicThrough ⊤ g₀ F :=
      Homeomorph.IsotopicThrough.trans (by
        obtain ⟨G, h0, h1, hG⟩ := Homeomorph.isotopicThrough_iff.1 hgd
        exact Homeomorph.isotopicThrough_iff.2
          ⟨G, h0, h1, fun t => (hG t).imp fun _ hk => ⟨trivial, hk.2⟩⟩) hFd.symm
    simpa using (Homeomorph.IsotopicThrough.refl (Subgroup.mem_top F⁻¹)).mul h1
  refine ((Surface.ClosedOriented.bijective_toHomeoMod ⟨o₀, hS₀⟩ hg).injective :
    Injective (Surface.toHomeoMod o₀)) ?_
  rw [← inv_mul_eq_one, ← map_inv, ← map_mul, ← QuotientGroup.mk_inv, ← QuotientGroup.mk_mul,
    Surface.toHomeoMod_mk, QuotientGroup.eq_one_iff, Homeomorph.mem_isotopicToOne]
  refine Surface.isotopicThrough_homeoGroup_of_top (Homeomorph.IsotopicThrough.transfer h.symm
    (fun y => ?_) hiso)
  have hinv : (f' : S₀ ≃ₜ S₀).symm ((f : S₀ ≃ₜ S₀) y) = h (F.symm (h.symm ((f : S₀ ≃ₜ S₀) y))) :=
    (f' : S₀ ≃ₜ S₀).injective (by simp [hFh])
  change F.symm (g₀ (h.symm y)) = h.symm ((f' : S₀ ≃ₜ S₀).symm ((f : S₀ ≃ₜ S₀) y))
  rw [hinv, h.symm_apply_apply]
  simp [hg₀]

end StableMappingClass
