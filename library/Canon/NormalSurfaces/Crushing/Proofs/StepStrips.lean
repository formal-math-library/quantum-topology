/-
The strips and the closed chains in the filling of a crushing step.
-/
import Canon.Lemmas.NormalSurfaces.Crushing.OuterBands
import Canon.NormalSurfaces.Crushing.Proofs.ChainFilling
import Canon.NormalSurfaces.Crushing.Proofs.OuterFilling
import Canon.NormalSurfaces.Crushing.Proofs.StepParting

/-!
# Strips and closed chains in a step

In the filling after surgery along the bands the strips over a part of the central region are
where it meets the bundle of the upper margin.  So the part of the space over a closed chain of
prisms is filled like the boundary of hexagon times disc, and with potentials of order three it is
a union of spheres.

## Main results

* `NormalSurfaces.IsFlatCoordinates.iUnion_strip_inter_image`.
* `NormalSurfaces.isSphereUnion_chainPart`.
-/

open Set Metric Topology Canon NormalSurface TetrahedralGluing

noncomputable section

namespace NormalSurfaces

/-- The bundle of fibres is compact. -/
theorem FibreFamily.isCompact_bundle {τ ι : Type} [Finite τ] [Finite ι] {g : TetrahedralGluing τ}
    (F : FibreFamily g ι) : IsCompact F.bundle := by
  have h : F.bundle = ⋃ i, (fun y => Quot.mk g.Glued ⟨F.tet i, y⟩) '' F.carrier i := by
    ext p
    simp [FibreFamily.bundle]
  rw [h]
  exact isCompact_iUnion fun i => (F.isClosed_carrier i).isCompact.image
    (continuous_quot_mk.comp continuous_sigmaMk)

/-- **The strips over a part of the central region** are the images of its points on the bundle
of the upper margin: the faces of the bands at the lower margin lie in the other bundle. -/
theorem IsFlatCoordinates.iUnion_strip_inter_image {τ : Type} [Finite τ] {g : TetrahedralGluing τ}
    {x : τ × Fin 10 → ℕ} {q : τ → Option (Fin 3)} {μ : τ → ZMod 2} {hμ : IsSigning g μ} {η ε : ℝ}
    (hx : IsFlatCoordinates g x) (hc : IsSquareChoice (withLinks x) q)
    (hm : IsMargin (withLinks x) η (2 * ε)) (hε : 0 < ε) {V : Type*} [TopologicalSpace V]
    {κ : Type*} (F : Filling V (SideCircle q hμ × Bool) κ) {j : g.space → V}
    (hji : InjOn j (outerSet g x η \ openBands hμ x q η ε))
    (hstrip : ∀ (l : SideCircle q hμ) (b : Bool), F.strip (l, b) =
      j '' (l.band (withLinks x) η ε ''
        (sphere 0 1 ×ˢ Icc (-1 : ℝ) 1 ×ˢ {(faceLevel b : ℝ)})))
    {A : Set g.space} (hA : A ⊆ centralRegion (withLinks x) η (bandMargin ε 1) g q) :
    (⋃ i, F.strip i) ∩ j '' A = j '' (A ∩ (crushFibres hx hc (bandMargin_isMargin hm hε
      (show (1 : ℝ) ∈ Icc (-2) 2 by norm_num))).bundle) := by
  have h1 := hx.outerSet_diff_openBands hc hm hε (hμ := hμ)
  set hlo := bandMargin_isMargin hm hε (show (-1 : ℝ) ∈ Icc (-2) 2 by norm_num)
  have hface : ∀ (l : SideCircle q hμ) (b : Bool) (p : EuclideanSpace ℝ (Fin 2) × ℝ × ℝ),
      p ∈ sphere (0 : EuclideanSpace ℝ (Fin 2)) 1 ×ˢ Icc (-1 : ℝ) 1 ×ˢ {(faceLevel b : ℝ)} →
      (b = false ∧ l.band (withLinks x) η ε p ∈ (crushFibres hx hc hlo).bundle) ∨
        (b = true ∧ l.band (withLinks x) η ε p ∈
          centralRegion (withLinks x) η (bandMargin ε 1) g q ∩ (crushFibres hx hc
            (bandMargin_isMargin hm hε (show (1 : ℝ) ∈ Icc (-2) 2 by norm_num))).bundle) := by
    rintro l b ⟨z, u, t⟩ ⟨hz, hu, ht : t = (faceLevel b : ℝ)⟩
    cases b
    · refine .inl ⟨rfl, (hx.band_mem_bundle_iff hc hm l ⟨hz, hu, ?_⟩ hε hlo
        (bandMargin_mem hε (by norm_num)).2).2 ?_⟩
      · norm_num [ht, faceLevel]
      · simp [ht, faceLevel]
    · exact .inr ⟨rfl, (hx.iUnion_band_one hc hm hε).subset
        (mem_iUnion.2 ⟨l, _, ⟨hz, hu, by simp [ht, faceLevel]⟩, rfl⟩)⟩
  refine Subset.antisymm ?_ ?_
  · rintro _ ⟨hs, a, ha, rfl⟩
    obtain ⟨⟨l, b⟩, hs⟩ := mem_iUnion.1 hs
    rw [hstrip] at hs
    obtain ⟨_, ⟨p, hp, rfl⟩, hpa⟩ := hs
    rcases hface l b p hp with ⟨-, hb⟩ | ⟨-, hb⟩ <;>
      obtain rfl := hji (h1.superset (by first | exact .inr hb | exact .inl hb.1))
        (h1.superset (.inl (hA ha))) hpa
    · exact ((hx.disjoint_central_bundle hc hlo (not_le.1 ((bandMargin_le_iff hε).not.2
        (by norm_num)))).le_bot ⟨hA ha, hb⟩).elim
    · exact mem_image_of_mem j ⟨ha, hb.2⟩
  · rintro _ ⟨a, ⟨ha, hab⟩, rfl⟩
    refine ⟨?_, mem_image_of_mem j ha⟩
    obtain ⟨l, hl⟩ := mem_iUnion.1 ((hx.iUnion_band_one hc hm hε (hμ := hμ)).superset ⟨hA ha, hab⟩)
    obtain ⟨p, hp, rfl⟩ := hl
    refine mem_iUnion.2 ⟨(l, true), ?_⟩
    rw [hstrip]
    exact mem_image_of_mem j ⟨p, ⟨hp.1, hp.2.1, by simpa [faceLevel] using hp.2.2⟩, rfl⟩

/-- **A part over a closed chain of prisms is a union of spheres** if the space has potentials
of order three. -/
theorem isSphereUnion_chainPart {Y V : Type*} [TopologicalSpace Y] [TopologicalSpace V] [T2Space V]
    {ι κ ν : Type*} [Finite ι] [Finite κ] [Finite ν] (F : Filling V ι κ)
    (hreg : ∀ k, BallCut.IsBallPair (EuclideanSpace ℝ (Fin 3)) (F.region k) (F.rim k))
    {K : ν → Set V} (hK : F.CoreSplit K) {m : ν} {j : Y → V} {C Z B S : Set Y}
    (hj : ContinuousOn j C) (hji : InjOn j C) (hZ : Z ⊆ C) (hKm : K m = j '' Z)
    (hhor : F.horizontal = j '' (C ∩ B)) (hstrips : (⋃ i, F.strip i) ∩ K m = j '' (Z ∩ S))
    {π : Equiv.Perm (Fin 3)} (hπ : Equiv.Perm.sign π = 1)
    {Φ : (Fin 3 → ℝ) × ℝ → Y} (hΦ : ContinuousOn Φ (chainHexagon ×ˢ univ))
    (hΦim : Φ '' (chainHexagon ×ˢ univ) = Z)
    (hΦeq : ∀ h ∈ chainHexagon, ∀ h' ∈ chainHexagon, ∀ s s', Φ (h, s) = Φ (h', s') ↔
      ∃ m : ℤ, s' = s + m ∧ ∀ a, h' ((π ^ m) a) = h a)
    (hΦc : Φ '' ({w | w ∈ chainHexagon ∧ ∃ a, w a = 3 / 4} ×ˢ univ) = Z ∩ B)
    (hΦs : Φ '' ({w | w ∈ chainHexagon ∧ ∃ a, w a = 0} ×ˢ univ) = Z ∩ S)
    (hpot : HasPotentials (Multiplicative (ZMod 3)) V) : IsSphereUnion (hK.partSet m) := by
  classical
  rcases isEmpty_or_nonempty (hK.partSet m) with h0 | h0
  · exact fun z => (h0.false z).elim
  let j' : (Fin 3 → ℝ) × ℝ → hK.partSet m := fun p =>
    if h : j (Φ p) ∈ hK.partSet m then ⟨j (Φ p), h⟩ else h0.some
  have hmem : ∀ p ∈ chainHexagon ×ˢ (univ : Set ℝ), Φ p ∈ Z := fun p hp =>
    hΦim.subset (mem_image_of_mem Φ hp)
  have hj' : ∀ p ∈ chainHexagon ×ˢ (univ : Set ℝ), (j' p : V) = j (Φ p) := fun p hp => by
    have h : j (Φ p) ∈ hK.partSet m :=
      hK.subset_partSet m (hKm ▸ mem_image_of_mem j (hmem p hp))
    simp only [j', dif_pos h]
  have himage : ∀ {A : Set ((Fin 3 → ℝ) × ℝ)}, A ⊆ chainHexagon ×ˢ univ →
      ((↑) ⁻¹' (j '' (Φ '' A)) : Set (hK.partSet m)) = j' '' A := by
    intro A hA
    ext v
    constructor
    · rintro ⟨_, ⟨p, hp, rfl⟩, he⟩
      exact ⟨p, hp, Subtype.ext ((hj' p (hA hp)).trans he)⟩
    · rintro ⟨p, hp, rfl⟩
      exact ⟨_, mem_image_of_mem Φ hp, (hj' p (hA hp)).symm⟩
  have hsub : ∀ {P : (Fin 3 → ℝ) → Prop},
      {w | w ∈ chainHexagon ∧ P w} ×ˢ (univ : Set ℝ) ⊆ chainHexagon ×ˢ univ :=
    @fun _ p hp => ⟨hp.1.1, hp.2⟩
  obtain ⟨e⟩ := (hK.piece m).nonempty_homeomorph_sphere_of_chain
    (fun k => hK.isBallPair_piece_region m k (hreg k.1)) (π := π⁻¹) (by simp [hπ]) (Φ := j')
    (by
      rw [IsInducing.subtypeVal.continuousOn_iff]
      exact (hj.comp hΦ fun p hp => hZ (hmem p hp)).congr hj')
    (by rw [← himage Subset.rfl, hΦim, ← hKm]; rfl)
    (fun p hp p' hp' => by
      have hinj : j' p = j' p' ↔ Φ p = Φ p' := by
        refine ⟨fun h => hji (hZ (hmem p hp)) (hZ (hmem p' hp')) ?_, fun h => Subtype.ext ?_⟩
        · rw [← hj' p hp, ← hj' p' hp', h]
        · rw [hj' p hp, hj' p' hp', h]
      rw [hinj, hΦeq p.1 hp.1 p'.1 hp'.1 p.2 p'.2]
      refine exists_congr fun k => and_congr_right fun _ => ⟨fun h => funext fun a => ?_,
        fun h a => ?_⟩
      · have := h ((π ^ k)⁻¹ a)
        rw [Equiv.Perm.coe_inv, Equiv.apply_symm_apply] at this
        simpa [inv_zpow] using this
      · rw [h]
        simp)
    (by rw [← himage hsub, hΦc, hK.horizontal_piece, hKm, hhor, ← hji.image_inter hZ
      inter_subset_left, ← inter_assoc, inter_eq_left.2 hZ])
    (by rw [← himage hsub, hΦs, hK.iUnion_strip_piece, hstrips])
    (hK.hasPotentials_partSet m hpot)
  have : ConnectedSpace (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) :=
    isConnected_iff_connectedSpace.1
      (isConnected_sphere (by simp [← Module.finrank_eq_rank]) 0 zero_le_one)
  have : ConnectedSpace (hK.partSet m) := e.symm.surjective.connectedSpace e.symm.continuous
  exact isSphereUnion_iff_of_connectedSpace.2 ⟨e⟩

end NormalSurfaces
