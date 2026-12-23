import Canon.Other.Proofs.Lemmas.Manifold.Boundary.Sum
import Canon.Other.Proofs.Lemmas.Manifold.Interior.Loops
import Canon.Other.Proofs.Lemmas.Manifold.PeripheralRigid.SurfaceTree
import Canon.Other.Proofs.Lemmas.Manifold.Pi1Injective.Range
import Canon.Other.Proofs.Lemmas.Manifold.ProductLine
import Canon.Other.Proofs.Lemmas.Manifold.SurfaceComplexity.Basic
import Canon.Other.Proofs.Lemmas.Manifold.ThreeSurface.RimNullhomotopic
import Canon.Other.Proofs.Lemmas.Manifold.Waldhausen.Crossing
import Canon.Other.Proofs.Lemmas.Manifold.Waldhausen.Position.SideCrossing
import Canon.Other.Proofs.Lemmas.Topology.CollaredComplement
import Canon.Other.Proofs.Lemmas.Topology.SurfaceTree.Sides

/-!
# The groups of the pieces of two crossing surfaces

Two π₁-injective surfaces with collars cross along circles that are π₁-injective. Then what is left
of either off the other, and what is left of the manifold off both, is π₁-injective.

## Main results

* `Canon.isPi1Injective_sdiff_of_collar`
* `Canon.TwoSidedCut.isPi1Injective_compl`
* `Canon.Crossing.isPi1Injective_sdiff`
* `Canon.TwoSidedCut.isPi1Injective_compl_union`
* `Canon.SideCrossing.isPi1Injective_sdiff`
-/

noncomputable section

open Set Topology Function
open scoped unitInterval

namespace Canon

universe u

/-- The points of an open piece of a manifold, possibly with boundary, have simply connected open
neighbourhoods in each of their neighbourhoods. -/
theorem IsTopologicalManifoldWithBoundary.exists_simplyConnected_nhds_of_isOpenEmbedding {n : ℕ}
    [NeZero n] {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y]
    (hX : IsTopologicalManifoldWithBoundary n X) {i : Y → X} (hi : IsOpenEmbedding i) (y : Y)
    (O : Set Y) (hO : O ∈ 𝓝 y) :
    ∃ N : Set Y, IsOpen N ∧ y ∈ N ∧ N ⊆ O ∧ SimplyConnectedSpace N := by
  obtain ⟨N, hNO, hN, hy, hs⟩ :=
    hX.exists_isSimplyConnected_nhds (i y) (i '' O) (hi.image_mem_nhds.2 hO)
  have := hs.simplyConnectedSpace
  have e : i '' (i ⁻¹' N) = N := image_preimage_eq_of_subset (hNO.trans (image_subset_range _ _))
  let φ : ↥(i ⁻¹' N) ≃ₜ N :=
    ((hi.isEmbedding.comp IsEmbedding.subtypeVal).toHomeomorph).trans
      (Homeomorph.setCongr (by rw [range_comp, Subtype.range_coe, e]))
  exact ⟨i ⁻¹' N, hN.preimage hi.continuous, hy,
    fun z hz => hi.injective.mem_set_image.1 (hNO hz), φ.toHomotopyEquiv.simplyConnectedSpace⟩

variable {M : Type u} [TopologicalSpace M]

/-- What is left of a π₁-injective set off a π₁-injective part with a collar in it, closed in
it, is π₁-injective. -/
theorem isPi1Injective_sdiff_of_collar {Y L : Set M} (hLY : L ⊆ Y)
    (hL : IsClosed (Subtype.val ⁻¹' L : Set Y)) (hY : IsPi1Injective Y)
    (hnice : ∀ x : Y, ∀ O ∈ 𝓝 x,
      ∃ N : Set Y, IsOpen N ∧ x ∈ N ∧ N ⊆ O ∧ SimplyConnectedSpace N)
    (hinj : IsPi1Injective L) {Ω : Set (L × ℝ)} (hΩ : IsOpen Ω)
    (h₀ : ∀ s : L, ((s, 0) : L × ℝ) ∈ Ω)
    (hstar : ∀ p ∈ Ω, ∀ r ∈ Icc (0 : ℝ) 1, (p.1, r * p.2) ∈ Ω)
    {k : Ω → Y} (hk : IsOpenEmbedding k) (hk₀ : ∀ s, (k ⟨(s, 0), h₀ s⟩ : M) = s) :
    IsPi1Injective (Y \ L) := by
  let L' : Set Y := Subtype.val ⁻¹' L
  let φ : L' ≃ₜ L :=
    { toFun := fun z => ⟨z.1.1, z.2⟩
      invFun := fun z => ⟨⟨z.1, hLY z.2⟩, z.2⟩
      left_inv := fun z => rfl
      right_inv := fun z => rfl }
  let Φ : L' × ℝ ≃ₜ L × ℝ := φ.prodCongr (Homeomorph.refl ℝ)
  have hinj' : ∀ x : L', Injective
      (FundamentalGroup.map (⟨Subtype.val, continuous_subtype_val⟩ : C(L', Y)) x) := fun x => by
    refine fundamentalGroup_map_injective_of_comp
      (g := (⟨Subtype.val, continuous_subtype_val⟩ : C(Y, M))) ?_
    rw [show (⟨Subtype.val, continuous_subtype_val⟩ : C(Y, M)).comp
      (⟨Subtype.val, continuous_subtype_val⟩ : C(L', Y)) =
        (⟨Subtype.val, continuous_subtype_val⟩ : C(L, M)).comp (φ : C(L', L)) from rfl]
    intro a b h
    simp only [fundamentalGroup_map_comp_apply] at h
    refine (fundamentalGroup_map_injective_of_comp (g := (φ.symm : C(L, L'))) ?_) (hinj _ h)
    rw [show (φ.symm : C(L, L')).comp (φ : C(L', L)) = ContinuousMap.id L' from
      ContinuousMap.ext φ.symm_apply_apply]
    exact fundamentalGroup_map_id_injective _
  have h := injective_map_compl_of_collar hL hnice hinj' (hΩ.preimage Φ.continuous)
    (fun s => h₀ (φ s)) (fun p hp r hr => hstar _ hp r hr)
    (k := fun q => k ⟨Φ q.1, q.2⟩) (hk.comp ((Φ.sets rfl).isOpenEmbedding))
    (fun s => Subtype.ext (hk₀ (φ s)))
  let ι : C(↥L'ᶜ, M) := ⟨fun z => z.1.1, by fun_prop⟩
  have hι : IsEmbedding ι := IsEmbedding.subtypeVal.comp IsEmbedding.subtypeVal
  have hr : range ι = Y \ L := Set.ext fun z =>
    ⟨fun ⟨w, hw⟩ => hw ▸ ⟨w.1.2, w.2⟩, fun hz => ⟨⟨⟨z, hz.1⟩, hz.2⟩, rfl⟩⟩
  rw [← hr]
  refine isPi1Injective_range hι fun a l hl => ?_
  have h2 := (fundamentalGroup_map_injective_iff _ _).1 (h a) (Path.Homotopic.Quotient.mk l) ?_
  · rwa [← Path.Homotopic.Quotient.mk_refl, Path.Homotopic.Quotient.eq] at h2
  refine (fundamentalGroup_map_injective_iff _ _).1 (hY _) _ ?_
  rw [← Path.Homotopic.Quotient.mk_map, ← Path.Homotopic.Quotient.mk_map,
    ← Path.Homotopic.Quotient.mk_refl, Path.Homotopic.Quotient.eq]
  exact hl

namespace TwoSidedCut

variable [T2Space M]

/-- The complement of a π₁-injective surface with a collar is π₁-injective. -/
theorem isPi1Injective_compl (C : TwoSidedCut M) (hM : IsTopologicalManifoldWithBoundary 3 M)
    (hinj : IsPi1Injective C.surface) : IsPi1Injective C.surfaceᶜ := by
  have hu : IsPi1Injective (univ : Set M) := fun x => by
    refine fundamentalGroup_map_injective_of_comp
      (g := (⟨fun y => ⟨y, mem_univ y⟩, by fun_prop⟩ : C(M, (univ : Set M)))) ?_
    exact fundamentalGroup_map_id_injective x
  rw [show C.surfaceᶜ = univ \ C.surface from compl_eq_univ_sdiff _]
  exact isPi1Injective_sdiff_of_collar (subset_univ _)
    (C.isCompact.isClosed.preimage continuous_subtype_val) hu
    (hM.exists_simplyConnected_nhds_of_isOpenEmbedding (Homeomorph.Set.univ M).isOpenEmbedding)
    hinj isOpen_univ (fun _ => mem_univ _) (fun _ _ _ _ => mem_univ _)
    (k := fun q => ⟨C.collar q.1, mem_univ _⟩)
    ((Homeomorph.Set.univ M).symm.isOpenEmbedding.comp
      (C.isOpenEmbedding.comp (Homeomorph.Set.univ _).isOpenEmbedding))
    C.collar_zero

/-- The complement of a surface with a collar and of a part, open in a second such surface and
closed off the first, is π₁-injective when the first surface and the part are. -/
theorem isPi1Injective_compl_union (C C' : TwoSidedCut M)
    (hM : IsTopologicalManifoldWithBoundary 3 M) (hinj : IsPi1Injective C.surface) {L : Set M}
    (hL : L ⊆ C'.surface \ C.surface) (hLo : IsOpen (Subtype.val ⁻¹' L : Set C'.surface))
    (hLc : IsClosed (Subtype.val ⁻¹' L : Set ↥C.surfaceᶜ)) (hinj' : IsPi1Injective L) :
    IsPi1Injective (C.surface ∪ L)ᶜ := by
  rw [show (C.surface ∪ L)ᶜ = C.surfaceᶜ \ L from Set.ext fun z => by
    simp only [mem_compl_iff, mem_union, Set.mem_sdiff]; tauto]
  let g : (L × ℝ) × I → M := fun q =>
    C'.collar (⟨q.1.1.1, (hL q.1.1.2).1⟩, (q.2 : ℝ) * q.1.2)
  have hg : Continuous g := C'.isOpenEmbedding.continuous.comp
    (((continuous_subtype_val.comp (continuous_fst.comp continuous_fst)).subtype_mk _).prodMk
      (by fun_prop))
  let Ω : Set (L × ℝ) := {p | ∀ u, g (p, u) ∈ C.surfaceᶜ}
  have hΩ : IsOpen Ω := isOpen_iff_mem_nhds.2 fun p hp => by
    obtain ⟨U, V, hU, -, hpU, hV, hUV⟩ := generalized_tube_lemma (isCompact_singleton (x := p))
      (isCompact_univ (X := I)) (C.isCompact.isClosed.isOpen_compl.preimage hg)
      (by rintro ⟨q, u⟩ ⟨rfl : q = p, -⟩; exact hp u)
    exact Filter.mem_of_superset (hU.mem_nhds (hpU rfl)) fun q hq u =>
      hUV (mk_mem_prod hq (hV (mem_univ u)))
  have h₀ : ∀ s : L, ((s, 0) : L × ℝ) ∈ Ω := fun s u => by
    show C'.collar (⟨s.1, (hL s.2).1⟩, (u : ℝ) * 0) ∈ _
    rw [mul_zero, C'.collar_zero]
    exact (hL s.2).2
  let k : Ω → ↥C.surfaceᶜ := fun q => ⟨g (q.1, 1), q.2 1⟩
  have hk : IsOpenEmbedding k := by
    have hval : IsOpenEmbedding (Subtype.val : ↥C.surfaceᶜ → M) :=
      C.isCompact.isClosed.isOpen_compl.isOpenEmbedding_subtypeVal
    refine IsOpenEmbedding.of_comp _ hval ?_
    let j : L → C'.surface := fun s => ⟨s.1, (hL s.2).1⟩
    have hj : IsOpenEmbedding j :=
      ⟨IsEmbedding.of_comp (by fun_prop) continuous_subtype_val IsEmbedding.subtypeVal, by
        convert hLo using 1
        exact Set.ext fun z => ⟨fun ⟨s, hs⟩ => hs ▸ s.2, fun h => ⟨⟨z.1, h⟩, rfl⟩⟩⟩
    have : Subtype.val ∘ k = C'.collar ∘ (fun q : Ω => (j q.1.1, q.1.2)) := funext fun q => by
      simp [k, g, j]
    rw [this]
    exact C'.isOpenEmbedding.comp
      ((hj.prodMap IsOpenEmbedding.id).comp hΩ.isOpenEmbedding_subtypeVal)
  refine isPi1Injective_sdiff_of_collar (fun z hz => (hL hz).2) hLc (C.isPi1Injective_compl hM hinj)
    (hM.exists_simplyConnected_nhds_of_isOpenEmbedding
      C.isCompact.isClosed.isOpen_compl.isOpenEmbedding_subtypeVal)
    hinj' hΩ h₀ (fun p hp r hr u => ?_) hk (fun s => ?_)
  · have := hp (⟨r * (u : ℝ), mul_nonneg hr.1 u.2.1, mul_le_one₀ hr.2 u.2.1 u.2.2⟩ : I)
    show C'.collar (_, (u : ℝ) * (r * p.2)) ∈ _
    rwa [← mul_assoc, mul_comm (u : ℝ) r]
  · show C'.collar (_, ((1 : I) : ℝ) * 0) = _
    rw [mul_zero, C'.collar_zero]

end TwoSidedCut

/-- What is left of a π₁-injective properly embedded surface off one that it crosses along
π₁-injective circles is π₁-injective. -/
theorem Crossing.isPi1Injective_sdiff {S T : Set M} (C : Crossing S T (manifoldInterior 3 M))
    (hT : IsProperlyEmbeddedSurface T) (hTinj : IsPi1Injective T) (hS : IsClosed S)
    (hmeet : S ∩ T ∩ manifoldBoundary 3 M = T ∩ manifoldBoundary 3 M)
    (hinj : IsPi1Injective (S ∩ T ∩ manifoldInterior 3 M)) : IsPi1Injective (T \ S) := by
  set O := manifoldInterior 3 M
  have hTO : T \ S = (T ∩ O) \ (S ∩ T ∩ O) := Set.ext fun z => by
    refine ⟨fun h => ⟨⟨h.1, not_not.1 fun hz => h.2 ?_⟩, fun h' => h.2 h'.1.1⟩,
      fun h => ⟨h.1.1, fun hz => h.2 ⟨⟨hz, h.1.1⟩, h.1.2⟩⟩⟩
    exact (hmeet.ge ⟨h.1, hz⟩).1.1
  rw [hTO]
  have hY : IsPi1Injective (T ∩ O) := fun x => by
    have h := (hTinj _).comp (hT.interior_inclusion_injective x)
    intro a b hab
    refine h ?_
    simp only [comp_apply, ← fundamentalGroup_map_comp_apply]
    exact hab
  have hnice : ∀ x : ↥(T ∩ O), ∀ N ∈ 𝓝 x,
      ∃ U : Set ↥(T ∩ O), IsOpen U ∧ x ∈ U ∧ U ⊆ N ∧ SimplyConnectedSpace U := by
    have hopen : IsOpen O := isOpen_manifoldInterior
    refine hT.isSurface.exists_simplyConnected_nhds_of_isOpenEmbedding
      (i := Set.inclusion inter_subset_left) ⟨IsEmbedding.inclusion _, ?_⟩
    rw [range_inclusion]
    convert hopen.preimage (continuous_subtype_val : Continuous (Subtype.val : T → M)) using 1
    exact Set.ext fun z => ⟨fun h => h.2, fun h => ⟨z.2, h⟩⟩
  let Ω : Set (↥(S ∩ T ∩ O) × ℝ) := {p | |p.2| < 1}
  let k : Ω → ↥(T ∩ O) := fun q =>
    ⟨C.tube (q.1.1, ⟨q.1.2, abs_lt.1 q.2⟩, ⟨0, by simp⟩),
      (C.tube_mem_right _ _ _).2 rfl, C.tube_mem _⟩
  have hk : IsOpenEmbedding k := by
    refine ⟨IsEmbedding.of_comp ?_ continuous_subtype_val ?_, ?_⟩
    · exact (C.isOpenEmbedding_tube.continuous.comp (by fun_prop)).subtype_mk _
    · exact C.isOpenEmbedding_tube.isEmbedding.comp <|
        IsEmbedding.of_comp (g := fun q : ↥(S ∩ T ∩ O) × Ioo (-1 : ℝ) 1 × Ioo (-1 : ℝ) 1 =>
          (q.1, (q.2.1 : ℝ))) (by fun_prop) (by fun_prop) IsEmbedding.subtypeVal
    · rw [show range k = Subtype.val ⁻¹' range C.tube from ?_]
      · exact C.isOpenEmbedding_tube.isOpen_range.preimage continuous_subtype_val
      refine Subset.antisymm (range_subset_iff.2 fun q => mem_range_self _) ?_
      rintro z ⟨⟨p, a, b⟩, hz⟩
      have hb : (b : ℝ) = 0 := (C.tube_mem_right p a b).1 (hz ▸ z.2.1)
      refine ⟨⟨(p, a), abs_lt.2 a.2⟩, Subtype.ext ?_⟩
      show C.tube _ = _
      rw [← hz, show b = ⟨0, by simp⟩ from Subtype.ext hb]
  refine isPi1Injective_sdiff_of_collar (fun z hz => ⟨hz.1.2, hz.2⟩) ?_ hY hnice hinj
    (isOpen_lt continuous_snd.abs continuous_const) (fun _ => by simp) (fun p hp r hr => ?_)
    hk (fun s => C.tube_zero s)
  · convert hS.preimage (continuous_subtype_val : Continuous (Subtype.val : ↥(T ∩ O) → M)) using 1
    exact Set.ext fun z => ⟨fun h => h.1.1, fun h => ⟨⟨h, z.2.1⟩, z.2.2⟩⟩
  · show |r * p.2| < 1
    rw [abs_mul, abs_of_nonneg hr.1]
    exact lt_of_le_of_lt (mul_le_of_le_one_left (abs_nonneg _) hr.2) hp

/-- What is left of a π₁-injective surface with a collar off the edge and off some of the circles
along which a second set crosses it is π₁-injective when the circles off the edge are. -/
theorem SideCrossing.isPi1Injective_sdiff [T2Space M] {S : Set M} {D' : TwoSidedCut M}
    (C : SideCrossing S D'.surface (manifoldBoundary 3 M))
    (hT : IsTopologicalManifoldWithBoundary 2 D'.surface) (hTinj : IsPi1Injective D'.surface)
    {A : Set ↥(S ∩ D'.surface)} (hA : IsClopen A)
    (hinj : IsPi1Injective ((S ∩ D'.surface) \ manifoldBoundary 3 M)) :
    IsPi1Injective (D'.surface \ (Subtype.val '' A ∪ manifoldBoundary 3 M)) := by
  let T := D'.surface
  let E := manifoldBoundary 3 M
  have hbd : ∀ z : T, z ∈ manifoldBoundary 2 T ↔ (z : M) ∈ E := fun z => by
    rw [← hT.mem_manifoldBoundary_prod_real_iff (p := ((z, 0) : T × ℝ)),
      ← mem_manifoldBoundary_iff_of_isOpenEmbedding D'.isOpenEmbedding, D'.collar_zero]
  show IsPi1Injective (T \ (Subtype.val '' A ∪ E))
  rw [show T \ (Subtype.val '' A ∪ E) = (T \ E) \ (Subtype.val '' A \ E) from
    Set.ext fun z => by simp only [Set.mem_sdiff, mem_union]; tauto]
  let L := Subtype.val '' A \ E
  have hint : ∀ z : T, z ∈ manifoldInterior 2 T ↔ (z : M) ∉ E := fun z =>
    not_not.symm.trans (not_congr (hbd z))
  have hY : IsPi1Injective (T \ E) := by
    let ι : manifoldInterior 2 T → M := fun z => z.1.1
    have hι : IsEmbedding ι := IsEmbedding.subtypeVal.comp IsEmbedding.subtypeVal
    have hr : range ι = T \ E := Set.ext fun z =>
      ⟨fun ⟨w, hw⟩ => hw ▸ ⟨w.1.2, (hint _).1 w.2⟩,
        fun hz => ⟨⟨⟨z, hz.1⟩, (hint _).2 hz.2⟩, rfl⟩⟩
    rw [← hr]
    refine isPi1Injective_range hι fun a l hl => Path.Homotopic.Quotient.eq.1 ?_
    refine (fundamentalGroup_map_injective_iff _ _).1 (hT.interior_map_injective a) _ ?_
    refine (fundamentalGroup_map_injective_iff _ _).1 (hTinj _) _ ?_
    rw [← Path.Homotopic.Quotient.mk_map, ← Path.Homotopic.Quotient.mk_map,
      ← Path.Homotopic.Quotient.mk_refl, Path.Homotopic.Quotient.eq]
    exact hl
  have hnice : ∀ x : ↥(T \ E), ∀ N ∈ 𝓝 x,
      ∃ U : Set ↥(T \ E), IsOpen U ∧ x ∈ U ∧ U ⊆ N ∧ SimplyConnectedSpace U := by
    refine hT.exists_simplyConnected_nhds_of_isOpenEmbedding (i := Set.inclusion sdiff_subset)
      ⟨IsEmbedding.inclusion _, ?_⟩
    rw [range_inclusion]
    convert (isOpen_manifoldInterior (n := 2) (M := T)) using 1
    exact Set.ext fun z => ⟨fun h => (hint z).2 h.2, fun h => ⟨z.2, (hint z).1 h⟩⟩
  have hAo : IsOpen {p : ↥(S ∩ T) | p ∈ A ∧ (p : M) ∉ E} := hA.isOpen.inter C.isClopen_edge.1.isOpen_compl
  have hAc : IsClosed (Subtype.val '' A : Set M) := by
    have : CompactSpace ↥(S ∩ T) := isCompact_iff_compactSpace.1 C.isCompact_inter
    exact (hA.isClosed.isCompact.image continuous_subtype_val).isClosed
  have hLK : L ⊆ (S ∩ T) \ E := fun z hz => ⟨Subtype.coe_image_subset _ _ hz.1, hz.2⟩
  have hLinj : IsPi1Injective L := hinj.of_components_subset hLK fun y hy => by
    have hsub : connectedComponentIn ((S ∩ T) \ E) y ⊆ S ∩ T :=
      (connectedComponentIn_subset _ _).trans sdiff_subset
    intro z hz
    refine ⟨⟨⟨z, hsub hz⟩, ?_, rfl⟩, (connectedComponentIn_subset _ _ hz).2⟩
    have hpre : IsPreconnected
        (Subtype.val ⁻¹' connectedComponentIn ((S ∩ T) \ E) y : Set ↥(S ∩ T)) := by
      rw [← IsInducing.subtypeVal.isPreconnected_image, Subtype.image_preimage_coe,
        inter_eq_right.2 hsub]
      exact isPreconnected_connectedComponentIn
    obtain ⟨p, hpA, hpy⟩ := hy.1
    exact hpre.subset_isClopen hA
      ⟨p, show (p : M) ∈ connectedComponentIn ((S ∩ T) \ E) y by
        rw [hpy]; exact mem_connectedComponentIn (hLK hy), hpA⟩
      (show (⟨z, hsub hz⟩ : ↥(S ∩ T)) ∈ _ from hz)
  let j : L → ↥(S ∩ T) := Set.inclusion fun z hz => (hLK hz).1
  let k : {p : L × ℝ // |p.2| < 1} → ↥(T \ E) := fun q =>
    ⟨C.tube ⟨(j q.1.1, q.1.2, 0), q.2, by simp, fun h => absurd h q.1.1.2.2⟩,
      (C.mem_right _).2 rfl, fun h => q.1.1.2.2 ((C.mem_edge _).1 h).1⟩
  have hk : IsOpenEmbedding k := by
    refine ⟨IsEmbedding.of_comp ?_ continuous_subtype_val ?_, ?_⟩
    · exact (C.isOpenEmbedding_tube.continuous.comp (Continuous.subtype_mk (by fun_prop) _)).subtype_mk _
    · exact C.isOpenEmbedding_tube.isEmbedding.comp <|
        IsEmbedding.of_comp (g := fun q : SideCrossingDomain S T E => ((q.1.1 : M), q.1.2.1))
          (Continuous.subtype_mk (by fun_prop) _) (by fun_prop)
          ((IsEmbedding.subtypeVal.prodMap IsEmbedding.id).comp IsEmbedding.subtypeVal)
    · rw [show range k = Subtype.val ⁻¹'
        (C.tube '' ((fun q => q.1.1) ⁻¹' {p | p ∈ A ∧ (p : M) ∉ E})) from ?_]
      · exact (C.isOpenEmbedding_tube.isOpenMap _
          (hAo.preimage (continuous_fst.comp continuous_subtype_val))).preimage
          continuous_subtype_val
      refine Subset.antisymm (range_subset_iff.2 fun q => mem_image_of_mem _
        ⟨Subtype.val_injective.mem_set_image.1 q.1.1.2.1, q.1.1.2.2⟩) ?_
      rintro z ⟨⟨⟨p, a, b⟩, h1, h2, h3⟩, ⟨hpA, hpE⟩, hz⟩
      have hb : b = 0 := (C.mem_right _).1 (hz ▸ z.2.1)
      subst hb
      exact ⟨⟨(⟨p, mem_image_of_mem _ hpA, hpE⟩, a), h1⟩, Subtype.ext hz⟩
  refine isPi1Injective_sdiff_of_collar (fun z hz => ⟨(hLK hz).1.2, hz.2⟩) ?_ hY hnice hLinj
    (isOpen_lt continuous_snd.abs continuous_const) (fun _ => by simp) (fun p hp r hr => ?_)
    hk (fun s => C.tube_zero (j s))
  · convert hAc.preimage (continuous_subtype_val : Continuous (Subtype.val : ↥(T \ E) → M)) using 1
    exact Set.ext fun z => ⟨fun h => h.1, fun h => ⟨h, z.2.2⟩⟩
  · show |r * p.2| < 1
    rw [abs_mul, abs_of_nonneg hr.1]
    exact lt_of_le_of_lt (mul_le_of_le_one_left (abs_nonneg _) hr.2) hp

end Canon

end
