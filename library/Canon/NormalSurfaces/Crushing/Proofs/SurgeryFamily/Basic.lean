/-
Surgeries along finite families of disjoint spheres: the basic facts.
-/
import Canon.NormalSurfaces.Crushing.Proofs.SphereSurgery
import Mathlib.Analysis.Normed.Module.Connected

/-!
# Surgeries along families of spheres

The bicollars, caps and identification of a surgery along a family of spheres, and the facts used
to undo one sphere at a time.

## Main definitions and results

* `NormalSurfaces.IsSeparatingBicollar c`: the ends of the bicollar are on different sides.
* `NormalSurfaces.FamilySurgery ι W V`: `V` is the result of a surgery of `W` along a family.
* `NormalSurfaces.FamilySurgery.connectedComponent_cap_ne`.
-/

open Set Metric Filter Topology Function

noncomputable section

namespace NormalSurfaces

variable {W V : Type} [TopologicalSpace W] [TopologicalSpace V]

/-- The middle sphere of the bicollar separates the two ends: no connected set off the sphere has
points of the levels one and minus one. -/
def IsSeparatingBicollar (c : (sphere (0 : EuclideanSpace ℝ (Fin 3)) 1) × ℝ → W) : Prop :=
  ∀ (C : Set W) (v w : (sphere (0 : EuclideanSpace ℝ (Fin 3)) 1)), IsPreconnected C → Disjoint C
      (range fun u : (sphere (0 : EuclideanSpace ℝ (Fin 3)) 1) => c (u, 0)) →
    c (v, 1) ∈ C → c (w, -1) ∉ C

/-- In a union of spheres every bicollar separates. -/
theorem IsSphereUnion.isSeparatingBicollar [T2Space W] [LocallyConnectedSpace W]
    (hW : IsSphereUnion W) {c : (sphere (0 : EuclideanSpace ℝ (Fin 3)) 1) × ℝ → W}
        (hc : IsOpenEmbedding c) : IsSeparatingBicollar c := by
  intro C v w hC hCm hv hw
  have : PreconnectedSpace (sphere (0 : EuclideanSpace ℝ (Fin 3)) 1) :=
    Subtype.preconnectedSpace (isPreconnected_sphere KneserMilnor.one_lt_rank_space 0 1)
  set D := connectedComponent (c (v, 1))
  have : PreconnectedSpace D := Subtype.preconnectedSpace isPreconnected_connectedComponent
  obtain ⟨e⟩ : Nonempty (D ≃ₜ (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1)) := hW _
  let c₀ : (sphere (0 : EuclideanSpace ℝ (Fin 3)) 1) × ℝ → D := fun q =>
    ⟨c q, (isPreconnected_range hc.continuous).subset_connectedComponent (mem_range_self _)
      (mem_range_self q)⟩
  have hc₀ : IsOpenEmbedding c₀ := IsOpenEmbedding.of_comp c₀
    isOpen_connectedComponent.isOpenEmbedding_subtypeVal hc
  obtain ⟨P, N, hP, hN, hPN, hu, -, -, hp, hn⟩ := KneserMilnor.exists_sides hc₀
    (KneserMilnor.not_isPreconnected_compl_sphere_of_homeomorph e hc₀)
  have hCD : C ⊆ D := hC.subset_connectedComponent hv
  have hC' : IsPreconnected (Subtype.val ⁻¹' C : Set D) :=
    hC.preimage_of_isOpenMap Subtype.val_injective isOpen_connectedComponent.isOpenMap_subtype_val
      (by rwa [Subtype.range_coe])
  have hsub : (Subtype.val ⁻¹' C : Set D) ⊆ P ∪ N := by
    rw [hu]
    rintro y hy ⟨u, hu⟩
    exact disjoint_left.1 hCm hy ⟨u, congrArg Subtype.val hu⟩
  rcases hC'.subset_or_subset hP hN hPN hsub with h | h
  · exact disjoint_left.1 hPN (h (show c₀ (w, -1) ∈ Subtype.val ⁻¹' C from hw))
      (hn w (-1) (by norm_num))
  · exact disjoint_left.1 hPN (hp v 1 one_pos)
      (h (show c₀ (v, 1) ∈ Subtype.val ⁻¹' C from hv))

/-- A three-sphere less finitely many points is connected. -/
theorem isPreconnected_diff_finite {D : Set W} (e : D ≃ₜ (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1))
    {F : Set W} (hF : F.Finite)
    {p : W} (hp : p ∈ D) (hpF : p ∈ F) : IsPreconnected (D \ F) := by
  have : Fact (Module.finrank ℝ (EuclideanSpace ℝ (Fin 4)) = 3 + 1) := ⟨finrank_euclideanSpace_fin⟩
  let f := stereographic' 3 (e ⟨p, hp⟩)
  let h : (EuclideanSpace ℝ (Fin 3)) → W := fun z => (e.symm (f.symm z) : W)
  have hsrc : ∀ z, f.symm z ≠ e ⟨p, hp⟩ := fun z => by
    have hz : z ∈ f.target := by rw [stereographic'_target]; trivial
    have := f.map_target hz
    rwa [stereographic'_source] at this
  have hinj : Injective h := fun a b hab => by
    have := e.symm.injective (Subtype.ext hab)
    exact f.symm.injOn (by simp [f]) (by simp [f]) this
  have himg : D \ F = h '' (h ⁻¹' F)ᶜ := by
    ext x
    constructor
    · rintro ⟨hx, hxF⟩
      have hxs : e ⟨x, hx⟩ ∈ f.source := by
        rw [stereographic'_source]
        intro he
        obtain rfl : x = p := congrArg Subtype.val (e.injective (mem_singleton_iff.1 he))
        exact hxF hpF
      have hx' : h (f (e ⟨x, hx⟩)) = x := by simp [h, f.left_inv hxs]
      exact ⟨_, fun hF' => hxF (hx' ▸ hF'), hx'⟩
    · rintro ⟨z, hz, rfl⟩
      exact ⟨(e.symm _).2, hz⟩
  have hcont : Continuous h := continuous_subtype_val.comp (e.symm.continuous.comp
    (continuousOn_univ.1 (by simpa [f] using f.continuousOn_symm)))
  rw [himg]
  exact ((hF.preimage hinj.injOn).countable.isPathConnected_compl_of_one_lt_rank
    KneserMilnor.one_lt_rank_space).isConnected.isPreconnected.image _ hcont.continuousOn

/-- A space covered by two locally connected open parts is locally connected. -/
theorem locallyConnectedSpace_of_cover {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y]
    [LocallyConnectedSpace X] [LocallyConnectedSpace Y] {f : X → W} {g : Y → W}
    (hf : IsOpenEmbedding f) (hg : IsOpenEmbedding g) (hcov : range f ∪ range g = univ) :
    LocallyConnectedSpace W := by
  have key : ∀ {Z : Type} [TopologicalSpace Z] [LocallyConnectedSpace Z] {h : Z → W}
      (_ : IsOpenEmbedding h) (z : Z), ∀ U ∈ 𝓝 (h z),
      ∃ O ⊆ U, IsOpen O ∧ h z ∈ O ∧ IsConnected O := by
    intro Z _ _ h hh z U hU
    obtain ⟨O, hOU, hO, hzO, hOc⟩ := locallyConnectedSpace_iff_subsets_isOpen_isConnected.1
      ‹_› z _ (hh.continuous.continuousAt.preimage_mem_nhds hU)
    exact ⟨h '' O, image_subset_iff.2 hOU, hh.isOpenMap _ hO, mem_image_of_mem h hzO,
      hOc.image _ hh.continuous.continuousOn⟩
  refine locallyConnectedSpace_iff_subsets_isOpen_isConnected.2 fun x U hU => ?_
  rcases hcov.ge (mem_univ x) with ⟨z, rfl⟩ | ⟨z, rfl⟩
  · exact key hf z U hU
  · exact key hg z U hU

/-- `V` arises from `W` by surgery along the middle spheres of the disjoint bicollars `c i`: off
these the spaces agree by `map`, and the ends are closed by the centres of the charts `cap i`,
the positive one for `true`. -/
structure FamilySurgery (ι : Type) (W V : Type) [TopologicalSpace W] [TopologicalSpace V] where
  /-- The bicollars. -/
  c : ι → (sphere (0 : EuclideanSpace ℝ (Fin 3)) 1) × ℝ → W
  /-- The charts about the new points. -/
  cap : ι → Bool → (EuclideanSpace ℝ (Fin 3)) → V
  /-- The identification off the spheres. -/
  map : W → V
  isOpenEmbedding_c : ∀ i, IsOpenEmbedding (c i)
  disjoint_c : ∀ i j, i ≠ j → Disjoint (range (c i)) (range (c j))
  isOpenEmbedding_cap : ∀ i b, IsOpenEmbedding (cap i b)
  injective_centre : Injective fun q : ι × Bool => cap q.1 q.2 0
  isOpenEmbedding_map :
    IsOpenEmbedding ((⋃ i, range fun v : (sphere (0 : EuclideanSpace ℝ (Fin 3)) 1) => c i
        (v, 0))ᶜ.domRestrict map)
  image_map : map '' (⋃ i, range fun v : (sphere (0 : EuclideanSpace ℝ (Fin 3)) 1) => c i (v, 0))ᶜ =
    (range fun q : ι × Bool => cap q.1 q.2 0)ᶜ
  map_pos : ∀ i v t, 0 < t → map (c i (v, t)) = cap i true (t • (v : (EuclideanSpace ℝ (Fin 3))))
  map_neg : ∀ i v t, t < 0 → map (c i (v, t)) = cap i false
      ((-t) • (v : (EuclideanSpace ℝ (Fin 3))))

namespace FamilySurgery

variable {ι : Type} (s : FamilySurgery ι W V)

/-- The middle spheres. -/
def middles : Set W :=
  ⋃ i, range fun v : (sphere (0 : EuclideanSpace ℝ (Fin 3)) 1) => s.c i (v, 0)

/-- The new points. -/
def centres : Set V :=
  range fun q : ι × Bool => s.cap q.1 q.2 0

/-- A bicollar meets the middle spheres in its own one alone. -/
theorem c_mem_middles_iff {i : ι} {v : (sphere (0 : EuclideanSpace ℝ (Fin 3)) 1)} {t : ℝ} : s.c i
    (v, t) ∈ s.middles ↔ t = 0 := by
  constructor
  · intro h
    obtain ⟨j, w, hw⟩ := mem_iUnion.1 h
    by_cases hji : j = i
    · subst hji
      exact (congrArg Prod.snd ((s.isOpenEmbedding_c j).injective hw)).symm
    · exact absurd ⟨_, hw⟩ (disjoint_right.1 (s.disjoint_c j i hji) (mem_range_self (v, t)))
  · rintro rfl
    exact mem_iUnion.2 ⟨i, v, rfl⟩

/-- The identification is continuous. -/
theorem continuousOn_map : ContinuousOn s.map s.middlesᶜ :=
  continuousOn_iff_continuous_domRestrict.2 s.isOpenEmbedding_map.continuous

/-- The identification is injective. -/
theorem injOn_map : InjOn s.map s.middlesᶜ :=
  injOn_iff_injective.2 s.isOpenEmbedding_map.injective

/-- The identification takes no new point as a value. -/
theorem map_notMem_centres {x : W} (hx : x ∉ s.middles) : s.map x ∉ s.centres :=
  s.image_map.subset (mem_image_of_mem s.map hx)

/-- A cap meets the new points in its own centre alone. -/
theorem cap_notMem_centres {i : ι} {b : Bool} {x : (EuclideanSpace ℝ (Fin 3))} (hx : x ≠ 0) :
    s.cap i b x ∉ s.centres := by
  obtain ⟨v, t, ht, rfl⟩ := exists_pos_smul_eq hx
  cases b
  · rw [← neg_neg t, ← s.map_neg i v (-t) (neg_lt_zero.2 ht)]
    exact s.map_notMem_centres (mt s.c_mem_middles_iff.1 (neg_ne_zero.2 ht.ne'))
  · rw [← s.map_pos i v t ht]
    exact s.map_notMem_centres (mt s.c_mem_middles_iff.1 ht.ne')

/-- A point of a cap off its centre is that of a point of the bicollar off the middle. -/
theorem exists_map_c_eq_cap (i : ι) (b : Bool) {z : EuclideanSpace ℝ (Fin 3)} (hz : z ≠ 0) :
    ∃ q : (sphere (0 : EuclideanSpace ℝ (Fin 3)) 1) × ℝ,
      q.2 ≠ 0 ∧ s.map (s.c i q) = s.cap i b z ∧ |q.2| = ‖z‖ := by
  obtain ⟨v, t, ht, rfl⟩ := exists_pos_smul_eq hz
  cases b
  · exact ⟨(v, -t), neg_ne_zero.2 ht.ne', by simp [s.map_neg i v (-t) (neg_lt_zero.2 ht)],
      by simp [norm_smul, abs_of_pos ht]⟩
  · exact ⟨(v, t), ht.ne', s.map_pos i v t ht, by simp [norm_smul, abs_of_pos ht]⟩

/-- The middle spheres are closed. -/
theorem isClosed_middles [Finite ι] [T2Space W] : IsClosed s.middles :=
  isClosed_iUnion_of_finite fun i =>
    (KneserMilnor.isCompact_range_middle (s.isOpenEmbedding_c i).continuous).isClosed

include s in
/-- With no sphere the surgery is a homeomorphism. -/
theorem isSphereUnion_iff_of_isEmpty [IsEmpty ι] : IsSphereUnion W ↔ IsSphereUnion V := by
  have hm : s.middles = ∅ := by simp [middles]
  have hmem : ∀ x, x ∈ s.middlesᶜ := fun x => by simp [hm]
  have hf : IsOpenEmbedding s.map := .of_continuous_injective_isOpenMap
    (continuousOn_univ.1 (s.continuousOn_map.mono fun x _ => hmem x))
    (fun a b h => s.injOn_map (hmem a) (hmem b) h) fun T hT =>
      KneserMilnor.isOpen_image_of_domRestrict s.isOpenEmbedding_map (fun x _ => hmem x) hT
  have hsurj : Surjective s.map := fun y => by
    obtain ⟨x, -, hx⟩ := s.image_map.superset (show y ∈ s.centresᶜ by simp [centres])
    exact ⟨x, hx⟩
  let e : W ≃ₜ V := hf.isEmbedding.toHomeomorphOfSurjective hsurj
  exact ⟨fun h => h.of_homeomorph e, fun h => h.of_homeomorph e.symm⟩

/-- The two ends of a separating sphere are closed in different components. -/
theorem connectedComponent_cap_ne [Finite ι] [T2Space W] (hV : IsSphereUnion V) {i : ι}
    (hi : IsSeparatingBicollar (s.c i)) :
    connectedComponent (s.cap i true 0) ≠ connectedComponent (s.cap i false 0) := by
  intro h
  set A := connectedComponent (s.cap i true 0)
  obtain ⟨v⟩ : Nonempty (sphere (0 : EuclideanSpace ℝ (Fin 3)) 1) :=
      (NormedSpace.sphere_nonempty.2 zero_le_one).to_subtype
  obtain ⟨e⟩ : Nonempty (A ≃ₜ (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1)) := hV _
  have hmem : ∀ b, s.cap i b (v : (EuclideanSpace ℝ (Fin 3))) ∈ A \ s.centres := fun b => by
    refine ⟨?_, s.cap_notMem_centres (ne_zero_of_mem_unit_sphere v)⟩
    have := (isPreconnected_range (s.isOpenEmbedding_cap i b).continuous).subset_connectedComponent
      (mem_range_self (0 : EuclideanSpace ℝ (Fin 3))) (mem_range_self
          (v : (EuclideanSpace ℝ (Fin 3))))
    cases b
    · rwa [← h] at this
    · exact this
  have : Nonempty W := ⟨s.c i (v, 0)⟩
  obtain ⟨k, hk, hko, -⟩ :=
    KneserMilnor.exists_leftInverse s.isClosed_middles.isOpen_compl s.isOpenEmbedding_map
  have hsub : A \ s.centres ⊆ s.map '' s.middlesᶜ := fun x hx => s.image_map.superset hx.2
  have hC : IsPreconnected (k '' (A \ s.centres)) :=
    (isPreconnected_diff_finite e (finite_range _) mem_connectedComponent
      ⟨(i, true), rfl⟩).image _
      ((continuousOn_iff_continuous_domRestrict.2 hko.continuous).mono hsub)
  refine hi _ v v hC ?_ ⟨_, hmem true, ?_⟩ ⟨_, hmem false, ?_⟩
  · rw [disjoint_left]
    rintro _ ⟨y, hy, rfl⟩ hym
    obtain ⟨x, hx, rfl⟩ := hsub hy
    rw [hk x hx] at hym
    exact hx (mem_iUnion.2 ⟨i, hym⟩)
  · rw [show (v : (EuclideanSpace ℝ (Fin 3))) = (1 : ℝ) • (v : (EuclideanSpace ℝ (Fin 3))) by simp,
        ← s.map_pos i v 1 one_pos,
      hk _ (mt s.c_mem_middles_iff.1 one_ne_zero)]
  · rw [show (v : (EuclideanSpace ℝ (Fin 3))) = (-(-1) : ℝ) • (v : (EuclideanSpace ℝ (Fin 3))) by
        simp, ← s.map_neg i v (-1) (by norm_num),
      hk _ (mt s.c_mem_middles_iff.1 (by norm_num))]

end FamilySurgery

end NormalSurfaces
