/-
The surgery along a family of spheres exists.
-/
import Canon.NormalSurfaces.Crushing.Proofs.SurgeryFamily

/-!
# Cutting and capping

A compact manifold cut at finitely many disjoint bicollared spheres is capped at every new end by
a point, with a coordinate space around it.

## Main results

* `NormalSurfaces.exists_familySurgery`.
-/

open Set Metric Filter Topology Function

noncomputable section

namespace NormalSurfaces

/-- Polar coordinates off the origin, with the radius for the level. -/
private theorem exists_polar :
    ∃ pol : ({0}ᶜ : Set (EuclideanSpace ℝ (Fin 3))) →
        (sphere (0 : EuclideanSpace ℝ (Fin 3)) 1) × ℝ,
      IsOpenEmbedding pol ∧ (∀ x, 0 < (pol x).2) ∧
      ∀ (v : (sphere (0 : EuclideanSpace ℝ (Fin 3)) 1)) (t : ℝ) (_ : 0 < t)
        (h : t • (v : (EuclideanSpace ℝ (Fin 3))) ≠ 0), pol ⟨_, h⟩ = (v, t) := by
  obtain ⟨h₀, hh₀⟩ := Manifold3.RoundSphere.exists_homeomorph_radial (EuclideanSpace ℝ (Fin 3))
  let pol : ({0}ᶜ : Set (EuclideanSpace ℝ (Fin 3))) →
      (sphere (0 : EuclideanSpace ℝ (Fin 3)) 1) × ℝ :=
    fun x => ((h₀.symm x).1, Real.exp (h₀.symm x).2)
  have hpol : IsOpenEmbedding pol :=
    (IsOpenEmbedding.id.prodMap (isOpen_Ioi.isOpenEmbedding_subtypeVal.comp
      Real.expOrderIso.toHomeomorph.isOpenEmbedding)).comp h₀.symm.isOpenEmbedding
  have hpol0 : ∀ x, 0 < (pol x).2 := fun x => Real.exp_pos _
  have hpol' : ∀ (v : (sphere (0 : EuclideanSpace ℝ (Fin 3)) 1)) (t : ℝ) (_ : 0 < t)
      (h : t • (v : (EuclideanSpace ℝ (Fin 3))) ≠ 0), pol ⟨_, h⟩ = (v, t) := by
    intro v t ht h
    have e : h₀.symm ⟨_, h⟩ = (v, Real.log t) :=
      h₀.symm_apply_eq.2 (Subtype.ext (by rw [hh₀, Real.exp_log ht]))
    simp [pol, e, Real.exp_log ht]
  exact ⟨pol, hpol, hpol0, hpol'⟩

/-- The capped space is the image of what is left outside the open slabs and of the closed balls
at the new ends, so it is compact. -/
private theorem compactSpace_capped {W : Type} [TopologicalSpace W] [CompactSpace W] [T2Space W]
    {ι : Type} [Finite ι] [TopologicalSpace (ι × Bool)]
    {c : ι → (sphere (0 : EuclideanSpace ℝ (Fin 3)) 1) × ℝ → W}
    (hc : ∀ i, IsOpenEmbedding (c i))
    (hd : ∀ i j, i ≠ j → Disjoint (range (c i)) (range (c j))) {M : Set W} (hMc : IsClosed M)
    (hMdef : M = ⋃ i, range fun v : (sphere (0 : EuclideanSpace ℝ (Fin 3)) 1) => c i (v, 0))
    (hcM : ∀ i (q : (sphere (0 : EuclideanSpace ℝ (Fin 3)) 1) × ℝ), c i q ∈ M → q.2 = 0)
    {V : Type} [TopologicalSpace V]
    {f : (Mᶜ : Set W) → V} {g : (ι × Bool) × (EuclideanSpace ℝ (Fin 3)) → V}
    (hf : IsOpenEmbedding f)
    (hg : IsOpenEmbedding g) (hcov : range f ∪ range g = univ)
    (hglue : ∀ i b v t (_ : 0 < t) (h : c i (v, cond b 1 (-1) * t) ∈ Mᶜ),
      f ⟨_, h⟩ = g ((i, b), t • (v : (EuclideanSpace ℝ (Fin 3))))) : CompactSpace V := by
  let sgn : Bool → ℝ := fun b => cond b 1 (-1)
  set Z : Set W := M ∪ ⋃ i, c i '' univ ×ˢ Ioo (-1 : ℝ) 1
  have hK : IsCompact (Subtype.val ⁻¹' Zᶜ : Set (Mᶜ : Set W)) := by
    rw [hMc.isOpen_compl.isOpenEmbedding_subtypeVal.isEmbedding.isCompact_iff,
      Subtype.image_preimage_coe, inter_eq_self_of_subset_right
        (compl_subset_compl.2 subset_union_left)]
    have hZ : M ∪ ⋃ i, c i '' univ ×ˢ Ioo (-1 : ℝ) 1 = ⋃ i, c i '' univ ×ˢ Ioo (-1 : ℝ) 1 :=
      union_eq_self_of_subset_left (hMdef ▸ iUnion_mono fun i => by
        rintro _ ⟨v, rfl⟩
        exact ⟨(v, 0), ⟨trivial, by norm_num⟩, rfl⟩) |>.trans rfl
    rw [hZ]
    exact ((isOpen_iUnion fun i =>
      (hc i).isOpenMap _ (isOpen_univ.prod isOpen_Ioo)).isClosed_compl).isCompact
  exact ⟨by
    rw [show (univ : Set V) = f '' (Subtype.val ⁻¹' Zᶜ) ∪ g '' univ ×ˢ closedBall 0 1 from ?_]
    · exact (hK.image hf.continuous).union
        ((isCompact_univ.prod (isCompact_closedBall 0 1)).image hg.continuous)
    refine (eq_univ_of_forall fun z => ?_).symm
    rcases hcov.ge (mem_univ z) with ⟨a, rfl⟩ | ⟨⟨k, x⟩, rfl⟩
    · by_cases ha : (a : W) ∈ Z
      · obtain ⟨i, ⟨v, t⟩, ⟨-, ht⟩, hvt⟩ := mem_iUnion.1 (ha.resolve_left a.2)
        have ht0 : t ≠ 0 := fun h => a.2 (hMdef.symm.subset (mem_iUnion.2 ⟨i, v, by rw [← hvt, h]⟩))
        refine .inr ⟨((i, decide (0 < t)), |t| • (v : (EuclideanSpace ℝ (Fin 3)))), ⟨trivial, ?_⟩,
            ?_⟩
        · simpa [mem_closedBall_zero_iff, norm_smul] using (abs_lt.2 ht).le
        have hs : sgn (decide (0 < t)) * |t| = t := by
          rcases lt_or_gt_of_ne ht0 with h | h
          · simp [sgn, abs_of_neg h, not_lt.2 h.le]
          · simp [sgn, abs_of_pos h, h]
        rw [← hglue i _ v |t| (abs_pos.2 ht0) (by rw [hs, hvt]; exact a.2)]
        exact congrArg f (Subtype.ext (show c i (v, _) = (a : W) by rw [hs]; exact hvt))
      · exact .inl ⟨a, ha, rfl⟩
    · by_cases hx : ‖x‖ ≤ 1
      · exact .inr ⟨(k, x), ⟨trivial, mem_closedBall_zero_iff.2 hx⟩, rfl⟩
      · have hx0 : x ≠ 0 := fun h => hx (by simp [h])
        obtain ⟨v, t, ht, rfl⟩ := exists_pos_smul_eq hx0
        have ht1 : 1 < t := by simpa [norm_smul, abs_of_pos ht] using hx
        have habs : ∀ b, |sgn b * t| = t := fun b => by cases b <;> simp [sgn, abs_of_pos ht]
        have hm : c k.1 (v, sgn k.2 * t) ∈ Mᶜ := fun h => by
          have h' : |sgn k.2 * t| = 0 := abs_eq_zero.2 (hcM _ _ h)
          linarith [habs k.2]
        refine .inl ⟨⟨_, hm⟩, ?_, hglue _ _ _ _ ht hm⟩
        rintro (h | h)
        · exact hm h
        obtain ⟨j, ⟨w, u⟩, ⟨-, hu⟩, hw⟩ := mem_iUnion.1 h
        obtain rfl : j = k.1 := by
          by_contra hne
          exact disjoint_left.1 (hd j k.1 hne) ⟨_, hw⟩ (mem_range_self _)
        have hu' : u = sgn k.2 * t := congrArg Prod.snd ((hc _).injective hw)
        linarith [abs_lt.2 (hu' ▸ hu : sgn k.2 * t ∈ Ioo (-1 : ℝ) 1), habs k.2]⟩

section Halves

variable {W : Type} [TopologicalSpace W] {ι : Type} [TopologicalSpace (ι × Bool)]
  [DiscreteTopology (ι × Bool)] {c : ι → sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 × ℝ → W}
  {M : Set W} {pol : ({0}ᶜ : Set (EuclideanSpace ℝ (Fin 3))) →
    sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 × ℝ}

/-- The halves of the bicollars, in polar coordinates, embed openly off the middles. -/
private theorem isOpenEmbedding_halves (hc : ∀ i, IsOpenEmbedding (c i))
    (hd : ∀ i j, i ≠ j → Disjoint (range (c i)) (range (c j))) (hMc : IsClosed M)
    (hpol : IsOpenEmbedding pol) (hpol0 : ∀ x, 0 < (pol x).2)
    (hemb : ∀ (k : ι × Bool) x, c k.1 ((pol x).1, cond k.2 1 (-1) * (pol x).2) ∈ Mᶜ) :
    IsOpenEmbedding fun e : (ι × Bool) × ({0}ᶜ : Set (EuclideanSpace ℝ (Fin 3))) =>
      (⟨c e.1.1 ((pol e.2).1, cond e.1.2 1 (-1) * (pol e.2).2), hemb e.1 e.2⟩ : (Mᶜ : Set W)) := by
  let sgn : Bool → ℝ := fun b => cond b 1 (-1)
  let emb : ι × Bool → ({0}ᶜ : Set (EuclideanSpace ℝ (Fin 3))) → W := fun k x =>
    c k.1 ((pol x).1, sgn k.2 * (pol x).2)
  let p : (ι × Bool) × ({0}ᶜ : Set (EuclideanSpace ℝ (Fin 3))) → (Mᶜ : Set W) := fun e =>
    ⟨emb e.1 e.2, hemb e.1 e.2⟩
  change IsOpenEmbedding p
  have hembk : ∀ k, IsOpenEmbedding (emb k) := fun k =>
    (hc k.1).comp ((IsOpenEmbedding.id.prodMap ((Homeomorph.mulLeft₀ (sgn k.2)
      (by cases k.2 <;> simp [sgn])).isOpenEmbedding)).comp hpol)
  have hpinj : Injective p := by
    rintro ⟨⟨i, b⟩, x⟩ ⟨⟨j, b'⟩, y⟩ h
    have h' : emb (i, b) x = emb (j, b') y := congrArg Subtype.val h
    obtain rfl : i = j := by
      by_contra hne
      exact disjoint_left.1 (hd i j hne) (mem_range_self _) ⟨_, h'.symm⟩
    have h2 : sgn b * (pol x).2 = sgn b' * (pol y).2 :=
      congrArg Prod.snd ((hc i).injective h')
    obtain rfl : b = b' := by
      have hx := hpol0 x
      have hy := hpol0 y
      cases b <;> cases b' <;> simp [sgn] at h2 ⊢ <;> linarith
    rw [(hembk _).injective h']
  refine .of_continuous_injective_isOpenMap ?_ hpinj fun S hS => ?_
  · exact (continuous_prod_of_discrete_left.2 fun k => (hembk k).continuous).subtype_mk _
  · rw [hMc.isOpen_compl.isOpenEmbedding_subtypeVal.isOpen_iff_image_isOpen, image_image]
    have : (fun e => (p e : W)) '' S = ⋃ k, emb k '' ((fun x => (k, x)) ⁻¹' S) := by
      ext w
      simp [p, Prod.exists]
    rw [this]
    exact isOpen_iUnion fun k => (hembk k).isOpenMap _ (hS.preimage (by fun_prop))

/-- A point off the halves and an end are separated by the closed slab at the end. -/
private theorem exists_separated_nhds [T2Space W] (hc : ∀ i, IsOpenEmbedding (c i))
    (hMdef : M = ⋃ i, range fun v : sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 => c i (v, 0))
    (hpol' : ∀ (v : sphere (0 : EuclideanSpace ℝ (Fin 3)) 1) (t : ℝ) (_ : 0 < t)
      (h : t • (v : EuclideanSpace ℝ (Fin 3)) ≠ 0), pol ⟨_, h⟩ = (v, t))
    (hemb : ∀ (k : ι × Bool) x, c k.1 ((pol x).1, cond k.2 1 (-1) * (pol x).2) ∈ Mᶜ)
    (a : (Mᶜ : Set W))
    (ha : a ∉ range fun e : (ι × Bool) × ({0}ᶜ : Set (EuclideanSpace ℝ (Fin 3))) =>
      (⟨c e.1.1 ((pol e.2).1, cond e.1.2 1 (-1) * (pol e.2).2), hemb e.1 e.2⟩ : (Mᶜ : Set W)))
    (b : (ι × Bool) × EuclideanSpace ℝ (Fin 3))
    (hb : b ∉ range fun e : (ι × Bool) × ({0}ᶜ : Set (EuclideanSpace ℝ (Fin 3))) =>
      (e.1, (e.2 : EuclideanSpace ℝ (Fin 3)))) :
    ∃ U ∈ 𝓝 a, ∃ O ∈ 𝓝 b, ∀ e : (ι × Bool) × ({0}ᶜ : Set (EuclideanSpace ℝ (Fin 3))),
      (⟨c e.1.1 ((pol e.2).1, cond e.1.2 1 (-1) * (pol e.2).2), hemb e.1 e.2⟩ : (Mᶜ : Set W)) ∈ U →
        (e.1, (e.2 : EuclideanSpace ℝ (Fin 3))) ∉ O := by
  subst hMdef
  let sgn : Bool → ℝ := fun b => cond b 1 (-1)
  obtain ⟨k, y⟩ := b
  obtain rfl : y = 0 := by
    by_contra h
    exact hb ⟨(k, ⟨y, h⟩), rfl⟩
  refine ⟨Subtype.val ⁻¹' (c k.1 '' univ ×ˢ Icc (-1 : ℝ) 1)ᶜ, ?_, {z | z.1 = k ∧ ‖z.2‖ < 1},
    ((isOpen_discrete {k}).prod (isOpen_lt continuous_norm continuous_const)).mem_nhds
      ⟨rfl, by simp⟩, ?_⟩
  · refine ((((isCompact_univ.prod isCompact_Icc).image (hc k.1).continuous).isClosed
      ).isOpen_compl.preimage continuous_subtype_val).mem_nhds ?_
    rintro ⟨⟨v, t⟩, -, hvt⟩
    have ht : t ≠ 0 := fun h => a.2 (mem_iUnion.2 ⟨k.1, v, by rw [← hvt, h]⟩)
    rcases lt_or_gt_of_ne ht with ht | ht
    · refine ha ⟨((k.1, false), ⟨(-t) • (v : (EuclideanSpace ℝ (Fin 3))),
        smul_ne_zero (neg_ne_zero.2 ht.ne) (ne_zero_of_mem_unit_sphere v)⟩), Subtype.ext ?_⟩
      show c k.1 ((pol _).1, sgn false * (pol _).2) = a
      rw [hpol' v (-t) (neg_pos.2 ht)]
      simpa [sgn] using hvt
    · refine ha ⟨((k.1, true), ⟨t • (v : (EuclideanSpace ℝ (Fin 3))),
        smul_ne_zero ht.ne' (ne_zero_of_mem_unit_sphere v)⟩), Subtype.ext ?_⟩
      show c k.1 ((pol _).1, sgn true * (pol _).2) = a
      rw [hpol' v t ht]
      simpa [sgn] using hvt
  · rintro ⟨k', x, hx0⟩ hx ⟨hk, hxn⟩
    obtain rfl : k' = k := hk
    refine hx ⟨_, ⟨trivial, abs_le.1 ?_⟩, rfl⟩
    obtain ⟨v, t, ht, rfl⟩ := exists_pos_smul_eq (show x ≠ 0 from hx0)
    dsimp only
    rw [show pol ⟨t • (v : (EuclideanSpace ℝ (Fin 3))), hx0⟩ = (v, t) from hpol' v t ht hx0]
    have : t < 1 := by simpa [norm_smul, abs_of_pos ht] using hxn
    rcases k' with ⟨i, _ | _⟩ <;> simp [abs_of_pos ht, this.le]

/-- A space covered by two open images of second countable spaces is second countable. -/
private theorem secondCountableTopology_of_cover {X Y V : Type*} [TopologicalSpace X]
    [TopologicalSpace Y] [TopologicalSpace V] [SecondCountableTopology X]
    [SecondCountableTopology Y] {f : X → V} {g : Y → V} (hf : IsOpenEmbedding f)
    (hg : IsOpenEmbedding g) (hcov : range f ∪ range g = univ) : SecondCountableTopology V := by
  let U : Bool → Set V := fun b => cond b (range f) (range g)
  have : ∀ b, SecondCountableTopology (U b) := by
    rintro (_ | _)
    · exact hg.isEmbedding.toHomeomorph.symm.isEmbedding.secondCountableTopology
    · exact hf.isEmbedding.toHomeomorph.symm.isEmbedding.secondCountableTopology
  exact TopologicalSpace.secondCountableTopology_of_countable_cover (U := U)
    (by rintro (_ | _); exacts [hg.isOpen_range, hf.isOpen_range])
    (eq_univ_of_forall fun z => by
      rcases hcov.ge (mem_univ z) with h | h
      exacts [mem_iUnion.2 ⟨true, h⟩, mem_iUnion.2 ⟨false, h⟩])

end Halves

/-- **Capping.**  A compact second countable locally connected space cut at finitely many disjoint
bicollared spheres closes up by points to a space with the same properties. -/
theorem exists_familySurgery {W : Type} [TopologicalSpace W] [CompactSpace W] [T2Space W]
    [SecondCountableTopology W] [LocallyConnectedSpace W] {ι : Type} [Finite ι]
    (c : ι → (sphere (0 : EuclideanSpace ℝ (Fin 3)) 1) × ℝ → W) (hc : ∀ i, IsOpenEmbedding (c i))
    (hd : ∀ i j, i ≠ j → Disjoint (range (c i)) (range (c j))) :
    ∃ (V : Type) (_ : TopologicalSpace V), CompactSpace V ∧ T2Space V ∧
      SecondCountableTopology V ∧ LocallyConnectedSpace V ∧
      ∃ s : FamilySurgery ι W V, s.c = c := by
  classical
  let : TopologicalSpace (ι × Bool) := ⊥
  have : DiscreteTopology (ι × Bool) := ⟨rfl⟩
  set M : Set W := ⋃ i, range fun v : (sphere (0 : EuclideanSpace ℝ (Fin 3)) 1) => c i (v, 0) with
      hMdef
  have hMc : IsClosed M := isClosed_iUnion_of_finite fun i =>
    (KneserMilnor.isCompact_range_middle (hc i).continuous).isClosed
  have hcM : ∀ i (q : (sphere (0 : EuclideanSpace ℝ (Fin 3)) 1) × ℝ), c i q ∈ M → q.2 = 0 := by
    intro i q hq
    obtain ⟨j, w, hw⟩ := mem_iUnion.1 hq
    by_cases hji : j = i
    · subst hji
      exact (congrArg Prod.snd ((hc j).injective hw)).symm
    · exact absurd ⟨_, hw⟩ (disjoint_right.1 (hd j i hji) (mem_range_self q))
  obtain ⟨pol, hpol, hpol0, hpol'⟩ := exists_polar
  -- the halves of a bicollar in polar coordinates, by the sign for the end
  let sgn : Bool → ℝ := fun b => cond b 1 (-1)
  let E := (ι × Bool) × ({0}ᶜ : Set (EuclideanSpace ℝ (Fin 3)))
  let emb : ι × Bool → ({0}ᶜ : Set (EuclideanSpace ℝ (Fin 3))) → W := fun k x =>
    c k.1 ((pol x).1, sgn k.2 * (pol x).2)
  have hemb : ∀ k x, emb k x ∈ Mᶜ := fun k x h => by
    have h0 := hcM _ _ h
    rcases k with ⟨i, _ | _⟩ <;>
      simp only [sgn, cond, neg_mul, one_mul, neg_eq_zero] at h0 <;>
      exact (ne_of_gt (hpol0 x)) h0
  let p : E → (Mᶜ : Set W) := fun e => ⟨emb e.1 e.2, hemb _ _⟩
  let q : E → (ι × Bool) × (EuclideanSpace ℝ (Fin 3)) := fun e => (e.1, e.2)
  have hp : IsOpenEmbedding p := isOpenEmbedding_halves hc hd hMc hpol hpol0 hemb
  have hq : IsOpenEmbedding q :=
    IsOpenEmbedding.id.prodMap isOpen_compl_singleton.isOpenEmbedding_subtypeVal
  obtain ⟨V, _, f, g, hf, hg, hcov, hT2, hfg⟩ := KneserMilnor.exists_glued hp hq fun a ha b hb =>
    exists_separated_nhds hc hMdef hpol' hemb a ha b hb
  have hglue : ∀ i b v t (ht : 0 < t) (h : c i (v, sgn b * t) ∈ Mᶜ),
      f ⟨_, h⟩ = g ((i, b), t • (v : (EuclideanSpace ℝ (Fin 3)))) := fun i b v t ht h => by
    refine (hfg _ _).2 ⟨((i, b), ⟨t • (v : (EuclideanSpace ℝ (Fin 3))),
      smul_ne_zero ht.ne' (ne_zero_of_mem_unit_sphere v)⟩), Subtype.ext ?_, rfl⟩
    simp [p, emb, hpol' v t ht]
  have hcompact : CompactSpace V := compactSpace_capped hc hd hMc hMdef hcM hf hg hcov hglue
  have hsc : SecondCountableTopology V := secondCountableTopology_of_cover hf hg hcov
  have : LocallyConnectedSpace (Mᶜ : Set W) := hMc.isOpen_compl.locallyConnectedSpace
  have : LocallyConnectedSpace ((ι × Bool) × (EuclideanSpace ℝ (Fin 3))) := inferInstance
  have hlc : LocallyConnectedSpace V := locallyConnectedSpace_of_cover hf hg hcov
  refine ⟨V, inferInstance, hcompact, hT2, hsc, hlc, ?_⟩
  let m : W → V := fun w =>
    if h : w ∈ Mᶜ then f ⟨w, h⟩ else g (((mem_iUnion.1 (not_not.1 h)).choose, true), 0)
  have hm : ∀ w (h : w ∈ Mᶜ), m w = f ⟨w, h⟩ := fun w h => dif_pos h
  exact ⟨{
    c := c
    cap := fun i b x => g ((i, b), x)
    map := m
    isOpenEmbedding_c := hc
    disjoint_c := hd
    isOpenEmbedding_cap := fun i b => hg.comp (.of_continuous_injective_isOpenMap
      (by fun_prop) (fun x y h => congrArg Prod.snd h) fun S hS => by
        rw [show (fun x : (EuclideanSpace ℝ (Fin 3)) => ((i, b), x)) '' S = {(i, b)} ×ˢ S by rw
            [singleton_prod]]
        exact (isOpen_discrete _).prod hS)
    injective_centre := fun k k' h => congrArg Prod.fst (hg.injective h)
    isOpenEmbedding_map := by
      rw [show (Mᶜ : Set W).domRestrict m = f from funext fun a => hm a a.2]
      exact hf
    image_map := by
      rw [← hMdef]
      ext z
      constructor
      · rintro ⟨w, hw, rfl⟩ ⟨k, hk⟩
        rw [hm w hw] at hk
        obtain ⟨e, -, he⟩ := (hfg _ _).1 hk.symm
        exact e.2.2 (congrArg Prod.snd he)
      · intro hz
        rcases hcov.ge (mem_univ z) with ⟨a, rfl⟩ | ⟨⟨k, x⟩, rfl⟩
        · exact ⟨a, a.2, hm a a.2⟩
        · have hx : x ≠ 0 := fun h => hz ⟨k, by rw [h]⟩
          exact ⟨p (k, ⟨x, hx⟩), (p (k, ⟨x, hx⟩)).2,
            (hm _ _).trans ((hfg _ _).2 ⟨(k, ⟨x, hx⟩), rfl, rfl⟩)⟩
    map_pos := fun i v t ht => by
      have h : c i (v, sgn true * t) ∈ Mᶜ := fun h => ht.ne' (by simpa [sgn] using hcM _ _ h)
      have e := (hm _ h).trans (hglue i true v t ht h)
      simpa [sgn] using e
    map_neg := fun i v t ht => by
      have h : c i (v, sgn false * (-t)) ∈ Mᶜ := fun h => ht.ne (by simpa [sgn] using hcM _ _ h)
      have e := (hm _ h).trans (hglue i false v (-t) (neg_pos.2 ht) h)
      simpa [sgn] using e }, rfl⟩

end NormalSurfaces
