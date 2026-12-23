/-
The surgeries of the crushing procedure are surgeries along 2-spheres.
-/
import Canon.Lemmas.Links3.Topology.SurgeryCaps
import Canon.NormalSurfaces.Crushing.Proofs.SurgeryFamily.Basic

/-!
# Surgeries with caps in polar coordinates

The proofs on crushing record a surgery along one or finitely many 2-spheres by bicollars of the
spheres and charts about the new points, the centres of the balls glued in
(`NormalSurfaces.SphereSurgery`, `NormalSurfaces.FamilySurgery`).  Between Hausdorff spaces these
are the official surgeries along sets that consist of 2-spheres, `Published3.IsSphereSurgery`.

## Main results

* `Published3.Links.SphereSurgery.exists_sphereSurgery_iff`: surgery along one sphere.
* `Published3.Links.SphereSurgery.exists_familySurgery_iff`: surgery along finitely many spheres.
-/

open Set Metric Topology Function Published3.SurgeryCaps

namespace Published3.Links.SphereSurgery

/-- A copy of a space in a disjoint union of copies is open. -/
theorem isOpenEmbedding_prodMk {ι F : Type*} [TopologicalSpace ι] [DiscreteTopology ι]
    [TopologicalSpace F] (i : ι) : IsOpenEmbedding (Prod.mk i : F → ι × F) := by
  refine ⟨.of_comp (by fun_prop) continuous_snd .id, ?_⟩
  have h : range (Prod.mk i : F → ι × F) = Prod.fst ⁻¹' {i} := by
    ext ⟨j, x⟩
    simp [eq_comm]
  rw [h]
  exact (isOpen_discrete _).preimage continuous_fst

/-- Disjoint bicollars are together a bicollar of a disjoint union. -/
theorem isOpenEmbedding_bicollars {ι F W : Type*} [TopologicalSpace ι] [DiscreteTopology ι]
    [TopologicalSpace F] [TopologicalSpace W] {c : ι → F × ℝ → W} (hc : ∀ i, IsOpenEmbedding (c i))
    (hd : ∀ i j, i ≠ j → Disjoint (range (c i)) (range (c j))) :
    IsOpenEmbedding fun p : (ι × F) × ℝ => c p.1.1 (p.1.2, p.2) := by
  have h : IsOpenEmbedding fun p : ι × (F × ℝ) => c p.1 p.2 := by
    refine .of_continuous_injective_isOpenMap
      (continuous_prod_of_discrete_left.2 fun i => (hc i).continuous) ?_
      (isOpenMap_prod_of_discrete_left.2 fun i => (hc i).isOpenMap)
    rintro ⟨i, p⟩ ⟨j, q⟩ h
    obtain rfl : i = j := by_contra fun hij => disjoint_left.1 (hd i j hij) ⟨p, rfl⟩ ⟨q, h.symm⟩
    exact Prod.ext rfl ((hc i).injective h)
  exact h.comp (Homeomorph.prodAssoc _ _ _).isOpenEmbedding

/-- **Surgery along a 2-sphere.**  Let `W` and `V` be Hausdorff spaces.  There is a surgery with
caps from `W` to `V` along the subset `S` exactly when `S` is a 2-sphere and `V` is the result of
the official surgery of `W` along `S`. -/
theorem exists_sphereSurgery_iff {W V : Type*} [TopologicalSpace W] [T2Space W]
    [TopologicalSpace V] [T2Space V] {S : Set W} :
    (∃ s : NormalSurfaces.SphereSurgery W V, s.middle = S) ↔
      Nonempty (sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 ≃ₜ S) ∧ IsSphereSurgery S V := by
  have hu : Nonempty (sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 ≃ₜ S) ↔
      Nonempty (Unit × sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 ≃ₜ S) :=
    ⟨fun ⟨e⟩ => ⟨(Homeomorph.punitProd _).trans e⟩,
      fun ⟨e⟩ => ⟨(Homeomorph.punitProd _).symm.trans e⟩⟩
  rw [hu, isSphereSurgery_iff_exists_caps]
  constructor
  · rintro ⟨s, rfl⟩
    have hC := isOpenEmbedding_bicollars (ι := Unit) (fun _ => s.isOpenEmbedding_c)
      fun i j h => (h (Subsingleton.elim i j)).elim
    have hS : (fun p : (Unit × sphere (0 : EuclideanSpace ℝ (Fin 3)) 1) × ℝ => s.c (p.1.2, p.2)) ''
        {p | p.2 = 0} = s.middle := by
      ext y
      constructor
      · rintro ⟨⟨⟨_, v⟩, _⟩, rfl, rfl⟩
        exact ⟨v, rfl⟩
      · rintro ⟨v, rfl⟩
        exact ⟨(((), v), 0), rfl, rfl⟩
    have himg : s.map '' s.middleᶜ = ((fun p : (Unit × Bool) × EuclideanSpace ℝ (Fin 3) =>
        cond p.1.2 s.top s.bottom p.2) '' {p | p.2 = 0})ᶜ := by
      refine s.image_map.trans (congrArg compl ?_)
      ext z
      constructor
      · rintro (rfl | rfl)
        · exact ⟨(((), true), 0), rfl, rfl⟩
        · exact ⟨(((), false), 0), rfl, rfl⟩
      · rintro ⟨⟨⟨_, _ | _⟩, _⟩, rfl, rfl⟩
        · exact Or.inr rfl
        · exact Or.inl rfl
    have hmap : ∀ (_ : Unit) ε (v : sphere (0 : EuclideanSpace ℝ (Fin 3)) 1) (t : ℝ), 0 < t →
        s.map (s.c (v, cond ε t (-t))) =
          cond ε s.top s.bottom (t • (v : EuclideanSpace ℝ (Fin 3))) := by
      rintro _ (_ | _) v t ht
      · simpa using s.map_neg v (-t) (neg_lt_zero.2 ht)
      · exact s.map_pos v t ht
    refine ⟨_, _, s.map, hC, hS, isOpenEmbedding_of_caps (hS.symm ▸ s.injOn_map) hC.injective
      (hS.symm ▸ himg) hmap ?_ ?_, s.isOpenEmbedding_map, himg, hmap⟩
    · rintro ⟨_, _ | _⟩
      · exact s.isOpenEmbedding_bottom
      · exact s.isOpenEmbedding_top
    · rintro ⟨_, _ | _⟩ ⟨_, _ | _⟩ h
      · rfl
      · exact absurd h.symm s.top_ne_bottom
      · exact absurd h s.top_ne_bottom
      · rfl
  · rintro ⟨C, cap, map, hC, rfl, hcap, hm, himg, hmap⟩
    have hS : (range fun v => C (((), v), 0)) = C '' {p | p.2 = 0} := by
      ext y
      constructor
      · rintro ⟨v, rfl⟩
        exact ⟨(((), v), 0), rfl, rfl⟩
      · rintro ⟨⟨⟨_, v⟩, _⟩, rfl, rfl⟩
        exact ⟨v, rfl⟩
    refine ⟨{
      c := fun q => C (((), q.1), q.2)
      top := fun x => cap (((), true), x)
      bottom := fun x => cap (((), false), x)
      map := map
      isOpenEmbedding_c := hC.comp ((isOpenEmbedding_prodMk ()).prodMap .id)
      isOpenEmbedding_top := hcap.comp (isOpenEmbedding_prodMk _)
      isOpenEmbedding_bottom := hcap.comp (isOpenEmbedding_prodMk _)
      top_ne_bottom := fun h => by simpa using hcap.injective h
      isOpenEmbedding_map := hS.symm ▸ hm
      image_map := by
        rw [hS, himg]
        congr 1
        ext z
        constructor
        · rintro ⟨⟨⟨_, _ | _⟩, _⟩, rfl, rfl⟩
          · exact Or.inr rfl
          · exact Or.inl rfl
        · rintro (rfl | rfl)
          · exact ⟨(((), true), 0), rfl, rfl⟩
          · exact ⟨(((), false), 0), rfl, rfl⟩
      map_pos := fun v t ht => hmap () true v t ht
      map_neg := fun v t ht => by simpa using hmap () false v (-t) (neg_pos.2 ht) }, hS⟩

/-- **Surgery along finitely many 2-spheres.**  Let `W` and `V` be Hausdorff spaces.  There is a
surgery with caps from `W` to `V` along a family of spheres with union `S` exactly when `S` is a
disjoint union of 2-spheres with the given index set and `V` is the result of the official surgery
of `W` along `S`. -/
theorem exists_familySurgery_iff {ι W V : Type} [Finite ι] [TopologicalSpace ι]
    [DiscreteTopology ι] [TopologicalSpace W] [T2Space W] [TopologicalSpace V] [T2Space V]
    {S : Set W} :
    (∃ s : NormalSurfaces.FamilySurgery ι W V, s.middles = S) ↔
      Nonempty (ι × sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 ≃ₜ S) ∧ IsSphereSurgery S V := by
  rw [isSphereSurgery_iff_exists_caps]
  constructor
  · rintro ⟨s, rfl⟩
    have hC := isOpenEmbedding_bicollars s.isOpenEmbedding_c s.disjoint_c
    have hS : (fun p : (ι × sphere (0 : EuclideanSpace ℝ (Fin 3)) 1) × ℝ =>
        s.c p.1.1 (p.1.2, p.2)) '' {p | p.2 = 0} = s.middles := by
      ext y
      constructor
      · rintro ⟨⟨⟨i, v⟩, _⟩, rfl, rfl⟩
        exact mem_iUnion.2 ⟨i, v, rfl⟩
      · intro hy
        obtain ⟨i, v, rfl⟩ := mem_iUnion.1 hy
        exact ⟨((i, v), 0), rfl, rfl⟩
    have himg : s.map '' s.middlesᶜ = ((fun p : (ι × Bool) × EuclideanSpace ℝ (Fin 3) =>
        s.cap p.1.1 p.1.2 p.2) '' {p | p.2 = 0})ᶜ := by
      refine s.image_map.trans (congrArg compl ?_)
      ext z
      constructor
      · rintro ⟨k, rfl⟩
        exact ⟨(k, 0), rfl, rfl⟩
      · rintro ⟨⟨k, _⟩, rfl, rfl⟩
        exact ⟨k, rfl⟩
    have hmap : ∀ i ε (v : sphere (0 : EuclideanSpace ℝ (Fin 3)) 1) (t : ℝ), 0 < t →
        s.map (s.c i (v, cond ε t (-t))) = s.cap i ε (t • (v : EuclideanSpace ℝ (Fin 3))) := by
      rintro i (_ | _) v t ht
      · simpa using s.map_neg i v (-t) (neg_lt_zero.2 ht)
      · exact s.map_pos i v t ht
    exact ⟨_, _, s.map, hC, hS, isOpenEmbedding_of_caps (hS.symm ▸ s.injOn_map) hC.injective
      (hS.symm ▸ himg) hmap (fun k => s.isOpenEmbedding_cap k.1 k.2) s.injective_centre,
      s.isOpenEmbedding_map, himg, hmap⟩
  · rintro ⟨C, cap, map, hC, rfl, hcap, hm, himg, hmap⟩
    have hS : (⋃ i, range fun v => C ((i, v), 0)) = C '' {p | p.2 = 0} := by
      ext y
      constructor
      · intro hy
        obtain ⟨i, v, rfl⟩ := mem_iUnion.1 hy
        exact ⟨((i, v), 0), rfl, rfl⟩
      · rintro ⟨⟨⟨i, v⟩, _⟩, rfl, rfl⟩
        exact mem_iUnion.2 ⟨i, v, rfl⟩
    refine ⟨{
      c := fun i q => C ((i, q.1), q.2)
      cap := fun i ε x => cap ((i, ε), x)
      map := map
      isOpenEmbedding_c := fun i => hC.comp ((isOpenEmbedding_prodMk i).prodMap .id)
      disjoint_c := fun i j h => disjoint_left.2 fun _ ⟨p, hp⟩ ⟨q, hq⟩ =>
        h (congrArg (fun z => z.1.1) (hC.injective (hp.trans hq.symm)))
      isOpenEmbedding_cap := fun i ε => hcap.comp (isOpenEmbedding_prodMk _)
      injective_centre := fun k l h => congrArg Prod.fst (hcap.injective h)
      isOpenEmbedding_map := hS.symm ▸ hm
      image_map := by
        rw [hS, himg]
        congr 1
        ext z
        constructor
        · rintro ⟨⟨k, _⟩, rfl, rfl⟩
          exact ⟨k, rfl⟩
        · rintro ⟨k, rfl⟩
          exact ⟨(k, 0), rfl, rfl⟩
      map_pos := fun i v t ht => hmap i true v t ht
      map_neg := fun i v t ht => by simpa using hmap i false v (-t) (neg_pos.2 ht) }, hS⟩

end Published3.Links.SphereSurgery
