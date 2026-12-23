import Canon.Other.Proofs.Floer.Heegaard.Complex
import Canon.Other.Proofs.Lemmas.Floer.Heegaard.Examples.SphereBigonDomains

/-!
# The complex of two great circles with two base points

The system is nice and admissible, has two generators joined by exactly two bigons, so that the
boundary map vanishes and the homology has rank two.
-/

noncomputable section

open Metric Set Function Module
open scoped Manifold ContDiff

namespace Canon.Floer.Heegaard.Examples

theorem vertices_luneChain (s : Bool × Bool) :
    sphereBigon.vertices roundSphere (luneChain s) = range pole ∧
      ∀ u, sphereBigon.cornerSum roundSphere (luneChain s) (pole u) = 1 := by
  have h : ∀ u, sphereBigon.cornerSum roundSphere (luneChain s) (pole u) = 1 := fun u => by
    rw [cornerSum_pole]
    simp only [luneChain_apply]
    obtain ⟨⟨⟩, ⟨⟩⟩ := s <;> simp
  refine ⟨Set.ext fun p => ⟨fun hp => crossings_sphereBigon ▸ hp.1, fun hp => ?_⟩, h⟩
  obtain ⟨u, rfl⟩ := hp
  exact ⟨crossings_sphereBigon.symm ▸ mem_range_self u, by rw [h]; exact odd_one⟩

theorem ncard_range_pole : (range pole).ncard = 2 := by
  rw [Set.ncard_range_of_injective pole_injective]
  simp

/-- The two lunes without base points are empty embedded bigons from `(0, 1, 0)` to
`(0, -1, 0)`. -/
theorem isEmptyEmbeddedPolygon_lune (s : Bool × Bool)
    (hs : s = (false, true) ∨ s = (true, false)) :
    sphereBigon.IsEmptyEmbeddedPolygon roundSphere 1 (poleGenerator true) (poleGenerator false)
      (luneChain s) where
  isBasepointFreeDomain := (isBasepointFreeDomain_sphereBigon_iff _ _ _).2 (by
    rcases hs with rfl | rfl <;> simp [luneChain_apply])
  coeff R := by
    simp only [luneChain]
    split_ifs <;> simp
  isDisc := ⟨lunePoint s,
    ((continuous_lunePoint s).isClosedEmbedding (injective_lunePoint s)).isEmbedding,
    (range_lunePoint s).trans (support_luneChain s).symm⟩
  finite_vertices := (vertices_luneChain s).1 ▸ finite_range pole
  card_vertices := by rw [(vertices_luneChain s).1, ncard_range_pole]
  cornerSum_eq_one p hp := by
    obtain ⟨u, rfl⟩ := (vertices_luneChain s).1 ▸ hp
    exact (vertices_luneChain s).2 u
  empty i := by
    rw [support_luneChain]
    exact ⟨pole_notMem_interior _ _, pole_notMem_interior _ _⟩

/-- Every bigon or square runs from `(0, 1, 0)` to `(0, -1, 0)` and is one of the two lunes. -/
theorem eq_luneChain {n : ℕ} (hn : n ≠ 0) {s t : Bool} {φ : sphereBigon.Chain}
    (h : sphereBigon.IsEmptyEmbeddedPolygon roundSphere n (poleGenerator s) (poleGenerator t) φ) :
    n = 1 ∧ s = true ∧ t = false ∧
      (φ = luneChain (false, true) ∨ φ = luneChain (true, false)) := by
  obtain ⟨h0, h1, h2⟩ := (isBasepointFreeDomain_sphereBigon_iff s t φ).1 h.isBasepointFreeDomain
  have hcard := h.card_vertices
  rcases h.coeff (luneRegion (false, true)) with ha | ha <;>
    rcases h.coeff (luneRegion (true, false)) with hb | hb <;> rw [ha, hb] at h2
  · exfalso
    have : sphereBigon.vertices roundSphere φ = ∅ := eq_empty_iff_forall_notMem.2 fun p hp => by
      obtain ⟨u, rfl⟩ := crossings_sphereBigon ▸ hp.1
      have := hp.2
      rw [cornerSum_pole, h0, h1, ha, hb] at this
      simp at this
    rw [this, ncard_empty] at hcard
    omega
  all_goals
    have hst : s = true ∧ t = false := by cases s <;> cases t <;> simp at h2 ⊢
    obtain ⟨rfl, rfl⟩ := hst
    simp at h2
  · have e : φ = luneChain (true, false) := funext fun R => by
      obtain ⟨⟨⟨⟩, ⟨⟩⟩, rfl⟩ := luneRegion_surjective R <;> simp [luneChain_apply, h0, h1, ha, hb]
    subst e
    rw [(vertices_luneChain _).1, ncard_range_pole] at hcard
    exact ⟨by omega, rfl, rfl, Or.inr rfl⟩
  · have e : φ = luneChain (false, true) := funext fun R => by
      obtain ⟨⟨⟨⟩, ⟨⟩⟩, rfl⟩ := luneRegion_surjective R <;> simp [luneChain_apply, h0, h1, ha, hb]
    subst e
    rw [(vertices_luneChain _).1, ncard_range_pole] at hcard
    exact ⟨by omega, rfl, rfl, Or.inl rfl⟩

/-- Every coefficient of the boundary map is zero: the two lunes cancel modulo two. -/
theorem boundaryCoeff_sphereBigon (x y : sphereBigon.Generator) :
    sphereBigon.boundaryCoeff roundSphere x y = 0 := by
  obtain ⟨s, rfl⟩ := poleGenerator_surjective x
  obtain ⟨t, rfl⟩ := poleGenerator_surjective y
  by_cases hst : s = true ∧ t = false
  · obtain ⟨rfl, rfl⟩ := hst
    have hset : {φ : sphereBigon.Chain |
        sphereBigon.IsEmptyEmbeddedPolygon roundSphere 1 (poleGenerator true) (poleGenerator false)
            φ ∨
          sphereBigon.IsEmptyEmbeddedPolygon roundSphere 2 (poleGenerator true)
            (poleGenerator false) φ} = {luneChain (false, true), luneChain (true, false)} := by
      ext φ
      constructor
      · rintro (h | h)
        · exact (eq_luneChain one_ne_zero h).2.2.2
        · exact (eq_luneChain two_ne_zero h).2.2.2
      · rintro (rfl | rfl)
        · exact Or.inl (isEmptyEmbeddedPolygon_lune _ (Or.inl rfl))
        · exact Or.inl (isEmptyEmbeddedPolygon_lune _ (Or.inr rfl))
    have hne : luneChain (false, true) ≠ luneChain (true, false) := fun h => by
      have := congrFun h (luneRegion (false, true))
      simp [luneChain_apply] at this
    rw [CurveSystem.boundaryCoeff]
    have : Nat.card {φ : sphereBigon.Chain //
        sphereBigon.IsEmptyEmbeddedPolygon roundSphere 1 (poleGenerator true) (poleGenerator false)
            φ ∨
          sphereBigon.IsEmptyEmbeddedPolygon roundSphere 2 (poleGenerator true)
            (poleGenerator false) φ} = 2 := by
      exact (Nat.card_coe_set_eq _).trans ((congrArg Set.ncard hset).trans (Set.ncard_pair hne))
    rw [this]
    rfl
  · have : IsEmpty {φ : sphereBigon.Chain //
        sphereBigon.IsEmptyEmbeddedPolygon roundSphere 1 (poleGenerator s) (poleGenerator t) φ ∨
          sphereBigon.IsEmptyEmbeddedPolygon roundSphere 2 (poleGenerator s) (poleGenerator t)
            φ} :=
      ⟨fun φ => hst (φ.2.elim (fun h => ⟨(eq_luneChain one_ne_zero h).2.1,
        (eq_luneChain one_ne_zero h).2.2.1⟩) fun h => ⟨(eq_luneChain two_ne_zero h).2.1,
        (eq_luneChain two_ne_zero h).2.2.1⟩)⟩
    rw [CurveSystem.boundaryCoeff, Nat.card_of_isEmpty]
    rfl

theorem isNice_sphereBigon : sphereBigon.IsNice roundSphere := by
  intro R hR
  obtain ⟨s, rfl⟩ := luneRegion_surjective R
  refine Or.inl ⟨⟨(Homeomorph.setCongr (regionSet_luneRegion s)).trans (openLuneHomeomorph s)⟩,
    isClosed_closure.isCompact, ?_⟩
  rw [crossings_sphereBigon, finsum_mem_range pole_injective, finsum_eq_sum_of_fintype,
    ← luneChain_eq_regionChain, Fintype.sum_bool, (vertices_luneChain s).2,
    (vertices_luneChain s).2]
  rfl

theorem isAdmissible_sphereBigon : sphereBigon.IsAdmissible roundSphere := by
  intro φ hφ hpos
  have hd : sphereBigon.IsBasepointFreeDomain roundSphere (poleGenerator true) (poleGenerator
      true) φ :=
    ⟨fun p hp => by rw [hφ.1 p hp, sub_self], hφ.2⟩
  obtain ⟨h0, h1, h2⟩ := (isBasepointFreeDomain_sphereBigon_iff _ _ _).1 hd
  simp at h2
  have ha := hpos (luneRegion (false, true))
  have hb := hpos (luneRegion (true, false))
  funext R
  obtain ⟨⟨⟨⟩, ⟨⟩⟩, rfl⟩ := luneRegion_surjective R <;>
    simp [h0, h1] <;> linarith

end Canon.Floer.Heegaard.Examples

end
