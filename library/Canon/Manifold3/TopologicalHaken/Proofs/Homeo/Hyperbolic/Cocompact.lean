/-
Lattices with a bounded fundamental region have no cusps.
-/
import Canon.Lemmas.LowDimensionalTopology.HyperbolicPieces.Bridge.CuspSubgroups
import Canon.Lemmas.LowDimensionalTopology.HyperbolicPieces.NullRays
import Canon.Manifold3.TopologicalHaken.Proofs.Homeo.Hyperbolic.Structure
import Canon.Lemmas.Hyperbolic.StructureTransport

/-!
# Cocompact lattices

When every point lies within a fixed distance of an orbit, no element moves points as little as
wished, so there are no parabolic elements and no free abelian subgroups of rank two.  The group
of a structure on a compact space has this property.

## Main results

* `LowDimensionalTopology.exists_dist_orbit_le`: compact spaces give bounded regions.
* `LowDimensionalTopology.isEmpty_mulEquiv_of_cobounded`: no free abelian subgroup of rank two.
-/

open Real Set Metric Hyperbolic Hyperbolic.HalfSpaceModel Hyperbolic.HyperboloidCoord

noncomputable section

namespace LowDimensionalTopology

/-- A structure on a compact space has a bounded fundamental region. -/
theorem exists_dist_orbit_le {M : Type*} [TopologicalSpace M] [CompactSpace M]
    (S : CompleteStructure M) :
    ∃ (o : HalfSpaceModel 2) (R : ℝ), ∀ x, ∃ g ∈ S.Γ.map conjUpperHalfSpace, dist (g o) x ≤ R := by
  set q := UpperHalfSpace.mk 0 1 one_pos
  have hproj := S.proj_isQuotientCoveringMap
  obtain ⟨n, hn⟩ := isCompact_univ.elim_directed_cover (fun n : ℕ => S.proj '' ball q n)
    (fun n => hproj.isOpenQuotientMap.isOpenMap _ isOpen_ball) (fun z _ => by
      obtain ⟨p, rfl⟩ := hproj.isOpenQuotientMap.surjective z
      obtain ⟨n, hn⟩ := exists_nat_gt (dist p q)
      exact mem_iUnion.2 ⟨n, p, hn, rfl⟩)
    (fun a b => ⟨max a b, image_mono (ball_subset_ball (by simp)),
      image_mono (ball_subset_ball (by simp))⟩)
  refine ⟨upperHalfSpaceIsometryEquiv q, n, fun x => ?_⟩
  obtain ⟨p, rfl⟩ := upperHalfSpaceIsometryEquiv.surjective x
  obtain ⟨y, hy, hyp⟩ := hn (mem_univ (S.proj p))
  obtain ⟨γ, rfl⟩ := hproj.apply_eq_iff_mem_orbit.1 hyp.symm
  refine ⟨conjUpperHalfSpace γ.1, Subgroup.mem_map_of_mem _ γ.2, ?_⟩
  show dist (conjUpperHalfSpace γ.1 (upperHalfSpaceIsometryEquiv q))
    (upperHalfSpaceIsometryEquiv (γ.1 y)) ≤ n
  rw [conjUpperHalfSpace_apply, IsometryEquiv.dist_eq, IsometryEquiv.dist_eq, dist_comm]
  exact (mem_ball.1 hy).le

/-- **A cocompact lattice has no free abelian subgroup of rank two.** -/
theorem isEmpty_mulEquiv_of_cobounded {G : Type*} [Group G]
    {r : G →* (HalfSpaceModel 2 ≃ᵢ HalfSpaceModel 2)}
    (hr : Function.Injective r) (hΓ : IsTorsionFreeLattice r.range)
    (htrans : ∀ a, ∀ g ∈ cuspStab r.range a, (∀ x, (a (g x)).height = (a x).height) →
      ∃ v, ∀ x, a (g x) = similarity 1 one_pos (.refl ℝ _) v (a x))
    (o : HalfSpaceModel 2) (R : ℝ) (hR : ∀ x, ∃ g ∈ r.range, dist (g o) x ≤ R) (H : Subgroup G) :
    IsEmpty (H ≃* Multiplicative (ℤ × ℤ)) := ⟨fun e => by
  have hcomm : ∀ g ∈ H, ∀ h ∈ H, Commute g h := fun g hg h hh => by
    have := e.injective (a₁ := (⟨g, hg⟩ : H) * ⟨h, hh⟩) (a₂ := (⟨h, hh⟩ : H) * ⟨g, hg⟩)
      (by rw [map_mul, map_mul, mul_comm])
    exact congrArg Subtype.val this
  have hcyc : ¬ IsCyclic H := fun hc => not_isCyclic_prod_of_infinite_nontrivial
    (Multiplicative ℤ) (Multiplicative ℤ)
    ((e.trans (MulEquiv.prodMultiplicative ℤ ℤ)).isCyclic.1 hc)
  obtain ⟨a, ha⟩ := exists_cuspPoint_of_commute hr hΓ H hcomm hcyc
  obtain ⟨g, hgH, hg1⟩ : ∃ g ∈ H, g ≠ 1 := by
    by_contra! h
    have : Subsingleton H := ⟨fun x y => Subtype.ext ((h x x.2).trans (h y y.2).symm)⟩
    exact hcyc inferInstance
  have hfix : cuspPoint a ∈ fixedBoundary (r g) := by rw [ha g hgH hg1]; rfl
  have hmem : r g ∈ cuspStab r.range a := ⟨⟨g, rfl⟩, hfix⟩
  obtain ⟨v, hv⟩ := exists_translation_of_parabolic htrans hΓ hmem
    (fun h => hg1 (hr (h.trans (map_one r).symm))) (ha g hgH hg1 ▸ subsingleton_singleton) hmem
  -- a positive bound below the displacements
  obtain ⟨c, hc, hle⟩ : ∃ c : ℝ, 1 < c ∧ ∀ q ∈ r.range, q ≠ 1 → ∀ x ∈ closedBall o R,
      c ≤ cosh (dist (q x) x) := by
    classical
    have hR0 : 0 ≤ R := by
      obtain ⟨g, -, hg⟩ := hR o
      exact dist_nonneg.trans hg
    set F := (hΓ.finite_le o (2 * R + 1)).toFinset.erase 1
    have hmin : ∀ q ∈ F, ∃ m : ℝ, 1 < m ∧ ∀ x ∈ closedBall o R, m ≤ cosh (dist (q x) x) := by
      intro q hq
      obtain ⟨hq1, hq⟩ := Finset.mem_erase.1 hq
      obtain ⟨x₀, -, hmin⟩ := (isCompact_closedBall o R).exists_isMinOn
        ⟨o, mem_closedBall_self hR0⟩ (f := fun x => cosh (dist (q x) x)) (by fun_prop)
      exact ⟨_, one_lt_cosh.2 (dist_ne_zero.2 fun he => hq1 (hΓ.free q
        ((Set.Finite.mem_toFinset _).1 hq).1 x₀ he)), hmin⟩
    choose! m hm1 hm using hmin
    refine ⟨(insert (cosh 1) (F.image m)).min' (Finset.insert_nonempty _ _),
      (Finset.lt_min'_iff _ _).2 fun y hy => ?_, fun q hq hq1 x hx => ?_⟩
    · rcases Finset.mem_insert.1 hy with rfl | hy
      · exact one_lt_cosh.2 one_ne_zero
      · obtain ⟨q, hq, rfl⟩ := Finset.mem_image.1 hy
        exact hm1 q hq
    · by_cases hd : dist (q o) o ≤ 2 * R + 1
      · have hqF : q ∈ F := Finset.mem_erase.2 ⟨hq1, (Set.Finite.mem_toFinset _).2 ⟨hq, hd⟩⟩
        exact (Finset.min'_le _ _ (Finset.mem_insert_of_mem (Finset.mem_image_of_mem m hqF))).trans
          (hm q hqF x hx)
      · refine (Finset.min'_le _ _ (Finset.mem_insert_self _ _)).trans ?_
        rw [cosh_le_cosh, abs_one, abs_of_nonneg dist_nonneg]
        have h1 := dist_triangle4 (q o) (q x) x o
        rw [q.dist_eq, dist_comm o x] at h1
        rw [mem_closedBall] at hx
        linarith
  obtain ⟨s, hs, hlt⟩ := (isTranslation_cuspVector one_pos hv).exists_pos_forall_cosh_dist_lt
    (isFutureNull_cuspVector a one_pos) hc
  obtain ⟨y, hy⟩ := a.surjective (mk' (0 : EuclideanSpace ℝ (Fin 2)) (s + 1) (by linarith))
  obtain ⟨γ, hγ, hd⟩ := hR y
  refine (hle (γ⁻¹ * r g * γ) (mul_mem (mul_mem (inv_mem hγ) ⟨g, rfl⟩) hγ) (fun h => hg1 ?_)
    (γ⁻¹ y) ?_).not_gt ?_
  · rw [mul_assoc, inv_mul_eq_one, eq_comm, mul_eq_right] at h
    exact hr (h.trans (map_one r).symm)
  · rw [mem_closedBall, ← γ.dist_eq, IsometryEquiv.apply_inv_self, dist_comm]
    exact hd
  · rw [IsometryEquiv.mul_apply, IsometryEquiv.mul_apply, IsometryEquiv.apply_inv_self,
      IsometryEquiv.dist_eq]
    refine hlt y ?_
    rw [mem_horoball, level_smul, level_cuspVector, hy, height_mk', ← mul_div_assoc, mul_one,
      div_lt_one (by linarith)]
    linarith⟩

end LowDimensionalTopology
