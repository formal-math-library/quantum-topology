import Canon.Lemmas.VonNeumann.OrthogonalProjections
import Canon.Lemmas.VonNeumann.FiniteDimFactor
import Canon.Subfactor.Factor

/-!
# Algebras with finite-dimensional centre are finite sums of factors

For a central projection `z` of a von Neumann algebra `M` the restrictions of the elements of `M`
to the range of `z` form a von Neumann algebra, the corner of `M` at `z`; it is a factor when `z`
is minimal among the central projections. If the centre of `M` is finite-dimensional, the
identity is a finite sum of minimal central projections and `M` is the product of the corners at
them, which are factors.

## Main results

* `VonNeumannAlgebra.centralCorner`: the corner at a central projection.
* `VonNeumannAlgebra.mem_centralCorner_iff`: its elements are the restrictions of those of `M`.
* `VonNeumannAlgebra.isFactorB_centralCorner`: the corner at a minimal central projection is a
  factor.
* `VonNeumannAlgebra.exists_finset_factor_corners`: the decomposition.
-/

universe u

open scoped InnerProductSpace

namespace VonNeumannAlgebra

variable {H : Type u} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
  (M : VonNeumannAlgebra H)

/-- The centre `M ∩ M'` of a von Neumann algebra, as a von Neumann algebra. -/
noncomputable def centreAlgebra : VonNeumannAlgebra H :=
  ofCommutant ((M : Set (H →L[ℂ] H)) ∪ M.commutant)

/-- An operator lies in the centre exactly when it lies in `M` and in the commutant of `M`. -/
theorem mem_centreAlgebra {x : H →L[ℂ] H} :
    x ∈ centreAlgebra M ↔ x ∈ M ∧ x ∈ M.commutant := by
  rw [centreAlgebra, mem_ofCommutant_of_star_mem (fun g hg =>
    hg.elim (fun h => Or.inl (star_mem (s := M) h))
      fun h => Or.inr (star_mem (s := M.commutant) h))]
  constructor
  · intro h
    refine ⟨?_, mem_commutant_iff.mpr fun g hg => h g (Or.inl hg)⟩
    rw [← M.commutant_commutant, mem_commutant_iff]
    exact fun g hg => h g (Or.inr hg)
  · rintro ⟨hx, hx'⟩ g (hg | hg)
    · exact mem_commutant_iff.mp hx' g hg
    · exact (mem_commutant_iff.mp hg x hx).symm

section Corner

variable (z : H →L[ℂ] H)

/-- The subspace of the vectors fixed by `z`, which is the range when `z` is a projection. -/
def fixedSpace : Submodule ℂ H :=
  LinearMap.ker ((1 - z : H →L[ℂ] H) : H →ₗ[ℂ] H)

omit [CompleteSpace H] in
/-- Membership in the subspace of fixed vectors. -/
theorem mem_fixedSpace {v : H} : v ∈ fixedSpace z ↔ z v = v := by
  rw [fixedSpace, LinearMap.mem_ker]
  change v - z v = 0 ↔ _
  rw [sub_eq_zero, eq_comm]

/-- The subspace of fixed vectors is complete. -/
instance completeSpace_fixedSpace : CompleteSpace (fixedSpace z) :=
  (ContinuousLinearMap.isClosed_ker (1 - z : H →L[ℂ] H)).completeSpace_coe

variable {z}

omit [CompleteSpace H] in
/-- An operator commuting with `z` preserves the vectors fixed by `z`. -/
theorem apply_mem_fixedSpace_of_commute {x : H →L[ℂ] H} (h : z * x = x * z) {v : H}
    (hv : v ∈ fixedSpace z) : x v ∈ fixedSpace z := by
  rw [mem_fixedSpace] at hv ⊢
  have := congrArg (fun T : H →L[ℂ] H => T v) h
  simp only [mul_apply_eq_comp] at this
  rw [this, hv]

variable {M} (hz : z ∈ centreAlgebra M) (hp : IsStarProjection z)

/-- The restriction of the elements of `M` to the range of a central projection. -/
noncomputable def cornerHom : M.toStarSubalgebra →⋆ₐ[ℂ] (fixedSpace z →L[ℂ] fixedSpace z) :=
  restrictHom M (fixedSpace z) fun x hx _ hv => apply_mem_fixedSpace_of_commute
    (mem_commutant_iff.mp ((mem_centreAlgebra M).mp hz).2 x hx).symm hv

/-- The restriction of the commutant of `M` to the range of a central projection. -/
noncomputable def cornerHom' :
    M.commutant.toStarSubalgebra →⋆ₐ[ℂ] (fixedSpace z →L[ℂ] fixedSpace z) :=
  restrictHom M.commutant (fixedSpace z) fun _ hx _ hv => apply_mem_fixedSpace_of_commute
    (mem_commutant_iff.mp hx z ((mem_centreAlgebra M).mp hz).1) hv

/-- The corner of `M` at a central projection `z`: the algebra on the range of `z` commuting
with the restriction of the commutant of `M`. -/
noncomputable def centralCorner : VonNeumannAlgebra (fixedSpace z) :=
  ofCommutant (Set.range (cornerHom' hz))

/-- Membership in the corner: commuting with the restriction of the commutant. -/
theorem mem_centralCorner {y : fixedSpace z →L[ℂ] fixedSpace z} :
    y ∈ centralCorner hz ↔ ∀ g, cornerHom' hz g * y = y * cornerHom' hz g := by
  rw [centralCorner, mem_ofCommutant_of_star_mem (by
    rintro _ ⟨g, rfl⟩; exact ⟨star g, map_star (cornerHom' hz) g⟩)]
  exact ⟨fun h g => h _ ⟨g, rfl⟩, by rintro h _ ⟨g, rfl⟩; exact h g⟩

/-- Restrictions of elements of `M` lie in the corner. -/
theorem cornerHom_mem (x : M.toStarSubalgebra) : cornerHom hz x ∈ centralCorner hz := by
  rw [mem_centralCorner]
  intro g
  ext v
  change (g : H →L[ℂ] H) ((x : H →L[ℂ] H) v) = (x : H →L[ℂ] H) ((g : H →L[ℂ] H) v)
  exact (congrArg (fun T : H →L[ℂ] H => T v) (mem_commutant_iff.mp g.2 x x.2)).symm

include hp in
/-- An element of the corner extends by zero to an element of `M`. -/
theorem exists_extension {y : fixedSpace z →L[ℂ] fixedSpace z} (hy : y ∈ centralCorner hz) :
    ∃ x : M.toStarSubalgebra, cornerHom hz x = y ∧ (x : H →L[ℂ] H) * z = x ∧
      z * (x : H →L[ℂ] H) = x := by
  have hzz : ∀ v, z (z v) = z v := fun v => by
    rw [← mul_apply_eq_comp, hp.isIdempotentElem.eq]
  let q : H →L[ℂ] fixedSpace z := z.codRestrict (fixedSpace z) fun v =>
    (mem_fixedSpace z).mpr (hzz v)
  let x : H →L[ℂ] H := (fixedSpace z).subtypeL ∘L y ∘L q
  have hqapply : ∀ v, (q v : H) = z v := fun v => rfl
  have hx : x ∈ M := by
    rw [← M.commutant_commutant, mem_commutant_iff]
    intro g hg
    ext v
    have hc := congrArg (fun T => (T (q v) : H)) ((mem_centralCorner hz).mp hy ⟨g, hg⟩)
    have hgz : z (g v) = g (z v) := congrArg (fun T : H →L[ℂ] H => T v)
      (mem_commutant_iff.mp hg z ((mem_centreAlgebra M).mp hz).1)
    have hq : q (g v) = cornerHom' hz ⟨g, hg⟩ (q v) := Subtype.ext (by
      change z (g v) = g (z v); exact hgz)
    change g (y (q v) : H) = (y (q (g v)) : H)
    rw [hq]
    exact hc
  refine ⟨⟨x, hx⟩, ?_, ?_, ?_⟩
  · ext v
    change (y (q v) : H) = y v
    congr 1
    congr 1
    exact Subtype.ext ((mem_fixedSpace z).mp v.2)
  · ext v
    change (y (q (z v)) : H) = y (q v)
    congr 1
    congr 1
    exact Subtype.ext (hzz v)
  · ext v
    change z (y (q v) : H) = y (q v)
    exact (mem_fixedSpace z).mp (y (q v)).2

include hp in
/-- The corner consists of the restrictions of the elements of `M`. -/
theorem mem_centralCorner_iff {y : fixedSpace z →L[ℂ] fixedSpace z} :
    y ∈ centralCorner hz ↔ ∃ x, cornerHom hz x = y :=
  ⟨fun hy => (exists_extension hz hp hy).imp fun _ h => h.1,
    fun ⟨x, hx⟩ => hx ▸ cornerHom_mem hz x⟩

include hp in
/-- The corner at a minimal central projection is a factor. -/
theorem isFactorB_centralCorner (hmin : ∀ g ∈ centreAlgebra M, IsStarProjection g →
    z * g = g → g = 0 ∨ g = z) : (centralCorner hz).IsFactorB := by
  intro y hy hy'
  obtain ⟨x, hxy, hxz, hzx⟩ := exists_extension hz hp hy
  have hxc : (x : H →L[ℂ] H) ∈ centreAlgebra M := by
    refine (mem_centreAlgebra M).mpr ⟨x.2, mem_commutant_iff.mpr fun m hm => ?_⟩
    have hmz : m * z = z * m := mem_commutant_iff.mp ((mem_centreAlgebra M).mp hz).2 m hm
    ext v
    let w : fixedSpace z := ⟨z v, (mem_fixedSpace z).mpr (by
      rw [← mul_apply_eq_comp, hp.isIdempotentElem.eq])⟩
    have h := congrArg (fun T => (T w : H))
      (mem_commutant_iff.mp hy' _ (cornerHom_mem hz ⟨m, hm⟩))
    rw [← hxy] at h
    change m ((x : H →L[ℂ] H) (z v)) = (x : H →L[ℂ] H) (m (z v)) at h
    have e1 : (x : H →L[ℂ] H) (z v) = (x : H →L[ℂ] H) v :=
      congrArg (fun T : H →L[ℂ] H => T v) hxz
    have e2 : m (z v) = z (m v) := congrArg (fun T : H →L[ℂ] H => T v) hmz
    have e3 : (x : H →L[ℂ] H) (z (m v)) = (x : H →L[ℂ] H) (m v) :=
      congrArg (fun T : H →L[ℂ] H => T (m v)) hxz
    rw [e1, e2, e3] at h
    exact h
  obtain ⟨c, hc⟩ := exists_smul_eq_of_minimalProjection (centreAlgebra M) hp hz hmin hxc
  rw [hzx, hxz] at hc
  refine ⟨c, ?_⟩
  ext v
  rw [← hxy]
  change (x : H →L[ℂ] H) v = c • (v : H)
  rw [hc]
  change c • z v = c • (v : H)
  rw [(mem_fixedSpace z).mp v.2]

end Corner

/-- A von Neumann algebra with finite-dimensional centre is a finite product of factors: there
are finitely many pairwise orthogonal central projections of sum `1` whose corners are factors,
and an element of `M` is the same as a family of elements of the corners. -/
theorem exists_finset_factor_corners [FiniteDimensional ℂ (centreAlgebra M).toStarSubalgebra] :
    ∃ (s : Finset (H →L[ℂ] H)) (hs : ∀ z ∈ s, z ∈ centreAlgebra M),
      s.card ≤ Module.finrank ℂ (centreAlgebra M).toStarSubalgebra ∧
      (∀ z ∈ s, IsStarProjection z ∧ z ≠ 0) ∧ (∀ z ∈ s, ∀ w ∈ s, z ≠ w → z * w = 0) ∧
      ∑ z ∈ s, z = 1 ∧ (∀ z : s, (centralCorner (hs z z.2)).IsFactorB) ∧
      ∃ e : M.toStarSubalgebra ≃ ((z : s) → (centralCorner (hs z z.2)).toStarSubalgebra),
        ∀ x (z : s), ((e x z) : fixedSpace (z : H →L[ℂ] H) →L[ℂ] fixedSpace (z : H →L[ℂ] H)) =
          cornerHom (hs z z.2) x := by
  classical
  obtain ⟨s, hs, ho, hone, hcard⟩ := exists_minimal_projections_sum_eq_one (centreAlgebra M) _
    (card_orthogonal_le_finrank (centreAlgebra M))
  refine ⟨s, fun z hz => (hs z hz).1, hcard, fun z hz => ⟨(hs z hz).2.1, (hs z hz).2.2.1⟩, ho,
    hone, fun z => isFactorB_centralCorner _ (hs z z.2).2.1 (hs z z.2).2.2.2, ?_⟩
  let f : M.toStarSubalgebra →
      ((z : s) → (centralCorner (hs z z.2).1).toStarSubalgebra) :=
    fun x z => ⟨cornerHom (hs z z.2).1 x, cornerHom_mem (hs z z.2).1 x⟩
  have hf : Function.Bijective f := by
    constructor
    · intro a b hab
      refine Subtype.ext (ContinuousLinearMap.ext fun v => ?_)
      have h : ∀ z : s, (a : H →L[ℂ] H) ((z : H →L[ℂ] H) v) =
          (b : H →L[ℂ] H) ((z : H →L[ℂ] H) v) := fun z => by
        have hw : (z : H →L[ℂ] H) v ∈ fixedSpace (z : H →L[ℂ] H) := (mem_fixedSpace _).mpr (by
          rw [← mul_apply_eq_comp, (hs z z.2).2.1.isIdempotentElem.eq])
        exact congrArg (fun T : (centralCorner (hs z z.2).1).toStarSubalgebra =>
          (((T : fixedSpace (z : H →L[ℂ] H) →L[ℂ] fixedSpace (z : H →L[ℂ] H)) ⟨_, hw⟩ :
            fixedSpace (z : H →L[ℂ] H)) : H)) (congrFun hab z)
      have hv : ∑ z : s, (z : H →L[ℂ] H) v = v := by
        have := congrArg (fun T : H →L[ℂ] H => T v) hone
        rw [← Finset.sum_coe_sort] at this
        simpa using this
      rw [← hv, map_sum, map_sum]
      exact Finset.sum_congr rfl fun z _ => h z
    · intro y
      choose x hx hxr hxl using fun z : s =>
        exists_extension (hs z z.2).1 (hs z z.2).2.1 (y z).2
      refine ⟨∑ z, x z, funext fun w => Subtype.ext (ContinuousLinearMap.ext fun v => ?_)⟩
      rw [← hx w]
      refine Subtype.ext ?_
      change ((∑ z, x z : M.toStarSubalgebra) : H →L[ℂ] H) (v : H) =
        (x w : H →L[ℂ] H) (v : H)
      rw [AddSubmonoidClass.coe_finsetSum]
      rw [sum_apply, Finset.sum_eq_single w (fun z _ hzw => ?_)
        (fun h => absurd (Finset.mem_univ w) h)]
      have hv : (v : H) = (w : H →L[ℂ] H) v := ((mem_fixedSpace _).mp v.2).symm
      rw [hv, ← hxr z]
      change (x z : H →L[ℂ] H) ((z : H →L[ℂ] H) ((w : H →L[ℂ] H) v)) = 0
      have := congrArg (fun T : H →L[ℂ] H => T (v : H))
        (ho z z.2 w w.2 fun e => hzw (Subtype.ext e))
      simp only [mul_apply_eq_comp, zero_apply] at this
      rw [this, map_zero]
  exact ⟨Equiv.ofBijective f hf, fun _ _ => rfl⟩

end VonNeumannAlgebra
