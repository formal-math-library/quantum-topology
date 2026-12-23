import Canon.Other.Proofs.FiniteType.Kontsevich.FramedLink
import Canon.Other.Proofs.FiniteType.LMO.Iota
import Canon.Other.Proofs.Manifold.Surgery.Presentation
import Canon.Other.Proofs.Lemmas.FiniteType.Kontsevich.FramedAugmentation
import Canon.Other.Proofs.Lemmas.FiniteType.Kontsevich.FramedInvariance
import Canon.Other.Proofs.Lemmas.FiniteType.Kontsevich.RoundFramings
import Canon.Other.Proofs.Lemmas.FiniteType.LMO.IotaUnit
import Canon.Other.Proofs.Lemmas.FiniteType.Trivalent.One
import Canon.Other.Proofs.Lemmas.Knot.LinkingMatrixKnot
import Canon.Other.Proofs.Lemmas.FiniteType.Wheeling.WheelsFormula

/-!
# The part of degree zero of `ι_n` of a framed knot

Reading the part of degree zero of `A(∅)/D_{>n}` is multiplicative, and on a series of diagrams
on one circle `ι_n` puts there the sum of the coefficients in degree `n` times `(-2) ^ n n!`.

## Main results

* `Canon.FiniteType.LMO.component_zero_iotaSeries`: the part of degree zero.
-/

noncomputable section

namespace Canon

open FiniteType Kontsevich

namespace FiniteType

section Trivalent

variable {R : Type} [CommRing R]

/-- The empty graph has degree zero. -/
theorem degreeProj_zero_one : TrivalentSpace.degreeProj R 0 1 = 1 := by
  show TrivalentSpace.degreeProj R 0
    (TrivalentSpace.ofLegged (LeggedGraph.cls R LeggedGraph.emptyLegged)) = _
  rw [LeggedGraph.cls, TrivalentSpace.ofLegged, weaken_mk, TrivalentSpace.degreeProj_mk,
    if_pos (by rw [TrivalentSpace.degree_toDiagram]; simp)]
  show JacobiModule.mk _ _ = TrivalentSpace.ofLegged (LeggedGraph.cls R LeggedGraph.emptyLegged)
  rw [LeggedGraph.cls, TrivalentSpace.ofLegged, weaken_mk]

/-- A trivalent graph of degree zero is empty, so every combination is a scalar up to positive
degrees. -/
theorem exists_sub_algebraMap_mem (x : TrivalentSpace R) :
    ∃ r, x - algebraMap R _ r ∈ degreeGTIdeal R 0 := by
  suffices x ∈ (Submodule.span R {(1 : TrivalentSpace R)} ⊔
      (degreeGTIdeal R 0).restrictScalars R) by
    obtain ⟨y, hy, z, hz, rfl⟩ := Submodule.mem_sup.1 this
    obtain ⟨r, rfl⟩ := Submodule.mem_span_singleton.1 hy
    exact ⟨r, by rwa [Algebra.algebraMap_eq_smul_one, add_sub_cancel_left]⟩
  have hspan : ∀ D : JacobiDiagram (Skeleton.circles 0) Empty,
      (JacobiModule.mk D trivial : TrivalentSpace R) ∈
        Submodule.span R {(1 : TrivalentSpace R)} ⊔ (degreeGTIdeal R 0).restrictScalars R := by
    intro D
    by_cases hD : 0 < D.degree
    · exact Submodule.mem_sup_right (Ideal.subset_span ⟨D, hD, rfl⟩)
    · refine Submodule.mem_sup_left (Submodule.mem_span_singleton.2 ⟨1, ?_⟩)
      have hb : Function.Bijective D.colour :=
        ⟨fun i => (D.colour i).elim, fun x => x.elim⟩
      have hv : D.numVertices = 0 := by
        have h := D.two_mul_degree
        rw [Fintype.sum_sum_type] at h
        simp at h
        omega
      have : IsEmpty (Fin D.numVertices) := by rw [hv]; exact Fin.isEmpty'
      rw [one_smul, show (1 : TrivalentSpace R) =
        TrivalentSpace.ofLegged (LeggedGraph.cls R LeggedGraph.emptyLegged) from rfl,
        ← LeggedGraph.cls_eq_cls_emptyLegged (LeggedGraph.ofDiagram D hb),
        LeggedGraph.cls_ofDiagram, TrivalentSpace.ofLegged, weaken_mk]
  set S := Submodule.span R {(1 : TrivalentSpace R)} ⊔ (degreeGTIdeal R 0).restrictScalars R
  have hq : S.mkQ = 0 := JacobiModule.linearMap_ext fun D hD => by
    rw [LinearMap.zero_apply, Submodule.mkQ_apply, Submodule.Quotient.mk_eq_zero]
    exact hspan D
  rw [← Submodule.Quotient.mk_eq_zero, ← Submodule.mkQ_apply, hq, LinearMap.zero_apply]

/-- An element that is a scalar up to positive degrees has that scalar in degree zero. -/
theorem TruncatedTrivalentAlgebra.component_zero_mk {n : ℕ} {x : TrivalentSpace R} {r : R}
    (h : x - algebraMap R _ r ∈ degreeGTIdeal R 0) :
    component R n 0 (Ideal.Quotient.mk (degreeGTIdeal R n) x) = r • 1 := by
  show (if 0 ≤ n then TrivalentSpace.degreeProj R 0 else 0) x = _
  rw [if_pos n.zero_le, ← sub_add_cancel x (algebraMap R _ r), map_add,
    degreeProj_eq_zero_of_mem le_rfl h, zero_add, Algebra.algebraMap_eq_smul_one, map_smul,
    degreeProj_zero_one]

/-- The part of degree zero is multiplicative. -/
theorem TruncatedTrivalentAlgebra.component_zero_mul {n : ℕ}
    (u v : TruncatedTrivalentAlgebra R n) :
    component R n 0 (u * v) = component R n 0 u * component R n 0 v := by
  obtain ⟨x, rfl⟩ := Ideal.Quotient.mk_surjective u
  obtain ⟨y, rfl⟩ := Ideal.Quotient.mk_surjective v
  obtain ⟨r, hr⟩ := exists_sub_algebraMap_mem x
  obtain ⟨s, hs⟩ := exists_sub_algebraMap_mem y
  have h : x * y - algebraMap R _ (r * s) ∈ degreeGTIdeal R 0 := by
    rw [map_mul, show x * y - algebraMap R _ r * algebraMap R _ s =
      (x - algebraMap R _ r) * y + algebraMap R _ r * (y - algebraMap R _ s) by ring]
    exact add_mem (Ideal.mul_mem_right _ _ hr) (Ideal.mul_mem_left _ _ hs)
  rw [← map_mul, component_zero_mk h, component_zero_mk hr, component_zero_mk hs,
    ← Algebra.algebraMap_eq_smul_one, ← Algebra.algebraMap_eq_smul_one,
    ← Algebra.algebraMap_eq_smul_one, map_mul]

/-- The weight of the part of degree zero is multiplicative. -/
theorem TruncatedTrivalentAlgebra.trivalentWeight_component_zero_mul {n : ℕ}
    (u v : TruncatedTrivalentAlgebra R n) :
    trivalentWeight R (component R n 0 (u * v)) =
      trivalentWeight R (component R n 0 u) * trivalentWeight R (component R n 0 v) := by
  obtain ⟨x, rfl⟩ := Ideal.Quotient.mk_surjective u
  obtain ⟨y, rfl⟩ := Ideal.Quotient.mk_surjective v
  obtain ⟨r, hr⟩ := exists_sub_algebraMap_mem x
  obtain ⟨s, hs⟩ := exists_sub_algebraMap_mem y
  rw [component_zero_mul, component_zero_mk hr, component_zero_mk hs, smul_mul_smul_comm, mul_one,
    map_smul, map_smul, map_smul, trivalentWeight_one]
  simp

/-- The part of degree zero is its weight times the empty graph. -/
theorem TruncatedTrivalentAlgebra.component_zero_eq_smul {n : ℕ}
    (u : TruncatedTrivalentAlgebra R n) :
    component R n 0 u = trivalentWeight R (component R n 0 u) • 1 := by
  obtain ⟨x, rfl⟩ := Ideal.Quotient.mk_surjective u
  obtain ⟨r, hr⟩ := exists_sub_algebraMap_mem x
  rw [component_zero_mk hr, map_smul, trivalentWeight_one _, smul_eq_mul, mul_one]

end Trivalent

end FiniteType

namespace SpatialFramedLink

/-- A knot framed `f` has one positive eigenvalue of the linking matrix for `f > 0` and one negative
one for `f < 0`. -/
theorem sigma_of_isKnot (F : SpatialFramedLink) (hF : F.toLink.IsKnot) {f : ℤ}
    (hf : ∀ i, F.framingNumber i = f) :
    (F.sigmaPos = if 0 < f then 1 else 0) ∧ F.sigmaNeg = if f < 0 then 1 else 0 := by
  unfold SpatialFramedLink.sigmaPos SpatialFramedLink.sigmaNeg
  have : Subsingleton (Fin F.numComponents) := by rw [hF]; infer_instance
  have : Nonempty (Fin F.numComponents) := ⟨⟨0, hF ▸ one_pos⟩⟩
  have hc : Fintype.card (Fin F.numComponents) = 1 := by rw [Fintype.card_fin]; exact hF
  rw [F.realForm_linkingMatrix_of_numComponents_eq_one hF hf,
    QuadraticForm.sigPos_weightedSumSquares, QuadraticForm.sigNeg_weightedSumSquares]
  constructor <;> split_ifs with h <;> simp [h, hc]

end SpatialFramedLink

namespace FiniteType.LMO

variable {n : ℕ}

/-- The part of degree zero of `ι_n` of a series on one circle. -/
theorem component_zero_iotaSeries {k : ℕ} (hk : k = 1)
    (J : ∀ d, FramedChordSpace ℂ (Skeleton.circles k) d) :
    TruncatedTrivalentAlgebra.component ℂ n 0 (iotaSeries n J) =
      ((-2) ^ n * n.factorial * FramedChordSpace.augmentation (J n) : ℂ) • 1 := by
  subst hk
  rw [iotaSeries]
  refine TruncatedTrivalentAlgebra.component_zero_mk ?_
  rw [← Finset.add_sum_erase _ _ (Finset.mem_range.2 (show n < n + n * 1 + 1 by omega)),
    iotaChord_self]
  refine (congrArg (· ∈ degreeGTIdeal ℂ 0) (add_sub_cancel_left _ _)).mpr (sum_mem fun d hd => ?_)
  rcases lt_or_gt_of_ne (Finset.ne_of_mem_erase hd) with h | h
  · rw [iotaChord_eq_zero h]; exact zero_mem _
  · exact iotaChord_mem_degreeGTIdeal (by omega) _

/-- The value `ι_n` of the modified invariant of a framed knot has `(-f) ^ n` in degree zero, `f`
being the framing number. -/
theorem component_zero_iotaSeries_modified {G : SpatialFramedLink} (hG : G.toLink.IsKnot)
    {J : ∀ m, FramedChordSpace ℂ (Skeleton.circles G.numComponents) m}
    (hJ : G.IsModifiedKontsevichIntegral J) (i : Fin G.numComponents) :
    TruncatedTrivalentAlgebra.component ℂ n 0 (iotaSeries n J) =
      ((-(G.framingNumber i : ℂ)) ^ n) • 1 := by
  rw [component_zero_iotaSeries hG,
    hJ.augmentation_eq hG i]
  congr 1
  rw [mul_assoc, mul_div_assoc', mul_div_cancel_left₀ _ (by exact_mod_cast n.factorial_ne_zero),
    ← mul_pow]
  congr 1
  ring

/-- An element with a non-zero part of degree zero is invertible. -/
theorem isUnit_of_trivalentWeight_ne_zero {w : TruncatedTrivalentAlgebra ℂ n}
    (h : trivalentWeight ℂ (TruncatedTrivalentAlgebra.component ℂ n 0 w) ≠ 0) : IsUnit w := by
  obtain ⟨x, rfl⟩ := Ideal.Quotient.mk_surjective w
  obtain ⟨r, hr⟩ := exists_sub_algebraMap_mem x
  refine TruncatedTrivalentAlgebra.isUnit_mk (r := r) (isUnit_iff_ne_zero.2 ?_) hr
  rintro rfl
  rw [TruncatedTrivalentAlgebra.component_zero_mk hr, zero_smul, map_zero] at h
  exact h rfl

/-- The part of degree zero of the inverse of an invertible element. -/
theorem trivalentWeight_component_zero_inv_pow (a : (TruncatedTrivalentAlgebra ℂ n)ˣ) {r : ℂ}
    (h : trivalentWeight ℂ (TruncatedTrivalentAlgebra.component ℂ n 0 a) = r) (k : ℕ) :
    trivalentWeight ℂ (TruncatedTrivalentAlgebra.component ℂ n 0
      ((a⁻¹ ^ k : (TruncatedTrivalentAlgebra ℂ n)ˣ) : TruncatedTrivalentAlgebra ℂ n)) =
        r⁻¹ ^ k := by
  have hmul := TruncatedTrivalentAlgebra.trivalentWeight_component_zero_mul (R := ℂ) (n := n)
  have h1 : trivalentWeight ℂ (TruncatedTrivalentAlgebra.component ℂ n 0 1) = 1 := by
    rw [← map_one (Ideal.Quotient.mk (degreeGTIdeal ℂ n)),
      TruncatedTrivalentAlgebra.component_zero_mk (r := 1) (by simp), one_smul,
      trivalentWeight_one]
  induction k with
  | zero => rw [pow_zero, pow_zero, Units.val_one, h1]
  | succ k ih =>
    rw [pow_succ, pow_succ, Units.val_mul, hmul, ih]
    have := hmul a (a⁻¹ : (TruncatedTrivalentAlgebra ℂ n)ˣ)
    rw [Units.mul_inv, h1, h] at this
    rw [eq_inv_of_mul_eq_one_right this.symm]

/-- For `f ≠ 0` a Morse unknot with framing number `f` has a modified invariant whose value under
`ι_n` is invertible, with `(-f) ^ n` in degree zero. -/
theorem exists_unit_iotaSeries_unknot (n : ℕ) {f : ℤ} (hf : f ≠ 0) :
    ∃ (U : SpatialFramedLink) (J : ∀ m, FramedChordSpace ℂ (Skeleton.circles U.numComponents) m)
      (u : (TruncatedTrivalentAlgebra ℂ n)ˣ), U.toLink.IsKnot ∧ U.toLink.IsUnknot ∧
      (∀ i, U.framingNumber i = f) ∧ U.IsModifiedKontsevichIntegral J ∧ iotaSeries n J = u ∧
      trivalentWeight ℂ (TruncatedTrivalentAlgebra.component ℂ n 0 u) = (-(f : ℂ)) ^ n := by
  obtain ⟨U, hU, hUf⟩ := exists_round_framingNumber f
  have hk : U.toLink.IsKnot := hU ▸ rfl
  obtain ⟨J, hJ⟩ := U.exists_isModifiedKontsevichIntegral (hU ▸ isMorse_round)
  have h : trivalentWeight ℂ (TruncatedTrivalentAlgebra.component ℂ n 0 (iotaSeries n J)) =
      (-(f : ℂ)) ^ n := by
    rw [component_zero_iotaSeries_modified hk hJ ⟨0, hk ▸ one_pos⟩, hUf, map_smul,
      trivalentWeight_one _, smul_eq_mul, mul_one]
  have hu := isUnit_of_trivalentWeight_ne_zero
    (h ▸ pow_ne_zero _ (neg_ne_zero.2 (Int.cast_ne_zero.2 hf)))
  exact ⟨U, J, hu.unit, hk, hU ▸ isUnknot_roundKnot, hUf, hJ, rfl, h⟩

end FiniteType.LMO

end Canon
