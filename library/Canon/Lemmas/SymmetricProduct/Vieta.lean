/-
Continuity of the roots of a monic polynomial in its coefficients: the symmetric product of the
complex plane is homeomorphic to the space of coefficients.
-/
import Canon.Lemmas.SymmetricProduct.RootsOpen
import Canon.Lemmas.SymmetricProduct.Topology
import Mathlib.Analysis.Normed.Module.FiniteDimension
import Mathlib.Topology.Maps.Proper.Basic

/-!
# Continuity of roots

The coordinates of an unordered tuple, the lower coefficients of the monic polynomial with the
values of a function at its points as roots, depend continuously on the tuple, and the unordered
tuple of the roots of a monic polynomial depends continuously on the coefficients.

## Main results

* `SymmetricProductSpace.continuousOn_coefficients`: the coordinates for a function continuous
  on an open set `U` are continuous on the unordered tuples of points of `U`.
* `SymmetricProductSpace.continuous_ofCoefficients_id`: the unordered tuple of the roots is a
  continuous function of the lower coefficients.  The map from ordered tuples of roots to
  coefficients is proper, as roots are bounded by the coefficients, hence a quotient map.
* `SymmetricProductSpace.continuousOn_ofCoefficients`: the same for the images of the roots
  under a function continuous on an open set that contains them.
* `SymmetricProductSpace.vieta`: the homeomorphism of the symmetric product of the complex
  plane with the space of lower coefficients.
-/

open Polynomial Topology

/-- The coefficients of a finite product of polynomials depend continuously on a parameter when
the coefficients of the factors do. -/
theorem Polynomial.continuousOn_coeff_prod {R Y ι : Type*} [CommSemiring R] [TopologicalSpace R]
    [IsTopologicalSemiring R] [TopologicalSpace Y] {A : Set Y} (s : Finset ι)
    (P : ι → Y → R[X]) (h : ∀ k ∈ s, ∀ n, ContinuousOn (fun y => (P k y).coeff n) A) (n : ℕ) :
    ContinuousOn (fun y => (∏ k ∈ s, P k y).coeff n) A := by
  classical
  induction s using Finset.induction_on generalizing n with
  | empty =>
    simp only [Finset.prod_empty, coeff_one]
    exact continuousOn_const
  | insert a s ha ih =>
    simp only [Finset.prod_insert ha, coeff_mul]
    refine continuousOn_finsetSum _ fun x _ => ?_
    exact (h a (Finset.mem_insert_self a s) x.1).mul
      (ih (fun k hk => h k (Finset.mem_insert_of_mem hk)) x.2)

namespace SymmetricProductSpace

universe u

variable {S : Type u} [TopologicalSpace S] {d : ℕ}

/-! ### Continuity of the coordinates -/

/-- The coordinates of the image of a tuple in the symmetric product are the lower coefficients
of the product of the factors `X - f (p k)` over the entries `p k` of the tuple. -/
theorem coefficients_mk (f : S → ℂ) (p : Fin d → S) (i : Fin d) :
    coefficients f (mk p) i = (∏ k, (X - C (f (p k)))).coeff i := by
  unfold coefficients
  rw [points_mk, Multiset.map_coe, Multiset.prod_coe, List.map_ofFn, List.prod_ofFn]
  rfl

/-- The coordinates of the unordered tuples of points of an open set `U` are continuous, for a
function continuous on `U`. -/
theorem continuousOn_coefficients {f : S → ℂ} {U : Set S} (hU : IsOpen U)
    (hf : ContinuousOn f U) :
    ContinuousOn (coefficients f : SymmetricProductSpace S d → Fin d → ℂ)
      {s | ∀ x ∈ points s, x ∈ U} := by
  rw [continuousOn_iff_comp_mk (isOpen_setOf_forall_mem hU)]
  refine continuousOn_pi.2 fun i => ?_
  have hfun : (fun p : Fin d → S => (coefficients f ∘ mk) p i) =
      fun p => (∏ k, (X - C (f (p k)))).coeff i := funext fun p => coefficients_mk f p i
  rw [hfun]
  refine Polynomial.continuousOn_coeff_prod _ _ (fun k _ n => ?_) _
  have hk : ContinuousOn (fun p : Fin d → S => f (p k))
      (mk ⁻¹' {s : SymmetricProductSpace S d | ∀ x ∈ points s, x ∈ U}) :=
    hf.comp (continuous_apply k).continuousOn fun p hp => hp (p k) (mem_points_mk.2 ⟨k, rfl⟩)
  simp only [coeff_sub, coeff_C]
  refine continuousOn_const.sub ?_
  by_cases hn : n = 0
  · simpa [hn] using hk
  · simpa [hn] using continuousOn_const

/-- The coordinates of the unordered tuples of complex numbers are continuous. -/
theorem continuous_coefficients_id :
    Continuous (coefficients (fun z => z) : SymmetricProductSpace ℂ d → Fin d → ℂ) := by
  rw [← continuousOn_univ]
  exact (continuousOn_coefficients (d := d) isOpen_univ
    (continuous_id (X := ℂ)).continuousOn).mono fun s _ x _ => Set.mem_univ x

/-! ### Continuity of the roots -/

/-- The map sending a tuple of complex numbers to the coordinates of its unordered tuple is
proper: the roots of a monic polynomial are bounded in terms of its coefficients. -/
theorem isProperMap_coefficients_comp_mk :
    IsProperMap fun p : Fin d → ℂ => coefficients (fun z => z) (mk p) := by
  have hcont : Continuous fun p : Fin d → ℂ => coefficients (fun z => z) (mk p) :=
    continuous_coefficients_id.comp mk.continuous
  rw [isProperMap_iff_isCompact_preimage]
  refine ⟨hcont, fun K hK => ?_⟩
  obtain ⟨R, hR⟩ := hK.isBounded.exists_norm_le
  refine Metric.isCompact_of_isClosed_isBounded (hK.isClosed.preimage hcont) ?_
  refine (Metric.isBounded_iff_subset_closedBall 0).2 ⟨R + 1, fun p hp => ?_⟩
  rw [mem_closedBall_zero_iff]
  have hR0 : 0 ≤ R := (norm_nonneg _).trans (hR _ hp)
  refine (pi_norm_le_iff_of_nonneg (by positivity)).2 fun k => ?_
  have hroot : p k ∈ (monicPolynomial (coefficients (fun z => z) (mk p))).roots := by
    rw [roots_monicPolynomial_coefficients, Multiset.map_id']
    exact mem_points_mk.2 ⟨k, rfl⟩
  exact (norm_lt_of_mem_roots_monicPolynomial hroot).le.trans (by gcongr; exact hR _ hp)

/-- The unordered tuple of the roots of a monic polynomial depends continuously on its lower
coefficients. -/
theorem continuous_ofCoefficients_id :
    Continuous (ofCoefficients (fun z => z) : (Fin d → ℂ) → SymmetricProductSpace ℂ d) := by
  have hv := isProperMap_coefficients_comp_mk (d := d)
  have hsurj : Function.Surjective fun p : Fin d → ℂ => coefficients (fun z => z) (mk p) := by
    intro e
    obtain ⟨p, hp⟩ := mk_surjective (ofCoefficients (fun z => z) e)
    refine ⟨p, ?_⟩
    change coefficients (fun z => z) (mk p) = e
    rw [hp]
    exact coefficients_ofCoefficients _ _ e fun z _ => rfl
  have hq : IsQuotientMap fun p : Fin d → ℂ => coefficients (fun z => z) (mk p) :=
    hv.isClosedMap.isQuotientMap hv.continuous hsurj
  rw [hq.continuous_iff]
  have hcomp : (ofCoefficients (fun z => z) ∘ fun p : Fin d → ℂ =>
      coefficients (fun z => z) (mk p)) = mk := by
    funext p
    change ofCoefficients (fun z => z) (coefficients (fun z => z) (mk p)) = mk p
    rw [ofCoefficients_coefficients]
    exact map_id' (mk p)
  rw [hcomp]
  exact mk.continuous

/-- The unordered tuple of the images of the roots of a monic polynomial is the image of the
unordered tuple of its roots. -/
theorem ofCoefficients_eq_map (g : ℂ → S) (e : Fin d → ℂ) :
    ofCoefficients g e = map g (ofCoefficients (fun z => z) e) :=
  ext (by rw [points_map, points_ofCoefficients, points_ofCoefficients, Multiset.map_id'])

/-- The unordered tuple of the images under `g` of the roots of a monic polynomial depends
continuously on its lower coefficients, where the roots lie in an open set on which `g` is
continuous. -/
theorem continuousOn_ofCoefficients {g : ℂ → S} {W : Set ℂ} (hW : IsOpen W)
    (hg : ContinuousOn g W) :
    ContinuousOn (ofCoefficients g : (Fin d → ℂ) → SymmetricProductSpace S d)
      {e | ∀ z ∈ (monicPolynomial e).roots, z ∈ W} := by
  have hfun : (ofCoefficients g : (Fin d → ℂ) → SymmetricProductSpace S d) =
      map g ∘ ofCoefficients (fun z => z) := funext (ofCoefficients_eq_map g)
  rw [hfun]
  refine (continuousOn_map hW hg).comp continuous_ofCoefficients_id.continuousOn
    fun e he x hx => ?_
  rw [points_ofCoefficients, Multiset.map_id'] at hx
  exact he x hx

/-! ### The homeomorphism -/

/-- The symmetric product of the complex plane is homeomorphic to the space of the lower
coefficients of the monic polynomials of degree `d`: an unordered tuple goes to the coefficients
of the monic polynomial with these roots. -/
noncomputable def vieta : SymmetricProductSpace ℂ d ≃ₜ (Fin d → ℂ) where
  toFun := coefficients fun z => z
  invFun := ofCoefficients fun z => z
  left_inv s := by rw [ofCoefficients_coefficients]; exact map_id' s
  right_inv e := coefficients_ofCoefficients _ _ e fun _ _ => rfl
  continuous_toFun := continuous_coefficients_id
  continuous_invFun := continuous_ofCoefficients_id

end SymmetricProductSpace
