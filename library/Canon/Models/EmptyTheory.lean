/-
The lasagna algebra of the empty link, for every level.
-/
import Canon.AlgebraicTopology.EulerCharacteristic.Sanity
import Canon.Lasagna.Theory
import Canon.Lemmas.Lasagna.KoszulSign

/-!
# The empty theory

For every `N` there is a lasagna algebra that has rank one in bidegree `0` on the empty link and
is zero on every other link; a diagram without surface multiplies its labels and every other
diagram gives zero.

## Main definitions

* `Lasagna.EmptyTheory.emptyTheory R N`: this lasagna algebra.
-/

open scoped Manifold ContDiff DirectSum

noncomputable section

namespace Lasagna.EmptyTheory

variable (R : Type) [CommRing R] {ι : Type} [Fintype ι]

open Classical in
/-- The rank of the part of bidegree `p` on the link `K`. -/
def rank (K : SphereLink) (p : ℤ × ℤ) : ℕ := if p = 0 ∧ K.carrier = ∅ then 1 else 0

/-- The part of bidegree `p` on the link `K`. -/
abbrev Part (K : SphereLink) (p : ℤ × ℤ) : Type := Fin (rank K p) → R

/-- The coefficient of a vector of a part. -/
def coefficient (K : SphereLink) (p : ℤ × ℤ) : Part R K p →ₗ[R] R := ∑ j, LinearMap.proj j

/-- The vector with a given coefficient. -/
def scalar (K : SphereLink) (p : ℤ × ℤ) : R →ₗ[R] Part R K p := LinearMap.pi fun _ => LinearMap.id

theorem rank_eq_one {K : SphereLink} {p : ℤ × ℤ} (h : p = 0 ∧ K.carrier = ∅) : rank K p = 1 := by
  simp [rank, h]

theorem coefficient_of_not {K : SphereLink} {p : ℤ × ℤ} (h : ¬(p = 0 ∧ K.carrier = ∅))
    (x : Part R K p) : coefficient R K p x = 0 := by
  have : IsEmpty (Fin (rank K p)) := by rw [show rank K p = 0 by simp [rank, h]]; infer_instance
  simp [coefficient]

theorem coefficient_scalar {K : SphereLink} {p : ℤ × ℤ} (h : p = 0 ∧ K.carrier = ∅) (r : R) :
    coefficient R K p (scalar R K p r) = r := by
  simp [coefficient, scalar, rank_eq_one h]

theorem scalar_coefficient (K : SphereLink) (p : ℤ × ℤ) (x : Part R K p) :
    scalar R K p (coefficient R K p x) = x := by
  funext j
  by_cases h : p = 0 ∧ K.carrier = ∅
  · have : Subsingleton (Fin (rank K p)) := by rw [rank_eq_one h]; infer_instance
    simp [scalar, coefficient, Fintype.sum_subsingleton _ j]
  · exact (Fin.cast (show rank K p = 0 by simp [rank, h]) j).elim0

open Classical in
/-- The value of a surface: `1` if it has no points, `0` otherwise. -/
def sign (S : Surface (𝓡 4) (EuclideanSpace ℝ (Fin 4))) : R := if S.carrier = ∅ then 1 else 0

/-- A diagram whose surface has no points has empty links. -/
theorem carrier_eq_empty {L : ι → SphereLink} {T : SphereLink} (D : Diagram L T)
    (h : D.surface.carrier = ∅) : T.carrier = ∅ ∧ ∀ i, (L i).carrier = ∅ := by
  refine ⟨?_, fun i => ?_⟩
  · have h1 := D.crosses_standard'.1
    rw [h, Set.empty_inter] at h1
    exact Set.image_eq_empty.1 h1.symm
  · have h1 := D.inter_image' i
    rw [h, Set.empty_inter] at h1
    exact Set.image_eq_empty.1 h1.symm

/-- A surface without points moves no bidegree. -/
theorem degree_of_carrier_eq_empty {N : ℕ} {S : Surface (𝓡 4) (EuclideanSpace ℝ (Fin 4))}
    (h : S.carrier = ∅) (d : ι → ℤ × ℤ) : S.degree N d = ∑ i, d i := by
  have e : AlgebraicTopology.eulerCharacteristic S.carrier = 0 := by
    rw [h]
    exact (AlgebraicTopology.EulerCharacteristicSanity.eulerCharacteristic_homeomorph_invariant
      (Homeomorph.empty : (∅ : Set (EuclideanSpace ℝ (Fin 4))) ≃ₜ Empty)).trans
      AlgebraicTopology.EulerCharacteristicSanity.eulerCharacteristic_empty
  simp [Surface.degree, e]

/-- The value of a diagram, as an element of the direct sum. -/
theorem of_value {N : ℕ} {L : ι → SphereLink} {T : SphereLink} (D : Diagram L T) (d : ι → ℤ × ℤ)
    (v : ∀ i, Part R (L i) (d i)) :
    DirectSum.of (Part R T) (D.surface.degree N d)
        (scalar R T _ (sign R D.surface * ∏ i, coefficient R (L i) (d i) (v i))) =
      DirectSum.of (Part R T) 0
        (scalar R T 0 (sign R D.surface * ∏ i, coefficient R (L i) (d i) (v i))) := by
  by_cases h : D.surface.carrier = ∅
  · by_cases hd : ∀ i, d i = 0
    · rw [show D.surface.degree N d = 0 by simp [degree_of_carrier_eq_empty h, hd]]
    · obtain ⟨i, hi⟩ := not_forall.1 hd
      rw [Finset.prod_eq_zero (Finset.mem_univ i) (coefficient_of_not R (fun h' => hi h'.1) _),
        mul_zero, map_zero, map_zero, map_zero, map_zero]
  · simp [sign, h]

/-- A vector is known by its coefficient. -/
theorem of_eq (K : SphereLink) (p : ℤ × ℤ) (x : Part R K p) :
    DirectSum.of (Part R K) p x = DirectSum.of (Part R K) 0 (scalar R K 0 (coefficient R K p x)) := by
  by_cases h : p = 0
  · subst h
    rw [scalar_coefficient]
  · rw [coefficient_of_not R (fun h' => h h'.1), map_zero, map_zero,
      show x = 0 from (scalar_coefficient R K p x).symm.trans (by
        rw [coefficient_of_not R (fun h' => h h'.1), map_zero]), map_zero]

/-- The sum of the coefficients over all bidegrees. -/
def total (K : SphereLink) : (⨁ p, Part R K p) →ₗ[R] R :=
  DirectSum.toModule R (ℤ × ℤ) R (coefficient R K)

theorem total_of (K : SphereLink) (p : ℤ × ℤ) (x : Part R K p) :
    total R K (DirectSum.of (Part R K) p x) = coefficient R K p x := by
  rw [← DirectSum.lof_eq_of R]
  exact DirectSum.toModule_lof R p x

/-- The value of a diagram has the product as coefficient. -/
theorem coefficient_value {N : ℕ} {L : ι → SphereLink} {T : SphereLink} (D : Diagram L T)
    (d : ι → ℤ × ℤ) (v : ∀ i, Part R (L i) (d i)) :
    coefficient R T (D.surface.degree N d)
        (scalar R T _ (sign R D.surface * ∏ i, coefficient R (L i) (d i) (v i))) =
      sign R D.surface * ∏ i, coefficient R (L i) (d i) (v i) := by
  by_cases h : D.surface.carrier = ∅
  · rw [← total_of, of_value R D d v, total_of, coefficient_scalar R ⟨rfl, (carrier_eq_empty D h).1⟩]
  · simp [sign, h]

theorem rank_eq_of_isMappedTo {g : Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1 →
      Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1} {K K' : SphereLink}
    (h : K.IsMappedTo g K') (p : ℤ × ℤ) : rank K p = rank K' p := by
  have e : K'.carrier = g '' K.carrier := by
    rw [OrientedFramedLink.carrier, OrientedFramedLink.carrier, ← h.1, Set.image_image,
      Set.image_image]
    rfl
  simp [rank, e]

theorem coefficient_cast {K K' : SphereLink} {p : ℤ × ℤ} (h : rank K p = rank K' p)
    (x : Part R K p) :
    coefficient R K' p (LinearEquiv.funCongrLeft R R (finCongr h).symm x) =
      coefficient R K p x := by
  simp only [coefficient, LinearMap.coe_sum, Finset.sum_apply, LinearMap.proj_apply,
    LinearEquiv.funCongrLeft_apply, LinearMap.funLeft_apply]
  exact Equiv.sum_comp (finCongr h).symm x

/-- The lasagna algebra of the empty link: rank one in bidegree `0` there, zero on all other
links, at any level `N`. -/
def emptyTheory (N : ℕ) : Theory.{0} R N where
  space K p := ModuleCat.of R (Part R K p)
  transport _ _ K K' h p :=
    LinearEquiv.funCongrLeft R R (finCongr (rank_eq_of_isMappedTo h p)).symm
  transport_refl' _ _ _ _ _ := rfl
  transport_trans' _ _ _ _ _ _ _ _ _ _ _ _ _ := rfl
  evaluate {ι} _ _ {L} {T} D d :=
    (scalar R T (D.surface.degree N d)).compMultilinearMap
      (sign R D.surface • ((MultilinearMap.mkPiAlgebra R _ R).compLinearMap fun i =>
        coefficient R (L i) (d i)))
  evaluate_isotopic' := by
    rintro ι _ _ L T D D' ⟨-, F, H, -, -, -, hc, -⟩ d v
    have e : sign R D'.surface = sign R D.surface := by simp [sign, ← hc]
    refine (of_value R D' d v).trans (Eq.trans ?_ (of_value R D d v).symm)
    rw [e]
  evaluate_natural' := by
    intro ι ι' _ _ _ _ L L' T T' D D' f e g g₀ hG _ _ _ hg₀ hT d d' v v' h
    by_cases hd : ∀ i, d i = 0
    swap
    · obtain ⟨i, hi⟩ := not_forall.1 hd
      have h0 : coefficient R (L i) (d i) (v i) = 0 := coefficient_of_not R (fun h' => hi h'.1) _
      have h1 : coefficient R (L' (e i)) (d' (e i)) (v' (e i)) = 0 := by
        have h' := congrArg (total R (L' (e i))) (h i)
        erw [total_of, total_of] at h'
        exact (h'.trans (coefficient_cast R (rank_eq_of_isMappedTo (hG.2.2.2.2.2.2 i) _) (v i))).trans
          h0
      refine (of_value R D' d' v').trans ?_
      rw [Finset.prod_eq_zero (Finset.mem_univ (e i)) h1, mul_zero, map_zero, map_zero]
      refine (smul_eq_zero_of_right _ ?_).symm
      refine (of_eq R T' _ _).trans ?_
      rw [coefficient_cast R (rank_eq_of_isMappedTo hT _)]
      erw [coefficient_value R D d v]
      rw [Finset.prod_eq_zero (Finset.mem_univ i) h0, mul_zero, map_zero, map_zero]
    rw [koszulSign_eq_one fun i j _ _ => by simp [hd i], Units.val_one, one_smul]
    have es : sign R D'.surface = sign R D.surface := by simp [sign, ← hG.1]
    refine (of_value R D' d' v').trans (Eq.trans ?_ (of_eq R T' _ _).symm)
    refine congrArg (DirectSum.of (Part R T') 0) (congrArg (scalar R T' 0) ?_)
    rw [es, ← e.prod_comp]
    refine Eq.trans ?_ ((coefficient_cast R (rank_eq_of_isMappedTo hT _) _).trans
      (coefficient_value R D d v)).symm
    refine congrArg (sign R D.surface * ·) (Finset.prod_congr rfl fun i _ => ?_)
    have h' := congrArg (total R (L' (e i))) (h i)
    erw [total_of, total_of] at h'
    exact h'.trans (coefficient_cast R (rank_eq_of_isMappedTo (hG.2.2.2.2.2.2 i) _) (v i))
  evaluate_radial' := by
    intro K D hD p x
    refine (of_value R D (fun _ => p) fun _ => x).trans (Eq.trans ?_ (of_eq R K p x).symm)
    refine congrArg (DirectSum.of (Part R K) 0) (congrArg (scalar R K 0) ?_)
    rw [Fintype.prod_unique]
    by_cases hK : K.carrier = ∅
    · obtain ⟨r, -, -, -, hc, -⟩ := hD
      simp [sign, hc, hK]
    · rw [coefficient_of_not R (fun h => hK h.2), mul_zero]
  evaluate_comp' := by
    intro ι₁ ι₂ _ _ _ _ L₁ L₂ K T D₁ D₂ D hI d₁ d₂ v₁ v₂
    refine (of_value R D _ _).trans (Eq.trans ?_ (of_value R D₂ _ _).symm)
    refine congrArg (DirectSum.of (Part R T) 0) (congrArg (scalar R T 0) ?_)
    have es : sign R D.surface = sign R D₂.surface * sign R D₁.surface := by
      by_cases h2 : D₂.surface.carrier = ∅ <;> by_cases h1 : D₁.surface.carrier = ∅ <;>
        simp [sign, hI.2.2.1, h1, h2]
    rw [Fintype.prod_sum_type, Fintype.prod_option, es]
    simp only [Option.elim_none, Option.elim_some, Sum.elim_inl, Sum.elim_inr]
    erw [coefficient_value R D₁ d₁ v₁]
    simp only [← mul_assoc]
    rfl

/-- A diagram without surface multiplies the labels. -/
theorem coefficient_evaluate [LinearOrder ι] {N : ℕ} {L : ι → SphereLink} {T : SphereLink} (D : Diagram L T)
    (h : D.surface.carrier = ∅) (d : ι → ℤ × ℤ) (v : ∀ i, Part R (L i) (d i)) :
    coefficient R T (D.surface.degree N d) ((emptyTheory R N).evaluate D d v) =
      ∏ i, coefficient R (L i) (d i) (v i) :=
  (coefficient_value R D d v).trans (by simp [sign, h])

end Lasagna.EmptyTheory

end
