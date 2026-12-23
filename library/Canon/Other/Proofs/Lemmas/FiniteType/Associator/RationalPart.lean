import Canon.Other.Proofs.FiniteType.Associator
import Canon.Other.Proofs.Lemmas.Algebra.RationalPart
import Canon.Other.Proofs.Lemmas.FiniteType.Chord.Series
import Canon.Other.Proofs.Lemmas.FiniteType.Completion.DegreeCongruence

/-!
# Rational parts of chord diagrams

The four-term relations have integer coefficients, so a `ℚ`-linear projection of the scalars onto
`ℚ` gives a rational part of each space of chord diagrams. The rational combinations of diagrams
are preserved by stacking and by the operations on strands, and a series is rational when all its
homogeneous parts are.
-/

noncomputable section

namespace Canon.FiniteType

open TensorProduct Finset

variable {K : Type*} [CommRing K] [Algebra ℚ K] {m m' n : ℕ} {X : Skeleton}

namespace FramedChordSpace

theorem exists_isRationalPart (π : K →ₗ[ℚ] ℚ) :
    ∃ θ, IsRationalPart π
      (Submodule.span ℚ (Set.range (ofDiagram K : ChordDiagram X n → FramedChordSpace K X n)))
      θ := by
  let e : FramedChordSpace ℚ X n →ₗ[ℚ] FramedChordSpace K X n :=
    lift (ofDiagram K) (satisfiesFourTerm_ofDiagram K)
  let j : FramedChordSpace K X n →ₗ[K] K ⊗[ℚ] FramedChordSpace ℚ X n :=
    lift (fun D => 1 ⊗ₜ ofDiagram ℚ D) fun T => by
      simp only [← tmul_sub, ← tmul_sum, satisfiesFourTerm_ofDiagram ℚ T, tmul_zero]
  let θ : FramedChordSpace K X n →ₗ[ℚ] FramedChordSpace K X n :=
    e ∘ₗ (TensorProduct.lid ℚ _).toLinearMap ∘ₗ π.rTensor _ ∘ₗ j.restrictScalars ℚ
  refine ⟨θ, ?_, fun c r hr => ?_⟩
  · exact top_le_iff.1 (span_range_ofDiagram (R := K) (X := X) (n := n) ▸
      Submodule.span_mono Submodule.subset_span)
  · induction hr using Submodule.span_induction with
    | mem r hr =>
      obtain ⟨D, rfl⟩ := hr
      show e (TensorProduct.lid ℚ _ (π.rTensor _ (j (c • ofDiagram K D)))) = _
      rw [map_smul, show j (ofDiagram K D) = 1 ⊗ₜ ofDiagram ℚ D from lift_ofDiagram _ _ D,
        TensorProduct.smul_tmul', smul_eq_mul, mul_one,
        LinearMap.rTensor_tmul, TensorProduct.lid_tmul, map_smul]
      exact congrArg _ (lift_ofDiagram _ _ D)
    | zero => simp
    | add x y _ _ hx hy => rw [smul_add, map_add, hx, hy, smul_add]
    | smul q x _ hx => rw [smul_comm c q, map_smul, hx, smul_comm]

theorem stack_mem_span {i j : ℕ} {a : FramedChordSpace K (Skeleton.strands m) i}
    (ha : a ∈ Submodule.span ℚ (Set.range (ofDiagram K)))
    {b : FramedChordSpace K (Skeleton.strands m) j}
    (hb : b ∈ Submodule.span ℚ (Set.range (ofDiagram K))) :
    stack a b ∈ Submodule.span ℚ (Set.range (ofDiagram K)) := by
  induction ha using Submodule.span_induction with
  | mem u hu =>
    obtain ⟨D, rfl⟩ := hu
    induction hb using Submodule.span_induction with
    | mem v hv =>
      obtain ⟨D', rfl⟩ := hv
      exact Submodule.subset_span ⟨D.stack D', (stack_ofDiagram D D').symm⟩
    | zero => simp
    | add u v _ _ hu hv => rw [map_add]; exact add_mem hu hv
    | smul q u _ hu => rw [LinearMap.map_smul_of_tower]; exact Submodule.smul_mem _ q hu
  | zero => simp
  | add u v _ _ hu hv => rw [map_add, LinearMap.add_apply]; exact add_mem hu hv
  | smul q u _ hu =>
    rw [LinearMap.map_smul_of_tower, LinearMap.smul_apply]
    exact Submodule.smul_mem _ q hu

/-- A linear map keeps rational combinations rational as soon as it does so on the diagrams. -/
theorem map_mem_span {n' : ℕ} {Y : Skeleton}
    (f : FramedChordSpace K X n →ₗ[K] FramedChordSpace K Y n')
    (hf : ∀ D, f (ofDiagram K D) ∈ Submodule.span ℚ (Set.range (ofDiagram K)))
    {x : FramedChordSpace K X n} (hx : x ∈ Submodule.span ℚ (Set.range (ofDiagram K))) :
    f x ∈ Submodule.span ℚ (Set.range (ofDiagram K)) :=
  (Submodule.span_le (p := (Submodule.span ℚ _).comap (f.restrictScalars ℚ))).2
    (by rintro _ ⟨D, rfl⟩; exact hf D) hx

theorem extendStrands_mem_span (ι : Fin m ↪ Fin m') {x : FramedChordSpace K (Skeleton.strands m) n}
    (hx : x ∈ Submodule.span ℚ (Set.range (ofDiagram K))) :
    extendStrands ι x ∈ Submodule.span ℚ (Set.range (ofDiagram K)) :=
  map_mem_span _ (fun D => Submodule.subset_span
    ⟨D.extendStrands ι, (extendStrands_ofDiagram ι D).symm⟩) hx

theorem pullStrands_mem_span (f : Fin m' → Fin m) {x : FramedChordSpace K (Skeleton.strands m) n}
    (hx : x ∈ Submodule.span ℚ (Set.range (ofDiagram K))) :
    pullStrands f x ∈ Submodule.span ℚ (Set.range (ofDiagram K)) := by
  refine map_mem_span _ (fun D => ?_) hx
  obtain ⟨w, rfl⟩ := ChordDiagram.mk_surjective D
  rw [pullStrands_ofDiagram]
  refine multiset_sum_mem _ fun v hv => ?_
  obtain ⟨u, -, rfl⟩ := Multiset.mem_pmap.1 hv
  exact Submodule.subset_span ⟨_, rfl⟩

end FramedChordSpace

namespace ChordSeries

open FramedChordSpace

theorem isRational_iff {x : ChordSeries K m} : IsRational x ↔
    ∀ n, component K m n x ∈ Submodule.span ℚ (Set.range (ofDiagram K)) := by
  refine forall_congr' fun n => ?_
  rw [Submodule.mem_span_range_iff_exists_fun]
  refine exists_congr fun c => ?_
  simp only [algebraMap_smul]
  exact eq_comm

theorem component_mul_mem_span {x y : ChordSeries K m}
    (hx : ∀ k ≤ n, component K m k x ∈ Submodule.span ℚ (Set.range (ofDiagram K)))
    (hy : ∀ k ≤ n, component K m k y ∈ Submodule.span ℚ (Set.range (ofDiagram K))) :
    component K m n (x * y) ∈ Submodule.span ℚ (Set.range (ofDiagram K)) := by
  rw [component, LinearMap.comp_apply, GradedCompletion.component_mul, map_sum]
  refine sum_mem fun p hp => ?_
  obtain rfl : p.1 + p.2 = n := Finset.mem_antidiagonal.1 hp
  rw [← lof_component, ← lof_component,
    show DirectSum.lof K ℕ _ p.1 (component K m p.1 x) *
        DirectSum.lof K ℕ _ p.2 (component K m p.2 y) =
      DirectSum.lof K ℕ (FramedChordSpace K (Skeleton.strands m)) (p.1 + p.2)
        (stack (component K m p.1 x) (component K m p.2 y)) from DirectSum.of_mul_of _ _,
    DirectSum.component.lof_self]
  exact stack_mem_span (hx _ (Nat.le_add_right _ _)) (hy _ (Nat.le_add_left _ _))

theorem component_one_mem_span :
    component K m n 1 ∈ Submodule.span ℚ (Set.range (ofDiagram K)) := by
  rcases eq_or_ne n 0 with rfl | hn
  · rw [component_zero_one]
    exact Submodule.subset_span ⟨ChordDiagram.empty _, rfl⟩
  · rw [component, LinearMap.comp_apply, GradedCompletion.component_one, if_neg hn, map_zero]
    exact zero_mem _

/-- The exponential of a rational multiple of a chord is rational. -/
theorem component_exp_chord_mem_span (q : ℚ) (i j : Fin m) (n : ℕ) (h) :
    component K m n (GradedCompletion.exp (algebraMap ℚ K q • singleChord i j) h) ∈
      Submodule.span ℚ (Set.range (ofDiagram K)) := by
  have ht : ∀ k, component K m k (algebraMap ℚ K q • singleChord i j) ∈
      Submodule.span ℚ (Set.range (ofDiagram K)) := fun k => by
    rw [map_smul, algebraMap_smul]
    refine Submodule.smul_mem _ _ ?_
    rcases eq_or_ne k 1 with rfl | hk
    · rw [component_singleChord]; exact Submodule.subset_span ⟨_, rfl⟩
    · rw [component_singleChord_of_ne _ _ hk]; exact zero_mem _
  have hp : ∀ l k, component K m k ((algebraMap ℚ K q • singleChord i j) ^ l) ∈
      Submodule.span ℚ (Set.range (ofDiagram K)) := by
    intro l
    induction l with
    | zero => intro k; rw [pow_zero]; exact component_one_mem_span
    | succ l ih =>
      intro k
      rw [pow_succ]
      exact component_mul_mem_span (fun a _ => ih a) fun a _ => ht a
  rw [GradedCompletion.exp, component, LinearMap.comp_apply,
    GradedCompletion.component_evalSeries, map_sum]
  refine sum_mem fun l _ => ?_
  rw [map_smul, PowerSeries.coeff_exp, algebraMap_smul]
  exact Submodule.smul_mem _ _ (hp l n)

theorem component_expHalfChord_mem_span (i j : Fin m) (n : ℕ) :
    component K m n (expHalfChord i j) ∈ Submodule.span ℚ (Set.range (ofDiagram K)) :=
  component_exp_chord_mem_span _ i j n _

theorem component_expNegHalfChord_mem_span (i j : Fin m) (n : ℕ) :
    component K m n (expNegHalfChord i j) ∈ Submodule.span ℚ (Set.range (ofDiagram K)) :=
  component_exp_chord_mem_span _ i j n _

end ChordSeries

end Canon.FiniteType

end
