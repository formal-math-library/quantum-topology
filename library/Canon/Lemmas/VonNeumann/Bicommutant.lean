import Mathlib.Analysis.VonNeumannAlgebra.Basic
import Mathlib.Analysis.InnerProductSpace.WeakOperatorTopology
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Analysis.InnerProductSpace.Projection.Basic
import Mathlib.Analysis.LocallyConvex.WeakOperatorTopology

/-!
# Von Neumann's bicommutant theorem

For a unital `*`-subalgebra `S` of the bounded operators on a complex Hilbert space `H`, the
double commutant `S''` (Mathlib: `Set.centralizer (Set.centralizer S)`) is the closure of `S` in
the weak operator topology, and also its closure in the strong operator topology.

## Main statements

* `Bicommutant.exists_forall_norm_apply_sub_lt`: an operator of `S''` is approximated by elements
  of `S` on any finite family of vectors (strong operator density).
* `Bicommutant.image_ofCLM_centralizer_centralizer`: `S''` is the weak operator closure of `S`,
  stated in Mathlib's type `H →WOT[ℂ] H`.
* `Bicommutant.mem_centralizer_centralizer_iff_forall_exists`: the strong operator form.
* `Bicommutant.isClosed_image_ofCLM_vonNeumannAlgebra`: a `VonNeumannAlgebra H` is closed in the
  weak operator topology.

## Proof

The classical one.  For a vector `ξ` the closure of `S ξ` is invariant under `S`, which is closed
under adjoints, so its orthogonal projection commutes with `S`; an operator `x` of `S''` commutes
with this projection, hence `x ξ` lies in the closure of `S ξ`.  Finite families of vectors are
handled by applying this to the diagonal copy of `S` on a finite `ℓ²` sum of copies of `H`.
-/

open scoped InnerProductSpace

namespace Bicommutant

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

/-! ### One vector -/

/-- The linear subspace `S ξ = {a ξ | a ∈ S}` of `H`. -/
noncomputable def orbit (S : StarSubalgebra ℂ (H →L[ℂ] H)) (ξ : H) : Submodule ℂ H :=
  Submodule.map ((ContinuousLinearMap.apply ℂ H ξ : (H →L[ℂ] H) →L[ℂ] H) : (H →L[ℂ] H) →ₗ[ℂ] H)
    (StarSubalgebra.toSubalgebra S).toSubmodule

/-- The closure of the subspace `S ξ`. -/
noncomputable def orbitClosure (S : StarSubalgebra ℂ (H →L[ℂ] H)) (ξ : H) : Submodule ℂ H :=
  (orbit S ξ).topologicalClosure

/-- Vectors `a ξ` with `a ∈ S` lie in the closure of `S ξ`. -/
theorem apply_mem_orbitClosure (S : StarSubalgebra ℂ (H →L[ℂ] H)) (ξ : H) {a : H →L[ℂ] H}
    (ha : a ∈ S) : a ξ ∈ orbitClosure S ξ :=
  Submodule.le_topologicalClosure _ ⟨a, ha, rfl⟩

/-- The vector `ξ` lies in the closure of `S ξ`, because `S` contains the identity. -/
theorem self_mem_orbitClosure (S : StarSubalgebra ℂ (H →L[ℂ] H)) (ξ : H) :
    ξ ∈ orbitClosure S ξ := by
  simpa using apply_mem_orbitClosure S ξ (one_mem S)

/-- The closure of `S ξ` is invariant under every element of `S`. -/
theorem map_mem_orbitClosure (S : StarSubalgebra ℂ (H →L[ℂ] H)) (ξ : H) {a : H →L[ℂ] H}
    (ha : a ∈ S) {v : H} (hv : v ∈ orbitClosure S ξ) : a v ∈ orbitClosure S ξ := by
  have hv' : v ∈ closure (orbit S ξ : Set H) := hv
  have hmaps : Set.MapsTo a (orbit S ξ : Set H) (orbit S ξ : Set H) := by
    rintro _ ⟨b, hb, rfl⟩
    have hb' : b ∈ S := hb
    exact ⟨a * b, S.mul_mem ha hb', rfl⟩
  exact map_mem_closure a.continuous hv' hmaps

/-- The closure of `S ξ` is a complete subspace, so it has an orthogonal projection. -/
instance instHasOrthogonalProjectionOrbitClosure (S : StarSubalgebra ℂ (H →L[ℂ] H)) (ξ : H) :
    (orbitClosure S ξ).HasOrthogonalProjection := by
  have : CompleteSpace (orbitClosure S ξ) :=
    (Submodule.isClosed_topologicalClosure _).completeSpace_coe
  infer_instance

/-- The orthogonal projection onto the closure of `S ξ` commutes with `S`. -/
theorem starProjection_orbitClosure_mem_centralizer (S : StarSubalgebra ℂ (H →L[ℂ] H)) (ξ : H) :
    (orbitClosure S ξ).starProjection ∈ Set.centralizer (S : Set (H →L[ℂ] H)) := by
  set P := (orbitClosure S ξ).starProjection with hP
  have key : ∀ a ∈ S, a * P = P * a * P := by
    intro a ha
    ext v
    exact ((Submodule.starProjection_eq_self_iff).mpr
      (map_mem_orbitClosure S ξ ha (Submodule.starProjection_apply_mem _ v))).symm
  have hPs : star P = P := isSelfAdjoint_starProjection _
  intro a ha
  have h1 := key a ha
  have h2 := key (star a) (star_mem ha)
  have h3 : P * a = P * a * P := by
    have := congrArg star h2
    simpa [star_mul, hPs, mul_assoc] using this
  rw [h1, ← h3]

/-- An operator `x` of the bicommutant of `S` is approximated on any single vector by elements of
`S`. -/
theorem exists_norm_apply_sub_lt (S : StarSubalgebra ℂ (H →L[ℂ] H)) {x : H →L[ℂ] H}
    (hx : x ∈ Set.centralizer (Set.centralizer (S : Set (H →L[ℂ] H)))) (ξ : H) {ε : ℝ}
    (hε : 0 < ε) : ∃ a ∈ S, ‖x ξ - a ξ‖ < ε := by
  have hcomm : (orbitClosure S ξ).starProjection * x = x * (orbitClosure S ξ).starProjection :=
    hx _ (starProjection_orbitClosure_mem_centralizer S ξ)
  have hmem : x ξ ∈ orbitClosure S ξ := by
    have h1 : (orbitClosure S ξ).starProjection ξ = ξ :=
      Submodule.starProjection_eq_self_iff.mpr (self_mem_orbitClosure S ξ)
    have h2 : (orbitClosure S ξ).starProjection (x ξ) = x ξ := by
      have := congrArg (fun T : H →L[ℂ] H => T ξ) hcomm
      simpa [h1] using this
    exact Submodule.starProjection_eq_self_iff.mp h2
  have hmem' : x ξ ∈ closure (orbit S ξ : Set H) := hmem
  obtain ⟨_, ⟨a, ha, rfl⟩, hlt⟩ := Metric.mem_closure_iff.mp hmem' ε hε
  exact ⟨a, ha, by simpa [dist_eq_norm] using hlt⟩

end Bicommutant

/-! ### Amplification to a finite `ℓ²` sum -/

namespace Bicommutant

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
variable (ι : Type*) [Fintype ι]

/-- The diagonal amplification of an operator `a` on `H` to the `ℓ²` sum of copies of `H`
indexed by `ι`: it applies `a` in every coordinate. -/
noncomputable def amp (a : H →L[ℂ] H) :
    PiLp 2 (fun _ : ι => H) →L[ℂ] PiLp 2 (fun _ : ι => H) :=
  (PiLp.continuousLinearEquiv 2 ℂ (fun _ : ι => H)).symm.toContinuousLinearMap ∘L
    (ContinuousLinearMap.pi fun i => a ∘L ContinuousLinearMap.proj i) ∘L
    (PiLp.continuousLinearEquiv 2 ℂ (fun _ : ι => H)).toContinuousLinearMap

omit [CompleteSpace H] [Fintype ι] in
/-- The amplification acts coordinatewise. -/
@[simp]
theorem amp_apply (a : H →L[ℂ] H) (w : PiLp 2 (fun _ : ι => H)) (i : ι) :
    amp ι a w i = a (w i) := rfl

/-- The diagonal amplification as a homomorphism of `*`-algebras. -/
noncomputable def ampHom :
    (H →L[ℂ] H) →⋆ₐ[ℂ] (PiLp 2 (fun _ : ι => H) →L[ℂ] PiLp 2 (fun _ : ι => H)) where
  toFun := amp ι
  map_one' := by ext w i; simp
  map_mul' a b := by ext w i; simp
  map_zero' := by ext w i; simp
  map_add' a b := by ext w i; simp
  commutes' c := by ext w i; simp [Algebra.algebraMap_eq_smul_one]
  map_star' a := by
    rw [ContinuousLinearMap.star_eq_adjoint, ContinuousLinearMap.star_eq_adjoint]
    refine (ContinuousLinearMap.eq_adjoint_iff (amp ι (ContinuousLinearMap.adjoint a))
      (amp ι a)).mpr fun x y => ?_
    simp [PiLp.inner_apply, ContinuousLinearMap.adjoint_inner_left]

variable [DecidableEq ι]

/-- The inclusion of `H` as the `j`-th summand of the `ℓ²` sum. -/
noncomputable def inj (j : ι) : H →L[ℂ] PiLp 2 (fun _ : ι => H) :=
  (PiLp.continuousLinearEquiv 2 ℂ (fun _ : ι => H)).symm.toContinuousLinearMap ∘L
    ContinuousLinearMap.single ℂ (fun _ : ι => H) j

omit [CompleteSpace H] [Fintype ι] in
/-- Coordinates of the inclusion of the `j`-th summand. -/
theorem inj_apply (j : ι) (v : H) (i : ι) : inj ι j v i = if i = j then v else 0 := by
  change (Pi.single j v : ι → H) i = _
  rw [Pi.single_apply]

omit [CompleteSpace H] [Fintype ι] in
/-- The amplification commutes with the inclusions of the summands. -/
theorem amp_inj (a : H →L[ℂ] H) (j : ι) (v : H) : amp ι a (inj ι j v) = inj ι j (a v) := by
  ext i
  rw [amp_apply, inj_apply, inj_apply]
  split_ifs <;> simp

omit [CompleteSpace H] in
/-- A vector of the `ℓ²` sum is the sum of its coordinates. -/
theorem sum_inj (w : PiLp 2 (fun _ : ι => H)) : ∑ j, inj ι j (w j) = w := by
  ext i
  rw [WithLp.ofLp_sum, Finset.sum_apply]
  simp_rw [inj_apply]
  simp

/-- The `(i, j)` matrix entry of an operator on the `ℓ²` sum, an operator on `H`. -/
noncomputable def entry (T : PiLp 2 (fun _ : ι => H) →L[ℂ] PiLp 2 (fun _ : ι => H)) (i j : ι) :
    H →L[ℂ] H :=
  PiLp.proj 2 (fun _ : ι => H) i ∘L T ∘L inj ι j

/-- The matrix entries of an operator commuting with the amplification of `S` commute with
`S`. -/
theorem entry_mem_centralizer (S : StarSubalgebra ℂ (H →L[ℂ] H))
    {T : PiLp 2 (fun _ : ι => H) →L[ℂ] PiLp 2 (fun _ : ι => H)}
    (hT : T ∈ Set.centralizer ((S.map (ampHom ι) : StarSubalgebra ℂ _) : Set _)) (i j : ι) :
    entry ι T i j ∈ Set.centralizer (S : Set (H →L[ℂ] H)) := by
  intro a ha
  have h := hT (amp ι a) ⟨a, ha, rfl⟩
  ext v
  have h2 := congrArg (fun R : PiLp 2 (fun _ : ι => H) →L[ℂ] PiLp 2 (fun _ : ι => H) =>
    R (inj ι j v) i) h
  change amp ι a (T (inj ι j v)) i = T (amp ι a (inj ι j v)) i at h2
  rw [amp_apply, amp_inj] at h2
  exact h2

/-- The amplification of an operator of the bicommutant of `S` lies in the bicommutant of the
amplification of `S`. -/
theorem amp_mem_centralizer_centralizer (S : StarSubalgebra ℂ (H →L[ℂ] H)) {x : H →L[ℂ] H}
    (hx : x ∈ Set.centralizer (Set.centralizer (S : Set (H →L[ℂ] H)))) :
    amp ι x ∈ Set.centralizer
      (Set.centralizer ((S.map (ampHom ι) : StarSubalgebra ℂ _) : Set _)) := by
  intro T hT
  ext w i
  change T (amp ι x w) i = x (T w i)
  have hw : amp ι x w = ∑ j, inj ι j (x (w j)) := by
    rw [← sum_inj ι (amp ι x w)]
    rfl
  have hentry : ∀ j (v : H), T (inj ι j (x v)) i = x (T (inj ι j v) i) := by
    intro j v
    have := hx (entry ι T i j) (entry_mem_centralizer ι S hT i j)
    have h2 := congrArg (fun R : H →L[ℂ] H => R v) this
    exact h2
  rw [hw, map_sum, WithLp.ofLp_sum, Finset.sum_apply]
  simp_rw [hentry]
  rw [← map_sum]
  congr 1
  conv_rhs => rw [← sum_inj ι w]
  rw [map_sum, WithLp.ofLp_sum, Finset.sum_apply]

end Bicommutant

/-! ### The theorem -/

namespace Bicommutant

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

/-- **Strong operator density.**  An operator `x` of the bicommutant of a unital `*`-subalgebra
`S` is approximated by elements of `S` on every finite family of vectors: for `ξ : ι → H` with `ι`
finite and `ε > 0` some `a ∈ S` has `‖x (ξ i) - a (ξ i)‖ < ε` for all `i`. -/
theorem exists_forall_norm_apply_sub_lt (ι : Type*) [Fintype ι]
    (S : StarSubalgebra ℂ (H →L[ℂ] H)) {x : H →L[ℂ] H}
    (hx : x ∈ Set.centralizer (Set.centralizer (S : Set (H →L[ℂ] H)))) (ξ : ι → H) {ε : ℝ}
    (hε : 0 < ε) : ∃ a ∈ S, ∀ i, ‖x (ξ i) - a (ξ i)‖ < ε := by
  classical
  let η : PiLp 2 (fun _ : ι => H) := WithLp.toLp 2 ξ
  obtain ⟨b, hb, hlt⟩ := exists_norm_apply_sub_lt (H := PiLp 2 (fun _ : ι => H))
    (S.map (ampHom ι)) (amp_mem_centralizer_centralizer ι S hx) η hε
  obtain ⟨a, ha, rfl⟩ := hb
  refine ⟨a, ha, fun i => ?_⟩
  have hnorm := PiLp.norm_apply_le (amp ι x η - amp ι a η) i
  have heq : (amp ι x η - amp ι a η) i = x (ξ i) - a (ξ i) := rfl
  rw [heq] at hnorm
  exact lt_of_le_of_lt hnorm hlt

/-- The commutant of any set of operators is closed in the weak operator topology. -/
theorem isClosed_image_ofCLM_centralizer (T : Set (H →L[ℂ] H)) :
    IsClosed (ContinuousLinearMapWOT.ofCLM '' Set.centralizer T : Set (H →WOT[ℂ] H)) := by
  have hset : (ContinuousLinearMapWOT.ofCLM '' Set.centralizer T : Set (H →WOT[ℂ] H)) =
      ⋂ t ∈ T, ⋂ (ξ : H), ⋂ (η : H),
        {A : H →WOT[ℂ] H | ⟪ContinuousLinearMap.adjoint t η, A ξ⟫_ℂ = ⟪η, A (t ξ)⟫_ℂ} := by
    ext A
    simp only [Set.mem_image, Set.mem_iInter]
    constructor
    · rintro ⟨B, hB, rfl⟩ t ht ξ η
      have h1 := hB t ht
      have h2 := congrArg (fun R : H →L[ℂ] H => R ξ) h1
      change t (B ξ) = B (t ξ) at h2
      change ⟪ContinuousLinearMap.adjoint t η, B ξ⟫_ℂ = ⟪η, B (t ξ)⟫_ℂ
      rw [ContinuousLinearMap.adjoint_inner_left, h2]
    · intro h
      refine ⟨A.toCLM, ?_, rfl⟩
      intro t ht
      ext ξ
      change t (A ξ) = A (t ξ)
      refine ext_inner_left ℂ fun η => ?_
      have h3 : ⟪ContinuousLinearMap.adjoint t η, A ξ⟫_ℂ = ⟪η, A (t ξ)⟫_ℂ := h t ht ξ η
      rw [← h3, ContinuousLinearMap.adjoint_inner_left]
  rw [hset]
  refine isClosed_biInter fun t _ => isClosed_iInter fun ξ => isClosed_iInter fun η => ?_
  exact isClosed_eq
    ((ContinuousLinearMapWOT.continuous_iff.mp continuous_id) ξ (ContinuousLinearMap.adjoint t η))
    ((ContinuousLinearMapWOT.continuous_iff.mp continuous_id) (t ξ) η)

/-- Every operator of the bicommutant of a unital `*`-subalgebra `S` lies in the weak operator
closure of `S`. -/
theorem ofCLM_mem_closure_of_mem_centralizer_centralizer (S : StarSubalgebra ℂ (H →L[ℂ] H))
    {x : H →L[ℂ] H} (hx : x ∈ Set.centralizer (Set.centralizer (S : Set (H →L[ℂ] H)))) :
    ContinuousLinearMapWOT.ofCLM x ∈
      closure (ContinuousLinearMapWOT.ofCLM '' (S : Set (H →L[ℂ] H)) : Set (H →WOT[ℂ] H)) := by
  rw [mem_closure_iff_nhds]
  intro U hU
  obtain ⟨s, r, hr, hball⟩ :=
    (ContinuousLinearMapWOT.withSeminorms.mem_nhds_iff _ U).mp hU
  set C : ℝ := ∑ p ∈ s, ‖p.2‖ + 1 with hC
  have hsum : 0 ≤ ∑ p ∈ s, ‖p.2‖ := Finset.sum_nonneg fun p _ => norm_nonneg _
  have hCpos : 0 < C := by linarith
  obtain ⟨a, ha, hlt⟩ := exists_forall_norm_apply_sub_lt (↥s) S hx (fun p => p.1.1)
    (div_pos hr hCpos)
  refine ⟨ContinuousLinearMapWOT.ofCLM a, hball ?_, ⟨a, ha, rfl⟩⟩
  rw [Seminorm.mem_ball]
  refine Seminorm.finset_sup_apply_lt hr fun p hp => ?_
  change ‖p.2 ((a - x) p.1)‖ < r
  have h1 : ‖p.2 ((a - x) p.1)‖ ≤ ‖p.2‖ * ‖(a - x) p.1‖ := p.2.le_opNorm _
  have h2 : ‖(a - x) p.1‖ < r / C := by
    have := hlt ⟨p, hp⟩
    rw [norm_sub_rev] at this
    simpa using this
  have h3 : ‖p.2‖ ≤ ∑ q ∈ s, ‖q.2‖ :=
    Finset.single_le_sum (f := fun q : H × StrongDual ℂ H => ‖q.2‖) (fun q _ => norm_nonneg _) hp
  have h4 : ‖p.2‖ * ‖(a - x) p.1‖ ≤ (C - 1) * ‖(a - x) p.1‖ :=
    mul_le_mul_of_nonneg_right (by rw [hC]; linarith) (norm_nonneg _)
  have h5 : (C - 1) * ‖(a - x) p.1‖ ≤ (C - 1) * (r / C) :=
    mul_le_mul_of_nonneg_left h2.le (by rw [hC]; linarith)
  have h6 : (C - 1) * (r / C) < r := by
    have : (C - 1) * (r / C) = r - r / C := by field_simp
    rw [this]
    linarith [div_pos hr hCpos]
  linarith

/-- **Von Neumann's bicommutant theorem**, weak operator form.  The bicommutant of a unital
`*`-subalgebra `S` of bounded operators, seen in `H →WOT[ℂ] H`, is the closure of `S` in the weak
operator topology. -/
theorem image_ofCLM_centralizer_centralizer (S : StarSubalgebra ℂ (H →L[ℂ] H)) :
    (ContinuousLinearMapWOT.ofCLM '' Set.centralizer (Set.centralizer (S : Set (H →L[ℂ] H))) :
      Set (H →WOT[ℂ] H)) =
      closure (ContinuousLinearMapWOT.ofCLM '' (S : Set (H →L[ℂ] H))) := by
  apply Set.Subset.antisymm
  · rintro _ ⟨x, hx, rfl⟩
    exact ofCLM_mem_closure_of_mem_centralizer_centralizer S hx
  · exact closure_minimal (Set.image_mono Set.subset_centralizer_centralizer)
      (isClosed_image_ofCLM_centralizer _)

/-- **Von Neumann's bicommutant theorem**, strong operator form.  An operator `x` lies in the
bicommutant of a unital `*`-subalgebra `S` exactly when, for any two vectors and any `ε > 0`,
some `a ∈ S` is `ε`-close to `x` on both vectors.  (By `exists_forall_norm_apply_sub_lt` the same
then holds for every finite family of vectors.) -/
theorem mem_centralizer_centralizer_iff_forall_exists (S : StarSubalgebra ℂ (H →L[ℂ] H))
    (x : H →L[ℂ] H) :
    x ∈ Set.centralizer (Set.centralizer (S : Set (H →L[ℂ] H))) ↔
      ∀ (ξ₁ ξ₂ : H) (ε : ℝ), 0 < ε → ∃ a ∈ S, ‖x ξ₁ - a ξ₁‖ < ε ∧ ‖x ξ₂ - a ξ₂‖ < ε := by
  constructor
  · intro hx ξ₁ ξ₂ ε hε
    obtain ⟨a, ha, h⟩ := exists_forall_norm_apply_sub_lt Bool S hx
      (fun b => if b then ξ₁ else ξ₂) hε
    exact ⟨a, ha, by simpa using h true, by simpa using h false⟩
  · intro h t ht
    ext ξ
    change t (x ξ) = x (t ξ)
    by_contra hne
    have hδ : 0 < ‖t (x ξ) - x (t ξ)‖ := norm_pos_iff.mpr (sub_ne_zero.mpr hne)
    have hden : 0 < 2 * (‖t‖ + 1) := by positivity
    obtain ⟨a, ha, h1, h2⟩ := h ξ (t ξ) _ (div_pos hδ hden)
    have hcomm : t (a ξ) = a (t ξ) := by
      have := congrArg (fun R : H →L[ℂ] H => R ξ) (ht a ha)
      exact this.symm
    have hsplit : t (x ξ) - x (t ξ) = t (x ξ - a ξ) - (x (t ξ) - a (t ξ)) := by
      rw [map_sub, hcomm]
      abel
    have hbound : ‖t (x ξ) - x (t ξ)‖ ≤ ‖t‖ * ‖x ξ - a ξ‖ + ‖x (t ξ) - a (t ξ)‖ := by
      rw [hsplit]
      exact (norm_sub_le _ _).trans (add_le_add (t.le_opNorm _) le_rfl)
    have hlt : ‖t‖ * ‖x ξ - a ξ‖ + ‖x (t ξ) - a (t ξ)‖
        < (‖t‖ + 1) * (‖t (x ξ) - x (t ξ)‖ / (2 * (‖t‖ + 1))) := by
      have h3 : ‖t‖ * ‖x ξ - a ξ‖ ≤ ‖t‖ * (‖t (x ξ) - x (t ξ)‖ / (2 * (‖t‖ + 1))) :=
        mul_le_mul_of_nonneg_left h1.le (norm_nonneg _)
      linarith
    have heq : (‖t‖ + 1) * (‖t (x ξ) - x (t ξ)‖ / (2 * (‖t‖ + 1)))
        = ‖t (x ξ) - x (t ξ)‖ / 2 := by
      have : ‖t‖ + 1 ≠ 0 := by positivity
      field_simp
    rw [heq] at hlt
    linarith

/-- A von Neumann algebra (Mathlib: a `*`-subalgebra equal to its bicommutant) is closed in the
weak operator topology. -/
theorem isClosed_image_ofCLM_vonNeumannAlgebra (M : VonNeumannAlgebra H) :
    IsClosed (ContinuousLinearMapWOT.ofCLM '' (M : Set (H →L[ℂ] H)) : Set (H →WOT[ℂ] H)) := by
  have h := isClosed_image_ofCLM_centralizer (Set.centralizer (M : Set (H →L[ℂ] H)))
  rwa [M.centralizer_centralizer] at h

end Bicommutant
