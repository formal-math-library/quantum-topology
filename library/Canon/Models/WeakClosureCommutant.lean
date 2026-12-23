import Mathlib.Analysis.InnerProductSpace.WeakOperatorTopology
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Analysis.InnerProductSpace.Projection.Basic

namespace WeakClosureCommutant

open ContinuousLinearMapWOT
open scoped InnerProductSpace

section Closed

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

/-- For a fixed vector pair, `T ↦ ⟪y, (s T) z⟫` is weakly continuous: it is `T ↦ ⟪s† y, T z⟫`. -/
theorem continuous_inner_mul_left (s : H →L[ℂ] H) (z y : H) :
    Continuous fun T : H →WOT[ℂ] H => ⟪y, (ofCLM s * T) z⟫_ℂ := by
  have h : (fun T : H →WOT[ℂ] H => ⟪y, (ofCLM s * T) z⟫_ℂ) =
      fun T : H →WOT[ℂ] H => ⟪ContinuousLinearMap.adjoint s y, T z⟫_ℂ := by
    funext T
    rw [ContinuousLinearMap.adjoint_inner_left]
    rfl
  rw [h]
  exact ContinuousLinearMapWOT.continuous_iff.mp continuous_id z _

/-- For a fixed vector pair, `T ↦ ⟪y, (T s) z⟫` is weakly continuous: it is `T ↦ ⟪y, T (s z)⟫`. -/
theorem continuous_inner_mul_right (s : H →L[ℂ] H) (z y : H) :
    Continuous fun T : H →WOT[ℂ] H => ⟪y, (T * ofCLM s) z⟫_ℂ :=
  ContinuousLinearMapWOT.continuous_iff.mp continuous_id (s z) y

/-- The commutant `S'` of any set `S ⊆ B(H)` is closed in the weak operator topology. -/
theorem isClosed_centralizer (S : Set (H →L[ℂ] H)) :
    IsClosed (toCLM ⁻¹' Set.centralizer S : Set (H →WOT[ℂ] H)) := by
  have h : (toCLM ⁻¹' Set.centralizer S : Set (H →WOT[ℂ] H)) =
      ⋂ s ∈ S, {T : H →WOT[ℂ] H | ofCLM s * T = T * ofCLM s} := by
    ext T
    rw [Set.mem_preimage, Set.mem_centralizer_iff, Set.mem_iInter₂]
    refine forall₂_congr fun s _ => ?_
    change _ ↔ ofCLM s * T = T * ofCLM s
    rw [← toCLM_injective.eq_iff, toCLM_mul, toCLM_mul, toCLM_ofCLM]
  rw [h]
  refine isClosed_biInter fun s _ => isClosed_eq ?_ ?_
  · exact ContinuousLinearMapWOT.continuous_iff.mpr fun z y => continuous_inner_mul_left s z y
  · exact ContinuousLinearMapWOT.continuous_iff.mpr fun z y => continuous_inner_mul_right s z y

/-- The easy half of the bicommutant theorem: the weak closure of any set `S ⊆ B(H)` lies in its
double commutant `S''`. -/
theorem closure_subset_centralizer_centralizer (S : Set (H →L[ℂ] H)) :
    closure (toCLM ⁻¹' S : Set (H →WOT[ℂ] H)) ⊆
      toCLM ⁻¹' Set.centralizer (Set.centralizer S) :=
  closure_minimal (Set.preimage_mono Set.subset_centralizer_centralizer)
    (isClosed_centralizer _)

end Closed

section OneVector

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]

/-- The closed subspace spanned by the orbit `S ξ` of a vector under a subspace `S ⊆ B(E)`: the
closure of `{a ξ | a ∈ S}`. -/
noncomputable def orbitClosure (S : Submodule ℂ (E →L[ℂ] E)) (ξ : E) : Submodule ℂ E :=
  (S.map (ContinuousLinearMap.apply ℂ E ξ : (E →L[ℂ] E) →ₗ[ℂ] E)).topologicalClosure

omit [CompleteSpace E] in
/-- The carrier of `orbitClosure S ξ` is the closure of `{a ξ | a ∈ S}`. -/
theorem coe_orbitClosure (S : Submodule ℂ (E →L[ℂ] E)) (ξ : E) :
    (orbitClosure S ξ : Set E) = closure ((fun a : E →L[ℂ] E => a ξ) '' (S : Set (E →L[ℂ] E))) :=
  by rw [orbitClosure, Submodule.topologicalClosure_coe, Submodule.map_coe]; rfl

omit [CompleteSpace E] in
/-- If `S` is closed under multiplication, each `a ∈ S` maps `orbitClosure S ξ` into itself. -/
theorem apply_mem_orbitClosure (S : Submodule ℂ (E →L[ℂ] E))
    (hmul : ∀ a ∈ S, ∀ b ∈ S, a * b ∈ S) (ξ : E) {a : E →L[ℂ] E} (ha : a ∈ S) {v : E}
    (hv : v ∈ orbitClosure S ξ) : a v ∈ orbitClosure S ξ := by
  have hle : S.map (ContinuousLinearMap.apply ℂ E ξ : (E →L[ℂ] E) →ₗ[ℂ] E) ≤
      (orbitClosure S ξ).comap (a : E →ₗ[ℂ] E) := by
    rintro _ ⟨b, hb, rfl⟩
    exact Submodule.le_topologicalClosure _ ⟨a * b, hmul a ha b hb, rfl⟩
  have hcl : IsClosed (((orbitClosure S ξ).comap (a : E →ₗ[ℂ] E) : Submodule ℂ E) : Set E) :=
    (Submodule.isClosed_topologicalClosure _).preimage a.continuous
  exact Submodule.topologicalClosure_minimal _ hle hcl hv

/-- `orbitClosure S ξ` is closed in the complete space `E`, so it has an orthogonal projection. -/
instance (S : Submodule ℂ (E →L[ℂ] E)) (ξ : E) : (orbitClosure S ξ).HasOrthogonalProjection :=
  haveI : CompleteSpace (orbitClosure S ξ) :=
    (Submodule.isClosed_topologicalClosure _).completeSpace_coe
  inferInstance

/-- If `S` is closed under multiplication and adjoints, the orthogonal projection onto
`orbitClosure S ξ` commutes with every `a ∈ S`. Ours. -/
theorem commute_starProjection (S : Submodule ℂ (E →L[ℂ] E))
    (hmul : ∀ a ∈ S, ∀ b ∈ S, a * b ∈ S) (hstar : ∀ a ∈ S, star a ∈ S) (ξ : E)
    {a : E →L[ℂ] E} (ha : a ∈ S) :
    a * (orbitClosure S ξ).starProjection = (orbitClosure S ξ).starProjection * a := by
  set K := orbitClosure S ξ
  have hfix : ∀ b ∈ S, ∀ v, K.starProjection (b (K.starProjection v)) = b (K.starProjection v) :=
    fun b hb v => Submodule.starProjection_eq_self_iff.mpr
      (apply_mem_orbitClosure S hmul ξ hb (K.starProjection_apply_mem v))
  have hsa : star a ∈ S := hstar a ha
  refine ContinuousLinearMap.ext fun v => ext_inner_left ℂ fun w => ?_
  change ⟪w, a (K.starProjection v)⟫_ℂ = ⟪w, K.starProjection (a v)⟫_ℂ
  have hs : ∀ u, (star a) u = ContinuousLinearMap.adjoint a u := fun u => by
    rw [ContinuousLinearMap.star_eq_adjoint]
  calc ⟪w, a (K.starProjection v)⟫_ℂ
      = ⟪w, K.starProjection (a (K.starProjection v))⟫_ℂ := by rw [hfix a ha v]
    _ = ⟪K.starProjection w, a (K.starProjection v)⟫_ℂ :=
        (Submodule.inner_starProjection_left_eq_right K w _).symm
    _ = ⟪ContinuousLinearMap.adjoint a (K.starProjection w), K.starProjection v⟫_ℂ := by
        rw [ContinuousLinearMap.adjoint_inner_left]
    _ = ⟪K.starProjection (ContinuousLinearMap.adjoint a (K.starProjection w)), v⟫_ℂ :=
        (Submodule.inner_starProjection_left_eq_right K _ v).symm
    _ = ⟪ContinuousLinearMap.adjoint a (K.starProjection w), v⟫_ℂ := by
        rw [← hs, hfix (star a) hsa w]
    _ = ⟪K.starProjection w, a v⟫_ℂ := by rw [ContinuousLinearMap.adjoint_inner_left]
    _ = ⟪w, K.starProjection (a v)⟫_ℂ := Submodule.inner_starProjection_left_eq_right K w _

/-- One vector: if `S ⊆ B(E)` is a subspace holding `1` and closed under multiplication and
adjoints, every `x ∈ S''` maps `ξ` into the closure of `{a ξ | a ∈ S}`. Ours; the projection
argument of the bicommutant theorem (Banica, Theorem 5.9). -/
theorem apply_mem_closure_image (S : Submodule ℂ (E →L[ℂ] E)) (h1 : 1 ∈ S)
    (hmul : ∀ a ∈ S, ∀ b ∈ S, a * b ∈ S) (hstar : ∀ a ∈ S, star a ∈ S) {x : E →L[ℂ] E}
    (hx : x ∈ Set.centralizer (Set.centralizer (S : Set (E →L[ℂ] E)))) (ξ : E) :
    x ξ ∈ closure ((fun a : E →L[ℂ] E => a ξ) '' (S : Set (E →L[ℂ] E))) := by
  rw [← coe_orbitClosure]
  set K := orbitClosure S ξ
  have hP : K.starProjection ∈ Set.centralizer (S : Set (E →L[ℂ] E)) :=
    Set.mem_centralizer_iff.mpr fun a ha => commute_starProjection S hmul hstar ξ ha
  have hxP : K.starProjection * x = x * K.starProjection :=
    Set.mem_centralizer_iff.mp hx _ hP
  have hξ : ξ ∈ K := Submodule.le_topologicalClosure _ ⟨1, h1, rfl⟩
  have h := congrArg (fun T : E →L[ℂ] E => T ξ) hxP
  change K.starProjection (x ξ) = x (K.starProjection ξ) at h
  rw [Submodule.starProjection_eq_self_iff.mpr hξ] at h
  rw [← h]
  exact K.starProjection_apply_mem _

end OneVector

section Amplification

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
variable {ι : Type*} [Fintype ι]

/-- The diagonal operator `a ⊕ ⋯ ⊕ a` on the Hilbert sum `PiLp 2 (fun _ : ι => H)`. -/
noncomputable def diag (a : H →L[ℂ] H) :
    PiLp 2 (fun _ : ι => H) →L[ℂ] PiLp 2 (fun _ : ι => H) :=
  (PiLp.continuousLinearEquiv 2 ℂ (fun _ : ι => H)).symm.toContinuousLinearMap ∘L
    (ContinuousLinearMap.pi fun i => a ∘L ContinuousLinearMap.proj i) ∘L
    (PiLp.continuousLinearEquiv 2 ℂ (fun _ : ι => H)).toContinuousLinearMap

omit [CompleteSpace H] [Fintype ι] in
/-- The diagonal operator acts coordinatewise. -/
theorem diag_apply (a : H →L[ℂ] H) (v : PiLp 2 (fun _ : ι => H)) (i : ι) :
    diag a v i = a (v i) := rfl

omit [CompleteSpace H] [Fintype ι] in
/-- `diag 1 = 1`. -/
theorem diag_one : diag (ι := ι) (1 : H →L[ℂ] H) = 1 :=
  ContinuousLinearMap.ext fun _ => PiLp.ext fun _ => rfl

omit [CompleteSpace H] [Fintype ι] in
/-- `diag (a * b) = diag a * diag b`. -/
theorem diag_mul (a b : H →L[ℂ] H) : diag (ι := ι) (a * b) = diag a * diag b :=
  ContinuousLinearMap.ext fun _ => PiLp.ext fun _ => rfl

/-- `diag (a†) = (diag a)†`. -/
theorem diag_star (a : H →L[ℂ] H) : diag (ι := ι) (star a) = star (diag a) := by
  rw [ContinuousLinearMap.star_eq_adjoint, ContinuousLinearMap.star_eq_adjoint,
    ContinuousLinearMap.eq_adjoint_iff]
  intro u v
  rw [PiLp.inner_apply, PiLp.inner_apply]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [diag_apply, diag_apply, ContinuousLinearMap.adjoint_inner_left]

/-- `diag` as a linear map `B(H) → B(⊕ᵢ H)`. -/
noncomputable def diagₗ :
    (H →L[ℂ] H) →ₗ[ℂ] (PiLp 2 (fun _ : ι => H) →L[ℂ] PiLp 2 (fun _ : ι => H)) where
  toFun := diag
  map_add' _ _ := ContinuousLinearMap.ext fun _ => PiLp.ext fun _ => rfl
  map_smul' _ _ := ContinuousLinearMap.ext fun _ => PiLp.ext fun _ => rfl

/-- The inclusion of `H` as the `j`-th summand of `⊕ᵢ H`. -/
noncomputable def sing [DecidableEq ι] (j : ι) : H →L[ℂ] PiLp 2 (fun _ : ι => H) :=
  (PiLp.continuousLinearEquiv 2 ℂ (fun _ : ι => H)).symm.toContinuousLinearMap ∘L
    ContinuousLinearMap.single ℂ (fun _ : ι => H) j

/-- The `(i, j)` matrix entry `πᵢ T ιⱼ` of an operator `T` on `⊕ᵢ H`. -/
noncomputable def entry [DecidableEq ι] (T : PiLp 2 (fun _ : ι => H) →L[ℂ] PiLp 2 (fun _ : ι => H))
    (i j : ι) : H →L[ℂ] H :=
  PiLp.proj 2 (fun _ : ι => H) i ∘L T ∘L sing j

omit [CompleteSpace H] in
/-- An operator on `⊕ᵢ H` acts by its matrix: `(T v)ᵢ = ∑ⱼ Tᵢⱼ vⱼ`. -/
theorem apply_eq_sum_entry [DecidableEq ι]
    (T : PiLp 2 (fun _ : ι => H) →L[ℂ] PiLp 2 (fun _ : ι => H)) (v : PiLp 2 (fun _ : ι => H))
    (i : ι) : T v i = ∑ j, entry T i j (v j) := by
  have hv : v = ∑ j, sing j (v j) := by
    refine PiLp.ext fun k => ?_
    change v k = (∑ j, sing j (v j)).ofLp k
    rw [WithLp.ofLp_sum]
    change v k = (∑ j, (Pi.single j (v j) : ι → H)) k
    rw [Finset.univ_sum_single]
  conv_lhs => rw [hv]
  rw [map_sum]
  change (∑ j, T (sing j (v j))).ofLp i = _
  rw [WithLp.ofLp_sum, Finset.sum_apply]
  rfl

omit [CompleteSpace H] [Fintype ι] in
/-- The diagonal operator commutes with the inclusions: `diag a ∘ ιⱼ = ιⱼ ∘ a`. -/
theorem diag_sing [DecidableEq ι] (a : H →L[ℂ] H) (j : ι) (h : H) :
    diag a (sing j h) = sing j (a h) :=
  PiLp.ext fun k => Pi.apply_single (fun _ => a) (fun _ => map_zero a) j h k

omit [CompleteSpace H] [Fintype ι] in
/-- If `T` commutes with every `diag a`, `a ∈ S`, each matrix entry of `T` lies in `S'`. -/
theorem entry_mem_centralizer [DecidableEq ι] (S : Set (H →L[ℂ] H))
    (T : PiLp 2 (fun _ : ι => H) →L[ℂ] PiLp 2 (fun _ : ι => H))
    (hT : ∀ a ∈ S, diag a * T = T * diag a) (i j : ι) : entry T i j ∈ Set.centralizer S := by
  refine Set.mem_centralizer_iff.mpr fun a ha => ContinuousLinearMap.ext fun h => ?_
  have h1 := congrArg (fun U : PiLp 2 (fun _ : ι => H) →L[ℂ] PiLp 2 (fun _ : ι => H) =>
    U (sing j h) i) (hT a ha)
  change a (T (sing j h) i) = T (sing j (a h)) i
  rw [← diag_sing]
  exact h1

omit [CompleteSpace H] in
/-- Amplification: if `x ∈ S''`, then `diag x` commutes with every operator on `⊕ᵢ H` that
commutes with every `diag a`, `a ∈ S`. Ours. -/
theorem diag_mul_comm [DecidableEq ι] (S : Set (H →L[ℂ] H)) {x : H →L[ℂ] H}
    (hx : x ∈ Set.centralizer (Set.centralizer S))
    (T : PiLp 2 (fun _ : ι => H) →L[ℂ] PiLp 2 (fun _ : ι => H))
    (hT : ∀ a ∈ S, diag a * T = T * diag a) : diag x * T = T * diag x := by
  refine ContinuousLinearMap.ext fun v => PiLp.ext fun i => ?_
  have hc : ∀ j, entry T i j * x = x * entry T i j := fun j =>
    Set.mem_centralizer_iff.mp hx _ (entry_mem_centralizer S T hT i j)
  change x (T v i) = T (diag x v) i
  rw [apply_eq_sum_entry, apply_eq_sum_entry, map_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [diag_apply]
  exact (congrArg (fun U : H →L[ℂ] H => U (v j)) (hc j)).symm

/-- Finitely many vectors: for a unital `*`-subalgebra `A` of `B(H)`, every `x ∈ A''` is
approximated on any finite set `F` of vectors by some `a ∈ A`, to within any `ε > 0` in norm.
Ours; the amplification step of the bicommutant theorem (Banica, Theorem 5.9). -/
theorem exists_near_of_mem_centralizer_centralizer (A : StarSubalgebra ℂ (H →L[ℂ] H))
    {x : H →L[ℂ] H} (hx : x ∈ Set.centralizer (Set.centralizer (A : Set (H →L[ℂ] H))))
    (F : Finset H) {ε : ℝ} (hε : 0 < ε) : ∃ a ∈ A, ∀ v ∈ F, ‖a v - x v‖ < ε := by
  classical
  let D : Submodule ℂ (PiLp 2 (fun _ : F => H) →L[ℂ] PiLp 2 (fun _ : F => H)) :=
    (Subalgebra.toSubmodule A.toSubalgebra).map diagₗ
  have h1 : (1 : PiLp 2 (fun _ : F => H) →L[ℂ] PiLp 2 (fun _ : F => H)) ∈ D :=
    ⟨1, one_mem A, diag_one⟩
  have hmul : ∀ m ∈ D, ∀ n ∈ D, m * n ∈ D := by
    rintro _ ⟨a, ha, rfl⟩ _ ⟨b, hb, rfl⟩
    have hab : a * b ∈ A := mul_mem (show a ∈ A from ha) (show b ∈ A from hb)
    exact ⟨a * b, hab, diag_mul a b⟩
  have hstar : ∀ m ∈ D, star m ∈ D := by
    rintro _ ⟨a, ha, rfl⟩
    have hsa : star a ∈ A := star_mem (show a ∈ A from ha)
    exact ⟨star a, hsa, diag_star a⟩
  have hxD : diag x ∈ Set.centralizer (Set.centralizer
      (D : Set (PiLp 2 (fun _ : F => H) →L[ℂ] PiLp 2 (fun _ : F => H)))) := by
    refine Set.mem_centralizer_iff.mpr fun T hT => ?_
    refine (diag_mul_comm (A : Set (H →L[ℂ] H)) hx T fun a ha => ?_).symm
    exact Set.mem_centralizer_iff.mp hT (diag a) ⟨a, ha, rfl⟩
  let ξ : PiLp 2 (fun _ : F => H) := WithLp.toLp 2 fun v => (v : H)
  have hcl := apply_mem_closure_image D h1 hmul hstar hxD ξ
  obtain ⟨_, ⟨_, ⟨a, ha, rfl⟩, rfl⟩, hd⟩ := Metric.mem_closure_iff.mp hcl ε hε
  refine ⟨a, ha, fun v hv => lt_of_le_of_lt ?_ hd⟩
  rw [dist_comm, dist_eq_norm]
  exact PiLp.norm_apply_le (diag a ξ - diag x ξ) ⟨v, hv⟩

end Amplification

section Closure

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

/-- The hard half of the bicommutant theorem: for a unital `*`-subalgebra `A` of `B(H)`, every
`x ∈ A''` lies in the weak closure of `A`. The net `(F, n) ↦ a_{F,n}`, with `a_{F,n} ∈ A` within
`1 / (n + 1)` of `x` on the finite set `F`, converges weakly to `x`. Ours; Banica, Theorem 5.9. -/
theorem mem_closure_of_mem_centralizer_centralizer (A : StarSubalgebra ℂ (H →L[ℂ] H))
    {x : H →L[ℂ] H} (hx : x ∈ Set.centralizer (Set.centralizer (A : Set (H →L[ℂ] H)))) :
    ofCLM x ∈ closure (toCLM ⁻¹' (A : Set (H →L[ℂ] H)) : Set (H →WOT[ℂ] H)) := by
  classical
  have hpos : ∀ n : ℕ, (0 : ℝ) < 1 / ((n : ℝ) + 1) := fun n => by positivity
  choose a ha hnear using fun p : Finset H × ℕ =>
    exists_near_of_mem_centralizer_centralizer A hx p.1 (hpos p.2)
  refine mem_closure_of_tendsto (f := fun p => ofCLM (a p)) (b := Filter.atTop) ?_
    (Filter.Eventually.of_forall fun p => ha p)
  refine ContinuousLinearMapWOT.tendsto_iff_forall_inner_apply_tendsto.mpr fun v y => ?_
  rw [Metric.tendsto_atTop]
  intro ε hε
  have hy : (0 : ℝ) < ‖y‖ + 1 := by positivity
  obtain ⟨n, hn⟩ := exists_nat_one_div_lt (div_pos hε hy)
  refine ⟨({v}, n), fun p hp => ?_⟩
  have hv : v ∈ p.1 := hp.1 (Finset.mem_singleton_self v)
  have hle : 1 / ((p.2 : ℝ) + 1) ≤ 1 / ((n : ℝ) + 1) := by
    gcongr
    exact_mod_cast hp.2
  have h1 : ‖a p v - x v‖ ≤ 1 / ((n : ℝ) + 1) := (hnear p v hv).le.trans hle
  rw [dist_eq_norm]
  change ‖⟪y, a p v⟫_ℂ - ⟪y, x v⟫_ℂ‖ < ε
  rw [← inner_sub_right]
  calc ‖⟪y, a p v - x v⟫_ℂ‖ ≤ ‖y‖ * ‖a p v - x v‖ := norm_inner_le_norm y _
    _ ≤ (‖y‖ + 1) * (1 / ((n : ℝ) + 1)) :=
        mul_le_mul (by linarith) h1 (norm_nonneg _) hy.le
    _ < (‖y‖ + 1) * (ε / (‖y‖ + 1)) := mul_lt_mul_of_pos_left hn hy
    _ = ε := by field_simp

/-- Von Neumann's bicommutant theorem: for a unital `*`-subalgebra `A` of `B(H)`, the closure of
`A` in the weak operator topology is the double commutant `A''`. Ours in its Lean form; Banica,
Principles of operator algebras, Theorem 5.9 (`A'' = Ā`). -/
theorem closure_eq_centralizer_centralizer (A : StarSubalgebra ℂ (H →L[ℂ] H)) :
    closure (toCLM ⁻¹' (A : Set (H →L[ℂ] H)) : Set (H →WOT[ℂ] H)) =
      toCLM ⁻¹' Set.centralizer (Set.centralizer (A : Set (H →L[ℂ] H))) :=
  (closure_subset_centralizer_centralizer _).antisymm fun _ hT =>
    mem_closure_of_mem_centralizer_centralizer A hT

/-- The bicommutant theorem with the weak closure read back in `B(H)`: the operators underlying
the weak closure of `A` are exactly `A''`. -/
theorem toCLM_image_closure (A : StarSubalgebra ℂ (H →L[ℂ] H)) :
    toCLM '' closure (toCLM ⁻¹' (A : Set (H →L[ℂ] H)) : Set (H →WOT[ℂ] H)) =
      Set.centralizer (Set.centralizer (A : Set (H →L[ℂ] H))) := by
  rw [closure_eq_centralizer_centralizer, Set.image_preimage_eq _ toCLM_surjective]

end Closure

section Separable

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

/-- If a unital subspace `S ⊆ B(H)`, closed under multiplication and adjoints, has double
commutant `B(H)`, the orbit `S ξ` of any `ξ ≠ 0` is dense in `H`: the projection onto its
closure commutes with every operator, and a rank-one operator maps `ξ` to any vector. -/
theorem mem_closure_image_of_centralizer_centralizer_eq_univ (S : Submodule ℂ (H →L[ℂ] H))
    (h1 : 1 ∈ S) (hmul : ∀ a ∈ S, ∀ b ∈ S, a * b ∈ S) (hstar : ∀ a ∈ S, star a ∈ S)
    (h : Set.centralizer (Set.centralizer (S : Set (H →L[ℂ] H))) = Set.univ) {ξ : H}
    (hξ : ξ ≠ 0) (v : H) :
    v ∈ closure ((fun a : H →L[ℂ] H => a ξ) '' (S : Set (H →L[ℂ] H))) := by
  rw [← coe_orbitClosure]
  set K := orbitClosure S ξ
  have hP : K.starProjection ∈ Set.centralizer (S : Set (H →L[ℂ] H)) :=
    Set.mem_centralizer_iff.mpr fun a ha => commute_starProjection S hmul hstar ξ ha
  let T : H →L[ℂ] H := ((⟪ξ, ξ⟫_ℂ)⁻¹ • innerSL ℂ ξ).smulRight v
  have hT : T ξ = v := by
    simp only [T, ContinuousLinearMap.smulRight_apply, FunLike.coe_smul, Pi.smul_apply,
      innerSL_apply_apply, smul_eq_mul]
    rw [inv_mul_cancel₀ (inner_self_ne_zero.mpr hξ), one_smul]
  have hTm : T ∈ Set.centralizer (Set.centralizer (S : Set (H →L[ℂ] H))) := h ▸ Set.mem_univ T
  have hcomm : K.starProjection * T = T * K.starProjection :=
    Set.mem_centralizer_iff.mp hTm _ hP
  have hξK : ξ ∈ K := Submodule.le_topologicalClosure _ ⟨1, h1, rfl⟩
  have hx := congrArg (fun U : H →L[ℂ] H => U ξ) hcomm
  change K.starProjection (T ξ) = T (K.starProjection ξ) at hx
  rw [Submodule.starProjection_eq_self_iff.mpr hξK, hT] at hx
  rw [← hx]
  exact K.starProjection_apply_mem v

/-- If a unital `*`-subalgebra `A` of `B(H)` is a separable set and `A'' = B(H)`, then `H` is
separable: `H` is the closure of the separable orbit `A ξ`. Ours. -/
theorem separableSpace_of_centralizer_centralizer_eq_univ (A : StarSubalgebra ℂ (H →L[ℂ] H))
    (hA : TopologicalSpace.IsSeparable (A : Set (H →L[ℂ] H)))
    (h : Set.centralizer (Set.centralizer (A : Set (H →L[ℂ] H))) = Set.univ) :
    TopologicalSpace.SeparableSpace H := by
  rcases subsingleton_or_nontrivial H with _ | _
  · infer_instance
  obtain ⟨ξ, hξ⟩ := exists_ne (0 : H)
  have hmul : ∀ a ∈ Subalgebra.toSubmodule A.toSubalgebra,
      ∀ b ∈ Subalgebra.toSubmodule A.toSubalgebra,
      a * b ∈ Subalgebra.toSubmodule A.toSubalgebra := fun a ha b hb =>
    show a * b ∈ A from mul_mem (show a ∈ A from ha) (show b ∈ A from hb)
  have hstar : ∀ a ∈ Subalgebra.toSubmodule A.toSubalgebra,
      star a ∈ Subalgebra.toSubmodule A.toSubalgebra := fun a ha =>
    show star a ∈ A from star_mem (show a ∈ A from ha)
  have hsep : TopologicalSpace.IsSeparable
      (closure ((fun a : H →L[ℂ] H => a ξ) '' (A : Set (H →L[ℂ] H)))) :=
    (hA.image (ContinuousLinearMap.apply ℂ H ξ).continuous).closure
  refine TopologicalSpace.isSeparable_univ_iff.mp (hsep.mono fun v _ => ?_)
  exact mem_closure_image_of_centralizer_centralizer_eq_univ
    (Subalgebra.toSubmodule A.toSubalgebra) (one_mem A) hmul hstar h hξ v

end Separable

end WeakClosureCommutant
