/-
The flags of a graded pair fixed by the torus of a homogeneous basis.
-/
import Canon.Lemmas.SkeinStructure.PlaneCurve.Twist.Sweep.Climb
import Canon.Lemmas.SkeinStructure.PlaneCurve.Twist.TupleComponent
import Mathlib.LinearAlgebra.Lagrange

/-!
# Fixed level flags

A basis of weights and a homogeneous basis give a torus acting on the level flags of a graded
pair, when the operator lowers the weights by `θ σ` and the covector lives in weight `0`.  A
fixed flag has an operator preserving its levels, so by climbing an eigenvector of weight `w`
lies in the levels below `θ w` alone.  Hence a pair with a non-zero homogeneous part away from
the pattern has no fixed flag (`θ = 0`), and a good pair has only the flag of its own basis.

## Main results

* `SkeinStructure.PlaneCurve.map_scaleOp_mem_levelFlags`: the torus moves the flags.
* `SkeinStructure.PlaneCurve.weight_eq_zero_of_fixed`: a fixed flag for `θ = 0`.
* `SkeinStructure.PlaneCurve.levelSpan_eq_of_fixed`: a fixed flag for `θ = 1`.
-/

open Set Module

noncomputable section

namespace SkeinStructure.PlaneCurve

variable {ι κ : Type} {D : ℕ} {deg : ι → ZMod D}

/-- A graded piece is cut out by the coordinates of the other degrees. -/
theorem mem_gradePiece_iff {r : ZMod D} {v : ι → ℂ} :
    v ∈ gradePiece deg r ↔ ∀ i, deg i ≠ r → v i = 0 := by
  simp [gradePiece, Submodule.mem_iInf]

/-- The operator scaling the vector `q` of a basis by `t ^ w q`. -/
def scaleOp (b : Basis κ ℂ (ι → ℂ)) (w : κ → ℤ) (t : ℂ) : End ℂ (ι → ℂ) :=
  b.constr ℂ fun q => t ^ w q • b q

/-- The scaling on a basis vector. -/
theorem scaleOp_basis (b : Basis κ ℂ (ι → ℂ)) (w : κ → ℤ) (t : ℂ) (q : κ) :
    scaleOp b w t (b q) = t ^ w q • b q :=
  b.constr_basis ℂ _ q

/-- The operator multiplying the vector `q` of a basis by `φ (w q)`. -/
def weightMap (b : Basis κ ℂ (ι → ℂ)) (w : κ → ℤ) (φ : ℤ → ℂ) : End ℂ (ι → ℂ) :=
  b.constr ℂ fun q => φ (w q) • b q

/-- A function of the weight on a basis vector. -/
theorem weightMap_basis (b : Basis κ ℂ (ι → ℂ)) (w : κ → ℤ) (φ : ℤ → ℂ) (q : κ) :
    weightMap b w φ (b q) = φ (w q) • b q :=
  b.constr_basis ℂ _ q

/-- The operator with eigenvalue `w q` on the vector `q` of a basis. -/
def weightOp (b : Basis κ ℂ (ι → ℂ)) (w : κ → ℤ) : End ℂ (ι → ℂ) :=
  b.constr ℂ fun q => (w q : ℂ) • b q

/-- The weight operator on a basis vector. -/
theorem weightOp_basis (b : Basis κ ℂ (ι → ℂ)) (w : κ → ℤ) (q : κ) :
    weightOp b w (b q) = (w q : ℂ) • b q :=
  b.constr_basis ℂ _ q

/-- A subspace fixed by the scaling by `2` is preserved by every function of the weight. -/
theorem weightMap_mem_of_fixed [Fintype κ] (b : Basis κ ℂ (ι → ℂ)) (w : κ → ℤ) (φ : ℤ → ℂ)
    {F : Submodule ℂ (ι → ℂ)} (hF : F.map (scaleOp b w 2) ≤ F) {v : ι → ℂ} (hv : v ∈ F) :
    weightMap b w φ v ∈ F := by
  classical
  set s : Finset ℤ := Finset.univ.image w
  have hinj : Set.InjOn (fun k : ℤ => (2 : ℂ) ^ k) s := by
    intro j _ k _ h
    have h' : (((2 : ℝ) ^ j : ℝ) : ℂ) = ((2 : ℝ) ^ k : ℝ) := by simpa using h
    exact zpow_right_injective₀ (by norm_num) (by norm_num) (Complex.ofReal_injective h')
  set p : Polynomial ℂ := Lagrange.interpolate s (fun k => (2 : ℂ) ^ k) φ
  have hp : Polynomial.aeval (scaleOp b w 2) p = weightMap b w φ := b.ext fun q => by
    rw [Module.End.aeval_apply_of_mem_apply_eq_smul (scaleOp_basis b w 2 q), weightMap_basis,
      Lagrange.eval_interpolate_at_node _ hinj (Finset.mem_image_of_mem w (Finset.mem_univ q))]
  rw [← hp]
  induction p using Polynomial.induction_on' with
  | add p q hp hq => simpa using F.add_mem hp hq
  | monomial k c =>
    rw [Polynomial.aeval_monomial, Module.End.mul_apply, Module.algebraMap_end_apply]
    refine F.smul_mem c ?_
    induction k with
    | zero => simpa using hv
    | succ k ih =>
      rw [pow_succ', Module.End.mul_apply]
      exact hF ⟨_, ih, rfl⟩

/-- A vector of a piece has no coordinate at a homogeneous basis vector of another piece. -/
theorem repr_eq_zero_of_mem_gradePiece (b : Basis κ ℂ (ι → ℂ)) {d : κ → ZMod D}
    (hb : ∀ q, b q ∈ gradePiece deg (d q)) {r : ZMod D} {v : ι → ℂ} (hv : v ∈ gradePiece deg r)
    {q : κ} (hq : d q ≠ r) : b.repr v q = 0 := by
  classical
  let π : End ℂ (ι → ℂ) :=
    LinearMap.pi fun i => if deg i = r then LinearMap.proj i else 0
  have hfix : ∀ {u}, u ∈ gradePiece deg r → π u = u := fun {u} hu => funext fun i => by
    by_cases hi : deg i = r
    · simp [π, hi]
    · simp [π, hi, mem_gradePiece_iff.1 hu i hi]
  have hkill : ∀ q, d q ≠ r → π (b q) = 0 := fun q hq => funext fun i => by
    by_cases hi : deg i = r
    · simp [π, hi, mem_gradePiece_iff.1 (hb q) i (fun h => hq (h.symm.trans hi))]
    · simp [π, hi]
  have hπ : π = b.constr ℂ fun q => if d q = r then b q else 0 := b.ext fun q => by
    rw [b.constr_basis]
    split_ifs with h
    · exact hfix (h ▸ hb q)
    · exact hkill q h
  have hv' := congrArg (fun u => b.repr u q) (hfix hv)
  simp only [hπ] at hv'
  rw [← hv']
  refine LinearMap.congr_fun (b.ext fun q' => ?_ :
    (Finsupp.lapply q).comp (b.repr.toLinearMap.comp
      (b.constr ℂ fun q => if d q = r then b q else 0)) = 0) v
  simp only [LinearMap.comp_apply, b.constr_basis, LinearEquiv.coe_coe, Finsupp.lapply_apply,
    LinearMap.zero_apply]
  split_ifs with h
  · simp [show q' ≠ q from fun e => hq (e ▸ h)]
  · simp

/-- A product of subspaces determines them. -/
theorem tupleSubspace_injective {β : Type} {F F' : β → Submodule ℂ (ι → ℂ)}
    (h : tupleSubspace F = tupleSubspace F') : F = F' := funext fun u => by
  rw [← map_funLeft_tupleSubspace F u, h, map_funLeft_tupleSubspace]

variable {a : End ℂ (ι → ℂ)} {η : Dual ℂ (ι → ℂ)} {μ : YoungDiagram} {σ θ : ℤ}
  {G : ℤ → Submodule ℂ (ι → ℂ)}

/-- The torus of a basis of weights lowered by `θ σ` moves level flags to level flags. -/
theorem map_scaleOp_mem_levelFlags (b : Basis κ ℂ (ι → ℂ)) (w : κ → ℤ)
    (hG : ∀ (c : ℤ) (t : ℂ), ∀ v ∈ G c, scaleOp b w t v ∈ G c)
    (hcomm : ∀ t : ℂ, t ≠ 0 → ∀ v, t ^ (θ * σ) • scaleOp b w t (a v) = a (scaleOp b w t v))
    (hη : ∀ t : ℂ, t ≠ 0 → η ∘ₗ scaleOp b w t = η) {t : ℂ} (ht : t ≠ 0)
    {F : μ.cells → Submodule ℂ (ι → ℂ)} (hF : tupleSubspace F ∈ levelFlags μ σ G a η) :
    tupleSubspace (fun q => (F q).map (scaleOp b w t)) ∈ levelFlags μ σ G a η := by
  obtain ⟨b', hG', ha', hη', hP⟩ := hF
  have hinv : ∀ u : ℂ, u ≠ 0 → ∀ v, scaleOp b w u⁻¹ (scaleOp b w u v) = v := fun u hu v => by
    refine LinearMap.congr_fun (b.ext fun q => ?_ :
      (scaleOp b w u⁻¹).comp (scaleOp b w u) = LinearMap.id) v
    simp [scaleOp_basis, smul_smul, mul_inv_cancel₀ (zpow_ne_zero _ hu)]
  let T : (ι → ℂ) ≃ₗ[ℂ] ι → ℂ := LinearEquiv.ofLinearMap (scaleOp b w t) (scaleOp b w t⁻¹)
    (LinearMap.ext fun v => by simpa using hinv t⁻¹ (inv_ne_zero ht) v)
    (LinearMap.ext (hinv t ht))
  let u : μ.cells → ℂˣ := fun p => Units.mk0 (t ^ (-(θ * σ * content p.1))) (zpow_ne_zero _ ht)
  let b'' : Basis μ.cells ℂ (ι → ℂ) := (b'.map T).unitsSMul u
  have hb'' : ∀ p : μ.cells, b'' p = t ^ (-(θ * σ * content p.1)) • scaleOp b w t (b' p) :=
    fun p => by simp [b'', Basis.unitsSMul_apply, u, Units.smul_def, T]
  have hlevel : ∀ c, levelSpan μ σ b'' c = (levelSpan μ σ b' c).map (scaleOp b w t) := by
    intro c
    refine le_antisymm (Submodule.span_le.2 ?_) (Submodule.map_le_iff_le_comap.2
      (Submodule.span_le.2 ?_))
    · rintro _ ⟨p, hp, rfl⟩
      rw [SetLike.mem_coe, hb'']
      exact Submodule.smul_mem _ _ ⟨_, mem_levelSpan_self b' hp, rfl⟩
    · rintro _ ⟨p, hp, rfl⟩
      show scaleOp b w t (b' p) ∈ levelSpan μ σ b'' c
      have := Submodule.smul_mem _ (t ^ (θ * σ * content p.1)) (mem_levelSpan_self b'' hp)
      rwa [hb'', smul_smul, ← zpow_add₀ ht, add_neg_cancel, zpow_zero, one_smul] at this
  have hz : ∀ p : μ.cells, goodNext μ b'' p =
      t ^ (-(θ * σ * (content p.1 - 1))) • scaleOp b w t (goodNext μ b' p) := fun p => by
    unfold goodNext
    split
    · rw [hb'', content_nextCell]
    · simp
  refine ⟨b'', fun p => ?_, fun p => ?_, fun p hp => ?_, ?_⟩
  · rw [hb'']
    exact Submodule.smul_mem _ _ (hG _ t _ (hG' p))
  · rw [hlevel, hb'', hz, map_smul, ← hcomm t ht, smul_smul, ← zpow_add₀ ht,
      show -(θ * σ * content p.1) + θ * σ = -(θ * σ * (content p.1 - 1)) by ring, ← smul_sub,
      ← map_sub]
    exact Submodule.smul_mem _ _ ⟨_, ha' p, rfl⟩
  · rw [hb'', map_smul, show η (scaleOp b w t (b' p)) = η (b' p) from
      LinearMap.congr_fun (hη t ht) _, hη' p hp]
    by_cases hc : p.1.1 = p.1.2
    · simp [show content p.1 = 0 by simp [content, hc]]
    · simp [diagValue, hc]
  · refine congrArg tupleSubspace (funext fun q => ?_)
    rw [hlevel, tupleSubspace_injective hP]

/-- A flag fixed by the torus has an operator preserving its levels, and so lets an eigenvector
climb past every level at which its weight is not `θ` times the level. -/
theorem climb_of_fixed [Fintype κ] (hσ : σ = 1 ∨ σ = -1) (b : Basis κ ℂ (ι → ℂ)) (w : κ → ℤ)
    (hcomm : ∀ v, weightOp b w (a v) = a (weightOp b w v) - ((θ * σ : ℤ) : ℂ) • a v)
    (hηw : η ∘ₗ weightOp b w = 0) {b' : Basis μ.cells ℂ (ι → ℂ)}
    (ha : ∀ p : μ.cells,
      a (b' p) - goodNext μ b' p ∈ levelSpan μ σ b' (σ * (content p.1 - 1) + 1))
    (hη : ∀ p : μ.cells, 0 ≤ σ * content p.1 → η (b' p) = diagValue p.1)
    (hfix : ∀ q : μ.cells, (levelSpan μ σ b' (σ * content q.1)).map (scaleOp b w 2) ≤
      levelSpan μ σ b' (σ * content q.1))
    {u : ι → ℂ} {k : ℤ} (hu : weightOp b w u = (k : ℂ) • u) {s s' : ℤ} (hs : s ≤ s')
    (hmem : u ∈ levelSpan μ σ b' s) (hne : ∀ i, s ≤ i → i < s' → k ≠ θ * i) :
    u ∈ levelSpan μ σ b' s' := by
  have hH : ∀ p : μ.cells, weightOp b w (b' p) ∈ levelSpan μ σ b' (σ * content p.1) := fun p =>
    weightMap_mem_of_fixed b w (fun k => (k : ℂ)) (hfix p) (mem_levelSpan_self b' le_rfl)
  have hnil : IsNilpotent (reducedPart b' σ θ (weightOp b w)) :=
    isNilpotent_of_commute_goodBasis (isGoodBasis_pattern b')
      (reducedPart_commute hσ ha hH hcomm) (patternCovector_comp_reducedPart hσ hη hH hηw)
  have h := mem_levelSpan_of_apply_eq_smul hσ hH hnil hu hmem (s' - s).toNat
    fun i hi => hne _ (by omega) (by omega)
  rwa [show s + ((s' - s).toNat : ℤ) = s' by omega] at h

/-- The contents of a diagram are bounded. -/
theorem exists_bound_content (μ : YoungDiagram) :
    ∃ B : ℤ, 0 ≤ B ∧ ∀ p : μ.cells, -B ≤ content p.1 ∧ content p.1 ≤ B := by
  classical
  refine ⟨∑ p ∈ μ.cells, |content p|, Finset.sum_nonneg fun p _ => abs_nonneg _, fun p => ?_⟩
  exact abs_le.1 (Finset.single_le_sum (f := fun p => |content p|) (fun p _ => abs_nonneg _) p.2)

/-- A flag fixed by a torus commuting with the pair meets no non-zero weight. -/
theorem weight_eq_zero_of_fixed [Fintype κ] (hσ : σ = 1 ∨ σ = -1) (b : Basis κ ℂ (ι → ℂ))
    (w : κ → ℤ) (hcomm : ∀ v, weightOp b w (a v) = a (weightOp b w v))
    (hηw : η ∘ₗ weightOp b w = 0) {b' : Basis μ.cells ℂ (ι → ℂ)}
    (ha : ∀ p : μ.cells,
      a (b' p) - goodNext μ b' p ∈ levelSpan μ σ b' (σ * (content p.1 - 1) + 1))
    (hη : ∀ p : μ.cells, 0 ≤ σ * content p.1 → η (b' p) = diagValue p.1)
    (hfix : ∀ q : μ.cells, (levelSpan μ σ b' (σ * content q.1)).map (scaleOp b w 2) ≤
      levelSpan μ σ b' (σ * content q.1))
    (q : κ) : w q = 0 := by
  by_contra hw
  obtain ⟨B, hB, hμ⟩ := exists_bound_content μ
  have hbot : b q ∈ levelSpan μ σ b' (-B) := (mem_levelSpan_iff b').2 fun p _ => by
    rcases hσ with rfl | rfl <;> have := hμ p <;> omega
  have h := climb_of_fixed (θ := 0) hσ b w (by simpa using hcomm) hηw ha hη hfix
    (weightOp_basis b w q) (s' := B + 1) (by omega) hbot fun i _ _ => by simpa using hw
  refine b.ne_zero q (b'.repr.map_eq_zero_iff.1 (Finsupp.ext fun p => ?_))
  by_contra hp
  have := (mem_levelSpan_iff b').1 h p hp
  rcases hσ with rfl | rfl <;> have := hμ p <;> omega

/-- A flag fixed by the torus of a basis of weights lowered by `σ` is that of this basis. -/
theorem levelSpan_eq_of_fixed [Fintype κ] (hσ : σ = 1 ∨ σ = -1) (b : Basis κ ℂ (ι → ℂ))
    (w : κ → ℤ) (hcomm : ∀ v, weightOp b w (a v) = a (weightOp b w v) - (σ : ℂ) • a v)
    (hηw : η ∘ₗ weightOp b w = 0) {b' : Basis μ.cells ℂ (ι → ℂ)}
    (ha : ∀ p : μ.cells,
      a (b' p) - goodNext μ b' p ∈ levelSpan μ σ b' (σ * (content p.1 - 1) + 1))
    (hη : ∀ p : μ.cells, 0 ≤ σ * content p.1 → η (b' p) = diagValue p.1)
    (hfix : ∀ q : μ.cells, (levelSpan μ σ b' (σ * content q.1)).map (scaleOp b w 2) ≤
      levelSpan μ σ b' (σ * content q.1))
    (c : ℤ) : levelSpan μ σ b' c = Submodule.span ℂ (b '' {q | c ≤ w q}) := by
  classical
  obtain ⟨B, hB, hμ⟩ := exists_bound_content μ
  have hB' : ∀ p : μ.cells, -B ≤ σ * content p.1 ∧ σ * content p.1 ≤ B := fun p => by
    rcases hσ with rfl | rfl <;> have := hμ p <;> omega
  have hclimb : ∀ q : κ, ∀ s s' : ℤ, s ≤ s' → b q ∈ levelSpan μ σ b' s →
      (w q < s ∨ s' ≤ w q) → b q ∈ levelSpan μ σ b' s' := fun q s s' hs hmem hne =>
    climb_of_fixed (θ := 1) hσ b w (by simpa using hcomm) hηw ha hη hfix (weightOp_basis b w q)
      hs hmem fun i h1 h2 => by rw [one_mul]; omega
  have hbot : ∀ q, b q ∈ levelSpan μ σ b' (-B) := fun q =>
    (mem_levelSpan_iff b').2 fun p _ => (hB' p).1
  have htop : ∀ v ∈ levelSpan μ σ b' (B + 1), v = 0 := fun v hv =>
    b'.repr.map_eq_zero_iff.1 (Finsupp.ext fun p => by
      by_contra hp
      have := (mem_levelSpan_iff b').1 hv p hp
      have := (hB' p).2
      omega)
  -- every weight is a level met
  have hwB : ∀ q, -B ≤ w q ∧ w q ≤ B := fun q => by
    by_contra hne
    refine b.ne_zero q (htop _ (hclimb q (-B) (B + 1) (by omega) (hbot q) ?_))
    omega
  have hup : ∀ q, c ≤ w q → b q ∈ levelSpan μ σ b' c := fun q hq => by
    rcases le_or_gt c (-B) with h | h
    · exact levelSpan_anti b' h (hbot q)
    · exact hclimb q (-B) c h.le (hbot q) (Or.inr hq)
  refine le_antisymm (fun v hv => ?_) (Submodule.span_le.2 ?_)
  · rcases le_or_gt (B + 1) c with hc | hc
    · rw [htop v (levelSpan_anti b' hc hv)]
      exact zero_mem _
    rw [Basis.mem_span_image]
    intro q hq
    rw [Finset.mem_coe, Finsupp.mem_support_iff] at hq
    by_contra hlt
    replace hlt : w q < c := not_le.1 hlt
    -- the component of weight `w q` is an eigenvector in the level `c`, so it climbs out
    set P := weightMap b w fun k => if k = w q then 1 else 0
    have hfix' : (levelSpan μ σ b' c).map (scaleOp b w 2) ≤ levelSpan μ σ b' c := by
      rw [levelSpan, Submodule.map_span_le]
      rintro _ ⟨p, hp, rfl⟩
      exact levelSpan_anti b' hp (hfix p ⟨_, mem_levelSpan_self b' le_rfl, rfl⟩)
    have heig : weightOp b w (P v) = (w q : ℂ) • P v :=
      LinearMap.congr_fun (b.ext fun q' => by
        simp only [P, LinearMap.comp_apply, LinearMap.smul_apply, weightMap_basis, map_smul,
          weightOp_basis, smul_smul]
        split_ifs with h
        · simp [h]
        · simp : (weightOp b w).comp P = (w q : ℂ) • P) v
    have hz : P v = 0 := htop _ (climb_of_fixed (θ := 1) hσ b w (by simpa using hcomm) hηw ha hη
      hfix heig (by omega) (weightMap_mem_of_fixed b w _ hfix' hv)
      fun i h1 h2 => by rw [one_mul]; omega)
    refine hq ((LinearMap.congr_fun (b.ext fun q' => ?_ :
      (Finsupp.lapply q).comp b.repr.toLinearMap =
        (Finsupp.lapply q).comp (b.repr.toLinearMap.comp P)) v).trans (by simp [hz]))
    simp only [P, LinearMap.comp_apply, LinearEquiv.coe_coe, Finsupp.lapply_apply, weightMap_basis,
      map_smul, Basis.repr_self, Finsupp.single_apply, smul_eq_mul]
    by_cases h : q' = q
    · simp [h]
    · simp [h]
  · rintro _ ⟨q, hq, rfl⟩
    exact hup q hq

end SkeinStructure.PlaneCurve

end
