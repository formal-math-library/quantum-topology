/-
Reductions of a space of residual fields to the cohomological ones.
-/
import Canon.FieldTheoryResults.BVBFV.FibreIntegral
import Canon.Lemmas.QuantisationTheory.BVBFV.Reduction.Forms

/-!
# Cohomological residual fields inside a larger space

Every class is the class of a cycle of the complex, which gives the images of the coordinates of
the `A`-fields; the images of the dual coordinates are extensions of the pairing with the dual
classes.  They commute with the differentials, so every space of residual fields reduces to the
cohomological ones of any gauge fixing and coordinates.

## Main results

* `QuantisationTheory.BVBFV.nonempty_residualBases`: coordinates exist for every gauge fixing.
* `QuantisationTheory.BVBFV.exists_isResidualReduction_ofBases`: the reduction.

This file contains lemmas and auxiliary definitions only.
-/

open scoped Manifold ContDiff Classical
open Module BVBFV FieldTheoryResults.BVBFV

set_option maxSynthPendingDepth 3

noncomputable section

namespace QuantisationTheory.BVBFV

variable {n : ℕ} {P : PolarisedManifold n} (W : ResidualSpace P)

/-- Every gauge fixing has coordinates on the residual fields: those of its propagator. -/
theorem nonempty_residualBases (gf : GaugeFixing P) : Nonempty (ResidualBases gf) := by
  obtain ⟨-, -, -, h, -⟩ := gf.isPropagator
  obtain ⟨r, eA, eB, hd, -⟩ := h
  exact ⟨{ rank := r, basisA := eA, basisB := eB, duality := hd }⟩

/-- The homogeneous coefficient vectors of degree `p` that the differential kills. -/
def cycles (p : ℕ) : Submodule ℝ (W.Res → ℝ) where
  carrier := {a | IsHomogeneous W p a ∧ differentialA W a = 0}
  add_mem' := fun h h' => ⟨fun r hr => by simp [h.1 r hr, h'.1 r hr], by
    rw [map_add, h.2, h'.2, add_zero]⟩
  zero_mem' := ⟨fun _ _ => rfl, map_zero _⟩
  smul_mem' := fun c _ h => ⟨fun r hr => by simp [h.1 r hr], by rw [map_smul, h.2, smul_zero]⟩

/-- A cycle as a closed form. -/
def cycleForm (p : ℕ) : cycles W p →ₗ[ℝ] P.closedA p :=
  LinearMap.codRestrict _ (formA W p ∘ₗ (cycles W p).subtype) fun a => LinearMap.mem_ker.2 <| by
    show Manifold.relativeExtDerivLinear (𝓡∂ (n + 1)) P.M (𝓡 n) P.incl P.aPart p
      (formA W p a.1) = 0
    rw [extDeriv_formA W p a.1 a.2.1, a.2.2, map_zero]
    rfl

/-- Two closed forms with the same values are equal. -/
theorem closed_ext {t : Set P.N} {p : ℕ}
    {β β' : LinearMap.ker (Manifold.relativeExtDerivLinear (𝓡∂ (n + 1)) P.M (𝓡 n) P.incl t p)}
    (h : ∀ x (w : Fin p → EuclideanSpace ℝ (Fin (n + 1))), β.1.1 x w = β'.1.1 x w) : β = β' :=
  Subtype.ext (Subtype.ext (funext fun x => ContinuousAlternatingMap.ext (h x)))

/-- **Every class is the class of a cycle.** -/
theorem surjective_classA_cycleForm (p : ℕ) :
    Function.Surjective (P.classA p ∘ₗ cycleForm W p) := fun x => by
  obtain ⟨α, rfl⟩ := Submodule.mkQ_surjective _ x
  obtain ⟨a, hdeg, hcyc, β, hβ, hval⟩ := W.exists_cycle p α
  refine ⟨⟨a, hdeg, funext fun s => (differentialA_apply W a s).trans (hcyc s)⟩, ?_⟩
  show P.classA p (cycleForm W p ⟨a, _⟩) = P.classA p α
  rw [← hβ]
  exact congrArg _ (closed_ext fun x w => (formA_apply W p a x w).trans (hval x w).symm)

/-- A boundary has the class zero. -/
theorem classA_cycleForm_boundary {p : ℕ} (r : W.Res) (hr : W.deg r + 1 = p)
    (h : W.differential r ∈ cycles W p) :
    P.classA p (cycleForm W p ⟨W.differential r, h⟩) = 0 := by
  subst hr
  refine (Submodule.Quotient.mk_eq_zero _).2 ⟨formA W (W.deg r) (Pi.single r 1),
    (extDeriv_formA W _ _ fun s hs => Pi.single_eq_of_ne (fun e : s = r => hs (e ▸ rfl)) _).trans
      ?_⟩
  rw [show differentialA W (Pi.single r 1) = W.differential r from funext fun s => by
      simp [differentialA_apply, Pi.single_apply, Finset.sum_ite_eq']]
  rfl

/-- **Every functional on classes is given by coefficients that the transposed differential
kills.** -/
theorem exists_coefficients (p : ℕ) (φ : P.cohomologyA p →ₗ[ℝ] ℝ) :
    ∃ b : W.Res → ℝ, IsHomogeneous W p b ∧ differentialB W b = 0 ∧
      ∀ a : cycles W p, ∑ r, a.1 r * b r = φ (P.classA p (cycleForm W p a)) := by
  obtain ⟨f, hf⟩ := LinearMap.exists_extend (φ ∘ₗ P.classA p ∘ₗ cycleForm W p)
  let b : W.Res → ℝ := fun r => if W.deg r = p then f (Pi.single r 1) else 0
  have hb : ∀ v, IsHomogeneous W p v → ∑ r, v r * b r = f v := fun v hv => by
    have hv' : f v = ∑ r, v r • f (Pi.single r 1) := by
      conv_lhs => rw [pi_eq_sum_univ' v]
      rw [map_sum]
      exact Finset.sum_congr rfl fun r _ => map_smul f _ _
    rw [hv']
    refine Finset.sum_congr rfl fun r _ => ?_
    by_cases hr : W.deg r = p
    · rw [show b r = f (Pi.single r 1) from if_pos hr, smul_eq_mul]
    · rw [hv r hr, zero_mul, zero_smul]
  have hcycle : ∀ a : cycles W p, f a.1 = φ (P.classA p (cycleForm W p a)) :=
    fun a => LinearMap.congr_fun hf a
  refine ⟨b, fun r hr => if_neg hr, funext fun r => ?_, fun a => (hb _ a.2.1).trans (hcycle a)⟩
  rw [differentialB_apply, Pi.zero_apply]
  by_cases hr : W.deg r + 1 = p
  · have h : W.differential r ∈ cycles W p :=
      ⟨hr ▸ isHomogeneous_differential W r, funext fun t =>
        (differentialA_apply W _ t).trans (differential_comp W r t)⟩
    rw [hb _ h.1, hcycle ⟨_, h⟩, classA_cycleForm_boundary W r hr h, map_zero]
  · refine Finset.sum_eq_zero fun s _ => ?_
    by_cases hs : W.deg s = p
    · rw [W.differential_eq_zero r s (by omega), zero_mul]
    · rw [show b s = 0 from if_neg hs, mul_zero]

/-- A combination of vectors is homogeneous and killed when each is. -/
theorem sum_coefficients {q : ℕ} {ρ : Type*} [Fintype ρ] (c : ρ → ℝ) (v : ρ → W.Res → ℝ)
    (d : ρ → ℕ) (hv : ∀ t, IsHomogeneous W (d t) (v t)) (hc : ∀ t, d t ≠ q → c t = 0) :
    IsHomogeneous W q fun r => ∑ t, c t * v t r := fun r hr =>
  Finset.sum_eq_zero fun t _ => by
    by_cases ht : d t = q
    · rw [hv t r (ht ▸ hr), mul_zero]
    · rw [hc t ht, zero_mul]

/-- **The transposed differential is the de Rham differential of the dual forms, up to sign.** -/
theorem extDeriv_formB (q : ℕ) {b : W.Res → ℝ} (hb : ∀ r, n + 1 - W.deg r ≠ q → b r = 0) :
    Manifold.relativeExtDerivLinear (𝓡∂ (n + 1)) P.M (𝓡 n) P.incl P.bPart q (formB W q b) =
      (formB W (q + 1) fun r => (-1 : ℝ) ^ (n + 1 + W.deg r) * differentialB W b r).1 := by
  let sign : W.Res → ℝ := fun r => (-1 : ℝ) ^ (n + 1 + W.deg r)
  have hterm : ∀ s, n + 1 - W.deg s = q →
      Manifold.relativeExtDerivLinear (𝓡∂ (n + 1)) P.M (𝓡 n) P.incl P.bPart q
          (chiDualTerm W q s) =
        (formB W (q + 1) fun r => sign r * W.differential r s).1 := fun s hs => by
    subst hs
    refine funext fun x => ContinuousAlternatingMap.ext fun w => ?_
    rw [chiDualTerm, dif_pos rfl]
    exact (W.extDeriv_chiDual s x w).trans (formB_apply W _ _ x w).symm
  have hsum : Manifold.relativeExtDerivLinear (𝓡∂ (n + 1)) P.M (𝓡 n) P.incl P.bPart q
      (formB W q b) =
        ((formB W (q + 1) (∑ s, b s • fun r => sign r * W.differential r s) :
          Manifold.relativeForms (𝓡∂ (n + 1)) P.M (𝓡 n) P.incl P.bPart (q + 1)) :
          (x : P.M) → TangentSpace (𝓡∂ (n + 1)) x [⋀^Fin (q + 1)]→L[ℝ] ℝ) := by
    simp only [map_sum, map_smul]
    rw [show formB W q b = ∑ s, b s • chiDualTerm W q s by simp [formB],
      map_sum, AddSubmonoidClass.coe_finsetSum]
    refine Finset.sum_congr rfl fun s _ => ?_
    rw [map_smul, SetLike.val_smul]
    by_cases hs : n + 1 - W.deg s = q
    · rw [hterm s hs]
    · rw [hb s hs, zero_smul, zero_smul]
  rw [hsum, show (∑ s, b s • fun r => sign r * W.differential r s) =
      fun r => sign r * differentialB W b r from funext fun r => by
    simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, differentialB_apply, Finset.mul_sum]
    exact Finset.sum_congr rfl fun s _ => by ring]

/-- The form of a vector that the transposed differential kills is closed. -/
theorem extDeriv_formB_eq_zero (q : ℕ) {b : W.Res → ℝ} (h : differentialB W b = 0)
    (hb : ∀ r, n + 1 - W.deg r ≠ q → b r = 0) :
    Manifold.relativeExtDerivLinear (𝓡∂ (n + 1)) P.M (𝓡 n) P.incl P.bPart q (formB W q b) = 0 := by
  rw [extDeriv_formB W q hb, h]
  simp only [Pi.zero_apply, mul_zero]
  exact congrArg Subtype.val (map_zero (formB W (q + 1)))

/-- The closed form of a vector that the transposed differential kills. -/
def cocycleForm (p : ℕ) (b : W.Res → ℝ) (hb : IsHomogeneous W p b)
    (h : differentialB W b = 0) : P.closedB (n + 1 - p) :=
  ⟨formB W (n + 1 - p) b, LinearMap.mem_ker.2 <| extDeriv_formB_eq_zero W _ h fun r hr =>
    hb r fun e => hr (by rw [e])⟩

/-- The classes of `H(M, ∂₂M)` of such forms are found by pairing with cycles. -/
theorem classB_cocycleForm (p : ℕ) (hp : p ≤ n + 1) (b : W.Res → ℝ)
    (hb : IsHomogeneous W p b) (h : differentialB W b = 0) (y : P.cohomologyB (n + 1 - p))
    (hy : ∀ a : cycles W p, ∑ r, a.1 r * b r =
      classPairing P p (n + 1 - p) y (P.classA p (cycleForm W p a))) :
    P.classB (n + 1 - p) (cocycleForm W p b hb h) = y := by
  refine sub_eq_zero.1 (eq_zero_of_classPairing_right P (p := p) (by omega) _ fun x => ?_)
  obtain ⟨a, rfl⟩ := surjective_classA_cycleForm W p x
  rw [map_sub, LinearMap.sub_apply, sub_eq_zero, LinearMap.comp_apply, classPairing_apply, ← hy]
  exact (wedgeIntegral_form W hp a.1 b a.2.1).trans (Finset.sum_congr rfl fun r _ => mul_comm _ _)

/-- Representatives of cycles in the classes of a basis give the class condition on the
`A`-fields. -/
theorem classA_combination {gf : GaugeFixing P} (c : ResidualBases gf)
    (a : ∀ t : (Σ p : Fin (n + 2), Fin (c.rank p)), cycles W t.1)
    (ha : ∀ t, P.classA _ (cycleForm W _ (a t)) = c.basisA t.1 t.2)
    {q : ℕ} (v : (Σ p : Fin (n + 2), Fin (c.rank p)) → ℝ) {β' β : P.closedA q}
    (hv : ∀ t, (t.1 : ℕ) ≠ q → v t = 0)
    (hval : ∀ x (w : Fin q → EuclideanSpace ℝ (Fin (n + 1))),
      β'.1.1 x w =
          ∑ t, v t * wedgeValue [⟨(t.1 : ℕ), (gf.repA _ (c.basisA t.1 t.2)).1.1 x⟩] w ∧
        β.1.1 x w = ∑ r, (∑ t, v t * (a t).1 r) * wedgeValue [⟨W.deg r, (W.chi r).1 x⟩] w) :
    P.classA q β = P.classA q β' := by
  have hz : ∀ t, v t • (a t).1 ∈ cycles W q := fun t => by
    by_cases ht : (t.1 : ℕ) = q
    · exact ht ▸ (cycles W _).smul_mem _ (a t).2
    · rw [hv t ht, zero_smul]; exact zero_mem _
  let put : (Σ p : Fin (n + 2), Fin (c.rank p)) → P.closedA q := fun t =>
    if h : (t.1 : ℕ) = q then h ▸ (v t • gf.repA t.1 (c.basisA t.1 t.2)) else 0
  have hput : ∀ t x (w : Fin q → EuclideanSpace ℝ (Fin (n + 1))), evaluation x w (put t).1 =
      v t * wedgeValue [⟨(t.1 : ℕ), (gf.repA _ (c.basisA t.1 t.2)).1.1 x⟩] w := fun t x w => by
    simp only [put]
    split
    next h => subst h; exact congrArg (v t * ·) (wedgeValue_singleton_apply _ w).symm
    next h => rw [hv t h, zero_mul]; exact map_zero _
  have hβ : β = cycleForm W q (∑ t, ⟨_, hz t⟩) := closed_ext fun x w => by
    refine ((hval x w).2).trans (Eq.trans ?_ (formA_apply W q _ x w).symm)
    simp
  have hβ' : β' = ∑ t, put t := by
    refine closed_ext fun x w => ((hval x w).1).trans ?_
    show _ = evaluation x w (((LinearMap.ker _).subtype) (∑ t, _))
    rw [map_sum, map_sum]
    exact Finset.sum_congr rfl fun t _ => (hput t x w).symm
  rw [hβ, hβ', map_sum, map_sum, map_sum]
  refine Finset.sum_congr rfl fun t _ => ?_
  simp only [put]
  split
  next h =>
    subst h
    refine Eq.trans ?_ ((P.classA _).map_smul (v t) _).symm
    refine Eq.trans ?_ (congrArg (v t • ·) (gf.classA_repA _ _).symm)
    refine Eq.trans (congrArg (fun z => P.classA _ z) ((cycleForm W _).map_smul (v t) (a t))) ?_
    exact ((P.classA _).map_smul (v t) _).trans (congrArg (v t • ·) (ha t))
  next h =>
    rw [show (⟨_, hz t⟩ : cycles W q) = 0 from Subtype.ext (by simp [hv t h]), map_zero,
      map_zero]

/-- Representatives with given pairings with the cycles give the class condition on the
`B`-fields. -/
theorem classB_combination {gf : GaugeFixing P} (c : ResidualBases gf)
    (γ : ∀ t : (Σ p : Fin (n + 2), Fin (c.rank p)), P.closedB (n + 1 - t.1))
    (hγ : ∀ t, P.classB _ (γ t) = c.basisB t.1 t.2)
    {q : ℕ} (v : (Σ p : Fin (n + 2), Fin (c.rank p)) → ℝ) {β' β : P.closedB q}
    (hv : ∀ t, n + 1 - (t.1 : ℕ) ≠ q → v t = 0)
    (hval : ∀ x (w : Fin q → EuclideanSpace ℝ (Fin (n + 1))),
      β'.1.1 x w = ∑ t, v t *
          wedgeValue [⟨n + 1 - (t.1 : ℕ), (gf.repB _ (c.basisB t.1 t.2)).1.1 x⟩] w ∧
        β.1.1 x w = ∑ t, v t * wedgeValue [⟨n + 1 - (t.1 : ℕ), (γ t).1.1 x⟩] w) :
    P.classB q β = P.classB q β' := by
  let put : (∀ t : (Σ p : Fin (n + 2), Fin (c.rank p)), P.closedB (n + 1 - t.1)) →
      (Σ p : Fin (n + 2), Fin (c.rank p)) → P.closedB q :=
    fun f t => if h : n + 1 - (t.1 : ℕ) = q then h ▸ (v t • f t) else 0
  have hput : ∀ f t x (w : Fin q → EuclideanSpace ℝ (Fin (n + 1))), evaluation x w (put f t).1 =
      v t * wedgeValue [⟨n + 1 - (t.1 : ℕ), (f t).1.1 x⟩] w := fun f t x w => by
    simp only [put]
    split
    next h => subst h; exact congrArg (v t * ·) (wedgeValue_singleton_apply _ w).symm
    next h => rw [hv t h, zero_mul]; exact map_zero _
  have hsum : ∀ (θ : P.closedB q) f, (∀ x (w : Fin q → EuclideanSpace ℝ (Fin (n + 1))), θ.1.1 x w =
      ∑ t, v t * wedgeValue [⟨n + 1 - (t.1 : ℕ), (f t).1.1 x⟩] w) → θ = ∑ t, put f t :=
    fun θ f h => closed_ext fun x w => (h x w).trans <| by
      show _ = evaluation x w (((LinearMap.ker _).subtype) (∑ t, _))
      rw [map_sum, map_sum]
      exact Finset.sum_congr rfl fun t _ => (hput f t x w).symm
  rw [hsum β γ fun x w => (hval x w).2, hsum β' _ fun x w => (hval x w).1, map_sum, map_sum]
  refine Finset.sum_congr rfl fun t _ => ?_
  simp only [put]
  split
  next h => subst h; rw [map_smul, map_smul, hγ, gf.classB_repB]
  next h => rfl

/-- **Every space of residual fields reduces to the cohomological ones.** -/
theorem exists_isResidualReduction_ofBases {gf : GaugeFixing P} (c : ResidualBases gf) :
    ∃ M, IsResidualReduction W (ResidualSpace.ofBases c) M := by
  choose a ha using fun t : (Σ p : Fin (n + 2), Fin (c.rank p)) =>
    surjective_classA_cycleForm W t.1 (c.basisA t.1 t.2)
  choose b hb hDb hab using fun t : (Σ p : Fin (n + 2), Fin (c.rank p)) =>
    exists_coefficients W t.1 (classPairing P t.1 (n + 1 - t.1) (c.basisB t.1 t.2))
  refine ⟨fun k t => if k then (a t).1 else b t, fun k t r h => ?_, fun t t' => ?_, fun t s => ?_,
    fun t s => ?_, fun q v β' β hv hval => classA_combination W c a ha v hv hval,
    fun q v β' β hv hval => ?_⟩
  · cases k
    · exact hb t r h
    · exact (a t).2.1 r h
  · show ∑ r, (a t).1 r * b t' r = _
    obtain ⟨p, i⟩ := t
    obtain ⟨p', j⟩ := t'
    by_cases h : p = p'
    · subst h
      rw [hab ⟨p, j⟩ (a ⟨p, i⟩), show P.classA p (cycleForm W p (a ⟨p, i⟩)) = c.basisA p i from
        ha ⟨p, i⟩, ← gf.classA_repA _ (c.basisA p i), ← gf.classB_repB _ (c.basisB p j),
        classPairing_apply, c.duality]
      refine if_congr ⟨fun e => ?_, fun e => ?_⟩ rfl rfl
      · subst e; rfl
      · exact (eq_of_heq (Sigma.mk.inj e).2).symm
    · refine Eq.trans ?_ (if_neg ?_).symm
      · refine Finset.sum_eq_zero fun r _ => ?_
        by_cases hr : W.deg r = p
        · rw [hb ⟨p', j⟩ r fun e => h (Fin.ext (hr.symm.trans e)), mul_zero]
        · rw [(a ⟨p, i⟩).2.1 r hr, zero_mul]
      · exact fun e => h (Sigma.mk.inj e).1
  · show ∑ r, (a t).1 r * W.differential r s = _
    rw [← differentialA_apply, (a t).2.2]
    exact (Finset.sum_eq_zero fun _ _ => zero_mul _).symm
  · show ∑ r, b t r * W.differential s r = _
    refine Eq.trans ?_ (Finset.sum_eq_zero fun _ _ => zero_mul _).symm
    have h := congrFun (hDb t) s
    rw [differentialB_apply] at h
    exact Eq.trans (Finset.sum_congr rfl fun r _ => mul_comm _ _) h
  · refine classB_combination c
      (fun t => cocycleForm W t.1 (b t) (hb t) (hDb t))
      (fun t => classB_cocycleForm W _ (Nat.lt_succ_iff.1 t.1.2) _ _ _ _ (hab t)) v hv
      fun x w => ⟨(hval x w).1, ?_⟩
    rw [(hval x w).2]
    simp only [Finset.sum_mul]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun t _ => ?_
    by_cases h : n + 1 - (t.1 : ℕ) = q
    · subst h
      refine Eq.trans ?_ (congrArg (v t * ·) (wedgeValue_singleton_apply _ w).symm)
      refine Eq.trans ?_ (congrArg (v t * ·) (formB_apply W _ (b t) x w).symm)
      simp only [Finset.mul_sum, mul_assoc]
      rfl
    · simp [hv t h]

end QuantisationTheory.BVBFV
