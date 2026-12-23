/-
Constant families and tangent families of maps from the odd line.
-/
import Canon.Supergeometry.OddPath
import Canon.Lemmas.Supergeometry.SuperDomain
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Comp

/-!
# Examples of maps `S × ℝ^{0|1} → X`

The constant map at a point, over any parameter supermanifold, and, over the superpoint
`ℝ^{0|1}` with coordinate `η`, the tangent family at a point of `ℝ`, pulling `f` back to
`f(x) + θ η f'(x)`.
-/

open TopologicalSpace Set
open scoped Manifold ContDiff

noncomputable section

universe u

namespace Supermanifold

/-- Two functions on the empty open set are equal. -/
theorem eq_of_eq_bot (M : Supermanifold.{u}) {U : Opens M.space} (hU : U = ⊥)
    (a b : M.functions U) : a = b := by
  have h : iSup (PEmpty.elim : PEmpty.{u + 1} → Opens M.space) = U := (iSup_of_empty _).trans hU.symm
  subst h
  obtain ⟨c, -, hc⟩ := M.glue PEmpty.elim (fun i => i.elim) fun i => i.elim
  exact (hc a fun i => i.elim).trans (hc b fun i => i.elim).symm

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type*} [TopologicalSpace H] (I : ModelWithCorners ℝ E H)
  {X : Type u} [TopologicalSpace X] [ChartedSpace H X] [IsManifold I ∞ X]

open Classical in
/-- The value at `x₀` of a function on an open set, and zero when `x₀` is outside it. -/
def valueAt {V : Opens X} (f : V → ℝ) (x₀ : X) : ℝ :=
  if h : x₀ ∈ V then f ⟨x₀, h⟩ else 0

/-- The constant map `S × ℝ^{0|1} → X` at the point `x₀`. -/
def OddPath.const (S : Supermanifold.{u}) (x₀ : X) : OddPath I X S where
  toContinuousMap := ContinuousMap.const S.space x₀
  pullback V :=
    { toFun := fun f => algebraMap ℝ _ (valueAt f x₀)
      map_one' := by
        by_cases h : x₀ ∈ V
        · simp [valueAt, h]
        · have hb : Opens.comap (ContinuousMap.const S.space x₀) V = ⊥ :=
            eq_bot_iff.mpr fun s hs => (h hs).elim
          exact SuperCommAlgebra.ThetaPair.ext (eq_of_eq_bot S hb _ _) (eq_of_eq_bot S hb _ _)
      map_mul' := fun f g => by
        by_cases h : x₀ ∈ V <;> simp [valueAt, h, map_mul]
      map_zero' := by by_cases h : x₀ ∈ V <;> simp [valueAt, h]
      map_add' := fun f g => by by_cases h : x₀ ∈ V <;> simp [valueAt, h, map_add]
      commutes' := fun r => by
        by_cases h : x₀ ∈ V
        · simp [valueAt, h]
          rfl
        · have hb : Opens.comap (ContinuousMap.const S.space x₀) V = ⊥ :=
            eq_bot_iff.mpr fun s hs => (h hs).elim
          exact SuperCommAlgebra.ThetaPair.ext (eq_of_eq_bot S hb _ _) (eq_of_eq_bot S hb _ _) }
  parity_pullback V f := AlgEquiv.commutes _ _
  pullback_restrict {U V} h f := by
    by_cases hU : x₀ ∈ U
    · have hv : valueAt (restrictFunction I h f) x₀ = valueAt f x₀ := by
        simp only [valueAt, dif_pos hU, dif_pos (h hU)]
        rfl
      refine Eq.trans ?_ (AlgHom.commutes _ _).symm
      exact congrArg (algebraMap ℝ _) hv
    · have hb : Opens.comap (ContinuousMap.const S.space x₀) U = ⊥ :=
        eq_bot_iff.mpr fun s hs => (hU hs).elim
      exact SuperCommAlgebra.ThetaPair.ext (eq_of_eq_bot S hb _ _) (eq_of_eq_bot S hb _ _)

/-- The superpoint `ℝ^{0|1}`. -/
def oddPoint : Supermanifold.{0} := superDomain 0 1 ⊤

/-- The coordinate `η` of the superpoint, on an open set. -/
def oddCoord (U : Opens oddPoint.space) : oddPoint.functions U :=
  show domainAlgebra 0 1 _ from
    ⟨fun _ => ExteriorAlgebra.ι ℝ (Pi.single 0 1), fun _ => contMDiff_const⟩

theorem parity_oddCoord (U : Opens oddPoint.space) :
    (oddPoint.functions U).parity (oddCoord U) = -oddCoord U :=
  Subtype.ext (funext fun _ => CliffordAlgebra.involute_ι _)

/-- The function on an open set of `ℝ`, extended by zero. -/
def extendZero {V : Opens ℝ} (f : V → ℝ) : ℝ → ℝ := fun t => valueAt f t

theorem differentiableAt_extendZero {V : Opens ℝ} (f : C^∞⟮𝓘(ℝ), V; 𝓘(ℝ), ℝ⟯) {t : ℝ}
    (ht : t ∈ V) : DifferentiableAt ℝ (extendZero f) t := by
  have he : (fun x : V => extendZero f x.1) = f := funext fun x => by
    simp [extendZero, valueAt]
  have h := f.contMDiff ⟨t, ht⟩
  rw [← he] at h
  exact ((contMDiffAt_subtype_iff (f := extendZero f)).mp h).contDiffAt.differentiableAt (by simp)

/-- The tangent family at `x` over `ℝ^{0|1}`: `f` pulls back to `f(x) + θ η f'(x)`. -/
def OddPath.tangent (x : ℝ) : OddPath 𝓘(ℝ) ℝ oddPoint where
  toContinuousMap := ContinuousMap.const _ x
  pullback V :=
    { toFun := fun f => SuperCommAlgebra.ThetaPair.mk (algebraMap ℝ _ (valueAt f x))
        (deriv (extendZero f) x • oddCoord _)
      map_one' := by
        by_cases h : x ∈ V
        · have e : extendZero (V := V) (1 : C^∞⟮𝓘(ℝ), V; 𝓘(ℝ), ℝ⟯) =ᶠ[nhds x] fun _ => 1 :=
            Filter.eventually_of_mem (V.2.mem_nhds h) fun t (ht : t ∈ V) => by
              simp [extendZero, valueAt, ht]
          refine SuperCommAlgebra.ThetaPair.ext ?_ ?_
          · change algebraMap ℝ _ (valueAt _ x) = 1
            simp [valueAt, h]
          · change deriv _ x • oddCoord _ = 0
            rw [e.deriv_eq, deriv_const, zero_smul]
        · have hb : Opens.comap (ContinuousMap.const oddPoint.space x) V = ⊥ :=
            eq_bot_iff.mpr fun s hs => (h hs).elim
          exact SuperCommAlgebra.ThetaPair.ext (eq_of_eq_bot _ hb _ _) (eq_of_eq_bot _ hb _ _)
      map_mul' := fun f g => by
        by_cases h : x ∈ V
        · have e : extendZero ⇑(f * g) = extendZero f * extendZero g := funext fun t => by
            by_cases ht : t ∈ V <;> simp [extendZero, valueAt, ht]
          refine SuperCommAlgebra.ThetaPair.ext ?_ ?_
          · change algebraMap ℝ _ (valueAt _ x) = algebraMap ℝ _ (valueAt f x) * algebraMap ℝ _ (valueAt g x)
            simp [valueAt, h, map_mul]
          · change deriv _ x • oddCoord _ =
              deriv (extendZero f) x • oddCoord _ * algebraMap ℝ _ (valueAt g x) +
                (oddPoint.functions _).parity (algebraMap ℝ _ (valueAt f x)) *
                  deriv (extendZero g) x • oddCoord _
            rw [AlgEquiv.commutes, e, deriv_mul (differentiableAt_extendZero f h) (differentiableAt_extendZero g h),
              ← Algebra.commutes, ← Algebra.smul_def, ← Algebra.smul_def, smul_smul, smul_smul,
              add_smul]
            simp [extendZero, mul_comm]
        · have hb : Opens.comap (ContinuousMap.const oddPoint.space x) V = ⊥ :=
            eq_bot_iff.mpr fun s hs => (h hs).elim
          exact SuperCommAlgebra.ThetaPair.ext (eq_of_eq_bot _ hb _ _) (eq_of_eq_bot _ hb _ _)
      map_zero' := by
        by_cases h : x ∈ V
        · have e : extendZero (V := V) (0 : C^∞⟮𝓘(ℝ), V; 𝓘(ℝ), ℝ⟯) = fun _ => 0 := funext fun t => by
            by_cases ht : t ∈ V <;> simp [extendZero, valueAt, ht]
          refine SuperCommAlgebra.ThetaPair.ext ?_ ?_
          · change algebraMap ℝ _ (valueAt _ x) = 0
            simp [valueAt, h]
          · change deriv _ x • oddCoord _ = 0
            rw [e, deriv_const, zero_smul]
        · have hb : Opens.comap (ContinuousMap.const oddPoint.space x) V = ⊥ :=
            eq_bot_iff.mpr fun s hs => (h hs).elim
          exact SuperCommAlgebra.ThetaPair.ext (eq_of_eq_bot _ hb _ _) (eq_of_eq_bot _ hb _ _)
      map_add' := fun f g => by
        by_cases h : x ∈ V
        · have e : extendZero ⇑(f + g) = extendZero f + extendZero g := funext fun t => by
            by_cases ht : t ∈ V <;> simp [extendZero, valueAt, ht]
          refine SuperCommAlgebra.ThetaPair.ext ?_ ?_
          · change algebraMap ℝ _ (valueAt _ x) = algebraMap ℝ _ (valueAt f x) + algebraMap ℝ _ (valueAt g x)
            simp [valueAt, h, map_add]
          · change deriv _ x • oddCoord _ =
              deriv (extendZero f) x • oddCoord _ + deriv (extendZero g) x • oddCoord _
            rw [e, deriv_add (differentiableAt_extendZero f h) (differentiableAt_extendZero g h),
              add_smul]
        · have hb : Opens.comap (ContinuousMap.const oddPoint.space x) V = ⊥ :=
            eq_bot_iff.mpr fun s hs => (h hs).elim
          exact SuperCommAlgebra.ThetaPair.ext (eq_of_eq_bot _ hb _ _) (eq_of_eq_bot _ hb _ _)
      commutes' := fun r => by
        by_cases h : x ∈ V
        · have e : extendZero ⇑(algebraMap ℝ C^∞⟮𝓘(ℝ), V; 𝓘(ℝ), ℝ⟯ r) =ᶠ[nhds x] fun _ => r :=
            Filter.eventually_of_mem (V.2.mem_nhds h) fun t (ht : t ∈ V) => by
              simp [extendZero, valueAt, ht]
              rfl
          refine SuperCommAlgebra.ThetaPair.ext ?_ ?_
          · change algebraMap ℝ _ (valueAt _ x) = algebraMap ℝ _ r
            simp [valueAt, h]
            rfl
          · change deriv _ x • oddCoord _ = 0
            rw [e.deriv_eq, deriv_const, zero_smul]
        · have hb : Opens.comap (ContinuousMap.const oddPoint.space x) V = ⊥ :=
            eq_bot_iff.mpr fun s hs => (h hs).elim
          exact SuperCommAlgebra.ThetaPair.ext (eq_of_eq_bot _ hb _ _) (eq_of_eq_bot _ hb _ _) }
  parity_pullback V f := by
    refine SuperCommAlgebra.ThetaPair.ext (AlgEquiv.commutes _ _) ?_
    change -(oddPoint.functions _).parity (_ • oddCoord _) = _ • oddCoord _
    rw [map_smul, parity_oddCoord, smul_neg, neg_neg]
  pullback_restrict {U V} h f := by
    by_cases hU : x ∈ U
    · have hv : valueAt (restrictFunction 𝓘(ℝ) h f) x = valueAt f x := by
        simp only [valueAt, dif_pos hU, dif_pos (h hU)]
        rfl
      have e : extendZero ⇑(restrictFunction 𝓘(ℝ) h f) =ᶠ[nhds x] extendZero f :=
        Filter.eventually_of_mem (U.2.mem_nhds hU) fun t (ht : t ∈ U) => by
          simp only [extendZero, valueAt, dif_pos ht, dif_pos (h ht)]
          rfl
      refine SuperCommAlgebra.ThetaPair.ext ?_ ?_
      · exact (congrArg _ hv).trans (AlgHom.commutes _ _).symm
      · refine Eq.trans ?_ (map_smul (oddPoint.restrict _).toAlgHom _ _).symm
        exact congrArg₂ (fun r c => r • c) e.deriv_eq rfl
    · have hb : Opens.comap (ContinuousMap.const oddPoint.space x) U = ⊥ :=
        eq_bot_iff.mpr fun s hs => (hU hs).elim
      exact SuperCommAlgebra.ThetaPair.ext (eq_of_eq_bot _ hb _ _) (eq_of_eq_bot _ hb _ _)

end Supermanifold
