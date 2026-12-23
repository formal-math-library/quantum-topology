/-
The de Rham complex with values in a flat metric bundle.
-/
import Canon.Lemmas.Analysis.DiracSystem.SectionInner
import Canon.Lemmas.Manifold.HodgeDecomposition.Flat.Operator
import Canon.Lemmas.Manifold.HodgeDecomposition.Inner

/-!
# The complex of forms with values in a flat metric bundle

The derivative and the codifferential square to zero on smooth families of tuples, they move the
degree by one and are adjoint to each other. If every closed family of a positive degree is
exact and a closed family of degree zero vanishes, then `d + δ` has no kernel.

## Main definitions

* `Manifold.flatDeriv g o K`, `Manifold.flatCodiff g o K`: the two operators.
* `Manifold.flatDegree g o K k`: the part of degree `k`.

## Main results

* `Manifold.inner_flatDeriv`: adjointness.
* `Manifold.eq_zero_of_flatOperator_eq_zero`: injectivity of `d + δ` from exactness.
-/

open Module Set Filter MeasureTheory DiracSystem.SectionCharts
open scoped Manifold ContDiff Topology Bundle RealInnerProductSpace

set_option maxSynthPendingDepth 3

noncomputable section

namespace Manifold

variable {n d : ℕ} {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin n)) M]
  [IsManifold (𝓡 n) ∞ M]
  {g : Bundle.ContMDiffRiemannianMetric (𝓡 n) ∞ (EuclideanSpace ℝ (Fin n))
    (fun x : M => TangentSpace (𝓡 n) x)}
  {o : Manifold.Orientation (𝓡 n) M} {K : FlatFrames d M}

/-- The part of degree `k` of a family of forms. -/
def degreePart (k : ℕ) (s : ∀ x : M, FormsAt n x) : ∀ x : M, FormsAt n x :=
  formSingle k fun x => s x k

/-- Taking the part of one degree is a local operator. -/
theorem isLocalOperator_degreePart (k : ℕ) :
    IsLocalOperator (degreePart k : (∀ x : M, FormsAt n x) → _) where
  congr {s t x} h := by simp only [degreePart, formSingle, h.self_of_nhds]
  isSmooth hs := isSmoothForm_formSingle (hs k)
  map_add _ _ := funext fun x => Pi.single_add
    (f := fun q => TangentSpace (𝓡 n) x [⋀^Fin q]→L[ℝ] ℝ) k _ _
  map_smul r _ := funext fun x => Pi.single_smul
    (f := fun q => TangentSpace (𝓡 n) x [⋀^Fin q]→L[ℝ] ℝ) k r _

/-- The derivative raises the degree by one. -/
theorem totalD_comp_degreePart (k : ℕ) :
    totalD ∘ degreePart k = degreePart (k + 1) ∘ (totalD : (∀ x : M, FormsAt n x) → _) :=
  funext fun _ => totalD_formSingle k _

/-- The codifferential lowers the degree by one. -/
theorem totalCodiff_comp_degreePart (k : ℕ) :
    totalCodiff g o ∘ degreePart (k + 1) = degreePart k ∘ totalCodiff g o :=
  funext fun _ => totalCodiff_formSingle_succ _

/-- A derivative has no part of degree zero. -/
theorem degreePart_zero_comp_totalD (s : ∀ x : M, FormsAt n x) :
    degreePart 0 (totalD s) = 0 :=
  funext fun x => Pi.single_zero (M := fun q => TangentSpace (𝓡 n) x [⋀^Fin q]→L[ℝ] ℝ) 0

variable [NeZero n] [T2Space M]

variable (g o K) in
/-- The derivative of smooth families of tuples. -/
def flatDeriv : (flatCharts g o K).sections →ₗ[ℝ] (flatCharts g o K).sections :=
  flatLinear g o K totalD isLocalOperator_totalD

variable (g o K) in
/-- The codifferential of smooth families of tuples. -/
def flatCodiff : (flatCharts g o K).sections →ₗ[ℝ] (flatCharts g o K).sections :=
  flatLinear g o K (totalCodiff g o) isLocalOperator_totalCodiff

variable (g o K) in
/-- The part of degree `k` of a smooth family of tuples. -/
def flatDegree (k : ℕ) : (flatCharts g o K).sections →ₗ[ℝ] (flatCharts g o K).sections :=
  flatLinear g o K (degreePart k) (isLocalOperator_degreePart k)

variable {p q : (flatCharts g o K).sections}

/-- The operator is the sum of the two. -/
theorem flatOperator_apply (p : (flatCharts g o K).sections) :
    flatOperator g o K p = flatDeriv g o K p + flatCodiff g o K p :=
  rfl

/-- The values of the part of degree `k`. -/
theorem flatTuple_flatDegree (k : ℕ) (p : (flatCharts g o K).sections) (x : M) (a : Fin d) :
    flatTuple (flatDegree g o K k p) x a = Pi.single k (flatTuple p x a k) := by
  show formSingle k (fun y => K.act x y (flatTuple p y) a k) x = _
  rw [formSingle, K.act_self]

/-- Compositions of local operators agree if the operators do on smooth germs. -/
theorem flatLinear_comm {L L' N N' : (∀ x : M, FormsAt n x) → ∀ x : M, FormsAt n x}
    (hL : IsLocalOperator L) (hL' : IsLocalOperator L') (hN : IsLocalOperator N)
    (hN' : IsLocalOperator N')
    (h : ∀ {t : ∀ x : M, FormsAt n x} {x}, HasSmoothGerm t x → L (L' t) x = N (N' t) x)
    (p : (flatCharts g o K).sections) :
    flatLinear g o K L hL (flatLinear g o K L' hL' p) =
      flatLinear g o K N hN (flatLinear g o K N' hN' p) := flatTuple_injective <| by
  have hs := isSmoothTuple_flatTuple p
  simp only [flatTuple_flatLinear, hL.twistOp_comp hL' hs, hN.twistOp_comp hN' hs]
  exact funext fun x => funext fun a => h (hs x a)

/-- Compositions of local operators vanish if they kill smooth germs. -/
theorem flatLinear_eq_zero {L L' : (∀ x : M, FormsAt n x) → ∀ x : M, FormsAt n x}
    (hL : IsLocalOperator L) (hL' : IsLocalOperator L')
    (h : ∀ {t : ∀ x : M, FormsAt n x} {x}, HasSmoothGerm t x → L (L' t) x = 0)
    (p : (flatCharts g o K).sections) :
    flatLinear g o K L hL (flatLinear g o K L' hL' p) = 0 := flatTuple_injective <| by
  simp only [flatTuple_flatLinear, hL.twistOp_comp hL' (isSmoothTuple_flatTuple p)]
  exact twistOp_eq_zero (isSmoothTuple_flatTuple p) fun ht => h ht

/-- **The derivative squares to zero.** -/
theorem flatDeriv_flatDeriv (p : (flatCharts g o K).sections) :
    flatDeriv g o K (flatDeriv g o K p) = 0 :=
  flatLinear_eq_zero _ _ (fun ht => ht.totalD_totalD) p

/-- **The codifferential squares to zero.** -/
theorem flatCodiff_flatCodiff (p : (flatCharts g o K).sections) :
    flatCodiff g o K (flatCodiff g o K p) = 0 :=
  flatLinear_eq_zero _ _ (fun ht => ht.totalCodiff_totalCodiff) p

/-- The square of `d + δ` is the sum of the two mixed products. -/
theorem flatOperator_flatOperator (p : (flatCharts g o K).sections) :
    flatOperator g o K (flatOperator g o K p) =
      flatDeriv g o K (flatCodiff g o K p) + flatCodiff g o K (flatDeriv g o K p) := by
  simp only [flatOperator_apply, map_add, flatDeriv_flatDeriv, flatCodiff_flatCodiff, zero_add,
    add_zero]
  exact add_comm _ _

/-- The derivative raises the degree by one. -/
theorem flatDeriv_flatDegree (k : ℕ) (p : (flatCharts g o K).sections) :
    flatDeriv g o K (flatDegree g o K k p) = flatDegree g o K (k + 1) (flatDeriv g o K p) :=
  flatLinear_comm (L := totalD) (L' := degreePart k) (N := degreePart (k + 1)) (N' := totalD)
    _ _ _ _ (fun {t x} _ => congrFun (congrFun (totalD_comp_degreePart k) t) x) p

/-- The codifferential lowers the degree by one. -/
theorem flatCodiff_flatDegree (k : ℕ) (p : (flatCharts g o K).sections) :
    flatCodiff g o K (flatDegree g o K (k + 1) p) = flatDegree g o K k (flatCodiff g o K p) :=
  flatLinear_comm (L := totalCodiff g o) (L' := degreePart (k + 1)) (N := degreePart k)
    (N' := totalCodiff g o) _ _ _ _
    (fun {t x} _ => congrFun (congrFun (totalCodiff_comp_degreePart k) t) x) p

/-- The codifferential kills degree zero. -/
theorem flatCodiff_flatDegree_zero (p : (flatCharts g o K).sections) :
    flatCodiff g o K (flatDegree g o K 0 p) = 0 :=
  flatLinear_eq_zero (L := totalCodiff g o) (L' := degreePart 0) _ _
    (fun {t x} _ => congrFun (totalCodiff_formSingle_zero fun y => t y 0) x) p

/-- A derivative has no part of degree zero. -/
theorem flatDegree_zero_flatDeriv (p : (flatCharts g o K).sections) :
    flatDegree g o K 0 (flatDeriv g o K p) = 0 :=
  flatLinear_eq_zero (L := degreePart 0) (L' := totalD) _ _
    (fun {t x} _ => congrFun (degreePart_zero_comp_totalD t) x) p

/-- The part of degree `k` has only that degree. -/
theorem flatDegree_flatDegree (k : ℕ) (p : (flatCharts g o K).sections) :
    flatDegree g o K k (flatDegree g o K k p) = flatDegree g o K k p :=
  flatTuple_injective <| funext fun x => funext fun a => by
    simp only [flatTuple_flatDegree, Pi.single_eq_same]

/-- A section all whose parts vanish is zero. -/
theorem eq_zero_of_flatDegree (h : ∀ k, flatDegree g o K k p = 0) : p = 0 :=
  flatTuple_injective <| funext fun x => funext fun a => funext fun k => by
    have hx := congrFun (congrFun (congrFun (congrArg flatTuple (h k)) x) a) k
    rw [flatTuple_flatDegree, Pi.single_eq_same] at hx
    exact hx

/-- **The square of `d + δ` keeps the degree.** -/
theorem flatOperator_sq_flatDegree (k : ℕ) (p : (flatCharts g o K).sections) :
    flatOperator g o K (flatOperator g o K (flatDegree g o K k p)) =
      flatDegree g o K k (flatOperator g o K (flatOperator g o K p)) := by
  simp only [flatOperator_flatOperator, map_add, flatDeriv_flatDegree, flatCodiff_flatDegree]
  congr 1
  match k with
  | 0 => rw [flatCodiff_flatDegree_zero, map_zero, flatDegree_zero_flatDeriv]
  | j + 1 => rw [flatCodiff_flatDegree, flatDeriv_flatDegree]

omit [T2Space M] [IsManifold (𝓡 n) ∞ M] [NeZero n] in
/-- Forms of different degrees at a point are orthogonal. -/
theorem inner_pointCoeff_single_of_ne {k l : ℕ} (h : k ≠ l) {x : M}
    (L : EuclideanSpace ℝ (Fin n) →L[ℝ] TangentSpace (𝓡 n) x)
    (u : TangentSpace (𝓡 n) x [⋀^Fin k]→L[ℝ] ℝ) (v : TangentSpace (𝓡 n) x [⋀^Fin l]→L[ℝ] ℝ) :
    ⟪pointCoeff L (Pi.single k u), pointCoeff L (Pi.single l v)⟫ = 0 := by
  rw [PiLp.inner_apply]
  refine Finset.sum_eq_zero fun S _ => ?_
  rw [pointCoeff_apply, pointCoeff_apply, FormCoeff.formCoeff_apply (k := S.card) rfl,
    FormCoeff.formCoeff_apply (k := S.card) rfl]
  rcases eq_or_ne S.card k with hS | hS
  · rw [Pi.single_eq_of_ne (M := fun q => TangentSpace (𝓡 n) x [⋀^Fin q]→L[ℝ] ℝ)
      (fun h' => h (hS.symm.trans h')) v]
    simp
  · rw [Pi.single_eq_of_ne (M := fun q => TangentSpace (𝓡 n) x [⋀^Fin q]→L[ℝ] ℝ) hS u]
    simp

variable [CompactSpace M]

/-- Parts of different degrees are orthogonal. -/
theorem sectionInner_flatDegree_of_ne {k l : ℕ} (h : k ≠ l) (p q : (flatCharts g o K).sections) :
    (flatCharts g o K).sectionInner volume (flatDegree g o K k p).1 (flatDegree g o K l q).1 = 0 :=
  sectionInner_eq_zero _ _ fun y => by
    rw [PiLp.inner_apply]
    refine Finset.sum_eq_zero fun a _ => ?_
    set x : M := Refined.toBase y
    show ⟪pointCoeff (positiveFrameMap g o x x) (K.act x x (flatTuple (flatDegree g o K k p) x) a),
      pointCoeff (positiveFrameMap g o x x) (K.act x x (flatTuple (flatDegree g o K l q) x) a)⟫ = 0
    rw [K.act_self, K.act_self, flatTuple_flatDegree, flatTuple_flatDegree]
    exact inner_pointCoeff_single_of_ne h _ _ _

/-- **The codifferential is adjoint to the derivative.** -/
theorem inner_flatDeriv (k : ℕ) (hp : flatDegree g o K k p = p)
    (hq : flatDegree g o K (k + 1) q = q) :
    (flatCharts g o K).sectionInner volume (flatDeriv g o K p).1 q.1 =
      (flatCharts g o K).sectionInner volume p.1 (flatCodiff g o K q).1 := by
  let _ := (flatCharts g o K).normedAddCommGroup volume
  let _ := (flatCharts g o K).innerProductSpace volume
  have hs := (isDirac_flatOperator g o K).isSymmetric p q
  have h1 : ⟪flatCodiff g o K p, q⟫ = 0 := by
    match k with
    | 0 => rw [← hp, flatCodiff_flatDegree_zero, inner_zero_left]
    | j + 1 =>
      rw [← hp, flatCodiff_flatDegree, ← hq]
      exact sectionInner_flatDegree_of_ne (by omega) _ _
  have h2 : ⟪p, flatDeriv g o K q⟫ = 0 := by
    rw [← hp, ← hq, flatDeriv_flatDegree]
    exact sectionInner_flatDegree_of_ne (by omega) _ _
  rw [flatOperator_apply, flatOperator_apply, inner_add_left, inner_add_right, h1, h2, add_zero,
    zero_add] at hs
  exact hs

omit [CompactSpace M] in
/-- The codifferential of a section killed by `d + δ` has no part of degree zero. -/
theorem flatDegree_zero_flatCodiff (hz : flatOperator g o K p = 0) :
    flatDegree g o K 0 (flatCodiff g o K p) = 0 := by
  have h := congrArg (flatDegree g o K 0) (flatOperator_apply p)
  rw [hz, map_zero, map_add, flatDegree_zero_flatDeriv p, zero_add] at h
  exact h.symm

/-- The parts of a section killed by `d + δ` are closed and coclosed. -/
theorem flatDeriv_eq_zero_and_flatCodiff_eq_zero (hz : flatOperator g o K p = 0) (j : ℕ) :
    flatDeriv g o K (flatDegree g o K j p) = 0 ∧
      flatCodiff g o K (flatDegree g o K (j + 1) p) = 0 := by
  let _ := (flatCharts g o K).normedAddCommGroup volume
  let _ := (flatCharts g o K).innerProductSpace volume
  have hsum : ∀ i, flatDeriv g o K (flatDegree g o K i p) +
      flatCodiff g o K (flatDegree g o K (i + 1 + 1) p) = 0 := fun i => by
    rw [flatDeriv_flatDegree, flatCodiff_flatDegree, ← map_add, ← flatOperator_apply, hz,
      map_zero]
  have hd : ∀ i, flatDeriv g o K (flatDegree g o K i p) = 0 := fun i => by
    have horth : ⟪flatDeriv g o K (flatDegree g o K i p),
        flatCodiff g o K (flatDegree g o K (i + 1 + 1) p)⟫ = 0 := by
      refine (inner_flatDeriv (i + 1) ?_ (flatDegree_flatDegree _ _)).symm.trans ?_
      · rw [flatDeriv_flatDegree, flatDegree_flatDegree]
      · rw [flatDeriv_flatDeriv]
        exact inner_zero_left (𝕜 := ℝ) (flatDegree g o K (i + 1 + 1) p)
    rw [eq_neg_of_add_eq_zero_right (hsum i), inner_neg_right, neg_eq_zero, inner_self_eq_zero]
      at horth
    exact horth
  refine ⟨hd j, ?_⟩
  match j with
  | 0 => exact (flatCodiff_flatDegree 0 p).trans (flatDegree_zero_flatCodiff hz)
  | i + 1 =>
    have h := hsum i
    rw [hd i, zero_add] at h
    exact h

/-- **Exactness makes `d + δ` injective.** -/
theorem eq_zero_of_flatOperator_eq_zero
    (h0 : ∀ p : (flatCharts g o K).sections,
      flatDegree g o K 0 p = p → flatDeriv g o K p = 0 → p = 0)
    (hex : ∀ (k : ℕ) (p : (flatCharts g o K).sections),
      flatDegree g o K (k + 1) p = p → flatDeriv g o K p = 0 → ∃ w, flatDeriv g o K w = p)
    (hz : flatOperator g o K p = 0) : p = 0 := by
  let _ := (flatCharts g o K).normedAddCommGroup volume
  let _ := (flatCharts g o K).innerProductSpace volume
  refine eq_zero_of_flatDegree fun j => ?_
  match j with
  | 0 =>
    exact h0 _ (flatDegree_flatDegree 0 p) (flatDeriv_eq_zero_and_flatCodiff_eq_zero hz 0).1
  | i + 1 =>
    obtain ⟨w, hw⟩ := hex i _ (flatDegree_flatDegree (i + 1) p)
      (flatDeriv_eq_zero_and_flatCodiff_eq_zero hz (i + 1)).1
    have key : ⟪flatDeriv g o K (flatDegree g o K i w), flatDegree g o K (i + 1) p⟫ = 0 := by
      refine (inner_flatDeriv i (flatDegree_flatDegree _ _) (flatDegree_flatDegree _ _)).trans ?_
      rw [(flatDeriv_eq_zero_and_flatCodiff_eq_zero hz i).2]
      exact inner_zero_right (𝕜 := ℝ) (flatDegree g o K i w : (flatCharts g o K).SmoothSection)
    rw [flatDeriv_flatDegree, hw, flatDegree_flatDegree] at key
    exact inner_self_eq_zero.1 key

end Manifold

end
