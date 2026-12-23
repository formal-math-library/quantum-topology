import Mathlib.Algebra.GroupWithZero.Indicator
import Mathlib.Algebra.Module.Submodule.Range
import Mathlib.RingTheory.TensorProduct.Maps
import Mathlib.Tactic.LinearCombination
import Canon.Soergel.FixedTensor

/-!
# Regular functions on unions of graphs of endomorphisms

Let `R = k[x_1, …, x_n]`. A degree-preserving algebra endomorphism `w` of `R` has a graph, on which
`f ⊗ g ∈ R ⊗ R` takes the value `f * w g`. For a set `I` of such endomorphisms the functions on
the union of the graphs are recorded here as the functions `w ↦ f * w g` supported on `I`.

* `Soergel.GraphBimodule.degreeEnd`: the monoid of degree-preserving endomorphisms.
* `Soergel.GraphBimodule.graphEval`, `graphSpan`: evaluation on the graphs in `I`, and its range.
* `Soergel.GraphBimodule.IsReflection`: an involution `σ` negating a root `α`, with
  `R = R^σ + α R^σ`.
* `Soergel.GraphBimodule.IsSplit`: the hypothesis under which `R ⊗_{R^σ}` the functions on `I`
  is the sum of the functions on `J = I ∪ σ I` and those on a `σ`-stable part `I'` of `I`.
-/

open TensorProduct MvPolynomial

noncomputable section

namespace Soergel.GraphBimodule

section

variable (k : Type) [CommRing k] (n : ℕ)

/-- The degree-preserving algebra endomorphisms of the polynomial ring. -/
def degreeEnd : Submonoid (MvPolynomial (Fin n) k →ₐ[k] MvPolynomial (Fin n) k) where
  carrier := {w | IsDegreePreserving w}
  one_mem' := fun _ _ hf => hf
  mul_mem' := fun {_ v} hu hv a f hf => hu a (v f) (hv a f hf)

variable {k n}

/-- Composition in `degreeEnd` is composition of maps. -/
theorem mul_apply (u v : degreeEnd k n) (f : MvPolynomial (Fin n) k) :
    (u * v).1 f = u.1 (v.1 f) :=
  rfl

/-- The value of `f ⊗ g` on the graph of `w` is `f * w g`. -/
def evalAt (w : degreeEnd k n) :
    MvPolynomial (Fin n) k ⊗[k] MvPolynomial (Fin n) k →ₐ[k] MvPolynomial (Fin n) k :=
  Algebra.TensorProduct.productMap (AlgHom.id k _) w.1

@[simp]
theorem evalAt_tmul (w : degreeEnd k n) (f g : MvPolynomial (Fin n) k) :
    evalAt w (f ⊗ₜ[k] g) = f * w.1 g := by
  simp [evalAt]

/-- Extension by zero from the set `I`. -/
def restrict (I : Set (degreeEnd k n)) :
    (degreeEnd k n → MvPolynomial (Fin n) k) →ₗ[k] (degreeEnd k n → MvPolynomial (Fin n) k) where
  toFun x := I.indicator x
  map_add' x y := Set.indicator_add' I x y
  map_smul' c x := Set.indicator_const_smul I c x

theorem restrict_of_mem {I : Set (degreeEnd k n)} {w : degreeEnd k n} (hw : w ∈ I)
    (x : degreeEnd k n → MvPolynomial (Fin n) k) : restrict I x w = x w :=
  Set.indicator_of_mem hw x

theorem restrict_of_notMem {I : Set (degreeEnd k n)} {w : degreeEnd k n} (hw : w ∉ I)
    (x : degreeEnd k n → MvPolynomial (Fin n) k) : restrict I x w = 0 :=
  Set.indicator_of_notMem hw x

/-- The value of an element of `R ⊗ R` on the graphs in `I`. -/
def graphEval (I : Set (degreeEnd k n)) :
    MvPolynomial (Fin n) k ⊗[k] MvPolynomial (Fin n) k →ₗ[k]
      (degreeEnd k n → MvPolynomial (Fin n) k) :=
  restrict I ∘ₗ LinearMap.pi fun w => (evalAt w).toLinearMap

theorem graphEval_of_mem {I : Set (degreeEnd k n)} {w : degreeEnd k n} (hw : w ∈ I)
    (t : MvPolynomial (Fin n) k ⊗[k] MvPolynomial (Fin n) k) : graphEval I t w = evalAt w t :=
  restrict_of_mem hw _

theorem graphEval_of_notMem {I : Set (degreeEnd k n)} {w : degreeEnd k n} (hw : w ∉ I)
    (t : MvPolynomial (Fin n) k ⊗[k] MvPolynomial (Fin n) k) : graphEval I t w = 0 :=
  restrict_of_notMem hw _

theorem graphEval_eq_zero_iff {I : Set (degreeEnd k n)}
    {t : MvPolynomial (Fin n) k ⊗[k] MvPolynomial (Fin n) k} :
    graphEval I t = 0 ↔ ∀ w ∈ I, evalAt w t = 0 := by
  refine ⟨fun h w hw => ?_, fun h => funext fun w => ?_⟩
  · rw [← graphEval_of_mem hw, h, Pi.zero_apply]
  · by_cases hw : w ∈ I
    · rw [graphEval_of_mem hw, h w hw, Pi.zero_apply]
    · rw [graphEval_of_notMem hw, Pi.zero_apply]

theorem restrict_graphEval {I I' : Set (degreeEnd k n)} (h : I' ⊆ I)
    (t : MvPolynomial (Fin n) k ⊗[k] MvPolynomial (Fin n) k) :
    restrict I' (graphEval I t) = graphEval I' t := by
  funext w
  by_cases hw : w ∈ I'
  · rw [restrict_of_mem hw, graphEval_of_mem (h hw), graphEval_of_mem hw]
  · rw [restrict_of_notMem hw, graphEval_of_notMem hw]

theorem graphEval_mul (I : Set (degreeEnd k n))
    (t t' : MvPolynomial (Fin n) k ⊗[k] MvPolynomial (Fin n) k) :
    graphEval I (t * t') = (fun w : degreeEnd k n => evalAt w t) * graphEval I t' := by
  funext w
  rw [Pi.mul_apply]
  by_cases hw : w ∈ I
  · rw [graphEval_of_mem hw, graphEval_of_mem hw, map_mul]
  · rw [graphEval_of_notMem hw, graphEval_of_notMem hw, mul_zero]

/-- The functions on the union of the graphs in `I`. -/
def graphSpan (I : Set (degreeEnd k n)) :
    Submodule k (degreeEnd k n → MvPolynomial (Fin n) k) :=
  LinearMap.range (graphEval I)

theorem apply_eq_zero_of_notMem {I : Set (degreeEnd k n)}
    {x : degreeEnd k n → MvPolynomial (Fin n) k} (hx : x ∈ graphSpan I) {w : degreeEnd k n}
    (hw : w ∉ I) : x w = 0 := by
  obtain ⟨t, rfl⟩ := hx
  exact graphEval_of_notMem hw t

theorem eq_zero_of_empty {x : degreeEnd k n → MvPolynomial (Fin n) k}
    (hx : x ∈ graphSpan (∅ : Set (degreeEnd k n))) : x = 0 :=
  funext fun _ => apply_eq_zero_of_notMem hx (Set.notMem_empty _)

theorem restrict_mem_graphSpan {I I' : Set (degreeEnd k n)} (h : I' ⊆ I)
    {x : degreeEnd k n → MvPolynomial (Fin n) k} (hx : x ∈ graphSpan I) :
    restrict I' x ∈ graphSpan I' := by
  obtain ⟨t, rfl⟩ := hx
  exact ⟨t, (restrict_graphEval h t).symm⟩

theorem mul_mem_graphSpan {I : Set (degreeEnd k n)}
    (t : MvPolynomial (Fin n) k ⊗[k] MvPolynomial (Fin n) k)
    {x : degreeEnd k n → MvPolynomial (Fin n) k} (hx : x ∈ graphSpan I) :
    (fun w : degreeEnd k n => evalAt w t) * x ∈ graphSpan I := by
  obtain ⟨t', rfl⟩ := hx
  exact ⟨t * t', graphEval_mul I t t'⟩

/-- A linear map on `R ⊗ R` that kills whatever vanishes on the graphs in `I`, as a linear map
on the functions on their union. -/
def graphLift {V : Type*} [AddCommGroup V] [Module k V] (I : Set (degreeEnd k n))
    (F : MvPolynomial (Fin n) k ⊗[k] MvPolynomial (Fin n) k →ₗ[k] V)
    (hF : ∀ t, graphEval I t = 0 → F t = 0) : graphSpan I →ₗ[k] V :=
  (LinearMap.ker (graphEval I)).liftQ F (fun t ht => hF t ht) ∘ₗ
    (graphEval I).quotKerEquivRange.symm.toLinearMap

@[simp]
theorem graphLift_apply {V : Type*} [AddCommGroup V] [Module k V] (I : Set (degreeEnd k n))
    (F : MvPolynomial (Fin n) k ⊗[k] MvPolynomial (Fin n) k →ₗ[k] V)
    (hF : ∀ t, graphEval I t = 0 → F t = 0)
    (t : MvPolynomial (Fin n) k ⊗[k] MvPolynomial (Fin n) k) :
    graphLift I F hF ⟨graphEval I t, ⟨t, rfl⟩⟩ = F t := by
  have h : (graphEval I).quotKerEquivRange.symm ⟨graphEval I t, ⟨t, rfl⟩⟩ =
      Submodule.Quotient.mk t :=
    (graphEval I).quotKerEquivRange.symm_apply_eq.mpr rfl
  exact (congrArg ((LinearMap.ker (graphEval I)).liftQ F fun t ht => hF t ht) h).trans
    (Submodule.liftQ_apply _ F t)

/-- The functions all of whose values are homogeneous of degree `a`. -/
def homPiece (a : ℤ) : Submodule k (degreeEnd k n → MvPolynomial (Fin n) k) :=
  Submodule.pi Set.univ fun _ => polyPiece k n a

theorem mem_homPiece {a : ℤ} {x : degreeEnd k n → MvPolynomial (Fin n) k} :
    x ∈ homPiece a ↔ ∀ w, x w ∈ polyPiece k n a := by
  simp [homPiece]

theorem evalAt_mem_polyPiece (w : degreeEnd k n) {a : ℤ}
    {t : MvPolynomial (Fin n) k ⊗[k] MvPolynomial (Fin n) k}
    (ht : t ∈ Internal.tensorPiece (polyPiece k n) (polyPiece k n) a) :
    evalAt w t ∈ polyPiece k n a := by
  induction ht using Submodule.span_induction with
  | mem t ht =>
    obtain ⟨p, f, g, hf, hg, rfl⟩ := ht
    rw [evalAt_tmul]
    have := mul_mem_polyPiece k n p (a - p) f _ hf (w.2 _ g hg)
    rwa [add_sub_cancel] at this
  | zero => simp
  | add x y _ _ hx hy => rw [map_add]; exact add_mem hx hy
  | smul c x _ hx => rw [map_smul]; exact Submodule.smul_mem _ c hx

theorem graphEval_mem_homPiece (I : Set (degreeEnd k n)) {a : ℤ}
    {t : MvPolynomial (Fin n) k ⊗[k] MvPolynomial (Fin n) k}
    (ht : t ∈ Internal.tensorPiece (polyPiece k n) (polyPiece k n) a) :
    graphEval I t ∈ homPiece a := by
  rw [mem_homPiece]
  intro w
  by_cases hw : w ∈ I
  · rw [graphEval_of_mem hw]
    exact evalAt_mem_polyPiece w ht
  · rw [graphEval_of_notMem hw]
    exact zero_mem _

theorem evalAt_proj (w : degreeEnd k n) (a : ℤ)
    (t : MvPolynomial (Fin n) k ⊗[k] MvPolynomial (Fin n) k) :
    evalAt w (Internal.proj (Internal.tensorPiece (polyPiece k n) (polyPiece k n))
        (Internal.isInternal_tensorPiece _ _ (isInternal_polyPiece k n) (isInternal_polyPiece k n))
        a t) =
      Internal.proj (polyPiece k n) (isInternal_polyPiece k n) a (evalAt w t) := by
  have hP := Internal.isInternal_tensorPiece (polyPiece k n) (polyPiece k n)
    (isInternal_polyPiece k n) (isInternal_polyPiece k n)
  have h : (evalAt w).toLinearMap ∘ₗ Internal.proj _ hP a =
      Internal.proj _ (isInternal_polyPiece k n) a ∘ₗ (evalAt w).toLinearMap := by
    refine Internal.ext_of_isInternal _ hP fun c v hv => ?_
    simp only [LinearMap.coe_comp, Function.comp_apply, AlgHom.toLinearMap_apply]
    by_cases hac : a = c
    · subst hac
      rw [Internal.proj_of_mem _ hP hv, Internal.proj_of_mem _ _ (evalAt_mem_polyPiece w hv)]
    · rw [Internal.proj_of_mem_ne _ hP hac hv,
        Internal.proj_of_mem_ne _ _ hac (evalAt_mem_polyPiece w hv), map_zero]
  exact LinearMap.congr_fun h t

/-- A homogeneous function on the graphs in `I` comes from a homogeneous element of `R ⊗ R`. -/
theorem exists_homogeneous {I : Set (degreeEnd k n)} {a : ℤ}
    {x : degreeEnd k n → MvPolynomial (Fin n) k} (hx : x ∈ graphSpan I) (hxa : x ∈ homPiece a) :
    ∃ t ∈ Internal.tensorPiece (polyPiece k n) (polyPiece k n) a, graphEval I t = x := by
  obtain ⟨t, rfl⟩ := hx
  refine ⟨_, Internal.proj_mem _
    (Internal.isInternal_tensorPiece _ _ (isInternal_polyPiece k n) (isInternal_polyPiece k n))
    a t, funext fun w => ?_⟩
  by_cases hw : w ∈ I
  · have h := mem_homPiece.mp hxa w
    rw [graphEval_of_mem hw] at h ⊢
    rw [evalAt_proj, Internal.proj_of_mem _ _ h, graphEval_of_mem hw]
  · rw [graphEval_of_notMem hw, graphEval_of_notMem hw]

/-- The subalgebra `R^σ ⊗ R` of `R ⊗ R`. -/
def fixedTensors (σ : degreeEnd k n) :
    Subalgebra k (MvPolynomial (Fin n) k ⊗[k] MvPolynomial (Fin n) k) :=
  (Algebra.TensorProduct.map (fixedPoly σ.1).val
    (AlgHom.id k (MvPolynomial (Fin n) k))).range

theorem tmul_mem_fixedTensors {σ : degreeEnd k n} {u : MvPolynomial (Fin n) k}
    (hu : σ.1 u = u) (g : MvPolynomial (Fin n) k) : u ⊗ₜ[k] g ∈ fixedTensors σ :=
  ⟨⟨u, mem_fixedPoly.mpr hu⟩ ⊗ₜ[k] g, rfl⟩

/-- Induction on an element of `R^σ ⊗ R`. -/
theorem fixedTensors_induction {σ : degreeEnd k n}
    {motive : MvPolynomial (Fin n) k ⊗[k] MvPolynomial (Fin n) k → Prop}
    (zero : motive 0) (tmul : ∀ u g, σ.1 u = u → motive (u ⊗ₜ[k] g))
    (add : ∀ s t, motive s → motive t → motive (s + t))
    {t : MvPolynomial (Fin n) k ⊗[k] MvPolynomial (Fin n) k} (ht : t ∈ fixedTensors σ) :
    motive t := by
  obtain ⟨s, rfl⟩ := ht
  induction s using TensorProduct.induction_on with
  | zero => rw [map_zero]; exact zero
  | tmul u g => exact tmul u.1 g u.2
  | add x y hx hy => rw [map_add]; exact add _ _ hx hy

theorem evalAt_mul_of_mem_fixedTensors (σ w : degreeEnd k n)
    {t : MvPolynomial (Fin n) k ⊗[k] MvPolynomial (Fin n) k} (ht : t ∈ fixedTensors σ) :
    evalAt (σ * w) t = σ.1 (evalAt w t) := by
  refine fixedTensors_induction (motive := fun t => evalAt (σ * w) t = σ.1 (evalAt w t))
    (by simp) (fun u g hu => ?_) (fun x y hx hy => by simp [hx, hy]) ht
  rw [evalAt_tmul, evalAt_tmul, map_mul, hu, mul_apply]

end

variable {k : Type} [Field k] {n : ℕ}

/-- `σ` is an involution negating the root `α`, of degree two, and `R = R^σ + α R^σ`. -/
structure IsReflection (σ : degreeEnd k n) (α : MvPolynomial (Fin n) k) : Prop where
  mul_self : σ * σ = 1
  map_root : σ.1 α = -α
  root_ne_zero : α ≠ 0
  root_mem : α ∈ polyPiece k n 2
  exists_decomp : ∀ f, ∃ u v, σ.1 u = u ∧ σ.1 v = v ∧ f = u + α * v

namespace IsReflection

variable {σ : degreeEnd k n} {α : MvPolynomial (Fin n) k} (hσ : IsReflection σ α)

include hσ

theorem mul_mul_self (w : degreeEnd k n) : σ * (σ * w) = w := by
  rw [← mul_assoc, hσ.mul_self, one_mul]

variable [CharZero k]

theorem two_root_ne_zero : 2 * α ≠ 0 := by
  refine mul_ne_zero ?_ hσ.root_ne_zero
  rw [show (2 : MvPolynomial (Fin n) k) = C 2 from (map_ofNat C 2).symm]
  exact C_eq_zero.not.mpr two_ne_zero

/-- The two parts of an element vanishing on a stable set vanish on it. -/
theorem eq_zero_of_stable {J : Set (degreeEnd k n)} (hJ : ∀ w ∈ J, σ * w ∈ J)
    {t₀ t₁ : MvPolynomial (Fin n) k ⊗[k] MvPolynomial (Fin n) k} (h₀ : t₀ ∈ fixedTensors σ)
    (h₁ : t₁ ∈ fixedTensors σ) (h : graphEval J (t₀ + (α ⊗ₜ[k] 1) * t₁) = 0) :
    graphEval J t₀ = 0 ∧ graphEval J t₁ = 0 := by
  rw [graphEval_eq_zero_iff] at h ⊢
  rw [graphEval_eq_zero_iff]
  have key : ∀ w ∈ J, evalAt w t₀ = 0 ∧ evalAt w t₁ = 0 := by
    intro w hw
    have e₁ := h w hw
    have e₂ := congrArg σ.1 (h (σ * w) (hJ w hw))
    simp only [map_add, map_mul, map_zero, evalAt_tmul, map_one, mul_one, hσ.map_root,
      ← evalAt_mul_of_mem_fixedTensors σ _ h₀, ← evalAt_mul_of_mem_fixedTensors σ _ h₁,
      hσ.mul_mul_self] at e₁ e₂
    have e₃ : (2 * α) * evalAt w t₁ = 0 := by linear_combination e₁ - e₂
    have h₁' := (mul_eq_zero.mp e₃).resolve_left hσ.two_root_ne_zero
    exact ⟨by rwa [h₁', mul_zero, add_zero] at e₁, h₁'⟩
  exact ⟨fun w hw => (key w hw).1, fun w hw => (key w hw).2⟩

end IsReflection

/-- `I'` is a `σ`-stable part of `I`, `J = I ∪ σ I`, and the element `α ⊗ 1 + τ`, for some `τ`
in `R^σ ⊗ R` of degree two, vanishes on the graphs in `I` outside `I'`. -/
structure IsSplit (σ : degreeEnd k n) (α : MvPolynomial (Fin n) k)
    (I J I' : Set (degreeEnd k n)) : Prop where
  subset_union : I ⊆ J
  union_cover : ∀ w ∈ J, w ∈ I ∨ σ * w ∈ I
  union_stable : ∀ w ∈ J, σ * w ∈ J
  inter_subset : I' ⊆ I
  inter_stable : ∀ w ∈ I', σ * w ∈ I'
  exists_twist : ∃ τ ∈ fixedTensors σ,
    τ ∈ Internal.tensorPiece (polyPiece k n) (polyPiece k n) 2 ∧
      ∀ w ∈ I, w ∉ I' → α + evalAt w τ = 0

/-- A stable set splits into two copies of itself. -/
theorem IsSplit.of_stable {σ : degreeEnd k n} {α : MvPolynomial (Fin n) k}
    {I : Set (degreeEnd k n)} (h : ∀ w ∈ I, σ * w ∈ I) : IsSplit σ α I I I where
  subset_union := subset_rfl
  union_cover _ hw := Or.inl hw
  union_stable := h
  inter_subset := subset_rfl
  inter_stable := h
  exists_twist := ⟨0, zero_mem _, zero_mem _, fun _ hw hw' => absurd hw hw'⟩

end Soergel.GraphBimodule
