import Canon.Lemmas.FurtherTheory.CohFT.HomogeneousUnit
import Canon.Lemmas.StableMappingClass.Recon.Givental.Forget
import Canon.Lemmas.StableMappingClass.Recon.Semisimple.Induction

/-!
# The defect of homogeneity

The defect of homogeneity of a cohomological field theory is half the degree of its classes, plus
their derivative along the Euler field, minus the expression with the weights.  Each of the three
terms obeys the gluing laws linearised at the theory, so the defect does.

## Main definitions

* `Supplements.CohFT.IsVariation F E`: the classes `E` obey the linearised gluing laws.
* `Supplements.CohFT.insertion F r`: the derivative along `r`.
* `Supplements.CohFT.eulerDefect F μ δ r`: the defect.

## Main results

* `Supplements.CohFT.isVariation_eulerDefect`: the defect is a variation.
* `Supplements.CohFT.eulerDefect_snoc_unit`: a point with the unit may be forgotten.
-/

open DirectSum AlgebraicTopology ModuliIntersectionData StableMappingClass.Moduli
open StableMappingClass StableMappingClass.Recon

noncomputable section

namespace Supplements.CohFT

/-- Half the degree obeys the rule of Leibniz. -/
theorem halfDegree_mul {X : Type 1} [TopologicalSpace X] (x y : ComplexCohomology X) :
    ComplexCohomology.halfDegree X (x * y) =
      ComplexCohomology.halfDegree X x * y + x * ComplexCohomology.halfDegree X y := by
  have hof : ∀ (k : ℕ) (a : singularCohomologyB ℂ X ℂ k),
      ComplexCohomology.halfDegree X (DirectSum.of (singularCohomologyB ℂ X ℂ) k a) =
        ((k : ℂ) / 2) • DirectSum.of (singularCohomologyB ℂ X ℂ) k a := fun k a => by
    rw [ComplexCohomology.halfDegree, ← DirectSum.lof_eq_of ℂ, DirectSum.toModule_lof]
    rfl
  induction x using DirectSum.induction_on with
  | zero => simp
  | add a b ha hb => simp only [add_mul, map_add, ha, hb]; abel
  | of k a =>
    induction y using DirectSum.induction_on with
    | zero => simp
    | add u w hu hw => simp only [mul_add, map_add, hu, hw]; abel
    | of l b =>
      rw [DirectSum.of_mul_of, hof, hof, hof, smul_mul_assoc, mul_smul_comm, DirectSum.of_mul_of,
        ← add_smul]
      congr 1
      push_cast
      ring

/-- A sum of classes in the first factor. -/
theorem pairClass_sum_left {X Y : Type 1} [TopologicalSpace X] [TopologicalSpace Y] {ι : Type*}
    (s : Finset ι) (a : ι → ComplexCohomology X) (b : ComplexCohomology Y) :
    pairClass (∑ i ∈ s, a i) b = ∑ i ∈ s, pairClass (a i) b := by
  rw [pairClass, map_sum, Finset.sum_mul]
  rfl

/-- A sum of classes in the second factor. -/
theorem pairClass_sum_right {X Y : Type 1} [TopologicalSpace X] [TopologicalSpace Y] {ι : Type*}
    (s : Finset ι) (a : ComplexCohomology X) (b : ι → ComplexCohomology Y) :
    pairClass a (∑ i ∈ s, b i) = ∑ i ∈ s, pairClass a (b i) := by
  rw [pairClass, map_sum, Finset.mul_sum]
  rfl

/-- Exchanging the last two entries. -/
theorem snoc_snoc_comp_swap {α : Type*} {n : ℕ} (u : Fin n → α) (x y : α) :
    (Fin.snoc (Fin.snoc u x : Fin (n + 1) → α) y : Fin (n + 2) → α) ∘
        Equiv.swap (Fin.last n).castSucc (Fin.last (n + 1)) =
      Fin.snoc (Fin.snoc u y : Fin (n + 1) → α) x := by
  funext j
  refine Fin.lastCases ?_ (fun i => ?_) j
  · simp
  · refine Fin.lastCases ?_ (fun k => ?_) i
    · simp
    · rw [Function.comp_apply, Equiv.swap_apply_of_ne_of_ne] <;>
        simp [Fin.ext_iff] <;> omega

/-- The last entry moved to the place `p`. -/
theorem snoc_comp_cycleIcc {α : Type*} {n : ℕ} (p : Fin (n + 1)) (v : Fin n → α) (r : α) :
    (Fin.snoc v r : Fin (n + 1) → α) ∘ ⇑(Fin.cycleIcc p (Fin.last n))⁻¹ =
      (p.insertNth r v : Fin (n + 1) → α) := by
  have h : ∀ j, (Fin.snoc v r : Fin (n + 1) → α) j =
      (p.insertNth r v : Fin (n + 1) → α) (Fin.cycleIcc p (Fin.last n) j) := fun j => by
    refine Fin.lastCases ?_ (fun k => ?_) j
    · rw [Fin.cycleIcc_of_last (Fin.le_last p)]
      simp
    · have := congrFun (Fin.cycleIcc_comp_succAbove p (Fin.last n) (Fin.le_last p)) k
      rw [Function.comp_apply, Fin.succAbove_last] at this
      rw [this]
      simp
  funext j
  exact (h _).trans (congrArg _ (Equiv.apply_symm_apply _ j))

variable {M : ModuliIntersectionData.{1}} {V : Type} [AddCommGroup V] [Module ℂ V]
  [FiniteDimensional ℂ V] (F : UnitalCohFT M V) {g n g₁ n₁ g₂ n₂ : ℕ}

/-- The class with one more vector on a separating node, the new point on the first curve. -/
theorem pullback_glueSepLeft_omega (h : g₁ + g₂ = g) (h' : n₁ + n₂ = n)
    (h₁ : 2 < 2 * g₁ + (n₁ + 2)) (h₂ : 2 < 2 * g₂ + (n₂ + 1)) {m : ℕ}
    (b : Module.Basis (Fin m) ℂ V) (v : Fin n → V) (r : V) :
    ComplexCohomology.pullback (glueSepLeft M h h') (F.omega g (n + 1) (Fin.snoc v r)) =
      ∑ i, pairClass
        (F.omega g₁ (n₁ + 2)
          (Fin.snoc (Fin.snoc (fun a => v (Fin.cast h' (Fin.castAdd n₂ a))) (b i)) r))
        (F.omega g₂ (n₂ + 1) (Fin.snoc (fun a => v (Fin.cast h' (Fin.natAdd n₁ a)))
          (F.pairing.dualBasis F.pairing_nondegenerate b i))) := by
  subst h'
  rw [glueSepLeft, ← singularCohomologyRingMap_map, ← singularCohomologyRingMap_map,
    F.omega_relabel (by omega), F.omega_glueSep h (by omega) h₁ h₂ b, map_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  refine (pullback_prodMap_pairClass _ _ _ _).trans ?_
  rw [F.omega_relabel h₁, snoc_comp_cycleIcc]
  refine congrArg₂ pairClass (congrArg (F.omega g₁ (n₁ + 2)) ?_)
    ((DFunLike.congr_fun (singularCohomologyRingMap_id ℂ) _).trans
      (congrArg (F.omega g₂ (n₂ + 1)) ?_))
  · rw [← snoc_snoc_comp_swap]
    refine congrArg (fun w => (Fin.snoc w (b i) : Fin (n₁ + 2) → V) ∘ _) ?_
    funext a
    refine Fin.lastCases ?_ (fun k => ?_) a
    · rw [Fin.snoc_last]
      exact Fin.insertNth_apply_same _ _ _
    · rw [Fin.snoc_castSucc]
      have e : (Fin.cast (by omega : n₁ + 1 + n₂ = n₁ + n₂ + 1)
          (Fin.castAdd n₂ k.castSucc) : Fin (n₁ + n₂ + 1)) =
            (⟨n₁, by omega⟩ : Fin (n₁ + n₂ + 1)).succAbove (Fin.castAdd n₂ k) := by
        rw [Fin.succAbove_of_castSucc_lt _ _ (by simp [Fin.lt_def])]
        rfl
      rw [e, Fin.insertNth_apply_succAbove]
      rfl
  · refine congrArg (fun w : Fin n₂ → V => (Fin.snoc w _ : Fin (n₂ + 1) → V)) (funext fun k => ?_)
    have e : (Fin.cast (by omega : n₁ + 1 + n₂ = n₁ + n₂ + 1)
        (Fin.natAdd (n₁ + 1) k) : Fin (n₁ + n₂ + 1)) =
          (⟨n₁, by omega⟩ : Fin (n₁ + n₂ + 1)).succAbove (Fin.natAdd n₁ k) := by
      rw [Fin.succAbove_of_le_castSucc _ _ (by simp [Fin.le_def])]
      exact Fin.ext (by simp; omega)
    rw [e, Fin.insertNth_apply_succAbove]
    rfl

/-- The class with one more vector on a separating node, the new point on the second curve. -/
theorem pullback_glueSepRight_omega (h : g₁ + g₂ = g) (h' : n₁ + n₂ = n)
    (h₁ : 2 < 2 * g₁ + (n₁ + 1)) (h₂ : 2 < 2 * g₂ + (n₂ + 2)) {m : ℕ}
    (b : Module.Basis (Fin m) ℂ V) (v : Fin n → V) (r : V) :
    ComplexCohomology.pullback (glueSepRight M h h') (F.omega g (n + 1) (Fin.snoc v r)) =
      ∑ i, pairClass
        (F.omega g₁ (n₁ + 1) (Fin.snoc (fun a => v (Fin.cast h' (Fin.castAdd n₂ a))) (b i)))
        (F.omega g₂ (n₂ + 2) (Fin.snoc (Fin.snoc (fun a => v (Fin.cast h' (Fin.natAdd n₁ a)))
          (F.pairing.dualBasis F.pairing_nondegenerate b i)) r)) := by
  subst h'
  rw [glueSepRight, ← singularCohomologyRingMap_map, F.omega_glueSep h (by omega) h₁ h₂ b, map_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  refine (pullback_prodMap_pairClass _ _ _ _).trans ?_
  rw [F.omega_relabel h₂]
  refine congrArg₂ pairClass ((DFunLike.congr_fun (singularCohomologyRingMap_id ℂ) _).trans
    (congrArg (F.omega g₁ (n₁ + 1)) ?_)) (congrArg (F.omega g₂ (n₂ + 2)) ?_)
  · refine congrArg (fun w : Fin n₁ → V => (Fin.snoc w _ : Fin (n₁ + 1) → V)) (funext fun k => ?_)
    exact Fin.snoc_castSucc (α := fun _ => V) r v (Fin.castAdd n₂ k)
  · rw [← snoc_snoc_comp_swap]
    refine congrArg (fun w : Fin (n₂ + 1) → V => (Fin.snoc w _ : Fin (n₂ + 2) → V) ∘ _) ?_
    funext a
    refine Fin.lastCases ?_ (fun k => ?_) a
    · rw [Fin.snoc_last]
      exact Fin.snoc_last (α := fun _ => V) r v
    · rw [Fin.snoc_castSucc]
      exact Fin.snoc_castSucc (α := fun _ => V) r v (Fin.natAdd n₁ k)

/-- The class with one more vector on a non-separating node. -/
theorem pullback_glueNonsepNew_omega {g' : ℕ} (h : g' + 1 = g) (h₁ : 2 < 2 * g' + (n + 3)) {m : ℕ}
    (b : Module.Basis (Fin m) ℂ V) (v : Fin n → V) (r : V) :
    ComplexCohomology.pullback (glueNonsepNew M h) (F.omega g (n + 1) (Fin.snoc v r)) =
      ∑ i, F.omega g' (n + 3) (Fin.snoc (Fin.snoc (Fin.snoc v (b i))
        (F.pairing.dualBasis F.pairing_nondegenerate b i)) r) := by
  rw [glueNonsepNew, ← singularCohomologyRingMap_map, F.omega_glueNonsep h h₁ b, map_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [F.omega_relabel h₁]
  refine congrArg (F.omega g' (n + 3)) ?_
  set x := b i
  set y := F.pairing.dualBasis F.pairing_nondegenerate b i
  have e := snoc_comp_cycleIcc (Fin.last n).castSucc.castSucc
    (Fin.snoc (Fin.snoc v x : Fin (n + 1) → V) y : Fin (n + 2) → V) r
  have e' : (Fin.last n).castSucc.castSucc.insertNth r
      (Fin.snoc (Fin.snoc v x : Fin (n + 1) → V) y : Fin (n + 2) → V) =
        (Fin.snoc (Fin.snoc (Fin.snoc v r : Fin (n + 1) → V) x : Fin (n + 2) → V) y :
          Fin (n + 3) → V) := by
    refine Fin.insertNth_eq_iff.2 ⟨by simp, funext fun j => ?_⟩
    refine Fin.lastCases ?_ (fun k => Fin.lastCases ?_ (fun l => ?_) k) j
    · rw [Fin.snoc_last, Fin.removeNth_apply,
        Fin.succAbove_of_le_castSucc _ _ (Fin.castSucc_le_castSucc_iff.2 (Fin.le_last _))]
      exact (Fin.snoc_last (α := fun _ => V) _ _).symm
    · rw [Fin.snoc_castSucc, Fin.snoc_last, Fin.removeNth_apply,
        Fin.succAbove_of_le_castSucc _ _ (by simp), ← Fin.castSucc_succ,
        Fin.snoc_castSucc]
      exact (Fin.snoc_last (α := fun _ => V) _ _).symm
    · rw [Fin.snoc_castSucc, Fin.snoc_castSucc, Fin.removeNth_apply,
        Fin.succAbove_of_castSucc_lt _ _ (by simp [Fin.lt_def]), Fin.snoc_castSucc,
        Fin.snoc_castSucc, Fin.snoc_castSucc]
  rw [← e', ← e]
  funext j
  exact congrArg _ (Equiv.symm_apply_apply _ j)

/-- An operator of weight `δ` for the pairing multiplies the inverse of the pairing by `δ`. -/
theorem sum_operator_dualBasis {V : Type*} [AddCommGroup V] [Module ℂ V] {W : Type*}
    [AddCommGroup W] [Module ℂ W] {η : LinearMap.BilinForm ℂ V} (hη : η.Nondegenerate)
    {μ : Module.End ℂ V} {δ : ℂ}
    (hμ : ∀ x y, η (μ x) y + η x (μ y) = δ * η x y) {m : ℕ} (b : Module.Basis (Fin m) ℂ V)
    (B : V →ₗ[ℂ] V →ₗ[ℂ] W) :
    ∑ i, (B (μ (b i)) (η.dualBasis hη b i) + B (b i) (μ (η.dualBasis hη b i))) =
      δ • ∑ i, B (b i) (η.dualBasis hη b i) := by
  set b' := η.dualBasis hη b with hb'
  have h1 : ∀ x, x = ∑ j, η (b' j) x • b j := fun x => by
    conv_lhs => rw [← b.sum_repr x]
    refine Finset.sum_congr rfl fun j _ => congrArg (· • b j) ?_
    conv_rhs => rw [← b.sum_repr x]
    simp only [map_sum, map_smul, hb', LinearMap.BilinForm.apply_dualBasis_left, smul_eq_mul,
      mul_ite, mul_one, mul_zero, Finset.sum_ite_eq', Finset.mem_univ, if_true]
  have h2 : ∀ x, x = ∑ i, η x (b i) • b' i := fun x => by
    conv_lhs => rw [← b'.sum_repr x]
    exact Finset.sum_congr rfl fun i _ => by rw [hb', LinearMap.BilinForm.dualBasis_repr_apply]
  have e1 : ∀ i, B (μ (b i)) (b' i) = ∑ j, η (b' j) (μ (b i)) • B (b j) (b' i) := fun i => by
    conv_lhs => rw [h1 (μ (b i))]
    simp
  have e2 : ∀ j, B (b j) (μ (b' j)) = ∑ i, η (μ (b' j)) (b i) • B (b j) (b' i) := fun j => by
    conv_lhs => rw [h2 (μ (b' j))]
    simp
  simp only [e1, e2, Finset.sum_add_distrib]
  rw [Finset.sum_comm, ← Finset.sum_add_distrib, Finset.smul_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [← Finset.sum_add_distrib, Finset.sum_eq_single j]
  · rw [← add_smul, add_comm, hμ, hb', LinearMap.BilinForm.apply_dualBasis_left, if_pos rfl,
      mul_one]
  · intro i _ hi
    rw [← add_smul, add_comm, hμ, hb', LinearMap.BilinForm.apply_dualBasis_left, if_neg hi,
      mul_zero, zero_smul]
  · exact fun h => absurd (Finset.mem_univ _) h

/-- The push-forward along the map forgetting the last point. -/
def forgetPush (M : ModuliIntersectionData.{1}) (g n : ℕ) :
    ComplexCohomology (M.space g (n + 1)) →ₗ[ℂ] ComplexCohomology (M.space g n) :=
  if h : 2 < 2 * g + n then pushMap (M.forget h) (M.integral g (n + 1)) (M.integral g n) else 0

/-- It gives push-forwards. -/
theorem isForgetMap_forgetPush (hM : M.IsDeligneMumford) (h : 2 < 2 * g + n) :
    IsForgetMap M h (forgetPush M g n) := fun x => by
  rw [forgetPush, dif_pos h]
  exact isPushforward_pushMap (exists_isForgetMap (intersectionFacts_of_isDeligneMumford hM)
    (fun _ _ h _ => exists_isPushforward_space hM h _ _ _) h) x

/-- The derivative along a vector `r`: the classes with `r` at one more point, pushed forward. -/
def insertion (r : V) : MultilinearClasses M V := fun g n =>
  (forgetPush M g n).compMultilinearMap
    ((LinearMap.applyₗ r).compMultilinearMap (F.omega g (n + 1)).curryRight)

/-- Its values. -/
theorem insertion_apply (r : V) (g n : ℕ) (v : Fin n → V) :
    insertion F r g n v = forgetPush M g n (F.omega g (n + 1) (Fin.snoc v r)) :=
  rfl

/-- The classes `(g - 1)δ Ω(v) + ∑ Ω(…, μ v_i, …)`. -/
def weightClasses (μ : Module.End ℂ V) (δ : ℂ) : MultilinearClasses M V := fun g n =>
  (((g : ℂ) - 1) * δ) • F.omega g n +
    ∑ i, (F.omega g n).compLinearMap (Function.update (fun _ => LinearMap.id) i μ)

/-- Their values. -/
theorem weightClasses_apply (μ : Module.End ℂ V) (δ : ℂ) (g n : ℕ) (v : Fin n → V) :
    weightClasses F μ δ g n v = (((g : ℂ) - 1) * δ) • F.omega g n v +
      ∑ i, F.omega g n (Function.update v i (μ (v i))) := by
  rw [weightClasses, _root_.add_apply, _root_.smul_apply, _root_.sum_apply]
  refine congrArg _ (Finset.sum_congr rfl fun i _ => ?_)
  rw [MultilinearMap.compLinearMap_apply]
  refine congrArg _ (funext fun j => ?_)
  by_cases h : j = i
  · subst h; simp
  · simp [Function.update_of_ne h]

/-- The gluing laws linearised at the classes of a theory. -/
structure IsVariation (E : MultilinearClasses M V) : Prop where
  /-- Natural in the labels. -/
  relabel : ∀ g n, 2 < 2 * g + n → ∀ (σ : Equiv.Perm (Fin n)) (v : Fin n → V),
    ComplexCohomology.pullback (M.relabel σ).hom (E g n v) = E g n (v ∘ σ)
  /-- The law of the separating gluing. -/
  glueSep : ∀ g n g₁ n₁ g₂ n₂ (h : g₁ + g₂ = g) (h' : n₁ + n₂ = n),
    2 < 2 * g₁ + (n₁ + 1) → 2 < 2 * g₂ + (n₂ + 1) →
    ∀ (m : ℕ) (b : Module.Basis (Fin m) ℂ V) (v : Fin n → V),
    ComplexCohomology.pullback (M.glueSep h h').hom (E g n v) =
      ∑ i, (pairClass
          (E g₁ (n₁ + 1) (Fin.snoc (fun a => v (Fin.cast h' (Fin.castAdd n₂ a))) (b i)))
          (F.omega g₂ (n₂ + 1) (Fin.snoc (fun a => v (Fin.cast h' (Fin.natAdd n₁ a)))
            (F.pairing.dualBasis F.pairing_nondegenerate b i))) +
        pairClass
          (F.omega g₁ (n₁ + 1) (Fin.snoc (fun a => v (Fin.cast h' (Fin.castAdd n₂ a))) (b i)))
          (E g₂ (n₂ + 1) (Fin.snoc (fun a => v (Fin.cast h' (Fin.natAdd n₁ a)))
            (F.pairing.dualBasis F.pairing_nondegenerate b i))))
  /-- The law of the non-separating gluing. -/
  glueNonsep : ∀ g g' n (h : g' + 1 = g), 2 < 2 * g' + (n + 2) →
    ∀ (m : ℕ) (b : Module.Basis (Fin m) ℂ V) (v : Fin n → V),
    ComplexCohomology.pullback (M.glueNonsep h).hom (E g n v) =
      ∑ i, E g' (n + 2)
        (Fin.snoc (Fin.snoc v (b i)) (F.pairing.dualBasis F.pairing_nondegenerate b i))

variable {F}

/-- Variations may be added. -/
theorem IsVariation.add {E E' : MultilinearClasses M V} (hE : IsVariation F E)
    (hE' : IsVariation F E') : IsVariation F (E + E') where
  relabel g n h σ v := by
    simp only [Pi.add_apply, _root_.add_apply, map_add, hE.relabel g n h, hE'.relabel g n h]
  glueSep g n g₁ n₁ g₂ n₂ h h' h₁ h₂ m b v := by
    simp only [Pi.add_apply, _root_.add_apply, map_add, hE.glueSep g n g₁ n₁ g₂ n₂ h h' h₁ h₂ m b,
      hE'.glueSep g n g₁ n₁ g₂ n₂ h h' h₁ h₂ m b, pairClass_add_left, pairClass_add_right,
      ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun i _ => by abel
  glueNonsep g g' n h h₁ m b v := by
    simp only [Pi.add_apply, _root_.add_apply, map_add, hE.glueNonsep g g' n h h₁ m b,
      hE'.glueNonsep g g' n h h₁ m b, ← Finset.sum_add_distrib]

/-- The negative of a variation is one. -/
theorem IsVariation.neg {E : MultilinearClasses M V} (hE : IsVariation F E) :
    IsVariation F (-E) where
  relabel g n h σ v := by
    simp only [Pi.neg_apply, _root_.neg_apply, map_neg, hE.relabel g n h]
  glueSep g n g₁ n₁ g₂ n₂ h h' h₁ h₂ m b v := by
    simp only [Pi.neg_apply, _root_.neg_apply, map_neg, hE.glueSep g n g₁ n₁ g₂ n₂ h h' h₁ h₂ m b,
      ← Finset.sum_neg_distrib, neg_add, pairClass, neg_mul, mul_neg]
  glueNonsep g g' n h h₁ m b v := by
    simp only [Pi.neg_apply, _root_.neg_apply, map_neg, hE.glueNonsep g g' n h h₁ m b,
      ← Finset.sum_neg_distrib]

variable (F)

/-- Half the degree of the classes is a variation. -/
theorem isVariation_halfDegree : IsVariation F fun g n =>
    (ComplexCohomology.halfDegree (M.space g n)).compMultilinearMap (F.omega g n) where
  relabel g n h σ v := by
    simp only [LinearMap.compMultilinearMap_apply]
    rw [← FurtherTheory.CohFT.halfDegree_pullback, F.omega_relabel h]
  glueSep g n g₁ n₁ g₂ n₂ h h' h₁ h₂ m b v := by
    simp only [LinearMap.compMultilinearMap_apply]
    rw [← FurtherTheory.CohFT.halfDegree_pullback, F.omega_glueSep h h' h₁ h₂ b, map_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [halfDegree_mul, FurtherTheory.CohFT.halfDegree_pullback,
      FurtherTheory.CohFT.halfDegree_pullback]
    rfl
  glueNonsep g g' n h h₁ m b v := by
    simp only [LinearMap.compMultilinearMap_apply]
    rw [← FurtherTheory.CohFT.halfDegree_pullback, F.omega_glueNonsep h h₁ b, map_sum]

/-- **The derivative along a vector is a variation**: push-forward by forgetting a point commutes
with gluing. -/
theorem isVariation_insertion (r : V) : IsVariation F (insertion F r) where
  relabel g n h σ v := by
    have hM := F.isDeligneMumford
    have hQ := isForgetMap_forgetPush hM h
    simp only [insertion_apply]
    refine (intersectionFacts_of_isDeligneMumford hM).forget_unique h
      (isPushforward_forget_relabel M (relabelFacts_of_isDeligneMumford hM) h σ (hQ _)) ?_
    rw [F.omega_relabel (by omega)]
    convert hQ _ using 3
    funext j
    refine Fin.lastCases ?_ (fun k => ?_) j
    · simp [extendPerm_last]
    · simp [extendPerm_castSucc]
  glueSep g n g₁ n₁ g₂ n₂ h h' h₁ h₂ m b v := by
    have hM := F.isDeligneMumford
    rw [Finset.sum_add_distrib]
    refine pullback_glueSep_of_isPushforward hM (sectionBaseChange_of_isDeligneMumford hM)
      (forgetFacts_of_isDeligneMumford hM).baseChange g n g₁ n₁ g₂ n₂ h h' (by omega) h₁ h₂
      (F.omega g (n + 1) (Fin.snoc v r)) (insertion F r g n v) _ _
      (isForgetMap_forgetPush hM (by omega) _) ?_ ?_
    · rw [pullback_glueSepLeft_omega F h h' (by omega) h₂ b]
      exact IsPushforward.sum fun i _ => isPushforward_pairClass hM h₂ h₁ h₂
        (isForgetMap_forgetPush hM h₁ _) (isPushforward_id _ _)
    · rw [pullback_glueSepRight_omega F h h' h₁ (by omega) b]
      exact IsPushforward.sum fun i _ => isPushforward_pairClass hM (by omega) h₁ h₂
        (isPushforward_id _ _) (isForgetMap_forgetPush hM h₂ _)
  glueNonsep g g' n h h₁ m b v := by
    have hM := F.isDeligneMumford
    refine (intersectionFacts_of_isDeligneMumford hM).forget_unique h₁
      ((gluingBaseChange_of_isDeligneMumford hM).glueNonsep g g' n h (by omega) h₁
        (F.omega g (n + 1) (Fin.snoc v r)) _ (isForgetMap_forgetPush hM (by omega) _)) ?_
    rw [pullback_glueNonsepNew_omega F h (by omega) b]
    exact IsPushforward.sum fun i _ => isForgetMap_forgetPush hM h₁ _

/-- **An operator of weight `δ` for the pairing gives a variation**, as the number `g - 1` is less
by one than the sum over the pieces and every node has two slots. -/
theorem isVariation_weightClasses {μ : Module.End ℂ V} {δ : ℂ}
    (hμ : ∀ x y, F.pairing (μ x) y + F.pairing x (μ y) = δ * F.pairing x y) :
    IsVariation F (weightClasses F μ δ) where
  relabel g n h σ v := by
    rw [weightClasses_apply, weightClasses_apply, map_add, map_smul, map_sum, F.omega_relabel h,
      ← Equiv.sum_comp σ]
    refine congrArg _ (Finset.sum_congr rfl fun i _ => ?_)
    rw [F.omega_relabel h]
    refine congrArg _ ?_
    exact Function.update_comp_eq_of_injective v σ.injective i (μ (v (σ i)))
  glueSep g n g₁ n₁ g₂ n₂ h h' h₁ h₂ m b v := by
    subst h'
    subst h
    have key := sum_operator_dualBasis F.pairing_nondegenerate hμ b
      (LinearMap.mk₂ ℂ (fun x y => pairClass
          (F.omega g₁ (n₁ + 1) (Fin.snoc (fun a => v (Fin.castAdd n₂ a)) x))
          (F.omega g₂ (n₂ + 1) (Fin.snoc (fun a => v (Fin.natAdd n₁ a)) y)))
        (fun x x' y => by rw [MultilinearMap.snoc_add, pairClass_add_left])
        (fun c x y => by rw [MultilinearMap.snoc_smul, pairClass_smul_left])
        (fun x y y' => by rw [MultilinearMap.snoc_add, pairClass_add_right])
        fun c x y => by rw [MultilinearMap.snoc_smul, pairClass_smul_right])
    simp only [LinearMap.mk₂_apply] at key
    have hl : ∀ a y, (fun c => Function.update v (Fin.castAdd n₂ a) y (Fin.castAdd n₂ c)) =
        Function.update (fun c => v (Fin.castAdd n₂ c)) a y := fun a y =>
      Function.update_comp_eq_of_injective v (Fin.castAdd_injective n₁ n₂) a y
    have hr : ∀ a y, (fun c => Function.update v (Fin.natAdd n₁ a) y (Fin.natAdd n₁ c)) =
        Function.update (fun c => v (Fin.natAdd n₁ c)) a y := fun a y =>
      Function.update_comp_eq_of_injective v (Fin.natAdd_injective n₂ n₁) a y
    have hl' : ∀ a y, (fun c => Function.update v (Fin.castAdd n₂ a) y (Fin.natAdd n₁ c)) =
        fun c => v (Fin.natAdd n₁ c) := fun a y => funext fun c =>
      Function.update_of_ne (by simp [Fin.ext_iff]; omega) _ _
    have hr' : ∀ a y, (fun c => Function.update v (Fin.natAdd n₁ a) y (Fin.castAdd n₂ c)) =
        fun c => v (Fin.castAdd n₂ c) := fun a y => funext fun c =>
      Function.update_of_ne (by simp [Fin.ext_iff]; omega) _ _
    have hg : ∀ w, ComplexCohomology.pullback
        (M.glueSep (n₁ := n₁) (n₂ := n₂) (g₁ := g₁) (g₂ := g₂) rfl rfl).hom
          (F.omega (g₁ + g₂) (n₁ + n₂) w) =
        ∑ i, pairClass (F.omega g₁ (n₁ + 1) (Fin.snoc (fun a => w (Fin.castAdd n₂ a)) (b i)))
          (F.omega g₂ (n₂ + 1) (Fin.snoc (fun a => w (Fin.natAdd n₁ a))
            (F.pairing.dualBasis F.pairing_nondegenerate b i))) :=
      fun w => F.omega_glueSep rfl rfl h₁ h₂ b w
    rw [weightClasses_apply, map_add, map_smul, map_sum, hg, Fin.sum_univ_add]
    simp only [hg, hl, hr, hl', hr', Fin.cast_eq_self, weightClasses_apply, Fin.sum_univ_castSucc,
      Finset.sum_add_distrib, Fin.snoc_castSucc, Fin.snoc_last, Fin.update_snoc_last,
      ← Fin.snoc_update] at key ⊢
    simp only [pairClass_add_left, pairClass_add_right, pairClass_smul_left, pairClass_smul_right,
      pairClass_sum_left, pairClass_sum_right, Finset.sum_add_distrib, ← Finset.smul_sum]
    rw [Finset.sum_comm (γ := Fin n₁), Finset.sum_comm (γ := Fin n₂)]
    push_cast
    linear_combination (norm := module) -key
  glueNonsep g g' n h h₁ m b v := by
    subst h
    have key := sum_operator_dualBasis F.pairing_nondegenerate hμ b
      ((F.omega g' (n + 2)).curryRight.curryRight v)
    simp only [MultilinearMap.curryRight_apply] at key
    rw [weightClasses_apply, map_add, map_smul, map_sum, F.omega_glueNonsep rfl h₁ b]
    simp only [F.omega_glueNonsep rfl h₁ b, weightClasses_apply, Fin.sum_univ_castSucc,
      Finset.sum_add_distrib, Fin.snoc_castSucc, Fin.snoc_last, Fin.update_snoc_last,
      ← Fin.snoc_update] at key ⊢
    rw [Finset.sum_comm, ← Finset.smul_sum]
    push_cast
    linear_combination (norm := module) -key

/-- **The defect of homogeneity**, `Deg Ω(v) + π_*Ω(v, r) - (g - 1)δ Ω(v) - ∑ Ω(…, μ v_i, …)`. -/
def eulerDefect (μ : Module.End ℂ V) (δ : ℂ) (r : V) : MultilinearClasses M V :=
  (fun g n => (ComplexCohomology.halfDegree (M.space g n)).compMultilinearMap (F.omega g n)) +
    insertion F r + -weightClasses F μ δ

/-- Its values. -/
theorem eulerDefect_apply (μ : Module.End ℂ V) (δ : ℂ) (r : V) (g n : ℕ) (v : Fin n → V) :
    eulerDefect F μ δ r g n v = ComplexCohomology.halfDegree (M.space g n) (F.omega g n v) +
      forgetPush M g n (F.omega g (n + 1) (Fin.snoc v r)) - ((((g : ℂ) - 1) * δ) • F.omega g n v +
        ∑ i, F.omega g n (Function.update v i (μ (v i)))) := by
  rw [← weightClasses_apply, sub_eq_add_neg]
  rfl

/-- The defect is a variation. -/
theorem isVariation_eulerDefect {μ : Module.End ℂ V} {δ : ℂ} (r : V)
    (hμ : ∀ x y, F.pairing (μ x) y + F.pairing x (μ y) = δ * F.pairing x y) :
    IsVariation F (eulerDefect F μ δ r) :=
  ((isVariation_halfDegree F).add (isVariation_insertion F r)).add
    (isVariation_weightClasses F hμ).neg

/-- A point that carries the unit may be forgotten. -/
theorem eulerDefect_snoc_unit {μ : Module.End ℂ V} (hμ : μ F.unit = 0) (δ : ℂ) (r : V)
    (h : 2 < 2 * g + n) (v : Fin n → V) :
    eulerDefect F μ δ r g (n + 1) (Fin.snoc v F.unit) =
      ComplexCohomology.pullback (M.forget h) (eulerDefect F μ δ r g n v) := by
  have hM := F.isDeligneMumford
  have h' : 2 < 2 * g + (n + 1) := by omega
  have hp : forgetPush M g (n + 1) (F.omega g (n + 2) (Fin.snoc (Fin.snoc v F.unit) r)) =
      ComplexCohomology.pullback (M.forget h)
        (forgetPush M g n (F.omega g (n + 1) (Fin.snoc v r))) := by
    refine (intersectionFacts_of_isDeligneMumford hM).forget_unique h'
      (isForgetMap_forgetPush hM h' _) ?_
    rw [FurtherTheory.CohFT.omega_snoc_unit_snoc F h']
    exact (forgetFacts_of_isDeligneMumford hM).baseChange g n h h' _ _
      (isForgetMap_forgetPush hM h _)
  have h0 : F.omega g (n + 1) (Fin.snoc v 0) = 0 :=
    (F.omega g (n + 1)).map_coord_zero (Fin.last n) (Fin.snoc_last _ _)
  simp only [eulerDefect_apply, hp, Fin.sum_univ_castSucc, Fin.snoc_castSucc, Fin.snoc_last,
    Fin.update_snoc_last, ← Fin.snoc_update, hμ, h0, add_zero, F.omega_forget h,
    FurtherTheory.CohFT.halfDegree_pullback, map_sub, map_add, map_smul, map_sum]

end Supplements.CohFT
