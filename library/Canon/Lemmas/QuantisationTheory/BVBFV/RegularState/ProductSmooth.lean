/-
Smooth forms on the product of the compactified configuration spaces of two parts of a manifold.
-/
import Canon.Lemmas.QuantisationTheory.BVBFV.RegularState.BlowupPull
import Mathlib.Analysis.SpecialFunctions.SmoothTransition

/-!
# Configurations in two parts of a manifold

Let a closed manifold be the disjoint union of two parts.  Points of different parts do not collide,
so the product of the compactified configuration spaces of the parts is a union of components of the
compactified space of configurations of all the points.  A form on configurations in the two parts
is smooth on the product exactly when its extension by zero is smooth on that space.

## Main definitions

* `QuantisationTheory.BVBFV.IsSmoothOnProduct`: the smooth forms on the product.
* `QuantisationTheory.BVBFV.joinedForm`: the extension by zero.

## Main results

* `QuantisationTheory.BVBFV.isSmoothOnProduct_iff`: **smooth forms on the product**.
-/

open Function Set Filter
open scoped Manifold ContDiff Topology
open FieldTheoryResults.BVBFV _root_.BVBFV

set_option maxSynthPendingDepth 3

noncomputable section

namespace QuantisationTheory.BVBFV

variable {n m₁ m₂ q D : ℕ} {N : Type} [TopologicalSpace N]
  [ChartedSpace (EuclideanSpace ℝ (Fin n)) N]

/-- The form `L`, given on pairs of configurations of distinct points, `m₁` in the set `aPart` and
`m₂` in its complement, is **smooth on the product of the compactified configuration spaces** of the
two parts.  For a smooth embedding of `N` in a Euclidean space these are the closures of the
distinct points with their normalised clusters; the form is the restriction of a smooth form on the
product of the spaces around them.

See more: cmr-perturbative-quantum-gauge p.53 -/
def IsSmoothOnProduct (aPart : Set N)
    (L : (Fin m₁ → N) → (Fin m₂ → N) → (PowerVector n m₁ × PowerVector n m₂) [⋀^Fin q]→L[ℝ] ℝ) :
    Prop :=
  ∀ (D : ℕ) (ε : N → EuclideanSpace ℝ (Fin D)),
    ContMDiff (𝓡 n) 𝓘(ℝ, EuclideanSpace ℝ (Fin D)) ∞ ε → Topology.IsEmbedding ε →
    (∀ y, Injective (mfderiv (𝓡 n) 𝓘(ℝ, EuclideanSpace ℝ (Fin D)) ε y)) →
    ∃ Θ : BlowupSpace D m₁ × BlowupSpace D m₂ →
        (BlowupSpace D m₁ × BlowupSpace D m₂) [⋀^Fin q]→L[ℝ] ℝ, ContDiff ℝ ∞ Θ ∧
      ∀ y, Injective y → (∀ i, y i ∈ aPart) → ∀ z, Injective z → (∀ i, z i ∉ aPart) →
        L y z = (Θ (blowupMap (ε ∘ y), blowupMap (ε ∘ z))).compContinuousLinearMap
          ((blowupTangent ε y).prodMap (blowupTangent ε z))

/-- The first `m₁` and the last `m₂` tangent vectors. -/
def firstLast (n m₁ m₂ : ℕ) :
    PowerVector n (m₁ + m₂) →L[ℝ] PowerVector n m₁ × PowerVector n m₂ :=
  (ContinuousLinearMap.pi fun i => ContinuousLinearMap.proj (Fin.castAdd m₂ i)).prod
    (ContinuousLinearMap.pi fun i => ContinuousLinearMap.proj (Fin.natAdd m₁ i))

/-- The form `L` on configurations whose first `m₁` points lie in `aPart` and whose last `m₂` points
do not, extended by zero to all configurations. -/
def joinedForm (aPart : Set N)
    (L : (Fin m₁ → N) → (Fin m₂ → N) → (PowerVector n m₁ × PowerVector n m₂) [⋀^Fin q]→L[ℝ] ℝ)
    (y : Fin (m₁ + m₂) → N) : PowerVector n (m₁ + m₂) [⋀^Fin q]→L[ℝ] ℝ :=
  open Classical in
  if ∀ i, y i ∈ aPart ↔ (i : ℕ) < m₁ then
    (L (y ∘ Fin.castAdd m₂) (y ∘ Fin.natAdd m₁)).compContinuousLinearMap (firstLast n m₁ m₂)
  else 0

/-- A smooth function that is one over the square root from `c` on. -/
theorem exists_contDiff_eq_inv_sqrt {c : ℝ} (hc : 0 < c) :
    ∃ h : ℝ → ℝ, ContDiff ℝ ∞ h ∧ ∀ t, c ≤ t → h t = (Real.sqrt t)⁻¹ := by
  refine ⟨fun t => Real.smoothTransition (2 * t / c - 1) * (Real.sqrt t)⁻¹,
    contDiff_iff_contDiffAt.2 fun t => ?_, fun t ht => ?_⟩
  · rcases lt_or_ge 0 t with h | h
    · exact (Real.smoothTransition.contDiffAt.comp t (by fun_prop)).mul
        ((Real.contDiffAt_sqrt h.ne').inv (Real.sqrt_ne_zero'.2 h))
    · refine contDiffAt_const (c := (0 : ℝ)) |>.congr_of_eventuallyEq ?_
      filter_upwards [gt_mem_nhds (show t < c / 2 by linarith)] with s hs
      rw [Real.smoothTransition.zero_of_nonpos, zero_mul]
      rw [sub_nonpos, div_le_one hc]
      linarith
  · simp only
    rw [Real.smoothTransition.one_of_one_le, one_mul]
    rw [le_sub_iff_add_le, le_div_iff₀ hc]
    linarith

/-! ### Extension by zero -/

variable {m : ℕ} {aPart : Set N}

/-- **A smooth function tells which points of a configuration lie in a union of components.** -/
theorem exists_contDiff_eq_indicator [CompactSpace N] (hA : IsClopen aPart)
    {ε : N → EuclideanSpace ℝ (Fin D)} (h₁ : Continuous ε) (h₂ : Injective ε) (u : Fin m → Prop) :
    ∃ φ : BlowupSpace D m → ℝ, ContDiff ℝ ∞ φ ∧ ∀ y : Fin m → N,
      ((∀ i, y i ∈ aPart ↔ u i) → φ (blowupMap (ε ∘ y)) = 1) ∧
        ((¬∀ i, y i ∈ aPart ↔ u i) → φ (blowupMap (ε ∘ y)) = 0) := by
  classical
  obtain ⟨g, hg0, hg1, -⟩ := exists_contMDiffMap_zero_one_of_isClosed
    𝓘(ℝ, EuclideanSpace ℝ (Fin D)) (n := ⊤) (hA.compl.1.isCompact.image h₁).isClosed
    (hA.1.isCompact.image h₁).isClosed (disjoint_image_of_injective h₂ disjoint_compl_left)
  have hg : ContDiff ℝ ∞ g := g.contMDiff.contDiff
  refine ⟨fun z => ∏ i, if u i then g (z.1 i) else 1 - g (z.1 i), contDiff_prod fun i _ => ?_,
    fun y => ⟨fun h => Finset.prod_eq_one fun i _ => ?_, fun h => ?_⟩⟩
  · split_ifs
    · exact hg.comp (by fun_prop)
    · exact contDiff_const.sub (hg.comp (by fun_prop))
  · split_ifs with hi
    · exact hg1 (mem_image_of_mem ε ((h i).2 hi))
    · exact sub_eq_self.2 (hg0 (mem_image_of_mem ε (mt (h i).1 hi)))
  · push Not at h
    obtain ⟨i, hi⟩ := h
    refine Finset.prod_eq_zero (Finset.mem_univ i) ?_
    rcases hi with ⟨hi, hu⟩ | ⟨hi, hu⟩
    · rw [if_neg hu]
      exact sub_eq_zero.2 (hg1 (mem_image_of_mem ε hi)).symm
    · rw [if_pos hu]
      exact hg0 (mem_image_of_mem ε hi)

variable {L : (Fin m₁ → N) → (Fin m₂ → N) → (PowerVector n m₁ × PowerVector n m₂) [⋀^Fin q]→L[ℝ] ℝ}

/-- **The extension by zero of a smooth form on the product is smooth.** -/
theorem isSmoothOnCompactification_joinedForm [CompactSpace N] (hA : IsClopen aPart)
    (hL : IsSmoothOnProduct aPart L) : IsSmoothOnCompactification (joinedForm aPart L) := by
  intro D ε h₁ h₂ h₃
  obtain ⟨Θ, hΘ, hv⟩ := hL D ε h₁ h₂ h₃
  obtain ⟨φ, hφ, hφv⟩ := exists_contDiff_eq_indicator hA h₁.continuous h₂.injective
    fun i : Fin (m₁ + m₂) => (i : ℕ) < m₁
  let f := (forgetPoints (D := D) (Fin.castAdd m₂ : Fin m₁ → _)).prod
    (forgetPoints (D := D) (Fin.natAdd m₁ : Fin m₂ → _))
  refine ⟨fun z => φ z • (Θ (f z)).compContinuousLinearMap f,
    hφ.smul ((ContinuousAlternatingMap.compContinuousLinearMapCLM f :
      (_ [⋀^Fin q]→L[ℝ] ℝ) →L[ℝ] _).contDiff.comp (hΘ.comp f.contDiff)), fun y hy w => ?_⟩
  have hc := Fin.castAdd_injective m₁ m₂
  have hd := Fin.natAdd_injective m₂ m₁
  by_cases ht : ∀ i, y i ∈ aPart ↔ (i : ℕ) < m₁
  · have hf : f (blowupMap (ε ∘ y)) = (blowupMap (ε ∘ y ∘ Fin.castAdd m₂),
        blowupMap (ε ∘ y ∘ Fin.natAdd m₁)) :=
      Prod.ext (forgetPoints_blowupMap hc _) (forgetPoints_blowupMap hd _)
    rw [joinedForm, if_pos ht, hv _ (hy.comp hc) (fun i => (ht _).2 (by simp)) _ (hy.comp hd)
      fun i => mt (ht _).1 (by simp)]
    show _ = φ (blowupMap (ε ∘ y)) * Θ (f (blowupMap (ε ∘ y))) fun a => f (blowupTangent ε y (w a))
    rw [(hφv y).1 ht, one_mul, hf]
    refine congrArg (Θ _) (funext fun a => ?_)
    exact Prod.ext
      (congrArg (fun T => T (w a))
        (forgetPoints_comp_blowupTangent (n := n) hc (h₂.injective.comp hy))).symm
      (congrArg (fun T => T (w a))
        (forgetPoints_comp_blowupTangent (n := n) hd (h₂.injective.comp hy))).symm
  · rw [joinedForm, if_neg ht]
    exact (mul_eq_zero_of_left ((hφv y).2 ht) _).symm

/-! ### Restriction to the product -/

section Join

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

variable (m₁ m₂ E) in
/-- Two lists of vectors one after the other. -/
def appendCLM : (Fin m₁ → E) × (Fin m₂ → E) →L[ℝ] Fin (m₁ + m₂) → E :=
  ContinuousLinearMap.pi (Fin.addCases
    (fun i => (ContinuousLinearMap.proj i).comp (ContinuousLinearMap.fst ℝ _ _))
    fun i => (ContinuousLinearMap.proj i).comp (ContinuousLinearMap.snd ℝ _ _))

theorem appendCLM_apply (v : (Fin m₁ → E) × (Fin m₂ → E)) :
    appendCLM m₁ m₂ E v = Fin.append v.1 v.2 := by
  funext i
  refine i.addCases (fun i => ?_) fun i => ?_ <;> simp [appendCLM]

end Join

/-- The point of the space of the compactified configurations of `m₁ + m₂` points that is given by
those of the first and of the last points, if `h` is one over the square root at the squares of the
scales of clusters with points of both kinds. -/
def joinBlowup (h : ℝ → ℝ) (p : BlowupSpace D m₁ × BlowupSpace D m₂) : BlowupSpace D (m₁ + m₂) :=
  open Classical in
  (appendCLM m₁ m₂ _ (p.1.1, p.2.1), fun S =>
    if ∀ i, Fin.natAdd m₁ i ∉ S then
      appendCLM m₁ m₂ _ (p.1.2 (Finset.univ.filter fun i => Fin.castAdd m₂ i ∈ S), 0)
    else if ∀ i, Fin.castAdd m₂ i ∉ S then
      appendCLM m₁ m₂ _ (0, p.2.2 (Finset.univ.filter fun i => Fin.natAdd m₁ i ∈ S))
    else fun i => h (‖clusterCLM S (appendCLM m₁ m₂ _ (p.1.1, p.2.1))‖ ^ 2) •
      clusterCLM S (appendCLM m₁ m₂ _ (p.1.1, p.2.1)) i)

theorem contDiff_joinBlowup {h : ℝ → ℝ} (hh : ContDiff ℝ ∞ h) :
    ContDiff ℝ ∞ (joinBlowup h : BlowupSpace D m₁ × BlowupSpace D m₂ → _) := by
  have ha := (appendCLM m₁ m₂ (EuclideanSpace ℝ (Fin D))).contDiff (n := ∞)
  refine ContDiff.prodMk (ha.comp (by fun_prop)) (contDiff_pi.2 fun S => ?_)
  · dsimp only
    split_ifs
    · exact ha.comp (by fun_prop)
    · exact ha.comp (by fun_prop)
    · have hc : ContDiff ℝ ∞ fun p : BlowupSpace D m₁ × BlowupSpace D m₂ =>
          clusterCLM S (appendCLM m₁ m₂ _ (p.1.1, p.2.1)) :=
        (clusterCLM S).contDiff.comp (ha.comp (by fun_prop))
      exact contDiff_pi.2 fun i => (hh.comp (hc.norm_sq ℝ)).smul
        ((PiLp.proj (𝕜 := ℝ) 2 (fun _ : Fin (m₁ + m₂) => EuclideanSpace ℝ (Fin D)) i).contDiff.comp
          hc)

/-- **The joined blow-ups are the blow-up of the joined points.** -/
theorem joinBlowup_blowupMap {h : ℝ → ℝ} (x : (Fin m₁ → EuclideanSpace ℝ (Fin D)) ×
    (Fin m₂ → EuclideanSpace ℝ (Fin D)))
    (hx : ∀ S : Finset (Fin (m₁ + m₂)), (∃ i, Fin.castAdd m₂ i ∈ S) → (∃ i, Fin.natAdd m₁ i ∈ S) →
      h (‖clusterCLM S (appendCLM m₁ m₂ _ x)‖ ^ 2) = ‖clusterCLM S (appendCLM m₁ m₂ _ x)‖⁻¹) :
    joinBlowup h (blowupMap x.1, blowupMap x.2) = blowupMap (appendCLM m₁ m₂ _ x) := by
  classical
  refine Prod.ext rfl (funext fun S => ?_)
  simp only [joinBlowup]
  set X := appendCLM m₁ m₂ (EuclideanSpace ℝ (Fin D)) x with hX
  have hX1 : X ∘ Fin.castAdd m₂ = x.1 := funext fun i => by simp [hX, appendCLM_apply]
  have hX2 : X ∘ Fin.natAdd m₁ = x.2 := funext fun i => by simp [hX, appendCLM_apply]
  have h0 : ∀ i, i ∉ S → (blowupMap X).2 S i = 0 := fun i hi => by
    simp [blowupMap, centredPositions, hi]
  split_ifs with h1 h2
  · rw [appendCLM_apply]
    have hS : (Finset.univ.filter fun i => Fin.castAdd m₂ i ∈ S).image (Fin.castAdd m₂) = S := by
      ext i
      refine i.addCases (fun i => ?_) fun i => ?_
      · simp
      · refine iff_of_false (fun h => ?_) (h1 i)
        obtain ⟨j, -, hj⟩ := Finset.mem_image.1 h
        have := congrArg Fin.val hj
        simp only [Fin.val_castAdd, Fin.val_natAdd] at this
        omega
    funext i
    refine i.addCases (fun i => ?_) fun i => ?_
    · have h := congrArg (fun z => z.2 (Finset.univ.filter fun i => Fin.castAdd m₂ i ∈ S) i)
        (forgetPoints_blowupMap (Fin.castAdd_injective m₁ m₂) X)
      rw [hX1] at h
      refine (Fin.append_left _ _ i).trans (h.symm.trans ?_)
      exact congrArg (fun S => (blowupMap X).2 S (Fin.castAdd m₂ i)) hS
    · exact (Fin.append_right _ _ i).trans (h0 _ (h1 i)).symm
  · rw [appendCLM_apply]
    have hS : (Finset.univ.filter fun i => Fin.natAdd m₁ i ∈ S).image (Fin.natAdd m₁) = S := by
      ext i
      refine i.addCases (fun i => ?_) fun i => ?_
      · refine iff_of_false (fun h => ?_) (h2 i)
        obtain ⟨j, -, hj⟩ := Finset.mem_image.1 h
        have := congrArg Fin.val hj
        simp only [Fin.val_castAdd, Fin.val_natAdd] at this
        omega
      · simp
    funext i
    refine i.addCases (fun i => ?_) fun i => ?_
    · exact (Fin.append_left _ _ i).trans (h0 _ (h2 i)).symm
    · have h := congrArg (fun z => z.2 (Finset.univ.filter fun i => Fin.natAdd m₁ i ∈ S) i)
        (forgetPoints_blowupMap (Fin.natAdd_injective m₂ m₁) X)
      rw [hX2] at h
      refine (Fin.append_right _ _ i).trans (h.symm.trans ?_)
      exact congrArg (fun S => (blowupMap X).2 S (Fin.natAdd m₁ i)) hS
  · funext i
    push Not at h1 h2
    rw [blowupMap_snd_apply, clusterDirection, PiLp.smul_apply]
    exact congrArg (· • _) (hx S h2 h1)

/-- The derivative of the embedding at the points of two lists. -/
theorem embeddingTangent_append {ε : N → EuclideanSpace ℝ (Fin D)} (y : Fin m₁ → N)
    (z : Fin m₂ → N) (v : PowerVector n m₁ × PowerVector n m₂) :
    embeddingTangent ε (Fin.append y z) (appendCLM m₁ m₂ _ v) =
      appendCLM m₁ m₂ _ (embeddingTangent ε y v.1, embeddingTangent ε z v.2) := by
  rw [appendCLM_apply, appendCLM_apply]
  have h : ∀ x x' : N, ∀ w w' : EuclideanSpace ℝ (Fin n), x = x' → w = w' →
      (mfderiv (𝓡 n) 𝓘(ℝ, EuclideanSpace ℝ (Fin D)) ε x w : EuclideanSpace ℝ (Fin D)) =
        mfderiv (𝓡 n) 𝓘(ℝ, EuclideanSpace ℝ (Fin D)) ε x' w' := by
    rintro x _ w _ rfl rfl
    rfl
  funext i
  refine i.addCases (fun i => ?_) fun i => ?_
  · rw [Fin.append_left]
    exact h _ _ _ _ (Fin.append_left y z i) (Fin.append_left v.1 v.2 i)
  · rw [Fin.append_right]
    exact h _ _ _ _ (Fin.append_right y z i) (Fin.append_right v.1 v.2 i)

/-- **A smooth form on the compactified configurations is smooth on the product**, at the
configurations whose first `m₁` points lie in `aPart` and whose last `m₂` points do not. -/
theorem isSmoothOnProduct_append [CompactSpace N] (hA : IsClopen aPart)
    {κ : (Fin (m₁ + m₂) → N) → PowerVector n (m₁ + m₂) [⋀^Fin q]→L[ℝ] ℝ}
    (hκ : IsSmoothOnCompactification κ) : IsSmoothOnProduct aPart fun y z =>
      (κ (Fin.append y z)).compContinuousLinearMap (appendCLM m₁ m₂ _) := by
  intro D ε h₁ h₂ h₃
  obtain ⟨Θ, hΘ, hv⟩ := hκ D ε h₁ h₂ h₃
  obtain ⟨δ, hδ, hd⟩ := Metric.exists_pos_forall_lt_edist (hA.1.isCompact.image h₁.continuous)
    (hA.compl.1.isCompact.image h₁.continuous).isClosed
    (disjoint_image_of_injective h₂.injective disjoint_compl_right)
  have hδ' : (0 : ℝ) < δ := hδ
  obtain ⟨h, hh, hhv⟩ := exists_contDiff_eq_inv_sqrt (show 0 < ((δ : ℝ) / 4) ^ 2 by positivity)
  set s : BlowupSpace D m₁ × BlowupSpace D m₂ → BlowupSpace D (m₁ + m₂) := joinBlowup h
  have hs : ContDiff ℝ ∞ s := contDiff_joinBlowup hh
  refine ⟨fun p => (Θ (s p)).compContinuousLinearMap (fderiv ℝ s p),
    Manifold.contDiff_alternating_compContinuousLinearMap.comp
      ((hΘ.comp hs).prodMk (hs.fderiv_right (by simp))), fun y hy hyA z hz hzA => ?_⟩
  set A := appendCLM m₁ m₂ (EuclideanSpace ℝ (Fin D))
  set x₀ : (Fin m₁ → EuclideanSpace ℝ (Fin D)) × (Fin m₂ → EuclideanSpace ℝ (Fin D)) :=
    (ε ∘ y, ε ∘ z) with hx₀
  have hyz : Injective (Fin.append y z) :=
    Fin.append_injective_iff.2 ⟨hy, hz, fun i j he => hzA j (he ▸ hyA i)⟩
  have hX : A x₀ = ε ∘ Fin.append y z := by
    rw [appendCLM_apply]
    exact funext fun i => i.addCases (fun i => by simp [hx₀]) fun i => by simp [hx₀]
  have hev : ∀ᶠ x in 𝓝 x₀, s (blowupMap x.1, blowupMap x.2) = blowupMap (A x) := by
    have hS : ∀ S : Finset (Fin (m₁ + m₂)), ∀ᶠ x in 𝓝 x₀, (∃ i, Fin.castAdd m₂ i ∈ S) →
        (∃ i, Fin.natAdd m₁ i ∈ S) → (δ : ℝ) / 4 < ‖clusterCLM S (A x)‖ := fun S => by
      by_cases hm : (∃ i, Fin.castAdd m₂ i ∈ S) ∧ ∃ i, Fin.natAdd m₁ i ∈ S
      · obtain ⟨⟨i, hi⟩, j, hj⟩ := hm
        have hc : Continuous fun x => ‖clusterCLM S (A x)‖ :=
          ((clusterCLM S).continuous.comp A.continuous).norm
        refine (hc.continuousAt.eventually (lt_mem_nhds ?_)).mono fun x hx _ _ => hx
        have h1 := norm_sub_le_two_mul_clusterScale (A x₀) hi hj
        rw [clusterScale_eq_norm, hX, comp_apply, comp_apply, Fin.append_left,
          Fin.append_right, ← hX] at h1
        have h2 := hd _ (mem_image_of_mem ε (hyA i)) _ (mem_image_of_mem ε (hzA j))
        rw [edist_nndist, ENNReal.coe_lt_coe, ← NNReal.coe_lt_coe, coe_nndist, dist_eq_norm] at h2
        linarith
      · exact .of_forall fun x h1 h2 => absurd ⟨h1, h2⟩ hm
    filter_upwards [eventually_all.2 hS] with x hx
    refine joinBlowup_blowupMap x fun S h1 h2 => ?_
    rw [hhv _ (pow_le_pow_left₀ (by positivity) (hx S h1 h2).le 2), Real.sqrt_sq (norm_nonneg _)]
  have hb : HasFDerivAt (fun x : (Fin m₁ → EuclideanSpace ℝ (Fin D)) ×
      (Fin m₂ → EuclideanSpace ℝ (Fin D)) => (blowupMap x.1, blowupMap x.2))
      ((fderiv ℝ blowupMap (ε ∘ y)).prodMap (fderiv ℝ blowupMap (ε ∘ z))) x₀ :=
    HasFDerivAt.prodMap x₀
      ((contDiffAt_blowupMap (h₂.injective.comp hy)).differentiableAt (by simp)).hasFDerivAt
      ((contDiffAt_blowupMap (h₂.injective.comp hz)).differentiableAt (by simp)).hasFDerivAt
  have hder := ((hs.differentiable (by simp) _).hasFDerivAt.comp x₀ hb).unique
    (HasFDerivAt.congr_of_eventuallyEq (((contDiffAt_blowupMap (x := A x₀)
      (hX ▸ h₂.injective.comp hyz)).differentiableAt (by simp)).hasFDerivAt.comp x₀
        A.hasFDerivAt) hev)
  refine ContinuousAlternatingMap.ext fun v => (hv _ hyz _).trans ?_
  have hs₀ : s (blowupMap (ε ∘ y), blowupMap (ε ∘ z)) = blowupMap (ε ∘ Fin.append y z) :=
    hev.self_of_nhds.trans (congrArg blowupMap hX)
  refine congr (congrArg (fun z => ⇑(Θ z)) hs₀.symm) (funext fun a => ?_)
  have h := congrArg (fun T => T (embeddingTangent ε y (v a).1, embeddingTangent ε z (v a).2)) hder
  refine Eq.trans ?_ h.symm
  change fderiv ℝ blowupMap (ε ∘ Fin.append y z)
    (embeddingTangent ε (Fin.append y z) (appendCLM m₁ m₂ _ (v a))) = fderiv ℝ blowupMap (A x₀) _
  rw [embeddingTangent_append, hX]
  rfl

omit [TopologicalSpace N] [ChartedSpace (EuclideanSpace ℝ (Fin n)) N] in
/-- The values of the extension by zero on the configurations of both parts. -/
theorem joinedForm_append {y : Fin m₁ → N} {z : Fin m₂ → N} (hy : ∀ i, y i ∈ aPart)
    (hz : ∀ i, z i ∉ aPart) :
    (joinedForm aPart L (Fin.append y z)).compContinuousLinearMap (appendCLM m₁ m₂ _) = L y z := by
  rw [joinedForm, if_pos fun i => i.addCases (fun i => by simpa using hy i)
      fun i => by simpa using hz i,
    show Fin.append y z ∘ Fin.castAdd m₂ = y from funext (Fin.append_left y z),
    show Fin.append y z ∘ Fin.natAdd m₁ = z from funext (Fin.append_right y z)]
  refine ContinuousAlternatingMap.ext fun v => congrArg (L y z) (funext fun a => ?_)
  change firstLast n m₁ m₂ (appendCLM m₁ m₂ _ (v a)) = v a
  rw [appendCLM_apply]
  exact Prod.ext (funext (Fin.append_left _ _)) (funext (Fin.append_right _ _))

omit [TopologicalSpace N] [ChartedSpace (EuclideanSpace ℝ (Fin n)) N] in
/-- A form that vanishes unless exactly the first `m₁` points lie in `aPart` is the extension by
zero of its restriction. -/
theorem joinedForm_restrict {κ : (Fin (m₁ + m₂) → N) → PowerVector n (m₁ + m₂) [⋀^Fin q]→L[ℝ] ℝ}
    (h : ∀ y : Fin (m₁ + m₂) → N, (¬∀ i, y i ∈ aPart ↔ (i : ℕ) < m₁) → κ y = 0) :
    joinedForm aPart (fun y z =>
      (κ (Fin.append y z)).compContinuousLinearMap (appendCLM m₁ m₂ _)) = κ := by
  funext y
  by_cases hy : ∀ i : Fin (m₁ + m₂), y i ∈ aPart ↔ (i : ℕ) < m₁
  · rw [joinedForm, if_pos hy]
    have h1 : Fin.append (y ∘ Fin.castAdd m₂) (y ∘ Fin.natAdd m₁) = y := Fin.append_castAdd_natAdd
    have h2 : ∀ w, appendCLM m₁ m₂ _ (firstLast n m₁ m₂ w) = w := fun w =>
      (appendCLM_apply _).trans Fin.append_castAdd_natAdd
    refine ContinuousAlternatingMap.ext fun v => ?_
    change κ (Fin.append (y ∘ Fin.castAdd m₂) (y ∘ Fin.natAdd m₁))
      (fun a => appendCLM m₁ m₂ _ (firstLast n m₁ m₂ (v a))) = κ y v
    simp only [h1, h2]
  · rw [joinedForm, if_neg hy, h y hy]

/-- **Smooth forms on the product of the compactified configuration spaces** of the two parts are
those whose extension by zero is smooth on the compactified configurations of all the points. -/
theorem isSmoothOnProduct_iff [CompactSpace N] (hA : IsClopen aPart) :
    IsSmoothOnProduct aPart L ↔ IsSmoothOnCompactification (joinedForm aPart L) := by
  refine ⟨isSmoothOnCompactification_joinedForm hA, fun h D ε h₁ h₂ h₃ => ?_⟩
  obtain ⟨Θ, hΘ, hv⟩ := isSmoothOnProduct_append hA h D ε h₁ h₂ h₃
  exact ⟨Θ, hΘ, fun y hy hyA z hz hzA =>
    (joinedForm_append hyA hzA).symm.trans (hv y hy hyA z hz hzA)⟩

end QuantisationTheory.BVBFV

end
