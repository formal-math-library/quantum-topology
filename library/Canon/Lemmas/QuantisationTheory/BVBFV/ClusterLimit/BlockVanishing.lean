/-
Products of flat parts at a stratum of configurations at a seam integrate to zero.
-/
import Canon.Lemmas.FieldTheory.BVBFV.Stokes.OperatorSide.CutEdgeProduct
import Canon.Lemmas.QuantisationTheory.BVBFV.ClusterLimit.BaseSplit
import Canon.Lemmas.QuantisationTheory.BVBFV.ClusterLimit.OddKernels
import Canon.Lemmas.QuantisationTheory.BVBFV.ClusterLimit.RoundBlock

/-!
# The flat vanishing at a stratum

At a point of a stratum each flat factor is a sum of parts which are either blind to the relative
coordinates or read one pair of a block.  In a product of parts take the block of one point.  By
degree it has no fewer edges than points, so with few loops it either has one loop and is odd
under the reflections of fewer motions than axes, or lies at a seam surface with at most one
motion: on one, the product of two reflections negates it, and without motions the round forms
integrate to zero.

## Main results

* `QuantisationTheory.BVBFV.ClusterLimit.integral_factorValue_eq_zero_of_parts`
-/

open MeasureTheory Module Set Function BVBFV AngularForm
open scoped RealInnerProductSpace

set_option maxSynthPendingDepth 3

noncomputable section

namespace QuantisationTheory.BVBFV.ClusterLimit

section Sum

variable {Z Y : Type*} [NormedAddCommGroup Z] [NormedSpace ℝ Z] [MeasurableSpace Y] {μ : Measure Y}

/-- A product of sums of parts integrates to zero if every product of parts does. -/
theorem integral_factorValue_eq_zero_of_sum {M : ℕ} {ι : Type} {L : List ι} (hL : L.Nodup)
    (q : ι → ℕ) (flat : ∀ i, ℝ → Z → (Z × ℝ) [⋀^Fin (q i)]→L[ℝ] ℝ) (parts : ι → ℕ)
    (hparts : ∀ i, 0 < parts i)
    (part : ∀ i, Fin (parts i) → ℝ → Z → (Z × ℝ) [⋀^Fin (q i)]→L[ℝ] ℝ) (w : Y → Z)
    (b : Fin M → Z) (hflat : ∀ i ∈ L, ∀ y, flat i 1 (w y) = ∑ p, part i p 1 (w y))
    (hint : ∀ p : ∀ i, Fin (parts i),
      Integrable (fun y => factorValue L q (fun i => part i (p i)) b 1 (w y)) μ)
    (hzero : ∀ p : ∀ i, Fin (parts i),
      ∫ y, factorValue L q (fun i => part i (p i)) b 1 (w y) ∂μ = 0) :
    ∫ y, factorValue L q flat b 1 (w y) ∂μ = 0 := by
  classical
  let g : List ι → (∀ i, Fin (parts i)) → Y → ℝ := fun S p y =>
    factorValue L q
      (fun i _ _ => if i ∈ S then ∑ k, part i k 1 (w y) else part i (p i) 1 (w y)) b 1 (w y)
  suffices key : ∀ S : List ι, S.Nodup → (∀ i ∈ S, i ∈ L) →
      ∀ p, Integrable (g S p) μ ∧ ∫ y, g S p y ∂μ = 0 by
    refine Eq.trans (integral_congr_ae (Filter.Eventually.of_forall fun y => ?_))
      (key L hL (fun i hi => hi) fun i => ⟨0, hparts i⟩).2
    show factorValue L q flat b 1 (w y) = _
    simp only [g, factorValue]
    refine congrArg (fun l => wedgeValue l fun k => ((b k, 0) : Z × ℝ))
      (List.map_congr_left fun i hi => ?_)
    rw [if_pos hi, hflat i hi]
  intro S
  induction S with
  | nil =>
    intro _ _ p
    simpa [g, factorValue] using And.intro (hint p) (hzero p)
  | cons j S ih =>
    intro hS hsub p
    obtain ⟨hj, hS⟩ := List.nodup_cons.1 hS
    obtain ⟨pre, post, hpp⟩ := List.append_of_mem (hsub j List.mem_cons_self)
    have hnd := hpp ▸ hL
    rw [List.nodup_append, List.nodup_cons] at hnd
    have hg : g (j :: S) p = fun y => ∑ k, g S (update p j k) y := funext fun y => by
      have hsame : ∀ k, ∀ i ≠ j,
          (if i ∈ S then ∑ k, part i k 1 (w y) else part i (update p j k i) 1 (w y)) =
            if i ∈ j :: S then ∑ k, part i k 1 (w y) else part i (p i) 1 (w y) := fun k i hi => by
        simp [List.mem_cons, hi]
      simp only [g, factorValue, hpp, List.map_append, List.map_cons, if_pos List.mem_cons_self]
      rw [wedgeValue_sum]
      refine Finset.sum_congr rfl fun k _ => ?_
      rw [if_neg hj, update_self]
      refine congrArg₂ (fun a c => wedgeValue (a ++ _ :: c) fun k => ((b k, 0) : Z × ℝ))
        (List.map_congr_left fun i hi => ?_) (List.map_congr_left fun i hi => ?_)
      · rw [hsame k i (hnd.2.2 i hi j List.mem_cons_self)]
      · rw [hsame k i fun h => hnd.2.1.1 (h ▸ hi)]
    have h := fun k => ih hS (fun i hi => hsub i (List.mem_cons_of_mem _ hi)) (update p j k)
    rw [hg]
    refine ⟨integrable_finsetSum _ fun k _ => (h k).1, ?_⟩
    rw [integral_finsetSum _ fun k _ => (h k).1]
    exact Finset.sum_eq_zero fun k _ => (h k).2

end Sum

section Reads

variable {n N : ℕ} {Z : Type*} [NormedAddCommGroup Z] [NormedSpace ℝ Z] {R Q : Z →L[ℝ] Z}
  {x y : Z} {k : ℕ} {p : Z →L[ℝ] PairSpace n} {M : Z →L[ℝ] NormalMotions n N}
  {S : Coord (n + 2) →L[ℝ] Z →L[ℝ] Coord (n + 2)} {F : PairKernel n N}
  {f : Z → (Z × ℝ) [⋀^Fin k]→L[ℝ] ℝ}

/-- A part of a pair which is read by the projection `Q`. -/
theorem IsPairPart.comp_of_fixed (h : IsPairPart R x p M S F f) (hR : ∀ w, R (R w) = R w)
    (hRQ : ∀ w, R (Q w) = Q w) (hQR : ∀ w, Q (R w) = Q w) (hp : ∀ w, p (Q w) = p w)
    (hM : ∀ w, M (R w) = 0) (hS : ∀ d w, S d (R w) = 0) (hy : R y = y) :
    (f (x + y)).compContinuousLinearMap (ContinuousLinearMap.inl ℝ Z ℝ) =
      ((f (x + Q y)).compContinuousLinearMap (ContinuousLinearMap.inl ℝ Z ℝ)
        ).compContinuousLinearMap (ContinuousLinearMap.id ℝ Z - R + Q) := by
  obtain ⟨hk, h⟩ := h
  have hpR : ∀ w, p (R w) = p w := fun w => by rw [← hp, hQR, hp]
  have hMQ : ∀ w, M (Q w) = 0 := fun w => by rw [← hRQ]; exact hM _
  have hSQ : ∀ d w, S d (Q w) = 0 := fun d w => by rw [← hRQ]; exact hS d _
  refine ContinuousAlternatingMap.ext fun u => ?_
  show f (x + y) (fun m => (u m, 0)) =
    f (x + Q y) (fun m => ((ContinuousLinearMap.id ℝ Z - R + Q) (u m), 0))
  rw [h y hy, h (Q y) (hRQ y), hp]
  exact congrArg _ (funext fun m => by simp [hM, hMQ, hS, hSQ, hp, hpR, hR, hRQ])

/-- A part of a pair which the projection `Q` does not read. -/
theorem IsPairPart.comp_of_killed (h : IsPairPart R x p M S F f) (hR : ∀ w, R (R w) = R w)
    (hRQ : ∀ w, R (Q w) = Q w) (hp : ∀ w, p (Q w) = 0)
    (hM : ∀ w, M (R w) = 0) (hS : ∀ d w, S d (R w) = 0) (hy : R y = y) :
    (f (x + y)).compContinuousLinearMap (ContinuousLinearMap.inl ℝ Z ℝ) =
      ((f (x + (R y - Q y))).compContinuousLinearMap (ContinuousLinearMap.inl ℝ Z ℝ)
        ).compContinuousLinearMap (ContinuousLinearMap.id ℝ Z - Q) := by
  obtain ⟨hk, h⟩ := h
  have hMQ : ∀ w, M (Q w) = 0 := fun w => by rw [← hRQ]; exact hM _
  have hSQ : ∀ d w, S d (Q w) = 0 := fun d w => by rw [← hRQ]; exact hS d _
  refine ContinuousAlternatingMap.ext fun u => ?_
  show f (x + y) (fun m => (u m, 0)) =
    f (x + (R y - Q y)) (fun m => ((ContinuousLinearMap.id ℝ Z - Q) (u m), 0))
  rw [h y hy, h _ (by rw [map_sub, hR, hRQ]), map_sub, hp, sub_zero, hy]
  exact congrArg _ (funext fun m => by simp [hMQ, hSQ, hp, hRQ])

/-- A part of the base. -/
theorem IsBasePart.comp_of_sub (h : IsBasePart R x f) (hR : ∀ w, R (R w) = R w)
    (hRQ : ∀ w, R (Q w) = Q w) (hy : R y = y) :
    (f (x + y)).compContinuousLinearMap (ContinuousLinearMap.inl ℝ Z ℝ) =
      ((f (x + (R y - Q y))).compContinuousLinearMap (ContinuousLinearMap.inl ℝ Z ℝ)
        ).compContinuousLinearMap (ContinuousLinearMap.id ℝ Z - Q) := by
  refine ContinuousAlternatingMap.ext fun u => ?_
  show f (x + y) (fun m => (u m, 0)) =
    f (x + (R y - Q y)) (fun m => ((ContinuousLinearMap.id ℝ Z - Q) (u m), 0))
  rw [h y hy, h _ (by rw [map_sub, hR, hRQ])]
  exact congrArg _ (funext fun m => by simp [hRQ])

end Reads

variable {n N : ℕ} {E V Q : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [Fintype V]
  {l : Coord (n + 2) →L[ℝ] ℝ} {e : Coord (n + 2)} {cls : V → Q}
  {z : (V → Coord (n + 2)) × E} {v₀ : V}

/-- The dimension of the relative coordinates of a block. -/
theorem finrank_range_blockRel (he : l e = 1) (hv₀ : v₀ ∈ seamSet l z) :
    finrank ℝ (LinearMap.range (blockRel l e cls z v₀).toLinearMap) =
      ((blockSet l cls z v₀).card - 1) * (n + 2) + 1 := by
  classical
  rw [(blockCoords he hv₀).finrank_eq, finrank_prod, finrank_pi_fintype, finrank_self,
    Finset.sum_const, Finset.card_univ, Fintype.card_coe,
    Finset.card_erase_of_mem (blockRoot_mem_blockSet hv₀), finrank_euclideanSpace_fin,
    smul_eq_mul, add_comm]

/-- Two forms of equal degrees with equal values. -/
theorem homForm_ext {W : Type*} [NormedAddCommGroup W] [NormedSpace ℝ W] {k k' : ℕ} (h : k = k')
    {f : W [⋀^Fin k]→L[ℝ] ℝ} {g : W [⋀^Fin k']→L[ℝ] ℝ}
    (hfg : ∀ u, f u = g (u ∘ Fin.cast h.symm)) : (⟨k, f⟩ : HomForm W) = ⟨k', g⟩ := by
  subst h
  exact congrArg _ (ContinuousAlternatingMap.ext hfg)

/-- The coordinates of the pair `(u, v)` on the relative positions of a block. -/
abbrev blockPair (l : Coord (n + 2) →L[ℝ] ℝ) (e : Coord (n + 2)) (cls : V → Q)
    (z : (V → Coord (n + 2)) × E) (v₀ u v : V) :
    LinearMap.range (blockRel l e cls z v₀).toLinearMap →L[ℝ] PairSpace n :=
  (seamPairMap l u v).comp (LinearMap.range (blockRel l e cls z v₀).toLinearMap).subtypeL

variable {ι : Type} {L : List ι} {q : ι → ℕ} {ends : ι → V × V}
  {f : ∀ i, ℝ → (V → Coord (n + 2)) × E →
    (((V → Coord (n + 2)) × E) × ℝ) [⋀^Fin (q i)]→L[ℝ] ℝ}
  {x : (V → Coord (n + 2)) × E} {M : (V → Coord (n + 2)) × E →L[ℝ] NormalMotions n N}
  {S : Coord (n + 2) →L[ℝ] ((V → Coord (n + 2)) × E) →L[ℝ] Coord (n + 2)}
  {F : ι → PairKernel n N} [FiniteDimensional ℝ E] {k d : ℕ}

/-- A product of pair parts of one block is the product of the kernels on motions and the
relative positions of the block. -/
theorem factorValue_pairParts_eq (he : l e = 1) (hv₀ : v₀ ∈ seamSet l z)
    (hsub : ∀ i ∈ L, (ends i).1 ∈ blockSet l cls z v₀ ∧ (ends i).2 ∈ blockSet l cls z v₀)
    (hM : ∀ w, M (stratumRel l e cls z w) = 0)
    (hS : ∀ d w, S d (stratumRel l e cls z w) = 0) (hSl : ∀ d w, l (S d w) = 0)
    (hF : ∀ i ∈ L, IsPairPart (stratumRel l e cls z) x (seamPairMap l (ends i).1 (ends i).2) M S
      (F i) (f i 1))
    (c : Fin k → LinearMap.ker (stratumRel l e cls z).toLinearMap)
    (b₁ : Basis (Fin d) ℝ (LinearMap.range (blockRel l e cls z v₀).toLinearMap))
    (y : LinearMap.range (blockRel l e cls z v₀).toLinearMap) :
    factorValue L q f (Fin.append (fun i => (c i).1) fun j => (b₁ j).1) 1 (x + y.1) =
      wedgeValue (L.map fun i =>
        (⟨n + 1, kernelFactor (F i) (blockPair l e cls z v₀ (ends i).1 (ends i).2) y⟩ :
          HomForm (NormalMotions n N × LinearMap.range (blockRel l e cls z v₀).toLinearMap)))
        (Fin.append (fun j => (M (c j).1, 0)) fun j => (0, b₁ j)) := by
  obtain ⟨Γ, hΓ⟩ := exists_blockShear (cls := cls) he hv₀ S hSl
  have hRY : ∀ w : LinearMap.range (blockRel l e cls z v₀).toLinearMap,
      stratumRel l e cls z w.1 = w.1 := by
    rintro ⟨_, w, rfl⟩
    exact stratumRel_blockRel he w
  let K := LinearMap.ker (stratumRel l e cls z).toLinearMap
  let Y := LinearMap.range (blockRel l e cls z v₀).toLinearMap
  let ι₁ : K × Y →L[ℝ] ((V → Coord (n + 2)) × E) × ℝ :=
    (ContinuousLinearMap.inl ℝ _ ℝ).comp (K.subtypeL.coprod Y.subtypeL)
  let Λ : K × Y →L[ℝ] NormalMotions n N × Y :=
    ((M.comp K.subtypeL).comp (ContinuousLinearMap.fst ℝ K Y)).prod
      (ContinuousLinearMap.snd ℝ K Y +
        ((Γ y).comp K.subtypeL).comp (ContinuousLinearMap.fst ℝ K Y))
  let v : Fin (k + d) → K × Y :=
    Fin.append (fun i => (c i, (0 : Y))) fun j => ((0 : K), b₁ j)
  let Φ : List (HomForm (NormalMotions n N × Y)) := L.map fun i =>
    ⟨n + 1, kernelFactor (F i) (blockPair l e cls z v₀ (ends i).1 (ends i).2) y⟩
  have hlist : (L.map fun i => (⟨q i, f i 1 (x + y.1)⟩ :
      HomForm (((V → Coord (n + 2)) × E) × ℝ))).map (fun a : HomForm _ => a.comp ι₁) =
      Φ.map fun a : HomForm _ => a.comp Λ := by
    simp only [Φ, List.map_map]
    refine List.map_congr_left fun i hi => ?_
    obtain ⟨hk', hP⟩ := hF i hi
    refine homForm_ext hk'.symm fun u => ?_
    show f i 1 (x + y.1) (fun m => ((u m).1.1 + (u m).2.1, 0)) =
      F i (seamPairMap l (ends i).1 (ends i).2 y.1) fun m => (M (u (Fin.cast hk' m)).1.1,
        seamPairMap l (ends i).1 (ends i).2
          ((u (Fin.cast hk' m)).2.1 + (Γ y (u (Fin.cast hk' m)).1.1).1))
    rw [hP y.1 (hRY y)]
    refine congrArg _ (funext fun m => ?_)
    have hc0 : stratumRel l e cls z (u (Fin.cast hk' m)).1.1 = 0 := (u (Fin.cast hk' m)).1.2
    obtain ⟨-, hd⟩ := hΓ y (u (Fin.cast hk' m)).1.1 _ (hsub i hi).1
    have hl2 := (hΓ y (u (Fin.cast hk' m)).1.1 _ (hsub i hi).2).1
    have hMw : M (u (Fin.cast hk' m)).2.1 = 0 := by rw [← hRY]; exact hM _
    have hSw : ∀ d, S d (u (Fin.cast hk' m)).2.1 = 0 := fun d => by rw [← hRY]; exact hS d _
    simp only [map_add, hc0, hRY, hMw, hSw, add_zero, zero_add]
    refine congrArg _ (congrArg _ ?_)
    rw [seamPairMap_apply, seamPairMap_apply, hd _ (hsub i hi).2, hl2]
  have h := congrArg (fun l => wedgeValue l v) hlist
  simp only [wedgeValue_map_comp] at h
  rw [← wedgeValue_append_shift b₁ _ (fun j => M (c j).1) fun j => Γ y (c j).1]
  refine Eq.trans ?_ (h.trans (congrArg _ (funext fun m => ?_)))
  · refine congrArg _ (funext fun m => ?_)
    refine Fin.addCases (fun i => ?_) (fun j => ?_) m <;> simp [ι₁, v, K, Y]
  · refine Fin.addCases (fun i => ?_) (fun j => ?_) m <;> simp [Λ, v, K, Y]

variable [MeasurableSpace E] [BorelSpace E]
  {ν₁ : Measure (LinearMap.range (blockRel l e cls z v₀).toLinearMap)} [ν₁.IsAddHaarMeasure]

/-- **The pair parts of one block integrate to zero** on any motions of the stratum. -/
theorem integral_pairParts_eq_zero (he : l e = 1) (hv₀ : v₀ ∈ seamSet l z)
    {A : Coord (n + 2) →L[ℝ] Coord N} (hA : A ∈ immersive)
    (hsub : ∀ i ∈ L, (ends i).1 ∈ blockSet l cls z v₀ ∧ (ends i).2 ∈ blockSet l cls z v₀ ∧
      (ends i).1 ≠ (ends i).2)
    (hM : ∀ w, M (stratumRel l e cls z w) = 0) (hMl : ∀ w c, l (M w c) = 0)
    (hS : ∀ d w, S d (stratumRel l e cls z w) = 0) (hSl : ∀ d w, l (S d w) = 0)
    (hF : ∀ i ∈ L, IsReflectionOdd A l (F i) ∧ IsRoundKernel A l (F i) ∧
      IsPairPart (stratumRel l e cls z) x (seamPairMap l (ends i).1 (ends i).2) M S (F i) (f i 1))
    (hloop : L.length ≤ (blockSet l cls z v₀).card ∨
      (n = 1 ∧ 2 * L.length < 3 * (blockSet l cls z v₀).card))
    (b₁ : Basis (Fin d) ℝ (LinearMap.range (blockRel l e cls z v₀).toLinearMap))
    (hk : (L.map q).sum = k + d)
    (c : Fin k → LinearMap.ker (stratumRel l e cls z).toLinearMap)
    (hint : Integrable (fun y => factorValue L q f
      (Fin.append (fun i => (c i).1) fun j => (b₁ j).1) 1 (x + y.1)) ν₁) :
    ∫ y, factorValue L q f (Fin.append (fun i => (c i).1) fun j => (b₁ j).1) 1 (x + y.1) ∂ν₁ =
      0 := by
  classical
  have hl0 : l ≠ 0 := fun h => by simp [h] at he
  simp only [factorValue_pairParts_eq he hv₀ (fun i hi => ⟨(hsub i hi).1, (hsub i hi).2.1⟩) hM hS
    hSl (fun i hi => (hF i hi).2.2) c b₁] at hint ⊢
  have hT : ∀ O : Coord (n + 2) →L[ℝ] Coord (n + 2), (∀ x, O (O x) = x) → (∀ x, l (O x) = l x) →
      LinearMap.det O.toLinearMap = -1 →
      ∃ T : LinearMap.range (blockRel l e cls z v₀).toLinearMap ≃L[ℝ]
          LinearMap.range (blockRel l e cls z v₀).toLinearMap,
        (∀ i ∈ L, ∀ y, blockPair l e cls z v₀ (ends i).1 (ends i).2 (T y) =
          (O (blockPair l e cls z v₀ (ends i).1 (ends i).2 y).1,
            (blockPair l e cls z v₀ (ends i).1 (ends i).2 y).2)) ∧
        LinearMap.det (T : LinearMap.range (blockRel l e cls z v₀).toLinearMap →L[ℝ]
          LinearMap.range (blockRel l e cls z v₀).toLinearMap).toLinearMap = (-1) ^
            ((blockSet l cls z v₀).card - 1) :=
    fun O hO hOl hdet => by
    obtain ⟨T, hd, hh, hdetT⟩ := exists_blockReflection (cls := cls) he hv₀ O hO hOl
    exact ⟨T, fun i hi y => Prod.ext (hd y _ (hsub i hi).1 _ (hsub i hi).2.1)
      (hh y _ (hsub i hi).2.1), hdetT.trans (by rw [hdet])⟩
  have hcard : 1 ≤ (blockSet l cls z v₀).card := Finset.card_pos.2 ⟨_, blockRoot_mem_blockSet hv₀⟩
  obtain ⟨m', hm⟩ := Nat.exists_eq_add_of_le hcard
  have hd : d = m' * (n + 2) + 1 := by
    rw [show m' = (blockSet l cls z v₀).card - 1 by omega, ← finrank_range_blockRel he hv₀,
      finrank_eq_card_basis b₁,
      Fintype.card_fin]
  have hlen : L.length * (n + 1) = k + (m' * (n + 2) + 1) := by
    rw [← hd, ← hk, List.map_congr_left (g := fun _ => n + 1) fun i hi =>
      (hF i hi).2.2.choose.symm, List.map_const', List.sum_replicate, smul_eq_mul]
  by_cases hsmall : L.length ≤ (blockSet l cls z v₀).card
  · have hm' : L.length = m' + 1 := by
      refine le_antisymm (by omega) (Nat.lt_of_not_le fun h => ?_)
      have := Nat.mul_le_mul_right (n + 1) h
      nlinarith
    rw [hm'] at hlen
    exact integral_oddKernels_eq_zero hA hl0 b₁ _ L F (fun i hi => (hF i hi).1) hT
      ⟨m', by omega⟩ (by nlinarith) _ hint
  obtain ⟨rfl, h⟩ := hloop.resolve_left hsmall
  have hkm : k = 0 ∨ k = 1 := by omega
  rcases hkm with rfl | rfl
  · have hΦ : ∀ (Φ : List (HomForm (NormalMotions 1 N ×
        LinearMap.range (blockRel l e cls z v₀).toLinearMap))) (m : Fin 0 → NormalMotions 1 N),
        wedgeValue Φ (Fin.append (fun j => (m j, 0)) fun j => (0, b₁ j)) =
          wedgeValue (Φ.map fun a : HomForm _ => a.comp (ContinuousLinearMap.inr ℝ
            (NormalMotions 1 N) (LinearMap.range (blockRel l e cls z v₀).toLinearMap))) b₁ :=
      fun Φ m => by
      rw [wedgeValue_map_comp, show (fun j => ((m j, 0) : NormalMotions 1 N ×
          LinearMap.range (blockRel l e cls z v₀).toLinearMap)) = Fin.elim0 from
        Subsingleton.elim _ _, Fin.elim0_append]
      exact (wedgeValue_congr_cast Φ (zero_add d) _).symm
    simp only [hΦ, List.map_map] at hint ⊢
    exact integral_roundBlock_eq_zero he cls z hv₀ rfl hA ν₁ b₁ L (fun j => (ends j).1)
      (fun j => (ends j).2) hsub (by omega) (by omega) F (fun j hj => (hF j hj).2.1) hint
  · exact integral_oddKernels_eq_zero_of_surface rfl hA hl0 b₁ _ L F (fun i hi => (hF i hi).1)
      hT _ fun w => hMl _ w

/-- **The flat vanishing at a point `x` of a stratum.**  The flat factors at width one are sums of
base parts and of pair parts with odd kernels, round at a seam surface, and every block has few
loops. -/
theorem integral_factorValue_eq_zero_of_parts (he : l e = 1) (cls : V → Q)
    (z : (V → Coord (n + 2)) × E) (hz : (seamSet l z).Nonempty)
    (ν : Measure (LinearMap.range (stratumRel l e cls z).toLinearMap)) [ν.IsAddHaarMeasure]
    {M₀ : ℕ} (b : Basis (Fin M₀) ℝ ((V → Coord (n + 2)) × E))
    (x : (V → Coord (n + 2)) × E)
    (A : V → Coord (n + 2) →L[ℝ] Coord N) (hA : ∀ v ∈ seamSet l z, A v ∈ immersive)
    (M : V → (V → Coord (n + 2)) × E →L[ℝ] NormalMotions n N)
    (hM : ∀ v w, M v (stratumRel l e cls z w) = 0) (hMl : ∀ v w c, l (M v w c) = 0)
    (S : V → Coord (n + 2) →L[ℝ] ((V → Coord (n + 2)) × E) →L[ℝ] Coord (n + 2))
    (hS : ∀ v d w, S v d (stratumRel l e cls z w) = 0) (hSl : ∀ v d w, l (S v d w) = 0)
    {ι : Type} {L : List ι} (hL : L.Nodup) (q : ι → ℕ) (ends : ι → V × V)
    (flat : ∀ i, ℝ → (V → Coord (n + 2)) × E →
      (((V → Coord (n + 2)) × E) × ℝ) [⋀^Fin (q i)]→L[ℝ] ℝ)
    (parts : ι → ℕ) (hparts : ∀ i, 0 < parts i)
    (part : ∀ i, Fin (parts i) → ℝ → (V → Coord (n + 2)) × E →
      (((V → Coord (n + 2)) × E) × ℝ) [⋀^Fin (q i)]→L[ℝ] ℝ)
    (hflat : ∀ i ∈ L, ∀ w, flat i 1 w = ∑ p, part i p 1 w)
    (hkind : ∀ i ∈ L, ∀ p, IsBasePart (stratumRel l e cls z) x (part i p 1) ∨
      ((ends i).1, (ends i).2) ∈ collapsedPairs l cls z ∧ ∃ F : PairKernel n N,
        IsReflectionOdd (A (blockRoot cls z (ends i).1)) l F ∧
        IsRoundKernel (A (blockRoot cls z (ends i).1)) l F ∧
        IsPairPart (stratumRel l e cls z) x (seamPairMap l (ends i).1 (ends i).2)
          (M (blockRoot cls z (ends i).1)) (S (blockRoot cls z (ends i).1)) F (part i p 1))
    (hloops : ∀ v₀ ∈ seamSet l z, HasLowLoops L ends n (blockSet l cls z v₀))
    (hterm : ∀ p : ∀ i, Fin (parts i), Integrable (fun y =>
      factorValue L q (fun i => part i (p i)) b 1 (x + y.1)) ν)
    (hblock : ∀ (p : ∀ i, Fin (parts i)) (v₀ : V) (d : ℕ)
      (ν₁ : Measure (LinearMap.range (blockRel l e cls z v₀).toLinearMap)) [ν₁.IsAddHaarMeasure]
      (b₁ : Basis (Fin d) ℝ (LinearMap.range (blockRel l e cls z v₀).toLinearMap))
      (L' : List ι), L'.Sublist L → ∀ (k : ℕ)
        (c : Fin k → LinearMap.ker (stratumRel l e cls z).toLinearMap),
        (∀ i ∈ L', (ends i).1 ∈ blockSet l cls z v₀ ∧ (ends i).2 ∈ blockSet l cls z v₀) →
        Integrable (fun y => factorValue L' q (fun i => part i (p i))
          (Fin.append (fun i => (c i).1) fun j => (b₁ j).1) 1 (x + y.1)) ν₁) :
    ∫ y, factorValue L q flat b 1 (x + y.1) ∂ν = 0 := by
  classical
  obtain ⟨v₀, hv₀⟩ := hz
  have key := integral_factorValue_eq_zero_of_sum (μ := ν) hL q flat parts hparts part
    (fun y : LinearMap.range (stratumRel l e cls z).toLinearMap => x + y.1) (⇑b)
    (fun i hi y => hflat i hi _)
  refine key hterm fun p => ?_
  have hRR : ∀ w, stratumRel l e cls z (stratumRel l e cls z w) = stratumRel l e cls z w :=
    stratumRel_stratumRel he
  have hRQ : ∀ w, stratumRel l e cls z (blockRel l e cls z v₀ w) = blockRel l e cls z v₀ w :=
    stratumRel_blockRel he
  have hfix : ∀ y ∈ LinearMap.range (stratumRel l e cls z).toLinearMap,
      stratumRel l e cls z y = y := by
    rintro _ ⟨w, rfl⟩
    exact hRR w
  -- the pair parts in the block and the other parts
  let P : ι → Prop := fun i =>
    ¬IsBasePart (stratumRel l e cls z) x (part i (p i) 1) ∧
      (ends i).1 ∈ blockSet l cls z v₀ ∧ (ends i).2 ∈ blockSet l cls z v₀
  set L₁ := L.filter fun i => decide (P i)
  set L₂ := L.filter fun i => !decide (P i)
  have hL₁ : ∀ i ∈ L₁, i ∈ L ∧ P i := fun i hi => by simpa [L₁] using hi
  have hpairs : ∀ i ∈ L₁, ((ends i).1, (ends i).2) ∈ collapsedPairs l cls z ∧
      ∃ F : PairKernel n N, IsReflectionOdd (A (blockRoot cls z v₀)) l F ∧
        IsRoundKernel (A (blockRoot cls z v₀)) l F ∧
        IsPairPart (stratumRel l e cls z) x (seamPairMap l (ends i).1 (ends i).2)
          (M (blockRoot cls z v₀)) (S (blockRoot cls z v₀)) F (part i (p i) 1) :=
    fun i hi => by
    obtain ⟨hiL, hnb, hu, -⟩ := hL₁ i hi
    obtain ⟨hc, hF⟩ := (hkind i hiL (p i)).resolve_left hnb
    rw [blockRoot_of_mem_blockSet hu] at hF
    exact ⟨hc, hF⟩
  let F : ι → PairKernel n N := fun i => if h : i ∈ L₁ then (hpairs i h).2.choose else 0
  have hF : ∀ i ∈ L₁, IsReflectionOdd (A (blockRoot cls z v₀)) l (F i) ∧
      IsRoundKernel (A (blockRoot cls z v₀)) l (F i) ∧
      IsPairPart (stratumRel l e cls z) x (seamPairMap l (ends i).1 (ends i).2)
        (M (blockRoot cls z v₀)) (S (blockRoot cls z v₀)) (F i) (part i (p i) 1) := fun i hi => by
    simp only [F, dif_pos hi]
    exact (hpairs i hi).2.choose_spec
  set d := finrank ℝ (LinearMap.range (blockRel l e cls z v₀).toLinearMap)
  let ν₁ : Measure (LinearMap.range (blockRel l e cls z v₀).toLinearMap) := Measure.addHaar
  have : ν₁.IsAddHaarMeasure := inferInstanceAs (Measure.addHaar :
    Measure (LinearMap.range (blockRel l e cls z v₀).toLinearMap)).IsAddHaarMeasure
  let b₁ := Module.finBasis ℝ (LinearMap.range (blockRel l e cls z v₀).toLinearMap)
  refine integral_factorValue_eq_zero_of_block he cls z v₀ ν ν₁ b b₁
    (List.filter_append_perm (fun i => decide (P i)) L).symm q (fun i => part i (p i)) x
    (fun i hi y hy => ?_) (fun i hi y hy => ?_) fun k hk c => ?_
  · obtain ⟨-, -, hu, hv⟩ := hL₁ i hi
    exact (hF i hi).2.2.comp_of_fixed hRR hRQ (blockRel_stratumRel he)
      (fun w => by simp only [seamPairMap_apply, sub_blockRel w hu hv, height_blockRel he w hv])
      (hM _) (hS _) (hfix y hy)
  · have hiL : i ∈ L ∧ ¬P i := by simpa [L₂] using hi
    by_cases hb : IsBasePart (stratumRel l e cls z) x (part i (p i) 1)
    · exact hb.comp_of_sub hRR hRQ (hfix y hy)
    obtain ⟨hc, G, -, -, hP⟩ := (hkind i hiL.1 (p i)).resolve_left hb
    obtain ⟨-, hus, hvs, hcl, hpt⟩ := mem_collapsedPairs.1 hc
    have hiff : (ends i).1 ∈ blockSet l cls z v₀ ↔ (ends i).2 ∈ blockSet l cls z v₀ := by
      simp [mem_blockSet, hus, hvs, hcl, hpt]
    have hnot : (ends i).1 ∉ blockSet l cls z v₀ := fun h => hiL.2 ⟨hb, h, hiff.1 h⟩
    exact hP.comp_of_killed hRR hRQ
      (fun w => by simp [seamPairMap_apply, blockRel_of_notMem w hnot,
        blockRel_of_notMem w (mt hiff.2 hnot)]) (hM _) (hS _) (hfix y hy)
  have hint := hblock p v₀ d ν₁ b₁ L₁ List.filter_sublist k c fun i hi => (hL₁ i hi).2.2
  refine ⟨hint, integral_pairParts_eq_zero he hv₀
    (hA (blockRoot cls z v₀) (mem_blockSet.1 (blockRoot_mem_blockSet hv₀)).1)
    (fun i hi => ⟨(hL₁ i hi).2.2.1, (hL₁ i hi).2.2.2, (mem_collapsedPairs.1 (hpairs i hi).1).1⟩)
    (hM _) (hMl _) (hS _) (hSl _) hF ?_ b₁ hk c hint⟩
  have hcount : L₁.length ≤ L.countP fun i => decide ((ends i).1 ≠ (ends i).2 ∧
      (ends i).1 ∈ blockSet l cls z v₀ ∧ (ends i).2 ∈ blockSet l cls z v₀) := by
    rw [← List.countP_eq_length_filter]
    exact List.countP_mono_left fun i hiL h => by
      simp only [decide_eq_true_eq] at h ⊢
      exact ⟨(mem_collapsedPairs.1 ((hkind i hiL (p i)).resolve_left h.1).1).1, h.2⟩
  exact (hloops v₀ hv₀).imp hcount.trans fun ⟨hn, h⟩ =>
    ⟨hn, lt_of_le_of_lt (Nat.mul_le_mul_left 2 hcount) h⟩

end QuantisationTheory.BVBFV.ClusterLimit

end
