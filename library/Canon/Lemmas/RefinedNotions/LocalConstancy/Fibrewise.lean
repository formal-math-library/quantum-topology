/-
Operators on the fields of Euclidean space, applied in every level of the next coordinate.
-/
import Canon.Lemmas.FurtherTheory.BV.PlaneDeRham
import Canon.Lemmas.RefinedNotions.LocalConstancy.ApplyFamily
import Canon.Lemmas.RefinedNotions.LocalConstancy.Partial
import Canon.Lemmas.FurtherNotions.ClassicalObservables.Relations

/-!
# Fibrewise operators

An operator on the fields of `ℝⁿ` acts on those of `ℝⁿ⁺¹` in every level of the last coordinate.
This keeps polydifferential operators, composites and partial derivatives, and the operators that
arise commute with the derivative in the last coordinate.

## Main definitions

* `BVTheory.joinPoint`, `BVTheory.initPoint`: points of `ℝⁿ⁺¹` as points of `ℝⁿ` in a level.
* `BVTheory.fibreOp`: the operator in every level.

## Main results

* `BVTheory.IsPolyDifferentialOperator.fibreOp`, `BVTheory.IsInsertion.fibreOp`
* `BVTheory.compositeFamily_fibreOp`: composites.
* `BVTheory.fibreOp_partialFamily`: derivatives within the levels.
* `BVTheory.compositeFamily_fibreOp_partialFamily`: the derivative across the levels.
-/

open scoped Manifold ContDiff Topology
open Finset FurtherNotions.PolyDifferential FurtherNotions.ClassicalObservables
open FurtherTheory.BVExamples (euclideanBundle projectField_euclideanBundle)

noncomputable section

namespace BVTheory

variable {n k l : ℕ}

/-- The point of `ℝⁿ⁺¹` over `x` with last coordinate `t`. -/
def joinPoint (x : EuclideanSpace ℝ (Fin n)) (t : ℝ) : EuclideanSpace ℝ (Fin (n + 1)) :=
  WithLp.toLp 2 (Fin.snoc (α := fun _ => ℝ) x t)

/-- The first `n` coordinates of a point of `ℝⁿ⁺¹`. -/
def initPoint (y : EuclideanSpace ℝ (Fin (n + 1))) : EuclideanSpace ℝ (Fin n) :=
  WithLp.toLp 2 fun i => y i.castSucc

@[simp]
theorem joinPoint_last (x : EuclideanSpace ℝ (Fin n)) (t : ℝ) : joinPoint x t (Fin.last n) = t := by
  simp [joinPoint]

@[simp]
theorem initPoint_joinPoint (x : EuclideanSpace ℝ (Fin n)) (t : ℝ) :
    initPoint (joinPoint x t) = x := by
  ext i
  simp [initPoint, joinPoint]

@[simp]
theorem joinPoint_initPoint (y : EuclideanSpace ℝ (Fin (n + 1))) :
    joinPoint (initPoint y) (y (Fin.last n)) = y := by
  ext i
  induction i using Fin.lastCases with
  | last => simp
  | cast i => simp [initPoint, joinPoint]

theorem joinPoint_add_smul (x v : EuclideanSpace ℝ (Fin n)) (t r c : ℝ) :
    joinPoint (x + c • v) (t + c * r) = joinPoint x t + c • joinPoint v r := by
  ext i
  induction i using Fin.lastCases with
  | last => simp
  | cast i => simp [joinPoint]

theorem joinPoint_single (i : Fin n) :
    joinPoint (EuclideanSpace.single i 1) 0 = EuclideanSpace.single i.castSucc 1 := by
  ext j
  induction j using Fin.lastCases with
  | last => simp [(Fin.castSucc_lt_last i).ne']
  | cast j => simp [joinPoint, Pi.single_apply]

theorem joinPoint_zero_one :
    joinPoint (0 : EuclideanSpace ℝ (Fin n)) 1 = EuclideanSpace.single (Fin.last n) 1 := by
  ext j
  induction j using Fin.lastCases with
  | last => simp
  | cast j => simp [joinPoint, (Fin.castSucc_lt_last j).ne]

theorem contDiff_joinPoint : ContDiff ℝ ∞ fun q : EuclideanSpace ℝ (Fin n) × ℝ =>
    joinPoint q.1 q.2 := by
  refine (contDiff_piLp 2).2 fun i => ?_
  induction i using Fin.lastCases with
  | last => simpa [joinPoint] using contDiff_snd
  | cast i =>
    simpa [joinPoint, Function.comp_def] using
      (EuclideanSpace.proj i : EuclideanSpace ℝ (Fin n) →L[ℝ] ℝ).contDiff.comp contDiff_fst

theorem contDiff_initPoint : ContDiff ℝ ∞ (initPoint : EuclideanSpace ℝ (Fin (n + 1)) → _) :=
  (contDiff_piLp 2).2 fun i =>
    (EuclideanSpace.proj i.castSucc : EuclideanSpace ℝ (Fin (n + 1)) →L[ℝ] ℝ).contDiff

variable {E : FieldBundle n (EuclideanSpace ℝ (Fin n))}

/-- An array on a power of `ℝⁿ⁺¹`, restricted to the points with given last coordinates. -/
def levelKernel (t : Fin k → ℝ) (s : Kernel (euclideanBundle (n + 1) E.degree) k) : Kernel E k :=
  fun x => s fun i => joinPoint (x i) (t i)

/-- The restrictions of a smooth array form a smooth family. -/
theorem contDiff_levelKernel {s : Kernel (euclideanBundle (n + 1) E.degree) k}
    (hs : IsSmoothKernel s) :
    ContDiff ℝ ∞ fun q : (Fin k → ℝ) × (Fin k → EuclideanSpace ℝ (Fin n)) =>
      levelKernel q.1 s q.2 :=
  (isSmoothKernel_iff_contDiff.1 hs).comp (contDiff_pi.2 fun i => contDiff_joinPoint.comp
    (((contDiff_apply ℝ _ i).comp contDiff_snd).prodMk ((contDiff_apply ℝ ℝ i).comp contDiff_fst)))

/-- A restriction of a smooth array is smooth. -/
theorem IsSmoothKernel.levelKernel {s : Kernel (euclideanBundle (n + 1) E.degree) k}
    (hs : IsSmoothKernel s) (t : Fin k → ℝ) : IsSmoothKernel (levelKernel t s : Kernel E k) :=
  isSmoothKernel_iff_contDiff.2 ((contDiff_levelKernel hs).comp (contDiff_const.prodMk contDiff_id))

/-- The operator in every level of the last coordinate. -/
def fibreOp (B : MultiOp E k) : MultiOp (euclideanBundle (n + 1) E.degree) k :=
  fun s y => B (levelKernel (fun _ => y (Fin.last n)) s) (initPoint y)

/-- **An operator of finite order in every level** is one on the product. -/
theorem HasFiniteOrder.fibreOp {B : MultiOp E k} (hB : HasFiniteOrder B) :
    HasFiniteOrder (fibreOp B) := by
  obtain ⟨D, ⟨r, hD⟩, hBD⟩ := hB
  have := boundaryless_powModel n k
  let lev : (Fin k → EuclideanSpace ℝ (Fin (n + 1))) → Fin k → ℝ := fun z i => z i (Fin.last n)
  let ini : (Fin k → EuclideanSpace ℝ (Fin (n + 1))) → Fin k → EuclideanSpace ℝ (Fin n) :=
    fun z i => initPoint (z i)
  let D' : Kernel (euclideanBundle (n + 1) E.degree) k →
      (Fin k → EuclideanSpace ℝ (Fin (n + 1))) → Fin E.size → ℝ := fun s z =>
    D (levelKernel (lev z) s) (ini z)
  have hcomm : ∀ (fs : List ((Fin k → EuclideanSpace ℝ (Fin (n + 1))) → ℝ))
      (s : Kernel (euclideanBundle (n + 1) E.degree) k)
      (z : Fin k → EuclideanSpace ℝ (Fin (n + 1))),
      iteratedCommutator fs D' s z = iteratedCommutator (fs.map fun f
        (x : Fin k → EuclideanSpace ℝ (Fin n)) => f fun i => joinPoint (x i) (lev z i))
          D (levelKernel (lev z) s) (ini z) := by
    intro fs
    induction fs with
    | nil => exact fun _ _ => rfl
    | cons f fs ih =>
      intro s z
      change iteratedCommutator fs D' (f • s) z - f z • iteratedCommutator fs D' s z = _
      rw [ih, ih]
      have hz : f z = f fun i => joinPoint (ini z i) (lev z i) :=
        congrArg f (funext fun i => (joinPoint_initPoint (z i)).symm)
      rw [hz]
      rfl
  refine ⟨D', ⟨r, fun s hs => ?_, fun s t hs ht => funext fun z => ?_,
    fun c s hs => funext fun z => ?_, fun fs hfs hf s hs => funext fun z => ?_⟩,
    fun s hs y => hBD _ (hs.levelKernel _) _⟩
  · have hlev : ContMDiff (powModel (n + 1) k) 𝓘(ℝ, Fin k → ℝ) ∞ lev :=
      contMDiff_pow_iff_contDiff.2 (contDiff_pi.2 fun i =>
        (EuclideanSpace.proj (Fin.last n) : EuclideanSpace ℝ (Fin (n + 1)) →L[ℝ] ℝ).contDiff.comp
          (contDiff_apply ℝ _ i))
    have hini : ContMDiff (powModel (n + 1) k) (powModel n k) ∞ ini :=
      contMDiff_pow_iff.2 fun i => contDiff_initPoint.contMDiff.comp (contMDiff_pow_apply i)
    exact (hD.contMDiff_apply_family (IP := 𝓘(ℝ, Fin k → ℝ)) (Φ := fun t => levelKernel t s)
      ((contDiff_levelKernel hs).contMDiff.comp
        (contMDiff_fst.prodMk_space (contMDiff_pow_id.comp contMDiff_snd)))).comp
      (hlev.prodMk hini)
  · exact congrFun (hD.map_add _ _ (IsSmoothKernel.levelKernel hs _)
      (IsSmoothKernel.levelKernel ht _)) _
  · exact congrFun (hD.map_smul c _ (IsSmoothKernel.levelKernel hs _)) _
  · rw [hcomm, hD.iteratedCommutator_eq_zero _ (by simpa using hfs) ?_ _
      (IsSmoothKernel.levelKernel hs _)]
    · rfl
    · intro g hg
      obtain ⟨f, hf', rfl⟩ := List.mem_map.1 hg
      exact contMDiff_pow_iff_contDiff.2 ((contMDiff_pow_iff_contDiff.1 (hf f hf')).comp
        (contDiff_pi.2 fun i => contDiff_joinPoint.comp
          ((contDiff_apply ℝ _ i).prodMk contDiff_const)))

/-- **A differential operator in every level** is one on the product. -/
theorem IsPolyDifferentialOperator.fibreOp {B : MultiOp E k} (hB : IsPolyDifferentialOperator B) :
    IsPolyDifferentialOperator (fibreOp B) := by
  refine isPolyDifferentialOperator_iff_exists_hasFiniteOrder.2 fun y => ?_
  obtain ⟨B', hB', h⟩ := isPolyDifferentialOperator_iff_exists_hasFiniteOrder.1 hB (initPoint y)
  exact ⟨_, hB'.fibreOp, (contDiff_initPoint.continuous.continuousAt.eventually h).mono
    fun z hz s hs => hz _ (hs.levelKernel _)⟩

/-- An operator in every level permutes its arguments as the operator does. -/
theorem fibreOp_reindex {B : MultiOp E k} (hB : ∀ (π : Equiv.Perm (Fin k)) s, IsSmoothKernel s →
    B (reindex π s) = B s) (π : Equiv.Perm (Fin k))
    {s : Kernel (euclideanBundle (n + 1) E.degree) k} (hs : IsSmoothKernel s) :
    fibreOp B (reindex π s) = fibreOp B s :=
  funext fun y => congrFun (hB π (levelKernel (fun _ => y (Fin.last n)) s) (hs.levelKernel _)) _

/-- **An insertion in every level** is one on the product. -/
theorem IsInsertion.fibreOp {e : ℤ} {B : MultiOp E k} (hB : IsInsertion e B)
    (hBD : IsPolyDifferentialOperator B) : IsInsertion e (fibreOp B) :=
  hBD.fibreOp.isInsertion (fun s _ => by rw [projectKernel_of_proj_eq_one fun _ => rfl])
    (fun s hs y a h => (onSmooth_apply (fun v => B v (initPoint y) a) (hs.levelKernel _)).symm.trans
      ((hB.isOfDegree _ _).apply_eq_zero (hB.isDistribution _ _) (hB.isCompact_distSupport _ _)
        (hs.levelKernel _) fun x α hα => h _ α (by
          change E.wordDegree α + e = E.degree a
          omega)))
    (fun s _ => projectField_euclideanBundle _ _)
    fun π _ hs => fibreOp_reindex hB.apply_reindex π hs

/-- An operator in the first places, in one level. -/
theorem levelKernel_applyFirst (B : MultiOp E k) (t : ℝ)
    (s : Kernel (euclideanBundle (n + 1) E.degree) (k + l)) :
    (levelKernel (fun _ => t) (applyFirst (fibreOp B) s) : Kernel E (1 + l)) =
      applyFirst B (levelKernel (fun _ => t) s) := by
  funext x γ
  change B _ (initPoint (joinPoint _ _)) _ = B _ _ _
  rw [initPoint_joinPoint]
  refine congrArg (fun w => B w _ _) (funext fun x' => funext fun α => ?_)
  refine congrArg (fun z => s z _) (funext fun i => ?_)
  refine Fin.addCases (fun i => ?_) (fun i => ?_) i
  · simp
  · simp

/-- **Operators in every level are composed in every level.** -/
theorem compositeFamily_fibreOp (P Q : (k : ℕ) → MultiOp E k) (q : ℕ)
    (s : Kernel (euclideanBundle (n + 1) E.degree) q) :
    compositeFamily (fun k => fibreOp (P k)) (fun k => fibreOp (Q k)) q s =
      fibreOp (compositeFamily P Q q) s := by
  funext y a
  simp only [compositeFamily, fibreOp, Finset.sum_apply]
  refine Finset.sum_congr rfl fun p _ => Finset.sum_congr rfl fun π _ => ?_
  exact congrArg (fun w => P _ w (initPoint y) a) (levelKernel_applyFirst _ _ _)

/-- The derivative in every level is the derivative in the same direction. -/
theorem fibreOp_partialFamily (v : EuclideanSpace ℝ (Fin n)) : ∀ (k : ℕ)
    {s : Kernel (euclideanBundle (n + 1) E.degree) k}, IsSmoothKernel s →
      fibreOp (partialFamily v k : MultiOp E k) s = partialFamily (joinPoint v 0) k s
  | 0, _, _ => rfl
  | 1, s, hs => funext fun y => funext fun a => by
    refine (slotDeriv_eq_deriv v (hs.levelKernel _) 0 _ _).trans
      (Eq.trans ?_ (slotDeriv_eq_deriv (joinPoint v 0) hs 0 _ _).symm)
    refine congrArg (fun f => deriv f 0) (funext fun t => congrArg (fun z => s z _)
      (funext fun i => ?_))
    obtain rfl := Subsingleton.elim i 0
    have h := joinPoint_add_smul (initPoint y) v (y (Fin.last n)) 0 t
    simpa using h
  | _ + 2, _, _ => rfl

/-- The other operators of the family of a derivative vanish. -/
theorem partialFamily_of_ne (v : EuclideanSpace ℝ (Fin n)) (hk : k ≠ 1) :
    (partialFamily v k : MultiOp E k) = 0 := by
  rcases k with _ | _ | k
  exacts [rfl, absurd rfl hk, rfl]

section

variable {e : ℤ} {P : (k : ℕ) → MultiOp E k} (hP : ∀ k, IsInsertion e (P k))
  (v : EuclideanSpace ℝ (Fin n)) {q : ℕ} {s : Kernel E q} (hs : IsSmoothKernel s)
include hP hs

/-- **An operator after the derivative**: all points of the array move. -/
theorem compositeFamily_partialFamily :
    compositeFamily P (partialFamily v) q s = P q fun y => fderiv ℝ s y fun _ => v := by
  have hsum : (fun y => fderiv ℝ s y fun _ => v) = ∑ j, slotDeriv j v s := by
    funext y
    rw [Finset.sum_apply]
    simp only [slotDeriv]
    rw [← map_sum, Finset.univ_sum_single]
  rw [hsum, (hP q).map_sum _ fun j _ => hs.slotDeriv v j]
  have hzero : ∀ {a b : ℕ} (h : a + b = q), a ≠ 1 → ∀ π : Equiv.Perm (Fin (a + b)),
      P (1 + b) (applyFirst (partialFamily v a) (reindex π (castKernel h.symm s))) = 0 :=
    fun {a b} h ha π => by
      have h0 := (hP (1 + b)).map_smul 0 (s := 0) contMDiff_const
      rw [zero_smul, zero_smul] at h0
      rw [partialFamily_of_ne v ha]
      exact h0
  obtain rfl | ⟨l, rfl⟩ : q = 0 ∨ ∃ l, q = 1 + l := by
    rcases q with _ | l
    exacts [Or.inl rfl, Or.inr ⟨l, Nat.add_comm l 1⟩]
  · refine Finset.sum_eq_zero fun p _ => Finset.sum_eq_zero fun π _ =>
      hzero (Finset.mem_antidiagonal.mp p.2) ?_ π
    have := Finset.mem_antidiagonal.mp p.2
    omega
  · rw [compositeFamily, Finset.sum_eq_single ⟨(1, l), Finset.mem_antidiagonal.2 rfl⟩
      (fun p _ hp => ?_) (fun hnot => absurd (Finset.mem_univ _) hnot)]
    · have hf : ∀ π : Equiv.Perm (Fin (1 + l)),
          P (1 + l) (applyFirst (partialFamily v 1) (reindex π s)) =
            P (1 + l) (slotDeriv (π.symm (Fin.castAdd l 0)) v s) := fun π => by
        rw [applyFirst_partialFamily_one v (hs.reindex π), slotDeriv_reindex v hs]
        exact (hP _).apply_reindex π _ (hs.slotDeriv v _)
      funext x a
      simp only [castKernel_rfl, hf, Finset.sum_apply]
      exact sum_shuffles_symm_apply fun j => P (1 + l) (slotDeriv j v s) x a
    · obtain ⟨⟨a, b⟩, hab⟩ := p
      refine Finset.sum_eq_zero fun π _ =>
        hzero (Finset.mem_antidiagonal.mp hab)
          (fun ha : a = 1 => hp (Subtype.ext (Prod.ext ha ?_))) π
      have := Finset.mem_antidiagonal.mp hab
      change b = l
      omega

/-- **The derivative after an operator** is that of its value. -/
theorem partialFamily_compositeFamily (x : EuclideanSpace ℝ (Fin n)) (a : Fin E.size) :
    compositeFamily (partialFamily v) P q s x a = deriv (fun t : ℝ => P q s (x + t • v) a) 0 := by
  simp only [compositeFamily, Finset.sum_apply]
  rw [Fintype.sum_eq_single ⟨(q, 0), by simp⟩]
  · change ∑ π ∈ shuffles q 0, partialFamily v 1 (applyFirst (P q) (reindex π s)) x a = _
    rw [shuffles_right_zero, Finset.sum_singleton, reindex_one]
    refine (slotDeriv_eq_deriv v ((hP q).isSmoothKernel_applyFirst (l := 0) hs) 0 _ _).trans
      (congrArg (fun f => deriv f 0) (funext fun t => ?_))
    rw [← applyFirst_zero (P q) s (x + t • v) fun _ => a]
    refine congrArg (fun z => applyFirst (l := 0) (P q) s z _) (funext fun i : Fin 1 => ?_)
    obtain rfl := Subsingleton.elim i 0
    simp
  · rintro ⟨⟨k, l⟩, hkl⟩ hne
    refine Finset.sum_eq_zero fun π _ => ?_
    obtain ⟨j, rfl⟩ : ∃ j, l = j + 1 := Nat.exists_eq_succ_of_ne_zero fun h : l = 0 =>
      hne (Subtype.ext (Prod.ext (by
        have := Finset.mem_antidiagonal.1 hkl
        simp only at this
        change k = q
        omega) h))
    change partialFamily v (1 + (j + 1)) _ x a = 0
    rw [partialFamily_of_ne v (by omega)]
    rfl

end

/-- **Operators in every level commute with the derivative across the levels.** -/
theorem compositeFamily_fibreOp_partialFamily {e : ℤ} {P : (k : ℕ) → MultiOp E k}
    (hP : ∀ k, IsInsertion e (P k)) (hPD : ∀ k, IsPolyDifferentialOperator (P k)) (r : ℝ) {q : ℕ}
    {s : Kernel (euclideanBundle (n + 1) E.degree) q} (hs : IsSmoothKernel s) :
    compositeFamily (fun k => fibreOp (P k)) (partialFamily (joinPoint 0 r)) q s =
      compositeFamily (partialFamily (joinPoint 0 r)) (fun k => fibreOp (P k)) q s := by
  have hF : ∀ k, IsInsertion e (fibreOp (P k)) := fun k => (hP k).fibreOp (hPD k)
  rw [compositeFamily_partialFamily hF _ hs]
  funext y a
  rw [partialFamily_compositeFamily hF _ hs]
  let σ : ℝ → Kernel E q := fun t => levelKernel (fun _ => y (Fin.last n) + t * r) s
  have hσ : ContDiff ℝ ∞ fun z : ℝ × (Fin q → EuclideanSpace ℝ (Fin n)) => σ z.1 z.2 :=
    (contDiff_levelKernel hs).comp
      ((contDiff_pi.2 fun _ => contDiff_const.add (contDiff_fst.mul contDiff_const)).prodMk
        contDiff_snd)
  have hjoin : ∀ (x : EuclideanSpace ℝ (Fin n)) (c t : ℝ),
      joinPoint x c + t • joinPoint 0 r = joinPoint x (c + t * r) := fun x c t => by
    simpa using (joinPoint_add_smul x 0 c r t).symm
  have hder : (fun z α => deriv (fun t => σ t z α) 0) =
      levelKernel (fun _ => y (Fin.last n)) fun y => fderiv ℝ s y fun _ => joinPoint 0 r := by
    funext z α
    have hd := (contDiff_pi.1 (isSmoothKernel_iff_contDiff.1 hs) α).differentiable (by simp)
    refine Eq.trans ?_ ((hd _).lineDeriv_eq_fderiv.trans (hs.fderiv_apply _ _ α).symm)
    exact congrArg (fun f => deriv f 0) (funext fun t => congrArg (fun w => s w α)
      (funext fun i => (hjoin _ _ _).symm))
  have h := (((hP q).isDistribution (initPoint y) a).hasDerivAt_apply
    ((hP q).isCompact_distSupport _ _) hσ 0).deriv
  rw [hder] at h
  have hs' : IsSmoothKernel (E := euclideanBundle (n + 1) E.degree) fun y =>
      fderiv ℝ s y fun _ => joinPoint 0 r :=
    isSmoothKernel_iff_contDiff.2 (((isSmoothKernel_iff_contDiff.1 hs).fderiv_right (m := ∞)
      (by simp)).clm_apply contDiff_const)
  refine ((onSmooth_apply (fun v => P q v (initPoint y) a) (hs'.levelKernel _)).symm.trans
    h.symm).trans (congrArg (fun f => deriv f 0) (funext fun t => ?_))
  refine (onSmooth_apply (fun v => P q v (initPoint y) a) (hs.levelKernel _)).trans ?_
  have hy : y + t • joinPoint 0 r = joinPoint (initPoint y) (y (Fin.last n) + t * r) := by
    rw [← hjoin, joinPoint_initPoint]
  rw [hy]
  simp [fibreOp]

end BVTheory
