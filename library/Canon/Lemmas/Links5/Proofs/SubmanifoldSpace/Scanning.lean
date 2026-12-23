import Canon.CobordismProgram.Collapse.Proofs.BordismScan
import Canon.Lemmas.Links5.Proofs.SubmanifoldSpace.ClosedLoops
import Canon.Published5.ManifoldScanning

/-!
# The two scanning maps

Long manifolds are scanned along all axes but the first at once, or as members along one of them
after the other. The two maps agree, up to the change of the times of a loop.

## Main results

* `Links5.SubmanifoldSpace.longToClosed_closedSeqHom`: the maps from the sequence of long manifolds
  to that of the loops of closed manifolds agree.
-/

open Set CategoryTheory Published5
open CobordismProgram CobordismProgram.Submanifolds
open scoped unitInterval

noncomputable section

namespace Links5.SubmanifoldSpace

variable {d : ℕ} {X : Type} [TopologicalSpace X] {θ : C(X, TopCat.infiniteGrassmannian d)}

/-- Scanning along several axes in turn translates along all of them. -/
theorem scanFrom_eq_translate {N k : ℕ} (μ : Member (Stages.kind θ N)) :
    ∀ (q : ℕ) (h : k + q ≤ N) (y : Fin q → I), (∀ i, (y i : ℝ) ∈ Ioo 0 1) →
      Collapse.scanFrom θ k q h μ y = translate (∑ i : Fin q, Stages.speed (y i) •
        Stages.axis ⟨k + i.rev, (Nat.add_lt_add_left i.rev.2 k).trans_le h⟩) μ
  | 0, _, _, _ => (translate_zero μ).symm
  | q + 1, h, y, hy => by
    change Stages.scan _ (y 0) (Collapse.scanFrom θ k q _ μ fun i => y i.succ) = _
    rw [scanFrom_eq_translate μ q _ _ fun i => hy i.succ, Stages.scan, if_pos (hy 0),
      Fin.sum_univ_succ]
    refine funext fun e => congrArg μ ((sub_sub _ _ _).trans ?_)
    simp only [Fin.rev_zero, Fin.val_last, Fin.rev_succ, Fin.val_castSucc]

/-- At the boundary of the cube the scanned members are empty. -/
theorem scanFrom_of_mem_boundary {N k : ℕ} (μ : Member (Stages.kind θ N)) :
    ∀ (q : ℕ) (h : k + q ≤ N) (y : Fin q → I), y ∈ Cube.boundary (Fin q) →
      Collapse.scanFrom θ k q h μ y = emptyMember _
  | 0, _, _, hy => hy.choose.elim0
  | q + 1, _, y, ⟨i, hi⟩ => by
    change Stages.scan _ (y 0) (Collapse.scanFrom θ k q _ μ fun i => y i.succ) = _
    induction i using Fin.cases with
    | zero =>
      rcases hi with h | h <;> rw [h]
      exacts [Stages.scan_zero _ _, Stages.scan_one _ _]
    | succ l =>
      rw [scanFrom_of_mem_boundary μ q _ _ ⟨l, hi⟩, Stages.scan_emptyMember]

/-- The two ways to scan all axes but the first in turn agree. -/
theorem scanIter_eq_scanFrom {N : ℕ} (μ : Member (Stages.kind θ N)) : ∀ (q : ℕ) (h : q < N),
    Stages.scanIter θ q h μ = Collapse.scanFrom θ 1 q ((Nat.add_comm 1 q).trans_le h) μ
  | 0, _ => rfl
  | q + 1, _ => congrArg₂ (fun i γ => FamilyClass.suspend (Stages.scan (Stages.axis i)) γ)
    (Fin.ext (Nat.add_comm q 1)) (scanIter_eq_scanFrom μ q _)

/-- Translation commutes with the transport along an equality of dimensions. -/
theorem castMember_translate {m n : ℕ} (h : m = n) (M : ThetaSpace m θ)
    {v : EuclideanSpace ℝ (Fin m)} {w : EuclideanSpace ℝ (Fin n)}
    (hvw : ∀ i, v i = w (i.cast h)) :
    castMember h (M.translate v) = translate w (castMember h M) := by
  subst h
  rw [show v = w by ext i; exact hvw i]
  exact toMember_translate M w

/-- Manifolds in `ℝ × (-1, 1)^(m-1)` form confined families. -/
theorem isMember_castMember_longManifolds {m n : ℕ} (h : m = n) {P : Type} [TopologicalSpace P]
    (f : C(P, longManifolds (EuclideanSpace ℝ (Fin d)) (TangentialFibre θ) d m 1)) :
    (confinedClass (Stages.kind θ n) d 1).IsMember fun p => castMember h (f p).1 := by
  subst h
  refine ⟨isFamily_toMember.comp ⟨_, continuous_subtype_val.comp f.continuous⟩, fun p₀ R =>
    ⟨1, .of_forall fun p e he _ i hi => ?_⟩⟩
  exact ((f p).2 e ((carrier_toMember _).le he) i hi).le

variable (θ) in
/-- The inclusion of the space of long manifolds in `ℝ × (-1, 1)^(m-1)` into the space of confined
members. -/
def longHom {m n : ℕ} (h : m = n) :
    TopCat.toSSet.obj (TopCat.of
      (longManifolds (EuclideanSpace ℝ (Fin d)) (TangentialFibre θ) d m 1)) ⟶
        confinedSpace (Stages.kind θ n) d 1 :=
  FamilyClass.singularHom _ (fun M => castMember h M.1) (isMember_castMember_longManifolds h)

/-- The view of a manifold at a point of the cube is the member scanned there. -/
theorem castMember_scanView {k q N : ℕ} (h : k + q = N) (M : ThetaSpace (k + q) θ)
    (t : Fin q → I) : castMember h (scanView M (loopTimes q t)) =
      Collapse.scanFrom θ k q h.le (castMember h M) t := by
  rw [scanView_eq_translate]
  by_cases ht : ∀ i, (t i : ℝ) ∈ Ioo 0 1
  · let x : EuclideanSpace ℝ (Fin q) := WithLp.toLp 2 fun i => Stages.speed (t i)
    have hx : loopTimes q t = cubePoint q x := funext fun i => if_pos (ht i)
    rw [scanFrom_eq_translate _ _ _ _ ht, hx, scanVector_cubePoint]
    refine castMember_translate _ M fun i => ?_
    rw [WithLp.ofLp_sum, Finset.sum_apply]
    simp only [PiLp.smul_apply, PiLp.single_apply, smul_eq_mul, mul_ite, mul_one, mul_zero,
      Fin.ext_iff, Fin.val_cast]
    refine Fin.addCases (fun i => ?_) (fun j => ?_) i
    · rw [scanAxes_castAdd]
      refine (Finset.sum_eq_zero fun j _ => if_neg ?_).symm
      simp
      omega
    · rw [scanAxes_natAdd, Finset.sum_eq_single j.rev]
      · rw [if_pos (by simp)]
      · intro i _ hi
        refine if_neg fun h => hi (Fin.ext ?_)
        simp at h ⊢
        omega
      · simp
  · have hb : t ∈ Cube.boundary (Fin q) := by
      obtain ⟨i, hi⟩ := not_forall.1 ht
      refine ⟨i, or_iff_not_imp_left.2 fun h0 => by_contra fun h1 => hi ?_⟩
      exact ⟨unitInterval.pos_iff_ne_zero.2 h0, unitInterval.lt_one_iff_ne_one.2 h1⟩
    rw [scanVector_of_mem_boundary ((loopTimes_mem_boundary t).2 hb),
      scanFrom_of_mem_boundary _ _ _ _ hb]
    exact castMember_empty _

/-- The inclusions of the spaces of long manifolds commute with stabilisation. -/
theorem stabiliseLong_longHom {m n : ℕ} (h : m = n + 1) :
    TopCat.toSSet.map (TopCat.ofHom (stabiliseLong (EuclideanSpace ℝ (Fin d)) (TangentialFibre θ)
      d m 1)) ≫ longHom θ (congrArg (· + 1) h) = longHom θ h ≫ Stages.longStep θ n := by
  subst h
  ext L x
  exact Subtype.ext (funext fun s => toMember_stabilise _)

variable (θ)

/-- The comparison of the two sequences of spaces of long manifolds. -/
def longSeqHom : Published5.longSeq (EuclideanSpace ℝ (Fin d)) (TangentialFibre θ) d ⟶
    Stages.longSeq θ :=
  NatTrans.ofSequence (fun q => longHom θ (Nat.add_comm 1 q)) fun q =>
    (congrArg (· ≫ longHom θ _) (Functor.ofSequence_map_homOfLE_succ _ q)).trans
      ((stabiliseLong_longHom _).trans (congrArg (longHom θ _ ≫ ·)
        (Functor.ofSequence_map_homOfLE_succ (Stages.longStep θ) q).symm))

/-- The two scanning maps agree. -/
theorem longToClosed_closedSeqHom :
    Published5.longToClosed _ _ d ≫ closedSeqHom θ = longSeqHom θ ≫ Stages.longToClosed θ := by
  ext q L x
  exact Subtype.ext (funext fun s => funext fun t =>
    (castMember_scanView (Nat.add_comm 1 q) _ t).trans
      (congrFun (scanIter_eq_scanFrom _ q q.lt_succ_self) t).symm)

end Links5.SubmanifoldSpace
