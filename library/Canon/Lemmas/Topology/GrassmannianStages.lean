import Canon.Lemmas.ComplementaryLemmas.EmbeddedBundle.Stages
import Canon.Lemmas.CobordismProgram.Theta.InfiniteGrassmannian
import Canon.Lemmas.EilenbergMacLane.NeighbourhoodRetract
import Canon.Lemmas.RealAlgebraic.AlgebraicSet
import Mathlib.LinearAlgebra.Trace

/-!
# The Grassmannian of `ℝ^∞` as the union of the Grassmannians of the spaces `ℝ^q`

The planes of `ℝ^q` form a compact subspace of the Grassmannian of `ℝ^∞`, and the Grassmannian has
the weak topology for these subspaces. A plane is determined by the matrix of the orthogonal
projection onto it, so the planes of `ℝ^q` are a real algebraic set of matrices and a neighbourhood
retract. Hence they have the homotopy type of a CW complex, and their inclusion in the planes of
`ℝ^(q+1)` has the homotopy extension property.

## Main definitions and results

* `TopCat.grassmannianStage d q`: the planes of `ℝ^q`.
* `TopCat.isNbhdRetract_projEntries`: their matrices form a neighbourhood retract.
* `TopCat.hasCWHomotopyType_grassmannianStage`, `TopCat.isHCofibration_grassmannianStage`
* `TopCat.exists_map_eq_of_stages`: classes of the Grassmannians of the spaces `ℝ^q` are represented
  by one map.
-/

open AlgebraicTopology ComplementaryLemmas CobordismProgram.Theta EilenbergMacLane Module RealAlgebraic Set
  Topology

noncomputable section

namespace TopCat

variable {d : ℕ}

/-- The planes of `ℝ^q` in the Grassmannian of `ℝ^∞`. -/
def grassmannianStage (d q : ℕ) : Set (infiniteGrassmannian d) :=
  {W | W.1 ≤ LinearMap.range (finiteCoordinates q)}

/-- A vector of `ℝ^∞` lies in `ℝ^q` exactly when its other coordinates are zero. -/
theorem mem_range_finiteCoordinates_iff {q : ℕ} {x : ℕ →₀ ℝ} :
    x ∈ LinearMap.range (finiteCoordinates q) ↔ ∀ m, q ≤ m → x m = 0 := by
  constructor
  · rintro ⟨x, rfl⟩ m hm
    rw [finiteCoordinates_apply, dif_neg (not_lt.2 hm)]
  · refine fun h => ⟨WithLp.toLp 2 fun m => x m, Finsupp.ext fun m => ?_⟩
    rw [finiteCoordinates_apply]
    split
    exacts [rfl, (h m (not_lt.1 ‹_›)).symm]

theorem grassmannianStage_mono {q q' : ℕ} (h : q ≤ q') :
    grassmannianStage d q ⊆ grassmannianStage d q' := fun _ hW _ hx =>
  mem_range_finiteCoordinates_iff.2 fun m hm =>
    mem_range_finiteCoordinates_iff.1 (hW hx) m (h.trans hm)

/-- The planes of `ℝ^q` are the spans of the orthonormal frames of `ℝ^q`. -/
theorem range_plane (d q : ℕ) : range (plane d q) = grassmannianStage d q := by
  refine Subset.antisymm ?_ fun W hW => ?_
  · rintro _ ⟨v, rfl⟩
    exact Submodule.span_le.2 (range_subset_iff.2 fun i => LinearMap.mem_range_self _ _)
  let U : Submodule ℝ (EuclideanSpace ℝ (Fin q)) := W.1.comap (finiteCoordinates q)
  have hU : U.map (finiteCoordinates q) = W.1 := by
    rw [Submodule.map_comap_eq, inf_eq_right]
    exact hW
  have hd : finrank ℝ U = d := by
    rw [(Submodule.equivMapOfInjective _ (finiteCoordinates_injective q) U).finrank_eq, hU]
    exact finrank_eq W
  let b := (stdOrthonormalBasis ℝ U).reindex (finCongr hd)
  refine ⟨⟨fun i => b i, b.orthonormal.comp_linearIsometry U.subtypeₗᵢ⟩, Subtype.ext ?_⟩
  change Submodule.span ℝ (range (finiteCoordinates q ∘ U.subtype ∘ b)) = W.1
  rw [range_comp, ← Submodule.map_span, range_comp, ← Submodule.map_span, ← hU]
  have := b.toBasis.span_eq
  rw [b.coe_toBasis] at this
  rw [this, Submodule.map_top, Submodule.range_subtype]

/-- The planes of `ℝ^q` form a compact set. -/
theorem isCompact_grassmannianStage (d q : ℕ) : IsCompact (grassmannianStage d q) := by
  rw [← range_plane]
  have : CompactSpace {v : Fin d → EuclideanSpace ℝ (Fin q) // Orthonormal ℝ v} := by
    refine isCompact_iff_compactSpace.1 (IsCompact.of_isClosed_subset
      (isCompact_univ_pi fun _ => isCompact_closedBall (0 : EuclideanSpace ℝ (Fin q)) 1) ?_ ?_)
    · have h : {v : Fin d → EuclideanSpace ℝ (Fin q) | Orthonormal ℝ v} =
          ⋂ i, ⋂ j, {v | inner ℝ (v i) (v j) = if i = j then 1 else 0} := by
        ext v
        simp [orthonormal_iff_ite]
      change IsClosed {v : Fin d → EuclideanSpace ℝ (Fin q) | Orthonormal ℝ v}
      rw [h]
      exact isClosed_iInter fun i => isClosed_iInter fun j => isClosed_eq
        ((continuous_apply i).inner (continuous_apply j)) continuous_const
    · exact fun v hv i _ => by simp [(show Orthonormal ℝ v from hv).1 i]
  exact isCompact_range (continuous_plane q)

/-- The entries of the projection onto a plane with respect to the first `n` coordinates. -/
def projEntries (n : ℕ) (W : infiniteGrassmannian d) (k : Fin (n * n)) : ℝ :=
  projColumn W (finProdFinEquiv.symm k).1 (finProdFinEquiv.symm k).2

theorem continuous_projEntries (n : ℕ) : Continuous (projEntries (d := d) n) :=
  continuous_pi fun _ => continuous_projColumn _ _

theorem projEntries_apply {n : ℕ} (W : infiniteGrassmannian d) (i j : Fin n) :
    projEntries n W (finProdFinEquiv (i, j)) = projColumn W i j := by
  simp [projEntries]

/-- The matrix of a projection is symmetric. -/
theorem projColumn_comm (W : infiniteGrassmannian d) (i j : ℕ) :
    projColumn W i j = projColumn W j i := by
  obtain ⟨q, v, rfl⟩ := exists_plane_eq W
  simp [projColumn_plane, frameColumn, mul_comm]

/-- The projection onto a plane of `ℝ^q` has no other entries. -/
theorem projColumn_eq_zero {q : ℕ} {W : infiniteGrassmannian d} (hW : W ∈ grassmannianStage d q)
    (i : ℕ) {j : ℕ} (hj : q ≤ j) : projColumn W i j = 0 :=
  mem_range_finiteCoordinates_iff.1 (hW (projColumn_spec W i).1) j hj

/-- Planes of `ℝ^n` with the same projection matrix are equal. -/
theorem injOn_projEntries (n : ℕ) : InjOn (projEntries (d := d) n) (grassmannianStage d n) := by
  intro W hW W' hW' h
  refine Subtype.ext ?_
  rw [← span_projColumn W, ← span_projColumn W']
  congr 2
  ext i j
  by_cases hj : n ≤ j
  · rw [projColumn_eq_zero hW i hj, projColumn_eq_zero hW' i hj]
  by_cases hi : n ≤ i
  · rw [projColumn_comm, projColumn_eq_zero hW j hi, projColumn_comm, projColumn_eq_zero hW' j hi]
  have := congrFun h (finProdFinEquiv (⟨i, not_le.1 hi⟩, ⟨j, not_le.1 hj⟩))
  rwa [projEntries_apply, projEntries_apply] at this

/-- The pairing with a plane vector of `ℝ^n`, by coordinates. -/
theorem dot_eq_sum {n : ℕ} {w : ℕ →₀ ℝ} (hw : w ∈ LinearMap.range (finiteCoordinates n))
    (u : ℕ →₀ ℝ) : dot w u = ∑ k : Fin n, w k * u k := by
  obtain ⟨x, rfl⟩ := hw
  simp [dot_finiteCoordinates, finiteCoordinates_apply]

/-- The matrices of the projections onto the planes of `ℝ^q`, as matrices of size `n`: those of the
symmetric idempotent matrices of trace `d` whose entries lie in the first `q` rows. -/
theorem image_projEntries {q n : ℕ} (h : q ≤ n) :
    projEntries n '' grassmannianStage d q = {x | (∀ i j : Fin n,
      x (finProdFinEquiv (i, j)) = x (finProdFinEquiv (j, i)) ∧
      ∑ k, x (finProdFinEquiv (i, k)) * x (finProdFinEquiv (k, j)) = x (finProdFinEquiv (i, j)) ∧
      (q ≤ i → x (finProdFinEquiv (i, j)) = 0)) ∧ ∑ i, x (finProdFinEquiv (i, i)) = (d : ℝ)} := by
  refine Subset.antisymm ?_ fun x hx => ?_
  · rintro _ ⟨W, hW, rfl⟩
    have hWn := grassmannianStage_mono h hW
    simp only [mem_ofPred_eq, projEntries_apply]
    refine ⟨fun i j => ⟨projColumn_comm W i j, ?_, fun hi => ?_⟩, ?_⟩
    · rw [projColumn_comm W i j, ← (projColumn_spec W i).2 _ (projColumn_spec W j).1,
        dot_eq_sum (hWn (projColumn_spec W i).1)]
      exact Finset.sum_congr rfl fun k _ => by rw [projColumn_comm W k j]
    · rw [projColumn_comm, projColumn_eq_zero hW j hi]
    · rw [← range_plane] at hWn
      obtain ⟨v, rfl⟩ := hWn
      simp only [projColumn_plane, frameColumn, Finsupp.finsetSum_apply, Finsupp.smul_apply,
        smul_eq_mul, finiteCoordinates_apply, Fin.is_lt, dif_pos, Fin.eta]
      rw [Finset.sum_comm]
      have (j : Fin d) : ∑ i, v.1 j i * v.1 j i = 1 := by
        have := orthonormal_iff_ite.1 v.2 j j
        rw [if_pos rfl, PiLp.inner_apply] at this
        simpa only [RCLike.inner_apply, conj_trivial] using this
      simp [this]
  obtain ⟨hx, htr⟩ := hx
  let M : Matrix (Fin n) (Fin n) ℝ := .of fun i j => x (finProdFinEquiv (i, j))
  have hM : M * M = M := Matrix.ext fun i j => (hx i j).2.1
  let T := M.toLin'
  have hTa (y : Fin n → ℝ) (i : Fin n) : T y i = ∑ k, x (finProdFinEquiv (i, k)) * y k := by
    rw [Matrix.toLin'_apply, Matrix.mulVec, dotProduct]
    rfl
  have hT : IsIdempotentElem T := (Matrix.toLin'_mul M M).symm.trans (congrArg _ hM)
  have hd : finrank ℝ (LinearMap.range T) = d := by
    have := (LinearMap.IsIdempotentElem.isProj_range T hT).trace
    rw [Matrix.trace_toLin'_eq] at this
    exact_mod_cast this.symm.trans htr
  let L : (Fin n → ℝ) →ₗ[ℝ] (ℕ →₀ ℝ) :=
    (finiteCoordinates n).comp (WithLp.linearEquiv 2 ℝ (Fin n → ℝ)).symm.toLinearMap
  have hL : Function.Injective L :=
    (finiteCoordinates_injective n).comp (WithLp.linearEquiv 2 ℝ (Fin n → ℝ)).symm.injective
  have hLa (y : Fin n → ℝ) (i : Fin n) : L y i = y i :=
    (finiteCoordinates_apply n _ _).trans (dif_pos i.2)
  have hW : Module.rank ℝ ((LinearMap.range T).map L) = d := by
    rw [← finrank_eq_rank, ← (Submodule.equivMapOfInjective L hL _).finrank_eq, hd]
  let W : infiniteGrassmannian d := ⟨(LinearMap.range T).map L, hW⟩
  have hrow (i : Fin n) : projColumn W i = L (M.row i) := by
    refine eq_of_dot_eq (W := W.1) (projColumn_spec W i).1 ?_ fun w hw => ?_
    · refine ⟨_, ⟨Pi.single i 1, rfl⟩, congrArg L (funext fun j => ?_)⟩
      change M.mulVec (Pi.single i 1) j = M i j
      rw [Matrix.mulVec_single_one]
      exact (hx j i).1
    · rw [(projColumn_spec W i).2 w hw]
      obtain ⟨_, ⟨y, rfl⟩, rfl⟩ := hw
      have h := dot_eq_sum (n := n) (w := L (M.row i)) (LinearMap.mem_range_self _ _) (L (T y))
      simp only [hLa] at h ⊢
      exact (congrFun (LinearMap.congr_fun hT y).symm i).trans ((hTa _ i).trans h.symm)
  refine ⟨W, ?_, funext fun k => ?_⟩
  · rintro _ ⟨_, ⟨y, rfl⟩, rfl⟩
    refine mem_range_finiteCoordinates_iff.2 fun m hm => ?_
    by_cases hmn : m < n
    · rw [hLa _ ⟨m, hmn⟩, hTa]
      exact Finset.sum_eq_zero fun j _ => mul_eq_zero_of_left ((hx ⟨m, hmn⟩ j).2.2 hm) _
    · exact (finiteCoordinates_apply n _ _).trans (dif_neg hmn)
  · obtain ⟨⟨i, j⟩, rfl⟩ := finProdFinEquiv.surjective k
    rw [projEntries_apply, hrow, hLa]
    rfl

/-- **The projection matrices of the planes of `ℝ^q`** form a neighbourhood retract. -/
theorem isNbhdRetract_projEntries {q n : ℕ} (h : q ≤ n) :
    IsNbhdRetract (range fun W : grassmannianStage d q => projEntries n W.1) := by
  classical
  let X (i j : Fin n) : MvPolynomial (Fin (n * n)) ℝ := .X (finProdFinEquiv (i, j))
  let P (k : Fin n × Fin n) : Finset (MvPolynomial (Fin (n * n)) ℝ) :=
    {X k.1 k.2 - X k.2 k.1, ∑ l, X k.1 l * X l k.2 - X k.1 k.2, if q ≤ k.1 then X k.1 k.2 else 0}
  have := isNbhdRetract_zeroSet (insert (∑ i, X i i - .C (d : ℝ)) (Finset.univ.biUnion P))
  rw [← image_eq_range, image_projEntries h]
  convert this using 1
  ext x
  refine ⟨fun ⟨hx, ht⟩ p hp => ?_, fun hx => ⟨fun i j => ?_, ?_⟩⟩
  · rcases Finset.mem_insert.1 hp with rfl | hp
    · simp [X, ht]
    obtain ⟨⟨i, j⟩, -, hp⟩ := Finset.mem_biUnion.1 hp
    simp only [P, Finset.mem_insert, Finset.mem_singleton] at hp
    obtain ⟨h₁, h₂, h₃⟩ := hx i j
    rcases hp with rfl | rfl | rfl
    · simp [X, h₁]
    · simp [X, h₂]
    · split_ifs with hi
      · simp [X, h₃ hi]
      · exact map_zero _
  · have h (p) (hp : p ∈ P (i, j)) := hx p (Finset.mem_insert_of_mem
      (Finset.mem_biUnion.2 ⟨(i, j), Finset.mem_univ _, hp⟩))
    simp only [P, Finset.mem_insert, Finset.mem_singleton, forall_eq_or_imp, forall_eq] at h
    obtain ⟨h₁, h₂, h₃⟩ := h
    exact ⟨by simpa [X, sub_eq_zero] using h₁, by simpa [X, sub_eq_zero] using h₂,
      fun hi => by simpa [X, hi] using h₃⟩
  · simpa [X, sub_eq_zero] using hx _ (Finset.mem_insert_self _ _)

instance (q : ℕ) : CompactSpace (grassmannianStage d q) :=
  isCompact_iff_compactSpace.1 (isCompact_grassmannianStage d q)

theorem isClosedEmbedding_projEntries (n : ℕ) :
    IsClosedEmbedding fun W : grassmannianStage d n => projEntries n W.1 :=
  ((continuous_projEntries n).comp continuous_subtype_val).isClosedEmbedding
    (injOn_iff_injective.1 (injOn_projEntries n))

/-- The Grassmannian of `ℝ^q` has the homotopy type of a CW complex. -/
theorem hasCWHomotopyType_grassmannianStage (d q : ℕ) : HasCWHomotopyType (grassmannianStage d q) :=
  hasCWHomotopyType_of_isNbhdRetract (isClosedEmbedding_projEntries q)
    (isNbhdRetract_projEntries le_rfl)

theorem monotone_grassmannianStage (d : ℕ) : Monotone fun m => grassmannianStage d (d + m) :=
  fun _ _ h => grassmannianStage_mono (Nat.add_le_add_left h d)

/-- The inclusion of the Grassmannian of `ℝ^q` in that of `ℝ^(q+1)` has the homotopy extension
property. -/
theorem isHCofibration_grassmannianStage (m : ℕ) :
    (Stages.incl (monotone_grassmannianStage d) m).IsHCofibration :=
  have := t2Space (d := d)
  isHCofibration_of_isNbhdRetract ((ContinuousMap.continuous _).isClosedEmbedding
      (inclusion_injective (monotone_grassmannianStage d m.le_succ)))
    (isClosedEmbedding_projEntries _) (isNbhdRetract_projEntries le_rfl)
    (isNbhdRetract_projEntries (Nat.add_le_add_left m.le_succ d))

/-- The points of the Grassmannian of `ℝ^q` are nondegenerate. -/
theorem isWellPointed_grassmannianStage {q : ℕ} (b : grassmannianStage d q) : IsWellPointed b :=
  have := t2Space (d := d)
  isHCofibration_of_isNbhdRetract
    ((ContinuousMap.continuous _).isClosedEmbedding (Function.injective_of_subsingleton _))
    (isClosedEmbedding_projEntries _) (isNbhdRetract_projEntries le_rfl) (by
      rw [show (_ ∘ _ : PUnit → _) = fun _ => projEntries q b.1 from rfl, range_const]
      exact isNbhdRetract_of_retraction (fun _ => projEntries q b.1) continuous_const
        (fun _ => rfl) fun _ h => h.symm)

theorem plane_mem_grassmannianStage {q : ℕ}
    (v : {v : Fin d → EuclideanSpace ℝ (Fin q) // Orthonormal ℝ v}) :
    plane d q v ∈ grassmannianStage d (d + q) :=
  grassmannianStage_mono (Nat.le_add_left q d) (range_plane d q ▸ mem_range_self v)

/-- The Grassmannian has the weak topology for the planes of the spaces `ℝ^q`. -/
theorem isOpen_of_grassmannianStage {U : Set (infiniteGrassmannian d)}
    (hU : ∀ m, IsOpen ((↑) ⁻¹' U : Set (grassmannianStage d (d + m)))) : IsOpen U :=
  (isOpen_iff U).2 fun q =>
    (hU q).preimage ((continuous_plane q).subtype_mk plane_mem_grassmannianStage)

theorem exists_mem_grassmannianStage (W : infiniteGrassmannian d) :
    ∃ m, W ∈ grassmannianStage d (d + m) := by
  obtain ⟨q, v, rfl⟩ := exists_plane_eq W
  exact ⟨q, plane_mem_grassmannianStage v⟩

instance (m : ℕ) : Nonempty (grassmannianStage d (d + m)) :=
  let b := EuclideanSpace.basisFun (Fin d) ℝ
  have h : plane d d ⟨b, b.orthonormal⟩ ∈ grassmannianStage d d :=
    range_plane d d ▸ mem_range_self _
  ⟨⟨_, grassmannianStage_mono (Nat.le_add_right d m) h⟩⟩

/-- The inclusion of the planes of `ℝ^(d+m)`. -/
def grassmannianIncl (d m : ℕ) : C(grassmannianStage d (d + m), infiniteGrassmannian d) :=
  ⟨Subtype.val, continuous_subtype_val⟩

/-- A map from a compact space to the Grassmannian goes to the planes of some `ℝ^q`. -/
theorem exists_grassmannianIncl_comp_eq {Y : Type} [TopologicalSpace Y] [CompactSpace Y]
    (g : C(Y, infiniteGrassmannian d)) :
    ∃ (m : ℕ) (g' : C(Y, grassmannianStage d (d + m))), (grassmannianIncl d m).comp g' = g := by
  have := t2Space (d := d)
  obtain ⟨m, hm⟩ := Stages.exists_subset (monotone_grassmannianStage d) exists_mem_grassmannianStage
    (fun _ => isOpen_of_grassmannianStage) (isCompact_range g.continuous)
  exact ⟨m, ⟨fun y => ⟨g y, hm (mem_range_self y)⟩, by fun_prop⟩, rfl⟩

/-- **Compatible classes of the Grassmannians of the spaces `ℝ^q`** are represented by one map from
the Grassmannian of `ℝ^∞` to an Eilenberg–MacLane space. -/
theorem exists_map_eq_of_stages {K A : Type} [TopologicalSpace K] [AddCommGroup A] {n : ℕ}
    {ι : singularCohomologyB ℤ K A n} (hι : IsFundamentalClass ι) (hn : 2 ≤ n)
    (c : ∀ m, singularCohomologyB ℤ (grassmannianStage d (d + m)) A n)
    (hc : ∀ m, singularCohomologyB.map ℤ A n (Stages.incl (monotone_grassmannianStage d) m)
      (c (m + 1)) = c m) :
    ∃ f : C(infiniteGrassmannian d, K), ∀ m,
      singularCohomologyB.map ℤ A n (f.comp (grassmannianIncl d m)) ι = c m := by
  have hCW (m : ℕ) := hasCWHomotopyType_grassmannianStage d (d + m)
  choose h hh using fun m => hι.exists_map_eq_of_cw hn (hCW m) (c m)
  have hstep (m : ℕ) :
      ((h (m + 1)).comp (Stages.incl (monotone_grassmannianStage d) m)).Homotopic (h m) := by
    refine hι.homotopic_of_cw hn (hCW m) ?_
    rw [singularCohomologyB.map_comp, LinearMap.comp_apply, hh, hh, hc]
  obtain ⟨f, -, hf⟩ := Stages.exists_map (monotone_grassmannianStage d) exists_mem_grassmannianStage
    (fun _ => isOpen_of_grassmannianStage) isHCofibration_grassmannianStage h hstep
    (isWellPointed_grassmannianStage (Classical.arbitrary _)) (.refl _)
  exact ⟨f, fun m => (LinearMap.congr_fun
    (singularCohomologyB.map_eq_of_homotopic ℤ A n (hf m)) ι).trans (hh m)⟩

end TopCat
