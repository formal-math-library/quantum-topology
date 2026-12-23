import Canon.Lemmas.Tangle.Higher.BordStabilisation
import Canon.Tangle.Higher.Point

/-!
# The framed point under the map from framed tangles to framed bordisms

The framed point goes to the box of the last `k` directions with its standard framing in the
entry of the gap around `0`, and to nothing in the other entries.

## Main results

* `HigherTangle.Tang.mem_toBord_point`.
* `HigherTangle.Tang.mem_toBord_tangPoint`.
-/

namespace HigherTangle

open CategoryTheory Opposite Simplicial Bundle HigherBord HigherCat InfinityCat

variable {m k : ℕ} {K : Fin (m + k) → SimplexCategory} {l : ℕ}

/-- The transport along the constant path of the framed point reads off the last coordinates. -/
theorem TangSimplex.tangentFrame_point (x : (TangSimplex.point 0 m k (fun i => (K i).len) l).M)
    (v : (Fin 0 → ℝ) × (Fin (m + k) → ℝ)) (j : Fin k) :
    (TangSimplex.point 0 m k (fun i => (K i).len) l).tangentFrame x v j =
      v.2 (Fin.natAdd m j) := by
  have hP : (TangSimplex.point 0 m k (fun i => (K i).len) l).complPath x =
      fun _ => 1 - (basePoint 0 m k).1 :=
    rfl
  change (ProjectionPath.transport
    ((TangSimplex.point 0 m k (fun i => (K i).len) l).complPath x) (euclid 0 (m + k) v))
      (Sum.inr (Fin.natAdd m j)) = _
  rw [hP, ProjectionPath.transport_const (basePoint 0 m k).2.1.isIdempotentElem.one_sub]
  have h0 : ((basePoint 0 m k).1 (euclid 0 (m + k) v)) (Sum.inr (Fin.natAdd m j)) = 0 := by
    have h : (basePoint 0 m k).1 (euclid 0 (m + k) v) ∈ basePlane 0 m k :=
      Submodule.starProjection_apply_mem _ _
    exact h j
  simp [h0]
  rfl

/-- The vertical tangent vectors of the framed point are those along `0 × ℝ^k`. -/
theorem TangSimplex.mem_verticalSpace_point {x : Total 0 (m + k) l}
    (hx : x ∈ (TangSimplex.point 0 m k (fun i => (K i).len) l).M)
    (u : (Fin 0 → ℝ) × (Fin (m + k) → ℝ)) :
    u ∈ verticalSpace (TangSimplex.point 0 m k (fun i => (K i).len) l).M x ↔
      ∀ i : Fin m, u.2 (Fin.castAdd k i) = 0 := by
  have h : tangentSpace (fibre (TangSimplex.point 0 m k (fun i => (K i).len) l).M x.2.2)
      (euclid 0 (m + k) (x.1, x.2.1)) = fibrePointKer 0 m k :=
    tangentSpace_fibre_pointSet _ _ _ (euclid_mem_fibre hx)
  rw [TangSimplex.tangentSpace_fibre_eq _ hx] at h
  have h' := (SetLike.ext_iff.1 h (euclid 0 (m + k) u)).trans (mem_fibrePointKer _)
  rw [mem_verticalPlane_iff, ContinuousLinearEquiv.symm_apply_apply] at h'
  rw [h', fibrePointMap_apply]
  refine ⟨fun e i => congrFun (congrArg Prod.snd e) i, fun e => Prod.ext ?_ (funext e)⟩
  exact Subsingleton.elim _ _

/-- The framed point: the entry of a cell is `0` times the box of the last `k` directions, with
the standard framing `w ↦ w`, when all the coordinates of the cell are `0`, and empty otherwise.
The gap number `0` is the one around `0`. -/
theorem Tang.mem_toBord_point (β : Fin (DeltaN.numCells ((headIndex m k).obj K)))
    (z : GraphInf (EuclideanSpace ℝ (Fin k))
      (Bundle.Trivial PUnit (EuclideanSpace ℝ (Fin k))) k l) :
    z ∈ (((Tang.toBord m k).app (op K)).app (op ⦋l⦌)
        (TangSimplex.point 0 m k (fun i => (K i).len) l) :
      StableStrTuple (EuclideanSpace ℝ (Fin k)) (Bundle.Trivial PUnit (EuclideanSpace ℝ (Fin k)))
        k k
        (DeltaN.numCells ((headIndex m k).obj K))
        (fun j => ((tailIndex m k).obj K j).len) l).1.2 β ↔
      (∀ i, ((DeltaN.cellEquiv ((headIndex m k).obj K)).symm β i).val = 0) ∧
      z.1.1.1 = 0 ∧
      z.1.1.2 ∈ boxFamily (fun j : Fin k => standardIntervals (K (Fin.natAdd m j)).len l) ∧
      z.1.2.1 = 0 ∧
      z.2 = TotalSpace.mk' _ PUnit.unit (WithLp.toLp 2 z.1.2.2) := by
  generalize hc : (DeltaN.cellEquiv ((headIndex m k).obj K)).symm β = c
  change z ∈ ((TangSimplex.point 0 m k (fun i => (K i).len) l).framedPiece
    ((DeltaN.cellEquiv ((headIndex m k).obj K)).symm β)).graphInf ↔ _
  rw [hc]
  refine (TangSimplex.mem_graphInf_framedPiece _).trans ?_
  constructor
  · rintro ⟨⟨x, hx⟩, u, hpiece, hu, rfl⟩
    have hx0 : ∀ i, x.2.1 (Fin.castAdd k i) = 0 := hx.2.1
    have hu0 : u.1 = 0 := funext fun i => by
      have := (TangSimplex.mem_verticalSpace_point hx _).1 hu i
      rw [unsquashVec_castAdd] at this
      exact (mul_eq_zero.1 this).resolve_left (deriv_unsquash_ne_zero (squash_sq_lt_one _))
    refine ⟨fun i => ?_, ?_, fun j => hx.2.2 (Fin.natAdd m j), ?_, ?_⟩
    · by_contra hne
      have h1 := (hpiece.2 i).1
      rw [hx0] at h1
      have h2 : (1 : ℝ) ≤ ((c i).castSucc : ℕ) := by
        exact_mod_cast Nat.one_le_iff_ne_zero.2 hne
      change (4 * (((c i).castSucc : ℕ) : ℝ) - 1) < 0 at h1
      linarith
    · funext a
      change extendZero m (fun i => squash (x.2.1 (Fin.castAdd k i))) a = 0
      rw [funext fun i => show squash (x.2.1 (Fin.castAdd k i)) = 0 by rw [hx0]; simp [squash]]
      simp [extendZero]
    · funext a
      change extendZero m u.1 a = 0
      simp [extendZero, hu0]
    · refine congrArg (TotalSpace.mk' _ PUnit.unit) (PiLp.ext fun j => ?_)
      exact (TangSimplex.tangentFrame_point ⟨x, hx⟩ _ j).trans (unsquashVec_natAdd _ _ _)
  · obtain ⟨⟨⟨a, y, s⟩, v, w⟩, e⟩ := z
    rintro ⟨hc0, ha, hbox, hv, he⟩
    change a = 0 at ha
    change v = 0 at hv
    change e = TotalSpace.mk' _ PUnit.unit (WithLp.toLp 2 w) at he
    subst ha hv he
    let x : Total 0 (m + k) l := (0, Fin.addCases (fun _ => 0) y, s)
    have hgap : ∀ i, ((standardIntervals (K (Fin.castAdd k i)).len l).InGap (c i) s 0) := by
      intro i
      have h1 : (((c i).castSucc : ℕ) : ℝ) = 0 := by simp [hc0 i]
      have h2 : (((c i).succ : ℕ) : ℝ) = 1 := by simp [hc0 i]
      constructor
      · change 4 * (((c i).castSucc : ℕ) : ℝ) - 1 < 0
        rw [h1]; norm_num
      · change 0 < 4 * (((c i).succ : ℕ) : ℝ) - 3
        rw [h2]; norm_num
    have hx : x ∈ (TangSimplex.point 0 m k (fun i => (K i).len) l).M := by
      refine ⟨rfl, fun i => by simp [x], fun i => ?_⟩
      induction i using Fin.addCases with
      | left i =>
        simp only [x, Fin.addCases_left]
        obtain ⟨h1, h2⟩ := hgap i
        exact ⟨(((standardIntervals _ l).a_mono 0 _ (Fin.zero_le _) s).trans_lt
          ((standardIntervals _ l).lt _ s)).trans h1,
          (h2.trans ((standardIntervals _ l).lt _ s)).trans_le
            ((standardIntervals _ l).b_mono _ _ (Fin.le_last _) s)⟩
      | right j =>
        simp only [x, Fin.addCases_right]
        exact hbox j
    have hsq : ∀ i : Fin m, squash (x.2.1 (Fin.castAdd k i)) = 0 := fun i => by
      simp [x, squash]
    refine ⟨⟨x, hx⟩, (0, w), ⟨hx, fun i => by simpa [x] using! hgap i⟩,
      (TangSimplex.mem_verticalSpace_point hx _).2 fun i => by simp, ?_⟩
    refine Prod.ext (Prod.ext (Prod.ext ?_ (Prod.ext ?_ rfl)) (Prod.ext ?_ rfl)) ?_
    · funext a
      change extendZero m (fun i => squash (x.2.1 (Fin.castAdd k i))) a = 0
      rw [funext hsq]
      simp [extendZero]
    · funext j
      change x.2.1 (Fin.natAdd m j) = y j
      simp [x]
    · funext a
      change extendZero m 0 a = 0
      simp [extendZero]
    · refine congrArg (TotalSpace.mk' _ PUnit.unit) (PiLp.ext fun j => ?_)
      exact (TangSimplex.tangentFrame_point ⟨x, hx⟩ _ j).trans (unsquashVec_natAdd _ _ _)

/-- The generating point of `Tang 0 m k` goes to one nonempty bordism with the standard
framing. -/
theorem Tang.mem_toBord_tangPoint
    (β : Fin (DeltaN.numCells ((headIndex m k).obj (cellIndex (m + k) m))))
    (z : GraphInf (EuclideanSpace ℝ (Fin k))
      (Bundle.Trivial PUnit (EuclideanSpace ℝ (Fin k))) k 0) :
    z ∈ (((Tang.toBord m k).app (op (cellIndex (m + k) m))).app (op ⦋0⦌) (Tang.point 0 m k) :
      StableStrTuple (EuclideanSpace ℝ (Fin k)) (Bundle.Trivial PUnit (EuclideanSpace ℝ (Fin k)))
        k k
        (DeltaN.numCells ((headIndex m k).obj (cellIndex (m + k) m)))
        (fun j => ((tailIndex m k).obj (cellIndex (m + k) m) j).len) 0).1.2 β ↔
      z.1.1.1 = 0 ∧
      z.1.1.2 ∈ boxFamily
        (fun j : Fin k => standardIntervals (cellIndex (m + k) m (Fin.natAdd m j)).len 0) ∧
      z.1.2.1 = 0 ∧
      z.2 = TotalSpace.mk' _ PUnit.unit (WithLp.toLp 2 z.1.2.2) := by
  refine (Tang.mem_toBord_point (K := cellIndex (m + k) m) β z).trans (and_iff_right fun i => ?_)
  have h := ((DeltaN.cellEquiv ((headIndex m k).obj (cellIndex (m + k) m))).symm β i).2
  have h1 : (((headIndex m k).obj (cellIndex (m + k) m)) i).len = 1 := by
    simp [headIndex, selectIndex, cellIndex]
  omega

end HigherTangle
