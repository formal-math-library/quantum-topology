import Canon.Lemmas.Links3.Proofs.Tangle.SlabToBox
import Canon.Lemmas.Tangle.Coloured.Colouring
import Canon.Lemmas.Tangle.Ext
import Canon.Lemmas.Tangle.FramedStraighten

/-!
# Tangles in a box as tangles in the slab

The tangles `Canon.Tangle n m` in the slab are those tangles in the boxes
`[0, 2 R] × [-1, 1] × [0, 1]` whose arcs are vertical near their end points and end at the standard
points. This file has the way from the box to the slab; `Published3.Links.Slab.toBox` is the way
from the slab to the box.

## Main definitions

* `Published3.Links.Slab.ofBox`: the tangle in the slab.

## Main results

* `Published3.Links.Slab.toBox_ofBox`: the tangle in the box comes from the tangle in the slab.
-/

noncomputable section

open Set
open scoped ContDiff

namespace Published3.Links.Slab

/-- The affine map `(x, y, z) ↦ (x - R, R y, z)`, the inverse of `boxMap R`. -/
def slabMap (R : ℝ) (p : ℝ × ℝ × ℝ) : EuclideanSpace ℝ (Fin 3) :=
  !₂[p.1 - R, R * p.2.1, p.2.2]

variable {R : ℝ}

/-- Going to the slab and back to the box. -/
theorem boxMap_slabMap (hR : 0 < R) (p : ℝ × ℝ × ℝ) : boxMap R (slabMap R p) = p := by
  simp [boxMap, slabMap, hR.ne']

/-- Going to the box and back to the slab. -/
theorem slabMap_boxMap (hR : 0 < R) (p : EuclideanSpace ℝ (Fin 3)) :
    slabMap R (boxMap R p) = p :=
  boxMap_injective hR (boxMap_slabMap hR _)

/-- The map to the slab is smooth. -/
theorem contDiff_slabMap : ContDiff ℝ ∞ (slabMap R) := by
  refine contDiff_euclidean.2 fun i => ?_
  fin_cases i <;> simp [slabMap] <;> fun_prop

/-- The map to the slab takes regular curves to regular curves. -/
theorem deriv_slabMap_ne_zero (hR : 0 < R) {γ : ℝ → ℝ × ℝ × ℝ} {t : ℝ}
    (h : ContDiff ℝ ∞ γ) (h0 : deriv γ t ≠ 0) : deriv (fun s => slabMap R (γ s)) t ≠ 0 := by
  intro e
  have hd : DifferentiableAt ℝ (fun s => slabMap R (γ s)) t :=
    ((contDiff_slabMap.comp h).differentiable (by simp)) t
  have := (hasDerivAt_boxMap (R := R) hd.hasDerivAt).deriv
  simp only [boxMap_slabMap hR, e] at this
  exact h0 (this.trans (by simp))

variable {n m k l : ℕ}

/-- The standard end points are pairwise distinct. -/
theorem tangleBoundaryPoint_injective :
    Function.Injective (Canon.tangleBoundaryPoint (n := n) (m := m)) := by
  rintro (i | i) (j | j) h <;> have h0 := congrFun (congrArg WithLp.ofLp h) 0 <;>
    have h2 := congrFun (congrArg WithLp.ofLp h) 2 <;>
    simp [Canon.tangleBoundaryPoint, Fin.val_inj] at h0 h2 ⊢ <;> exact h0

/-- The tangle `S` in the box ends at the standard points. -/
def HasStandardEnds (n m : ℕ) (R : ℝ) (S : TangleB k l) : Prop :=
  range S.endPoint = range fun e : Fin n ⊕ Fin m => boxMap R (Canon.tangleBoundaryPoint e)

/-- The standard points at which the arcs of a tangle in the box end. -/
def ends {S : TangleB k l} (hS : HasStandardEnds n m R S) (hR : 0 < R) :
    Fin k × Fin 2 ≃ Fin n ⊕ Fin m :=
  ((Equiv.refl _).prodCongr finTwoEquiv).trans ((Equiv.ofInjective _ S.endPoint_injective).trans
    ((Equiv.setCongr hS).trans (Equiv.ofInjective _
      ((boxMap_injective hR).comp tangleBoundaryPoint_injective)).symm))

/-- The standard points at which the arcs end are their end points. -/
theorem boxMap_ends {S : TangleB k l} (hS : HasStandardEnds n m R S) (hR : 0 < R) (i : Fin k)
    (b : Fin 2) : boxMap R (Canon.tangleBoundaryPoint (ends hS hR (i, b))) =
      S.arc i ((b : ℕ) : ℝ) := by
  refine (Equiv.apply_ofInjective_symm
    ((boxMap_injective hR).comp tangleBoundaryPoint_injective) _).trans ?_
  change S.endPoint (i, finTwoEquiv b) = _
  fin_cases b <;> simp [TangleB.endPoint, finTwoEquiv]

/-- The tangle in the slab that a tangle in the box `[0, 2 R] × [-1, 1] × [0, 1]` becomes when it is
moved by `-R` in the direction of `x` and stretched by the factor `R` in the direction of `y`. The
arcs have to be vertical near their end points and to end at the standard points. -/
def ofBox (hR : 0 < R) {S : TangleB k l} (hh : S.height = 1) (hv : S.HasVerticalEnds)
    (hS : HasStandardEnds n m R S) : Canon.Tangle n m where
  numArcs := k
  numCircles := l
  arc i t := slabMap R (S.arc i t)
  circle j t := slabMap R (S.circle j t)
  contDiff_arc i := contDiff_slabMap.comp (S.arc_contDiff i)
  contDiff_circle j := contDiff_slabMap.comp (S.circle_contDiff j)
  periodic_circle j t := congrArg (slabMap R) (S.circle_periodic j t)
  deriv_arc_ne_zero i t ht :=
    deriv_slabMap_ne_zero hR (S.arc_contDiff i) (S.arc_deriv_ne_zero i t ht)
  deriv_circle_ne_zero j t :=
    deriv_slabMap_ne_zero hR (S.circle_contDiff j) (S.circle_deriv_ne_zero j t)
  injOn := by
    have hinj : Function.Injective (slabMap R) :=
      Function.LeftInverse.injective (boxMap_slabMap hR)
    rintro ⟨i | j, s⟩ hs ⟨i' | j', t⟩ ht h
    · obtain ⟨rfl, rfl⟩ := S.arc_injective i i' s hs t ht (hinj h)
      rfl
    · exact absurd (hinj h) (S.arc_ne_circle i j' s hs t)
    · exact absurd (hinj h).symm (S.arc_ne_circle i' j t ht s)
    · obtain ⟨rfl, rfl⟩ := S.circle_injective j j' s hs t ht (hinj h)
      rfl
  arc_mem_slab i t ht := by
    have := (S.arc_mem_openBox i t ht).2.2.2.2
    exact hh ▸ this
  circle_mem_slab j t := by
    have := (S.circle_mem_openBox j t).2.2.2.2
    exact hh ▸ this
  endpoint := ends hS hR
  arc_endpoint i b := by
    rw [← boxMap_ends hS hR, slabMap_boxMap hR]
  vertical_near_endpoint i b := by
    obtain ⟨δ, hδ, hδ0⟩ := (hv.eventually_arc_eq.and self_mem_nhdsWithin).exists
    have hb : ((b : ℕ) : ℝ) = 0 ∨ ((b : ℕ) : ℝ) = 1 := by fin_cases b <;> simp
    refine ⟨2 * δ, mul_pos two_pos hδ0, fun t ht hd => ?_⟩
    obtain ⟨h0, h1⟩ := hδ i _ hb t ht hd.le
    obtain ⟨-, h1'⟩ := hδ i _ hb ((b : ℕ) : ℝ) (by rcases hb with h | h <;> simp [h])
      (by simpa using hδ0.le)
    simp [slabMap, h0, h1, h1']

/-- The width of the box bounds the tangle in the slab. -/
theorem isBound_ofBox (hR : 0 < R) {S : TangleB k l} (hw : S.width = 2 * R) (hh : S.height = 1)
    (hv : S.HasVerticalEnds) (hS : HasStandardEnds n m R S) : IsBound (ofBox hR hh hv hS) R := by
  have key {p : ℝ × ℝ × ℝ} (h0 : 0 < p.1) (h1 : p.1 < S.width) (h2 : -1 < p.2.1) (h3 : p.2.1 < 1) :
      |slabMap R p 0| < R ∧ |slabMap R p 1| < R := by
    simp only [slabMap, abs_lt, PiLp.toLp_apply, Matrix.cons_val_zero, Matrix.cons_val_one]
    refine ⟨⟨?_, ?_⟩, ?_, ?_⟩ <;> nlinarith
  have hend {p : ℝ × ℝ × ℝ} (hp : p ∈ TangleB.endLines S.width S.height) :
      |slabMap R p 0| < R ∧ |slabMap R p 1| < R :=
    key hp.1 hp.2.1 (by rw [hp.2.2.1]; norm_num) (by rw [hp.2.2.1]; norm_num)
  have hbox {p : ℝ × ℝ × ℝ} (hp : p ∈ TangleB.openBox S.width S.height) :
      |slabMap R p 0| < R ∧ |slabMap R p 1| < R := key hp.1 hp.2.1 hp.2.2.1 hp.2.2.2.1
  refine ⟨hR, fun p hp => ?_⟩
  obtain ⟨i | j, t, ht, rfl⟩ := mem_iUnion.1 hp
  · rcases eq_endpoints_or_mem_Ioo_of_mem_Icc ht with rfl | rfl | ht
    exacts [hend (S.arc_zero_mem i), hend (S.arc_one_mem i), hbox (S.arc_mem_openBox i t ht)]
  · exact hbox (S.circle_mem_openBox j t)

/-- The tangle in the box is that of the tangle in the slab. -/
theorem toBox_ofBox (hR : 0 < R) {S : TangleB k l} (hw : S.width = 2 * R) (hh : S.height = 1)
    (hv : S.HasVerticalEnds) (hS : HasStandardEnds n m R S) :
    toBox (isBound_ofBox hR hw hh hv hS) = S :=
  TangleB.ext_of hw.symm hh.symm (fun _ _ => boxMap_slabMap hR _) fun _ _ => boxMap_slabMap hR _

/-- A tangle in the slab ends, in the box, at the standard points. -/
theorem hasStandardEnds_toBox {T : Canon.Tangle n m} (h : IsBound T R) :
    HasStandardEnds n m R (toBox h) := by
  have key (i : Fin T.numArcs) (b : Fin 2) : (toBox h).endPoint (i, finTwoEquiv b) =
      boxMap R (Canon.tangleBoundaryPoint (T.endpoint (i, b))) := by
    rw [← T.arc_endpoint]
    fin_cases b <;> simp [TangleB.endPoint, toBox, finTwoEquiv]
  refine Subset.antisymm ?_ ?_
  · rintro _ ⟨⟨i, b⟩, rfl⟩
    exact ⟨T.endpoint (i, finTwoEquiv.symm b),
      (key _ _).symm.trans (by rw [Equiv.apply_symm_apply])⟩
  · rintro _ ⟨e, rfl⟩
    exact ⟨_, (key _ _).trans (by rw [Prod.mk.eta, Equiv.apply_symm_apply])⟩

end Published3.Links.Slab
