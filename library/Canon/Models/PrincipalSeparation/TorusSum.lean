import Canon.Models.PrincipalSeparation.TorusLift
import Mathlib.Topology.Covering.Quotient
import Mathlib.Topology.Compactness.Paracompact
import Mathlib.Topology.Algebra.Group.Quotient
import Mathlib.Topology.Algebra.Constructions

open Set Metric MulOpposite

namespace PrincipalSeparation

/-- Integer sequences, written multiplicatively, with the discrete topology. -/
def IntSeq : Type := Multiplicative (ℕ → ℤ)

/-- The group law of integer sequences: termwise addition. -/
instance : CommGroup IntSeq := inferInstanceAs (CommGroup (Multiplicative (ℕ → ℤ)))

/-- Integer sequences carry the discrete topology. -/
instance : TopologicalSpace IntSeq := ⊥

/-- The topology on integer sequences is discrete. -/
instance : DiscreteTopology IntSeq := ⟨rfl⟩

/-- The sequence underlying an element of `IntSeq`. -/
def IntSeq.seq (g : IntSeq) : ℕ → ℤ := Multiplicative.toAdd g

/-- The element of `IntSeq` with a given sequence. -/
def IntSeq.mk (f : ℕ → ℤ) : IntSeq := Multiplicative.ofAdd f

/-- The sequence of a product is the termwise sum. -/
theorem IntSeq.seq_mul (g h : IntSeq) : (g * h).seq = g.seq + h.seq := rfl

/-- The sequence of the unit is zero. -/
theorem IntSeq.seq_one : (1 : IntSeq).seq = 0 := rfl

/-- The sequence of `IntSeq.mk f` is `f`. -/
theorem IntSeq.seq_mk (f : ℕ → ℤ) : (IntSeq.mk f).seq = f := rfl

/-- Elements of `IntSeq` with the same sequence are equal. -/
theorem IntSeq.ext {g h : IntSeq} (H : g.seq = h.seq) : g = h := H

/-- The base: the disjoint union of the tori `(ℝ/ℤ)ⁿ` over all `n`. -/
abbrev TorusSum : Type := Σ n : ℕ, Fin n → AddCircle (1 : ℝ)

/-- The total space: over the `n`-th torus, `ℝⁿ × ℤ^ℕ`. -/
abbrev TorusSumCover : Type := Σ n : ℕ, (Fin n → ℝ) × IntSeq

/-- The first `n` terms of a sequence, as a translation of `ℝⁿ`. -/
def lowPart (n : ℕ) (g : IntSeq) : Fin n → ℝ := intVec fun j : Fin n ↦ g.seq j

/-- The terms of a sequence from the `n`-th on, shifted down by `n`. -/
def highPart (n : ℕ) (g : IntSeq) : IntSeq := IntSeq.mk fun i ↦ g.seq (i + n)

/-- `lowPart` turns products into sums. -/
theorem lowPart_mul (n : ℕ) (g h : IntSeq) : lowPart n (g * h) = lowPart n g + lowPart n h := by
  funext j
  simp only [lowPart, intVec, IntSeq.seq_mul, Pi.add_apply, Int.cast_add]

/-- `lowPart` of the unit is zero. -/
theorem lowPart_one (n : ℕ) : lowPart n 1 = 0 := by
  funext j
  simp only [lowPart, intVec, IntSeq.seq_one, Pi.zero_apply, Int.cast_zero]

/-- `highPart` is multiplicative. -/
theorem highPart_mul (n : ℕ) (g h : IntSeq) : highPart n (g * h) = highPart n g * highPart n h :=
  IntSeq.ext (funext fun _ ↦ rfl)

/-- `highPart` of the unit is the unit. -/
theorem highPart_one (n : ℕ) : highPart n 1 = 1 := IntSeq.ext (funext fun _ ↦ rfl)

/-- The right action of `IntSeq` on the total space. -/
def coverSMul (g : IntSeqᵐᵒᵖ) (e : TorusSumCover) : TorusSumCover :=
  ⟨e.1, (e.2.1 + lowPart e.1 g.unop, e.2.2 * highPart e.1 g.unop)⟩

/-- The right action of `IntSeq` on the total space, as a `MulAction` of the opposite group. -/
instance coverAction : MulAction IntSeqᵐᵒᵖ TorusSumCover where
  smul := coverSMul
  one_smul := fun ⟨n, x, h⟩ ↦ by
    change (⟨n, (x + lowPart n 1, h * highPart n 1)⟩ : TorusSumCover) = ⟨n, (x, h)⟩
    rw [lowPart_one, highPart_one, add_zero, mul_one]
  mul_smul := fun a b ⟨n, x, h⟩ ↦ by
    change (⟨n, (x + lowPart n (b.unop * a.unop), h * highPart n (b.unop * a.unop))⟩ :
      TorusSumCover) = ⟨n, (x + lowPart n b.unop + lowPart n a.unop,
        h * highPart n b.unop * highPart n a.unop)⟩
    rw [lowPart_mul, highPart_mul, add_assoc, mul_assoc]

/-- The action on a point of the `n`-th summand. -/
theorem coverSMul_mk (g : IntSeqᵐᵒᵖ) (n : ℕ) (x : Fin n → ℝ) (h : IntSeq) :
    g • (⟨n, (x, h)⟩ : TorusSumCover) = ⟨n, (x + lowPart n g.unop, h * highPart n g.unop)⟩ :=
  rfl

/-- The projection to the sum of tori. -/
def coverProj (e : TorusSumCover) : TorusSum := ⟨e.1, torusProj e.1 e.2.1⟩

/-- The projection is continuous. -/
theorem continuous_coverProj : Continuous coverProj :=
  continuous_sigma fun n ↦ continuous_sigmaMk.comp ((continuous_torusProj n).comp continuous_fst)

/-- The action is continuous (the group is discrete). -/
instance continuousSMul_cover : ContinuousSMul IntSeqᵐᵒᵖ TorusSumCover :=
  ⟨continuous_prod_of_discrete_left.2 fun g ↦ continuous_sigma fun n ↦ by
    change Continuous fun a : (Fin n → ℝ) × IntSeq ↦
      (⟨n, (a.1 + lowPart n g.unop, a.2 * highPart n g.unop)⟩ : TorusSumCover)
    exact continuous_sigmaMk.comp ((continuous_fst.add continuous_const).prodMk
      ((continuous_of_discreteTopology (f := fun h : IntSeq ↦ h * highPart n g.unop)).comp
        continuous_snd))⟩

/-- The projection onto a torus is an open map. -/
theorem isOpenMap_torusProj (n : ℕ) : IsOpenMap (torusProj n) :=
  IsOpenMap.piMap (fun _ ↦ QuotientAddGroup.isOpenMap_coe)
    (Filter.Eventually.of_forall fun _ ↦ QuotientAddGroup.mk_surjective)

/-- The projection is an open map. -/
theorem isOpenMap_coverProj : IsOpenMap coverProj :=
  isOpenMap_sigma.2 fun n ↦ isOpenMap_sigmaMk.comp ((isOpenMap_torusProj n).comp isOpenMap_fst)

/-- The projection is onto. -/
theorem surjective_coverProj : Function.Surjective coverProj := fun ⟨n, y⟩ ↦ by
  choose x hx using fun j ↦ QuotientAddGroup.mk_surjective (y j)
  exact ⟨⟨n, (x, 1)⟩, Sigma.ext rfl (heq_of_eq (funext hx))⟩

/-- The projection is invariant under the action. -/
theorem coverProj_smul (g : IntSeqᵐᵒᵖ) (e : TorusSumCover) : coverProj (g • e) = coverProj e := by
  obtain ⟨n, x, h⟩ := e
  change (⟨n, torusProj n (x + lowPart n g.unop)⟩ : TorusSum) = ⟨n, torusProj n x⟩
  have hx : torusProj n x = torusProj n (x + lowPart n g.unop) :=
    torusProj_eq_iff.2 ⟨fun j ↦ g.unop.seq j, rfl⟩
  rw [← hx]

/-- Two points of the `n`-th summand over the same point of the torus differ by the action. -/
theorem exists_smul_eq_of_coverProj_eq {n : ℕ} {x x' : Fin n → ℝ} {h h' : IntSeq}
    (hp : torusProj n x = torusProj n x') :
    ∃ g : IntSeqᵐᵒᵖ, g • (⟨n, (x, h)⟩ : TorusSumCover) = ⟨n, (x', h')⟩ := by
  obtain ⟨m, hm⟩ := torusProj_eq_iff.1 hp
  let f : ℕ → ℤ := fun i ↦ if hi : i < n then m ⟨i, hi⟩ else h'.seq (i - n) - h.seq (i - n)
  refine ⟨op (IntSeq.mk f), ?_⟩
  rw [coverSMul_mk, unop_op]
  have h1 : lowPart n (IntSeq.mk f) = intVec m := funext fun j ↦ by
    simp only [lowPart, intVec, IntSeq.seq_mk, f, dif_pos j.isLt]
  have h2 : h * highPart n (IntSeq.mk f) = h' := IntSeq.ext (funext fun i ↦ by
    simp only [highPart, IntSeq.seq_mul, IntSeq.seq_mk, Pi.add_apply, f,
      dif_neg (Nat.not_lt.2 (Nat.le_add_left n i)), Nat.add_sub_cancel]
    ring)
  rw [h1, h2, ← hm]

/-- The action is free: a group element fixing a point is the unit. -/
theorem eq_one_of_smul_eq (g : IntSeqᵐᵒᵖ) (e : TorusSumCover) (hg : g • e = e) : g = 1 := by
  obtain ⟨n, x, h⟩ := e
  rw [coverSMul_mk] at hg
  have hx := (Prod.ext_iff.1 (eq_of_heq (Sigma.mk.inj_iff.1 hg).2))
  have hlow : lowPart n g.unop = 0 := by
    have := hx.1
    exact (add_eq_left).1 this
  have hhigh : highPart n g.unop = 1 := (mul_eq_left).1 hx.2
  refine unop_injective (IntSeq.ext (funext fun i ↦ ?_))
  rw [unop_one, IntSeq.seq_one, Pi.zero_apply]
  rcases lt_or_ge i n with hi | hi
  · have := congrFun hlow ⟨i, hi⟩
    simp only [lowPart, intVec, Pi.zero_apply, Int.cast_eq_zero] at this
    exact this
  · have := congrFun (congrArg IntSeq.seq hhigh) (i - n)
    simp only [highPart, IntSeq.seq_mk, IntSeq.seq_one, Pi.zero_apply,
      Nat.sub_add_cancel hi] at this
    exact this

/-- Points with the same projection differ by exactly one group element. -/
theorem existsUnique_smul_eq (e e' : TorusSumCover) (he : coverProj e = coverProj e') :
    ∃! g : IntSeqᵐᵒᵖ, g • e = e' := by
  obtain ⟨n, x, h⟩ := e
  obtain ⟨n', x', h'⟩ := e'
  obtain ⟨rfl, hxx⟩ := Sigma.mk.inj_iff.1 he
  obtain ⟨g, hg⟩ := exists_smul_eq_of_coverProj_eq (h := h) (h' := h') (eq_of_heq hxx)
  refine ⟨g, hg, fun g' hg' ↦ ?_⟩
  have : (g⁻¹ * g') • (⟨n, (x, h)⟩ : TorusSumCover) = ⟨n, (x, h)⟩ := by
    rw [mul_smul, hg', ← hg, inv_smul_smul]
  have h1 := eq_one_of_smul_eq _ _ this
  rw [inv_mul_eq_one] at h1
  exact h1.symm

/-- The projection is a covering map: a quotient covering map for the action. -/
theorem isQuotientCoveringMap_coverProj : IsQuotientCoveringMap coverProj IntSeqᵐᵒᵖ where
  toIsQuotientMap := isOpenMap_coverProj.isQuotientMap continuous_coverProj surjective_coverProj
  continuous_const_smul g := continuous_const_smul g
  apply_eq_iff_mem_orbit {e₁ e₂} := by
    constructor
    · intro h
      obtain ⟨g, hg, -⟩ := existsUnique_smul_eq e₂ e₁ h.symm
      exact ⟨g, hg⟩
    · rintro ⟨g, rfl⟩
      exact coverProj_smul g e₂
  disjoint e := by
    obtain ⟨n, x, h⟩ := e
    refine ⟨Sigma.mk n '' (ball x (1 / 2) ×ˢ {h}),
      (isOpenMap_sigmaMk _ (isOpen_ball.prod (isOpen_discrete _))).mem_nhds
        ⟨(x, h), ⟨mem_ball_self (by norm_num), rfl⟩, rfl⟩, fun g hg ↦ ?_⟩
    obtain ⟨_, ⟨_, ⟨⟨z, k⟩, ⟨hz, hk⟩, rfl⟩, rfl⟩, ⟨⟨z', k'⟩, ⟨hz', hk'⟩, hzz⟩⟩ := hg
    rw [mem_singleton_iff] at hk hk'
    subst hk hk'
    have hzz2 : (⟨n, (z', k')⟩ : TorusSumCover) =
        ⟨n, (z + lowPart n g.unop, k' * highPart n g.unop)⟩ := hzz
    have hz1 : dist z x < 1 / 2 := hz
    have hz1' : dist z' x < 1 / 2 := hz'
    have hzz' : z' = z + lowPart n g.unop ∧ k' = k' * highPart n g.unop :=
      Prod.ext_iff.1 (eq_of_heq (Sigma.mk.inj_iff.1 hzz2).2)
    refine unop_injective (IntSeq.ext (funext fun i ↦ ?_))
    rw [unop_one, IntSeq.seq_one, Pi.zero_apply]
    rcases lt_or_ge i n with hi | hi
    · have hd : dist z' z < 1 := (dist_triangle_right _ _ x).trans_lt (by linarith)
      have hj := (dist_le_pi_dist z' z ⟨i, hi⟩).trans_lt hd
      rw [hzz'.1, Real.dist_eq] at hj
      simp only [Pi.add_apply, lowPart, intVec, add_sub_cancel_left] at hj
      have hj' : |(g.unop.seq i : ℝ)| < 1 := hj
      rw [← Int.cast_abs] at hj'
      have : |g.unop.seq i| < 1 := by exact_mod_cast hj'
      have h3 := abs_lt.1 this
      omega
    · have := congrFun (congrArg IntSeq.seq ((mul_eq_left).1 hzz'.2.symm)) (i - n)
      simp only [highPart, IntSeq.seq_mk, IntSeq.seq_one, Pi.zero_apply,
        Nat.sub_add_cancel hi] at this
      exact this

/-- The projection is a covering map. -/
theorem isCoveringMap_coverProj : IsCoveringMap coverProj :=
  isQuotientCoveringMap_coverProj.isCoveringMap

/-- The base is Hausdorff. -/
theorem t2Space_torusSum : T2Space TorusSum := inferInstance

/-- Every point of the base has a compact neighbourhood: its torus. -/
theorem weaklyLocallyCompactSpace_torusSum : WeaklyLocallyCompactSpace TorusSum :=
  ⟨fun x ↦ ⟨range (Sigma.mk x.1), isCompact_range continuous_sigmaMk,
    isOpen_range_sigmaMk.mem_nhds ⟨x.2, rfl⟩⟩⟩

/-- The base is paracompact: a locally compact, σ-compact Hausdorff space. -/
theorem paracompactSpace_torusSum : ParacompactSpace TorusSum :=
  haveI := weaklyLocallyCompactSpace_torusSum
  inferInstance

/-- The `ℝⁿ`-coordinates of a point of the total space, read in a fixed dimension `n`: the first
`n` coordinates of its `ℝᵐ`-component, padded with zeros. Avoids casts between summands. -/
def slicePoint (e : TorusSumCover) (n : ℕ) : Fin n → ℝ :=
  fun j ↦ if h : (j : ℕ) < e.1 then e.2.1 ⟨j, h⟩ else 0

/-- The torus coordinates of a point of the base, read in a fixed dimension `n`, padded with
zeros. -/
def sliceBase (b : TorusSum) (n : ℕ) : Fin n → AddCircle (1 : ℝ) :=
  fun j ↦ if h : (j : ℕ) < b.1 then b.2 ⟨j, h⟩ else 0

/-- Reading a point of the `n`-th torus in dimension `n` gives the point back. -/
theorem sliceBase_mk (n : ℕ) (y : Fin n → AddCircle (1 : ℝ)) :
    sliceBase ⟨n, y⟩ n = y :=
  funext fun j ↦ dif_pos j.isLt

/-- The projection commutes with reading coordinates in a fixed dimension. -/
theorem torusProj_slicePoint (e : TorusSumCover) (n : ℕ) :
    torusProj n (slicePoint e n) = sliceBase (coverProj e) n := by
  funext j
  change ((slicePoint e n j : ℝ) : AddCircle (1 : ℝ)) =
    if h' : (j : ℕ) < e.1 then ((e.2.1 ⟨j, h'⟩ : ℝ) : AddCircle (1 : ℝ)) else 0
  by_cases h : (j : ℕ) < e.1
  · rw [dif_pos h]
    simp only [slicePoint, dif_pos h]
  · rw [dif_neg h]
    simp only [slicePoint, dif_neg h]
    exact QuotientAddGroup.mk_zero _

/-- Reading coordinates in a fixed dimension is continuous on the total space. -/
theorem continuous_slicePoint (n : ℕ) : Continuous fun e : TorusSumCover ↦ slicePoint e n := by
  refine continuous_sigma fun m ↦ ?_
  refine continuous_pi fun (j : Fin n) ↦ ?_
  by_cases h : (j : ℕ) < m
  · simp only [slicePoint, dif_pos h]
    exact (continuous_apply (⟨j, h⟩ : Fin m)).comp continuous_fst
  · simp only [slicePoint, dif_neg h]
    exact continuous_const

end PrincipalSeparation
