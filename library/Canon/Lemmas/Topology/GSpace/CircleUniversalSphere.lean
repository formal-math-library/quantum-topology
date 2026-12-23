import Canon.Lemmas.Topology.GSpace.ActionCells
import Canon.Topology.GSpace.UniversalFree
import Mathlib.Analysis.Complex.Circle
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Topology.CompactOpen

/-!
# The infinite sphere as a universal free space of the circle group

`Point` is the set of finitely supported complex sequences with squared norm `1`, with the
topology of the union of the odd spheres `Stage n ⊆ ℂⁿ`.  The circle acts by multiplication.

* `TopGSpace.CircleUniversalSphere.isUniversalFree`: it is a universal free space of the circle,
  with one free cell in each step `Stage n ⊆ Stage (n + 1)`; it is contractible through the
  shift of the coordinates.
-/

open CategoryTheory Limits HomotopicalAlgebra TopCat unitInterval Metric
open scoped BigOperators

noncomputable section

namespace TopGSpace.CircleUniversalSphere

/-- The squared norm of the first `n` coordinates. -/
def sq (n : ℕ) (z : ℕ → ℂ) : ℝ :=
  ∑ i ∈ Finset.range n, ‖z i‖ ^ 2

/-- The squared norm depends continuously on the sequence. -/
@[fun_prop]
theorem continuous_sq (n : ℕ) : Continuous (sq n) := by
  unfold sq
  fun_prop

/-- The sphere of `ℂⁿ`, as the sequences with zeros from place `n` on. -/
def stageSet (n : ℕ) : Set (ℕ → ℂ) :=
  {z | (∀ i, n ≤ i → z i = 0) ∧ sq n z = 1}

/-- Adding coordinates that are zero does not change the squared norm. -/
theorem sq_eq_of_le {n m : ℕ} (h : n ≤ m) {z : ℕ → ℂ} (hz : ∀ i, n ≤ i → z i = 0) :
    sq m z = sq n z :=
  Finset.eventually_constant_sum (fun i hi => by simp [hz i hi]) h

/-- The spheres increase. -/
theorem stageSet_mono {n m : ℕ} (h : n ≤ m) : stageSet n ⊆ stageSet m := fun _ hz =>
  ⟨fun i hi => hz.1 i (h.trans hi), (sq_eq_of_le h hz.1).trans hz.2⟩

/-- The `n`-th sphere. -/
abbrev Stage (n : ℕ) : Type := stageSet n

/-- A coordinate of a point of a sphere has absolute value at most one. -/
theorem norm_le_one {n : ℕ} {z : ℕ → ℂ} (hz : z ∈ stageSet n) (i : ℕ) : ‖z i‖ ≤ 1 := by
  rcases lt_or_ge i n with hi | hi
  · have h : ‖z i‖ ^ 2 ≤ 1 := hz.2 ▸
      Finset.single_le_sum (fun j _ => sq_nonneg ‖z j‖) (Finset.mem_range.2 hi)
    exact (pow_le_one_iff_of_nonneg (norm_nonneg _) two_ne_zero).1 h
  · simp [hz.1 i hi]

/-- The spheres are compact. -/
instance compactSpace_stage (n : ℕ) : CompactSpace (Stage n) := by
  rw [← isCompact_iff_compactSpace]
  refine (isCompact_univ_pi fun _ : ℕ => isCompact_closedBall (0 : ℂ) 1).of_isClosed_subset ?_
    fun z hz i _ => mem_closedBall_zero_iff.2 (norm_le_one hz i)
  rw [stageSet, Set.ofPred_and, Set.ofPred_forall]
  exact (isClosed_iInter fun i => by
    by_cases hi : n ≤ i
    · simpa [hi] using isClosed_eq (continuous_apply i) continuous_const
    · simp [hi]).inter (isClosed_eq (continuous_sq n) continuous_const)

/-- The sphere of `ℂ⁰` is empty. -/
instance isEmpty_stage_zero : IsEmpty (Stage 0) :=
  ⟨fun z => zero_ne_one (show (0 : ℝ) = 1 by simpa [sq] using z.2.2)⟩

/-- The points of the infinite sphere. -/
def Point : Type := {z : ℕ → ℂ // ∃ n, z ∈ stageSet n}

/-- The inclusion of a sphere. -/
def incl (n : ℕ) (z : Stage n) : Point := ⟨z.1, n, z.2⟩

/-- The topology of the union. -/
instance : TopologicalSpace Point := ⨆ n, TopologicalSpace.coinduced (incl n) inferInstance

/-- A map out of the infinite sphere is continuous when it is on every sphere. -/
theorem continuous_of_stage {Z : Type*} [TopologicalSpace Z] {f : Point → Z}
    (h : ∀ n, Continuous fun z => f (incl n z)) : Continuous f :=
  continuous_iSup_dom.2 fun n => continuous_coinduced_dom.2 (h n)

/-- The inclusions are continuous. -/
theorem continuous_incl (n : ℕ) : Continuous (incl n) :=
  continuous_iSup_rng (i := n) continuous_coinduced_rng

/-- A map on a product with a locally compact space is continuous when it is on every sphere. -/
theorem continuous_prod_of_stage {Y Z : Type*} [TopologicalSpace Y] [LocallyCompactSpace Y]
    [TopologicalSpace Z] {f : Y × Point → Z}
    (h : ∀ n, Continuous fun p : Y × Stage n => f (p.1, incl n p.2)) : Continuous f := by
  have hq : Topology.IsQuotientMap fun p : (Σ n, Stage n) => incl p.1 p.2 :=
    ⟨⟨by
      change _ = TopologicalSpace.coinduced _ (⨆ n : ℕ,
        TopologicalSpace.coinduced (@Sigma.mk ℕ (fun n => Stage n) n)
          (inferInstance : TopologicalSpace (Stage n)))
      rw [coinduced_iSup]
      simp only [coinduced_compose]
      rfl⟩, fun ⟨z, n, hz⟩ => ⟨⟨n, z, hz⟩, rfl⟩⟩
  have h' : Continuous fun p : (Σ n, Stage n × Y) => f (p.2.2, incl p.1 p.2.1) :=
    continuous_sigma fun n => (h n).comp continuous_swap
  exact (hq.continuous_lift_prod_left (g := fun p : Point × Y => f (p.2, p.1))
    (h'.comp (Homeomorph.sigmaProdDistrib (X := fun n => Stage n) (Y := Y)).continuous)).comp
      continuous_swap

/-- Multiplication by an element of the circle keeps the sphere of `ℂⁿ`. -/
theorem smul_mem {n : ℕ} (g : Circle) {z : ℕ → ℂ} (hz : z ∈ stageSet n) :
    (fun i => (g : ℂ) * z i) ∈ stageSet n := by
  refine ⟨fun i hi => by simp [hz.1 i hi], ?_⟩
  simpa [sq, Circle.norm_coe] using hz.2

/-- The circle acts on each sphere. -/
instance (n : ℕ) : MulAction Circle (Stage n) where
  smul g z := ⟨fun i => (g : ℂ) * z.1 i, smul_mem g z.2⟩
  one_smul z := Subtype.ext (funext fun i => by
    change ((1 : Circle) : ℂ) * z.1 i = z.1 i
    simp)
  mul_smul g h z := Subtype.ext (funext fun i => by
    change ((g * h : Circle) : ℂ) * z.1 i = g * (h * z.1 i)
    rw [Circle.coe_mul, mul_assoc])

/-- The action on a sphere is coordinatewise multiplication. -/
theorem stage_smul_val {n : ℕ} (g : Circle) (z : Stage n) (i : ℕ) :
    (g • z).1 i = (g : ℂ) * z.1 i :=
  rfl

/-- The action on a sphere is continuous. -/
instance (n : ℕ) : ContinuousSMul Circle (Stage n) :=
  ⟨Continuous.subtype_mk (continuous_pi fun i =>
    (continuous_subtype_val.comp continuous_fst).mul
      ((continuous_apply i).comp (continuous_subtype_val.comp continuous_snd))) _⟩

/-- The circle acts on the infinite sphere. -/
instance : MulAction Circle Point where
  smul g z := ⟨fun i => (g : ℂ) * z.1 i, z.2.choose, smul_mem g z.2.choose_spec⟩
  one_smul z := Subtype.ext (funext fun i => by
    change ((1 : Circle) : ℂ) * z.1 i = z.1 i
    simp)
  mul_smul g h z := Subtype.ext (funext fun i => by
    change ((g * h : Circle) : ℂ) * z.1 i = g * (h * z.1 i)
    rw [Circle.coe_mul, mul_assoc])

/-- The inclusions commute with the action. -/
theorem smul_incl {n : ℕ} (g : Circle) (z : Stage n) : g • incl n z = incl n (g • z) :=
  rfl

/-- The action on the infinite sphere is jointly continuous. -/
instance : ContinuousSMul Circle Point :=
  ⟨continuous_prod_of_stage fun n => (continuous_incl n).comp
    (continuous_smul : Continuous fun p : Circle × Stage n => p.1 • p.2)⟩

/-- A space with a continuous action of the circle, as an object. -/
def gSpace (X : Type) [TopologicalSpace X] [MulAction Circle X] [ContinuousSMul Circle X] :
    TopGSpace Circle :=
  ⟨{  V := TopCat.of X
      ρ :=
        { toFun g := TopCat.ofHom ⟨fun x => g • x, continuous_const_smul g⟩
          map_one' := TopCat.ext fun x : X => one_smul Circle x
          map_mul' g h := TopCat.ext fun x : X => mul_smul g h x } },
    (continuous_smul : Continuous fun p : Circle × X => p.1 • p.2)⟩

/-- The infinite sphere as a space of the circle. -/
def space : TopGSpace Circle := gSpace Point

/-- The inclusion of one sphere in a larger one. -/
def step {n m : ℕ} (h : n ≤ m) : gSpace (Stage n) ⟶ gSpace (Stage m) :=
  ObjectProperty.homMk ⟨TopCat.ofHom ⟨fun z : Stage n => (⟨z.1, stageSet_mono h z.2⟩ : Stage m),
    by fun_prop⟩, fun _ => rfl⟩

/-- The inclusion of a sphere in the infinite one. -/
def inclHom (n : ℕ) : gSpace (Stage n) ⟶ space :=
  ObjectProperty.homMk ⟨TopCat.ofHom ⟨incl n, continuous_incl n⟩, fun _ => rfl⟩

/-- The filtration by spheres. -/
def filtration : ℕ ⥤ TopGSpace Circle where
  obj n := gSpace (Stage n)
  map h := step (leOfHom h)
  map_id _ := rfl
  map_comp _ _ := rfl

/-! ### One cell in each step -/

/-- The dimension of the cell from `Stage n` to `Stage (n + 1)`: that of `ℂⁿ` over `ℝ`. -/
def cellDim (n : ℕ) : ℕ := Module.finrank ℝ (EuclideanSpace ℂ (Fin n))

/-- The real coordinates of `ℂⁿ`. -/
def coords (n : ℕ) : EuclideanSpace ℝ (Fin (cellDim n)) ≃ₗᵢ[ℝ] EuclideanSpace ℂ (Fin n) :=
  (stdOrthonormalBasis ℝ (EuclideanSpace ℂ (Fin n))).repr.symm

/-- The sequence `(v, √(1 - |v|²), 0, …)`. -/
def capSeq (n : ℕ) (v : EuclideanSpace ℝ (Fin (cellDim n))) (i : ℕ) : ℂ :=
  if h : i < n then coords n v ⟨i, h⟩ else if i = n then (√(1 - ‖v‖ ^ 2) : ℂ) else 0

/-- The first `n` coordinates of the cap have the squared norm of the vector. -/
theorem sq_capSeq (n : ℕ) (v : EuclideanSpace ℝ (Fin (cellDim n))) :
    sq n (capSeq n v) = ‖v‖ ^ 2 := by
  rw [sq, Finset.sum_range, ← (coords n).norm_map v, EuclideanSpace.norm_sq_eq]
  exact Finset.sum_congr rfl fun i _ => by simp [capSeq]

/-- The cap lies in the next sphere. -/
theorem capSeq_mem (n : ℕ) {v : EuclideanSpace ℝ (Fin (cellDim n))} (hv : ‖v‖ ≤ 1) :
    capSeq n v ∈ stageSet (n + 1) := by
  refine ⟨fun i hi => by simp [capSeq, show ¬ i < n by omega, show i ≠ n by omega], ?_⟩
  have h : sq (n + 1) (capSeq n v) = sq n (capSeq n v) + ‖capSeq n v n‖ ^ 2 :=
    Finset.sum_range_succ _ _
  rw [h, sq_capSeq]
  have hs : 0 ≤ 1 - ‖v‖ ^ 2 := by nlinarith [norm_nonneg v]
  simp [capSeq, Real.sq_sqrt hs]

/-- The cap of a unit vector lies in the smaller sphere. -/
theorem capSeq_mem_boundary (n : ℕ) {v : EuclideanSpace ℝ (Fin (cellDim n))} (hv : ‖v‖ = 1) :
    capSeq n v ∈ stageSet n := by
  refine ⟨fun i hi => ?_, by rw [sq_capSeq, hv, one_pow]⟩
  rcases hi.lt_or_eq with hi | rfl
  · simp [capSeq, show ¬ i < n by omega, show i ≠ n by omega]
  · simp [capSeq, hv]

/-- The cap depends continuously on the vector. -/
@[fun_prop]
theorem continuous_capSeq (n : ℕ) : Continuous (capSeq n) := by
  refine continuous_pi fun i => ?_
  unfold capSeq
  split_ifs <;> fun_prop

/-- The characteristic map `G × D → Stage (n + 1)`. -/
def charHom (n : ℕ) :
    (TopGSpace.translation Circle).obj (disk.{0} (cellDim n)) ⟶ gSpace (Stage (n + 1)) :=
  ObjectProperty.homMk ⟨TopCat.ofHom (X := TopCat.of (Circle × disk.{0} (cellDim n)))
      (Y := TopCat.of (Stage (n + 1)))
      ⟨fun p => p.1 • (⟨capSeq n p.2.down.1,
          capSeq_mem n (mem_closedBall_zero_iff.1 p.2.down.2)⟩ : Stage (n + 1)),
        continuous_fst.smul (Continuous.subtype_mk ((continuous_capSeq n).comp
          (continuous_subtype_val.comp (continuous_uliftDown.comp continuous_snd))) _)⟩,
    fun g => TopCat.ext fun p => mul_smul g p.1 (⟨capSeq n p.2.down.1,
      capSeq_mem n (mem_closedBall_zero_iff.1 p.2.down.2)⟩ : Stage (n + 1))⟩

/-- The attaching map `G × ∂D → Stage n`. -/
def attachHom (n : ℕ) :
    (TopGSpace.translation Circle).obj (diskBoundary.{0} (cellDim n)) ⟶ gSpace (Stage n) :=
  ObjectProperty.homMk ⟨TopCat.ofHom (X := TopCat.of (Circle × diskBoundary.{0} (cellDim n)))
      (Y := TopCat.of (Stage n))
      ⟨fun p => p.1 • (⟨capSeq n p.2.down.1,
          capSeq_mem_boundary n (norm_eq_of_mem_sphere p.2.down)⟩ : Stage n),
        continuous_fst.smul (Continuous.subtype_mk ((continuous_capSeq n).comp
          (continuous_subtype_val.comp (continuous_uliftDown.comp continuous_snd))) _)⟩,
    fun g => TopCat.ext fun p => mul_smul g p.1 (⟨capSeq n p.2.down.1,
      capSeq_mem_boundary n (norm_eq_of_mem_sphere p.2.down)⟩ : Stage n)⟩

/-- The old sphere and the cell, mapped to the next sphere. -/
def glue (n : ℕ) : Stage n ⊕ Circle × disk.{0} (cellDim n) → Stage (n + 1) :=
  Sum.elim (fun z => (step n.le_succ).hom.hom z) (fun p => (charHom n).hom.hom p)

/-- The old sphere and the cell cover the next sphere. -/
theorem glue_surjective (n : ℕ) : Function.Surjective (glue n) := by
  intro z
  by_cases h0 : z.1 n = 0
  · have hz : z.1 ∈ stageSet n := by
      have h : ∀ i, n ≤ i → z.1 i = 0 := fun i hi => by
        rcases hi.lt_or_eq with h | rfl
        · exact z.2.1 i h
        · exact h0
      exact ⟨h, (sq_eq_of_le n.le_succ h).symm.trans z.2.2⟩
    exact ⟨Sum.inl ⟨z.1, hz⟩, rfl⟩
  · let c : ℂ := z.1 n / (‖z.1 n‖ : ℂ)
    have hn : (‖z.1 n‖ : ℂ) ≠ 0 := by exact_mod_cast norm_ne_zero_iff.2 h0
    let g : Circle := ⟨c, mem_sphere_zero_iff_norm.2 (by simp [c, h0])⟩
    let w : EuclideanSpace ℂ (Fin n) := WithLp.toLp 2 fun i => (g⁻¹ : Circle) * z.1 i
    have hw : ‖w‖ ^ 2 + ‖z.1 n‖ ^ 2 = 1 := by
      rw [EuclideanSpace.norm_sq_eq]
      have e : sq (n + 1) z.1 = sq n z.1 + ‖z.1 n‖ ^ 2 := Finset.sum_range_succ _ _
      have e' : ∑ i, ‖w i‖ ^ 2 = sq n z.1 := by
        rw [sq, Finset.sum_range]
        exact Finset.sum_congr rfl fun i _ => by simp [w, Circle.norm_coe]
      rw [e', ← e, z.2.2]
    let v := (coords n).symm w
    have hv : ‖v‖ = ‖w‖ := (coords n).symm.norm_map w
    have hv1 : ‖v‖ ≤ 1 := by
      rw [hv]
      nlinarith [norm_nonneg w, sq_nonneg ‖z.1 n‖]
    refine ⟨Sum.inr (g, ⟨⟨v, mem_closedBall_zero_iff.2 hv1⟩⟩), Subtype.ext (funext fun i => ?_)⟩
    change (g : ℂ) * capSeq n v i = z.1 i
    rcases lt_trichotomy i n with hi | rfl | hi
    · simp only [capSeq, dif_pos hi]
      rw [show coords n v = w from (coords n).apply_symm_apply w]
      change (g : ℂ) * ((g⁻¹ : Circle) * z.1 i) = z.1 i
      rw [← mul_assoc, ← Circle.coe_mul, mul_inv_cancel, Circle.coe_one, one_mul]
    · simp only [capSeq, dif_neg (lt_irrefl i), if_true]
      rw [hv, show 1 - ‖w‖ ^ 2 = ‖z.1 i‖ ^ 2 by linarith, Real.sqrt_sq (norm_nonneg _)]
      exact div_mul_cancel₀ _ hn
    · simp [capSeq, show ¬ i < n by omega, show i ≠ n by omega, z.2.1 i (by omega)]

/-- Two points of the old sphere and the cell with one image are identified by the attaching
map. -/
theorem factorsThrough_glue (n : ℕ) {Z : TopGSpace Circle} (u : gSpace (Stage n) ⟶ Z)
    (w : (TopGSpace.translation Circle).obj (disk.{0} (cellDim n)) ⟶ Z)
    (h : (TopGSpace.translation Circle).map (diskBoundaryInclusion.{0} (cellDim n)) ≫ w =
      attachHom n ≫ u) :
    Function.FactorsThrough
      (Sum.elim (fun z => u.hom.hom z) (fun p => w.hom.hom p)) (glue n) := by
  -- points of the cell over the old sphere
  have key : ∀ (g : Circle) (b : disk.{0} (cellDim n)) (z : Stage n),
      glue n (Sum.inr (g, b)) = glue n (Sum.inl z) → w.hom.hom (g, b) = u.hom.hom z := by
    intro g b z e
    have e' : (g : ℂ) * capSeq n b.down.1 n = z.1 n := congrFun (congrArg Subtype.val e) n
    rw [z.2.1 n le_rfl] at e'
    have hs : ‖b.down.1‖ = 1 := by
      have := (mul_eq_zero.1 e').resolve_left g.coe_ne_zero
      simp only [capSeq, dif_neg (lt_irrefl n), if_true, Complex.ofReal_eq_zero] at this
      have h1 := mem_closedBall_zero_iff.1 b.down.2
      have h2 : 1 - ‖b.down.1‖ ^ 2 ≤ 0 := Real.sqrt_eq_zero'.1 this
      nlinarith [norm_nonneg b.down.1]
    have hw := congrArg (fun f : _ ⟶ Z => f.hom.hom
      ((g, ⟨⟨b.down.1, mem_sphere_zero_iff_norm.2 hs⟩⟩) :
        Circle × diskBoundary.{0} (cellDim n))) h
    refine hw.trans (congrArg (fun x => u.hom.hom x) (Subtype.ext ?_))
    exact (congrArg Subtype.val e :)
  rintro (z | ⟨g, b⟩) (z' | ⟨g', b'⟩) e
  · exact congrArg (fun x => u.hom.hom x) (Subtype.ext (congrArg Subtype.val e :))
  · exact (key g' b' z e.symm).symm
  · exact key g b z' e
  · -- two points of the cell
    by_cases hb : ‖b.down.1‖ = 1
    · have e₀ : glue n (Sum.inr (g, b)) = glue n (Sum.inl
          (g • ⟨capSeq n b.down.1, capSeq_mem_boundary n hb⟩ : Stage n)) := Subtype.ext rfl
      exact (key g b _ e₀).trans (key g' b' _ (e.symm.trans e₀)).symm
    · have hval : ∀ i, (g : ℂ) * capSeq n b.down.1 i = (g' : ℂ) * capSeq n b'.down.1 i :=
        fun i => congrFun (congrArg Subtype.val e) i
      have hn : (g : ℂ) * (√(1 - ‖b.down.1‖ ^ 2) : ℂ) =
          (g' : ℂ) * (√(1 - ‖b'.down.1‖ ^ 2) : ℂ) := by simpa [capSeq] using hval n
      have hr : √(1 - ‖b.down.1‖ ^ 2) = √(1 - ‖b'.down.1‖ ^ 2) := by
        have := congrArg norm hn
        simpa [Circle.norm_coe, abs_of_nonneg (Real.sqrt_nonneg _)] using this
      have hpos : (√(1 - ‖b.down.1‖ ^ 2) : ℂ) ≠ 0 := by
        have h1 := mem_closedBall_zero_iff.1 b.down.2
        have : 0 < √(1 - ‖b.down.1‖ ^ 2) := Real.sqrt_pos.2 (by
          nlinarith [norm_nonneg b.down.1, lt_of_le_of_ne h1 hb])
        exact_mod_cast this.ne'
      have hg : g = g' := by
        rw [← hr] at hn
        exact Subtype.ext (mul_right_cancel₀ hpos hn)
      subst hg
      have hb' : b = b' := by
        refine ULift.ext _ _ (Subtype.ext ((coords n).injective (PiLp.ext fun i => ?_)))
        have := mul_left_cancel₀ g.coe_ne_zero (hval i)
        simpa [capSeq] using this
      rw [hb']

/-- The step `Stage n ⊆ Stage (n + 1)` attaches one free cell. -/
theorem isPushout (n : ℕ) :
    IsPushout (attachHom n) ((TopGSpace.translation Circle).map (diskBoundaryInclusion _))
      (step n.le_succ) (charHom n) := by
  have hg : Continuous (glue n) :=
    (step n.le_succ).hom.hom.hom.continuous.sumElim (charHom n).hom.hom.hom.continuous
  have : CompactSpace (disk.{0} (cellDim n)) := Homeomorph.ulift.symm.compactSpace
  have hq : Topology.IsQuotientMap (⟨glue n, hg⟩ : C(_, _)) :=
    hg.isClosedMap.isQuotientMap hg (glue_surjective n)
  refine IsPushout.of_isColimit (c := PushoutCocone.mk (step n.le_succ) (charHom n)
    (ObjectProperty.hom_ext _ (Action.hom_ext _ _ (TopCat.ext fun _ => Subtype.ext rfl))))
    (PushoutCocone.IsColimit.mk _ (fun s => ?_) (fun s => ?_) (fun s => ?_) fun s m h₁ h₂ => ?_)
  · let F : C(Stage n ⊕ Circle × disk.{0} (cellDim n), s.pt.obj.V) :=
      ⟨Sum.elim (fun z => s.inl.hom.hom z) (fun p => s.inr.hom.hom p),
        s.inl.hom.hom.hom.continuous.sumElim s.inr.hom.hom.hom.continuous⟩
    let d := hq.lift F (factorsThrough_glue n s.inl s.inr s.condition.symm)
    refine ObjectProperty.homMk ⟨TopCat.ofHom (X := TopCat.of (Stage (n + 1))) d, fun g =>
      TopCat.ext fun (z : Stage (n + 1)) => ?_⟩
    have hd : ∀ x, d (glue n x) = F x := fun x =>
      congrArg (fun k : C(_, _) => k x)
        (hq.lift_comp F (factorsThrough_glue n s.inl s.inr s.condition.symm))
    change d (g • z) = (s.pt.obj.ρ g).hom (d z)
    obtain ⟨x, rfl⟩ := glue_surjective n z
    rcases x with z | ⟨k, b⟩
    · rw [show g • glue n (Sum.inl z) = glue n (Sum.inl (g • z)) from rfl, hd, hd]
      exact Action.hom_apply_smul s.inl g z
    · rw [show g • glue n (Sum.inr (k, b)) = glue n (Sum.inr (g * k, b)) from
          (mul_smul g k _).symm, hd, hd]
      exact Action.hom_apply_smul s.inr g ((k, b) : Circle × disk.{0} (cellDim n))
  · exact ObjectProperty.hom_ext _ (Action.hom_ext _ _ (TopCat.ext fun z =>
      congrArg (fun k : C(_, _) => k (Sum.inl z)) (hq.lift_comp _ _)))
  · exact ObjectProperty.hom_ext _ (Action.hom_ext _ _ (TopCat.ext fun p =>
      congrArg (fun k : C(_, _) => k (Sum.inr p)) (hq.lift_comp _ _)))
  · refine ObjectProperty.hom_ext _ (Action.hom_ext _ _ (TopCat.ext fun z => ?_))
    obtain ⟨x, rfl⟩ := glue_surjective n z
    let F : C(Stage n ⊕ Circle × disk.{0} (cellDim n), s.pt.obj.V) :=
      ⟨Sum.elim (fun z => s.inl.hom.hom z) (fun p => s.inr.hom.hom p),
        s.inl.hom.hom.hom.continuous.sumElim s.inr.hom.hom.hom.continuous⟩
    refine Eq.trans ?_ (congrArg (fun k : C(_, _) => k x)
      (hq.lift_comp F (factorsThrough_glue n s.inl s.inr s.condition.symm))).symm
    rcases x with z | p
    · exact congrArg (fun f : _ ⟶ s.pt => f.hom.hom z) h₁
    · exact congrArg (fun f : _ ⟶ s.pt => f.hom.hom p) h₂

/-- The step, as an attachment of one cell. -/
def attachCells (n : ℕ) :
    AttachCells.{0} (fun m : ℕ => (TopGSpace.translation Circle).map (diskBoundaryInclusion.{0} m))
      (step n.le_succ) where
  ι := PUnit
  π _ := cellDim n
  cofan₁ := Cofan.mk _ fun _ => 𝟙 ((TopGSpace.translation Circle).obj (diskBoundary (cellDim n)))
  cofan₂ := Cofan.mk _ fun _ => 𝟙 ((TopGSpace.translation Circle).obj (disk (cellDim n)))
  isColimit₁ := Cofan.IsColimit.mk _ (fun s => s.inj PUnit.unit) (fun _ _ => Category.id_comp _)
    fun _ m h => (Category.id_comp m).symm.trans (h PUnit.unit)
  isColimit₂ := Cofan.IsColimit.mk _ (fun s => s.inj PUnit.unit) (fun _ _ => Category.id_comp _)
    fun _ m h => (Category.id_comp m).symm.trans (h PUnit.unit)
  m := (TopGSpace.translation Circle).map (diskBoundaryInclusion (cellDim n))
  hm _ := by simp
  g₁ := attachHom n
  g₂ := charHom n
  isPushout := isPushout n

/-- The infinite sphere is the colimit of the spheres. -/
def isColimit :
    IsColimit (Cocone.mk space
      ({ app := inclHom, naturality := fun _ _ _ => rfl } :
        filtration ⟶ (Functor.const _).obj space)) where
  desc s := ObjectProperty.homMk
    ⟨TopCat.ofHom (X := TopCat.of Point)
      ⟨fun z => (s.ι.app z.2.choose).hom.hom (⟨z.1, z.2.choose_spec⟩ : Stage z.2.choose),
        continuous_of_stage fun n => by
          refine Continuous.congr ((s.ι.app n).hom.hom.hom.continuous) fun z => ?_
          exact (desc_aux s (incl n z).2.choose_spec z.2).symm⟩,
      fun g => TopCat.ext fun (z : Point) => by
        change (s.ι.app (g • z).2.choose).hom.hom (⟨_, (g • z).2.choose_spec⟩ : Stage _) = _
        rw [desc_aux s (g • z).2.choose_spec (smul_mem g z.2.choose_spec)]
        exact Action.hom_apply_smul (s.ι.app z.2.choose) g
          (⟨z.1, z.2.choose_spec⟩ : Stage z.2.choose)⟩
  fac s n := ObjectProperty.hom_ext _ (Action.hom_ext _ _ (TopCat.ext fun z : Stage n =>
    desc_aux s (incl n z).2.choose_spec z.2))
  uniq s m h := ObjectProperty.hom_ext _ (Action.hom_ext _ _ (TopCat.ext fun z : Point =>
    congrArg (fun f : gSpace (Stage z.2.choose) ⟶ s.pt =>
      f.hom.hom (⟨z.1, z.2.choose_spec⟩ : Stage z.2.choose)) (h z.2.choose)))
where
  desc_aux (s : Cocone filtration) {n m : ℕ} {z : ℕ → ℂ} (hn : z ∈ stageSet n)
      (hm : z ∈ stageSet m) :
      (s.ι.app n).hom.hom (⟨z, hn⟩ : Stage n) = (s.ι.app m).hom.hom (⟨z, hm⟩ : Stage m) := by
    rcases le_total n m with h | h
    · exact (congrArg (fun f : filtration.obj n ⟶ s.pt => f.hom.hom (⟨z, hn⟩ : Stage n))
        (s.w (homOfLE h))).symm
    · exact congrArg (fun f : filtration.obj m ⟶ s.pt => f.hom.hom (⟨z, hm⟩ : Stage m))
        (s.w (homOfLE h))

/-- The infinite sphere is a free cell complex of the circle. -/
theorem isFreeCellComplex : TopGSpace.IsFreeCellComplex Circle space := by
  have : IsEmpty (filtration.obj ⊥).obj.V := inferInstanceAs (IsEmpty (Stage 0))
  have : IsEmpty (TopGSpace.empty Circle).obj.V := inferInstanceAs (IsEmpty PEmpty)
  exact ⟨ℕ, inferInstance, inferInstance, inferInstance, inferInstance, ⟨{
    F := filtration
    isoBot := Action.isoOfIsEmpty _ _
    isWellOrderContinuous := ⟨fun m hm => (Order.not_isSuccLimit_of_isSuccArchimedean hm).elim⟩
    incl := { app := inclHom, naturality := fun _ _ _ => rfl }
    isColimit := isColimit
    fac := Action.hom_ext_of_isEmpty _ _
    attachCells := fun n _ => attachCells n }⟩⟩

/-! ### Contractibility -/

/-- The sequence moved one place up, with zero in front. -/
def shift (z : ℕ → ℂ) : ℕ → ℂ
  | 0 => 0
  | i + 1 => z i

/-- The shift is continuous. -/
@[fun_prop]
theorem continuous_shift : Continuous shift :=
  continuous_pi fun i => match i with
    | 0 => continuous_const
    | i + 1 => continuous_apply i

/-- The shift maps a sphere to the next. -/
theorem shift_mem {n : ℕ} {z : ℕ → ℂ} (hz : z ∈ stageSet n) : shift z ∈ stageSet (n + 1) := by
  refine ⟨fun i hi => ?_, ?_⟩
  · obtain ⟨j, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (show i ≠ 0 by omega)
    exact hz.1 j (by omega)
  · have h : sq (n + 1) (shift z) = ∑ i ∈ Finset.range n, ‖shift z (i + 1)‖ ^ 2 +
        ‖shift z 0‖ ^ 2 := Finset.sum_range_succ' _ _
    rw [h]
    simpa [shift, sq] using hz.2

/-- The sequence `1, 0, 0, …`. -/
def first : ℕ → ℂ := fun i => if i = 0 then 1 else 0

/-- It lies in every sphere but the empty one. -/
theorem first_mem (n : ℕ) : first ∈ stageSet (n + 1) := by
  refine ⟨fun i hi => if_neg (by omega), ?_⟩
  rw [sq, Finset.sum_range_succ']
  simp [first]

/-- The segment between two points of a sphere, moved onto the sphere. -/
def blend (n : ℕ) (t : ℝ) (a b : ℕ → ℂ) : ℕ → ℂ := fun i =>
  ((1 - t : ℝ) * a i + (t : ℂ) * b i) /
    (√(sq n fun j => (1 - t : ℝ) * a j + (t : ℂ) * b j) : ℂ)

/-- A segment that avoids zero gives points of the sphere. -/
theorem blend_mem {n : ℕ} {t : ℝ} {a b : ℕ → ℂ} (ha : a ∈ stageSet n) (hb : b ∈ stageSet n)
    (h : ∃ i, i < n ∧ ((1 - t : ℝ) : ℂ) * a i + (t : ℂ) * b i ≠ 0) :
    blend n t a b ∈ stageSet n := by
  refine ⟨fun i hi => by simp [blend, ha.1 i hi, hb.1 i hi], ?_⟩
  let c : ℕ → ℂ := fun j => ((1 - t : ℝ) : ℂ) * a j + (t : ℂ) * b j
  have hpos : 0 < sq n c := by
    obtain ⟨i, hi, hne⟩ := h
    exact Finset.sum_pos' (fun j _ => sq_nonneg _)
      ⟨i, Finset.mem_range.2 hi, pow_pos (norm_pos_iff.2 hne) 2⟩
  change ∑ i ∈ Finset.range n, ‖c i / (√(sq n c) : ℂ)‖ ^ 2 = 1
  simp only [norm_div, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (Real.sqrt_nonneg _),
    div_pow, Real.sq_sqrt hpos.le]
  rw [← Finset.sum_div]
  exact div_self hpos.ne'

/-- The sequence of a point and of its shift span no zero segment. -/
theorem exists_ne_zero_shift {n : ℕ} {z : ℕ → ℂ} (hz : z ∈ stageSet n) (t : ℝ) :
    ∃ i, i < n + 1 ∧ ((1 - t : ℝ) : ℂ) * z i + (t : ℂ) * shift z i ≠ 0 := by
  by_contra hcon
  push Not at hcon
  have hall : ∀ i, ((1 - t : ℝ) : ℂ) * z i + (t : ℂ) * shift z i = 0 := fun i => by
    rcases lt_or_ge i (n + 1) with hi | hi
    · exact hcon i hi
    · obtain ⟨j, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (show i ≠ 0 by omega)
      simp [shift, hz.1 _ (show n ≤ j + 1 by omega), hz.1 j (show n ≤ j by omega)]
  have hz0 : ∀ i, z i = 0 := by
    intro i
    rcases eq_or_ne t 1 with rfl | ht
    · simpa [shift] using hall (i + 1)
    · have ht' : ((1 - t : ℝ) : ℂ) ≠ 0 := by exact_mod_cast sub_ne_zero.2 ht.symm
      induction i with
      | zero =>
        have h := hall 0
        rw [shift, mul_zero, add_zero] at h
        exact (mul_eq_zero.1 h).resolve_left ht'
      | succ i ih =>
        have h := hall (i + 1)
        rw [shift, ih, mul_zero, add_zero] at h
        exact (mul_eq_zero.1 h).resolve_left ht'
  exact zero_ne_one (show (0 : ℝ) = 1 by simpa [sq, hz0] using hz.2)

/-- The shift and the first basis vector span no zero segment. -/
theorem exists_ne_zero_first {n : ℕ} {z : ℕ → ℂ} (hz : z ∈ stageSet n) (t : ℝ) :
    ∃ i, i < n + 1 ∧ ((1 - t : ℝ) : ℂ) * shift z i + (t : ℂ) * first i ≠ 0 := by
  rcases eq_or_ne t 0 with rfl | ht
  · by_contra hcon
    push Not at hcon
    have := (shift_mem hz).2
    rw [sq, Finset.sum_eq_zero fun i hi => ?_] at this
    · exact zero_ne_one this
    · simp [show shift z i = 0 by simpa using hcon i (Finset.mem_range.1 hi)]
  · exact ⟨0, by omega, by simp [shift, first, ht]⟩

/-- A blend does not depend on the sphere it is computed in. -/
theorem blend_eq {n m : ℕ} {t : ℝ} {a b : ℕ → ℂ} (ha : ∀ i, n ≤ i → a i = 0)
    (hb : ∀ i, n ≤ i → b i = 0) (h : n ≤ m) : blend m t a b = blend n t a b := by
  unfold blend
  rw [sq_eq_of_le h fun i hi => by simp [ha i hi, hb i hi]]

/-- A number of a sphere containing a point. -/
def level (z : Point) : ℕ := z.2.choose

/-- A point lies in the sphere of its number. -/
theorem level_spec (z : Point) : z.1 ∈ stageSet (level z) := z.2.choose_spec

/-- The homotopy from the identity to the shift. -/
def shiftHomotopy (p : I × Point) : Point :=
  ⟨blend (level p.2 + 1) p.1 p.2.1 (shift p.2.1), level p.2 + 1,
    blend_mem (stageSet_mono (level p.2).le_succ (level_spec p.2)) (shift_mem (level_spec p.2))
      (exists_ne_zero_shift (level_spec p.2) p.1)⟩

/-- The homotopy from the shift to a constant. -/
def firstHomotopy (p : I × Point) : Point :=
  ⟨blend (level p.2 + 1) p.1 (shift p.2.1) first, level p.2 + 1,
    blend_mem (shift_mem (level_spec p.2)) (first_mem _)
      (exists_ne_zero_first (level_spec p.2) p.1)⟩

/-- A homotopy computed on each sphere by a blend is continuous. -/
theorem continuous_blendFamily (a b : (ℕ → ℂ) → ℕ → ℂ) (ha : Continuous a) (hb : Continuous b)
    (hav : ∀ n z, z ∈ stageSet n → a z ∈ stageSet (n + 1))
    (hbv : ∀ n z, z ∈ stageSet n → b z ∈ stageSet (n + 1))
    (hne : ∀ n z, z ∈ stageSet n → ∀ t : ℝ,
      ∃ i, i < n + 1 ∧ ((1 - t : ℝ) : ℂ) * a z i + (t : ℂ) * b z i ≠ 0)
    (F : I × Point → Point)
    (hF : ∀ p, (F p).1 = blend (level p.2 + 1) p.1 (a p.2.1) (b p.2.1)) : Continuous F := by
  refine continuous_prod_of_stage fun n => ?_
  let c : I × Stage n → ℕ → ℂ := fun p j =>
    ((1 - (p.1 : ℝ) : ℝ) : ℂ) * a p.2.1 j + ((p.1 : ℝ) : ℂ) * b p.2.1 j
  have hc : Continuous c := by
    have hz : Continuous fun p : I × Stage n => p.2.1 :=
      continuous_subtype_val.comp continuous_snd
    have hat := ha.comp hz
    have hbt := hb.comp hz
    exact continuous_pi fun j =>
      ((Complex.continuous_ofReal.comp
          (continuous_const.sub (continuous_subtype_val.comp continuous_fst))).mul
          ((continuous_apply j).comp hat)).add
        ((Complex.continuous_ofReal.comp (continuous_subtype_val.comp continuous_fst)).mul
          ((continuous_apply j).comp hbt))
  have hne' : ∀ p : I × Stage n, (√(sq (n + 1) (c p)) : ℂ) ≠ 0 := fun p => by
    obtain ⟨i, hi, hnz⟩ := hne n p.2.1 p.2.2 p.1
    have : 0 < sq (n + 1) (c p) := Finset.sum_pos' (fun j _ => sq_nonneg _)
      ⟨i, Finset.mem_range.2 hi, pow_pos (norm_pos_iff.2 hnz) 2⟩
    exact_mod_cast (Real.sqrt_pos.2 this).ne'
  let f : C(I × Stage n, Stage (n + 1)) :=
    ⟨fun p => ⟨blend (n + 1) p.1 (a p.2.1) (b p.2.1),
      blend_mem (hav n _ p.2.2) (hbv n _ p.2.2) (hne n _ p.2.2 p.1)⟩,
      Continuous.subtype_mk (continuous_pi fun j => ((continuous_apply j).comp hc).div
        (Complex.continuous_ofReal.comp
          (Real.continuous_sqrt.comp ((continuous_sq _).comp hc))) hne') _⟩
  refine ((continuous_incl (n + 1)).comp f.continuous).congr fun p => Subtype.ext ?_
  change blend (n + 1) p.1 (a p.2.1) (b p.2.1) = (F (p.1, incl n p.2)).1
  rw [hF]
  dsimp only
  have hl : p.2.1 ∈ stageSet (level (incl n p.2)) := level_spec (incl n p.2)
  rcases le_total n (level (incl n p.2)) with h | h
  · exact (blend_eq (hav n _ p.2.2).1 (hbv n _ p.2.2).1 (by omega)).symm
  · exact blend_eq (hav _ _ hl).1 (hbv _ _ hl).1 (by omega)

/-- The infinite sphere is contractible. -/
instance contractibleSpace : ContractibleSpace Point := by
  let S : C(Point, Point) :=
    ⟨fun z => ⟨shift z.1, level z + 1, shift_mem (level_spec z)⟩,
      continuous_of_stage fun n => ((continuous_incl (n + 1)).comp
        (Continuous.subtype_mk (continuous_shift.comp continuous_subtype_val)
          fun z => shift_mem z.2)).congr fun _ => Subtype.ext rfl⟩
  let P : Point := ⟨first, 1, first_mem 0⟩
  have h₁ : (ContinuousMap.id Point).Homotopic S := ⟨{
    toFun := shiftHomotopy
    continuous_toFun := continuous_blendFamily id shift continuous_id continuous_shift
      (fun n _ h => stageSet_mono n.le_succ h) (fun _ _ => shift_mem)
      (fun _ _ h t => exists_ne_zero_shift h t) _ fun _ => rfl
    map_zero_left := fun z => Subtype.ext (funext fun i => by
      simp [shiftHomotopy, blend, (stageSet_mono (level z).le_succ (level_spec z)).2])
    map_one_left := fun z => Subtype.ext (funext fun i => by
      simp [shiftHomotopy, blend, S, (shift_mem (level_spec z)).2]
      rfl) }⟩
  have h₂ : S.Homotopic (ContinuousMap.const Point P) := ⟨{
    toFun := firstHomotopy
    continuous_toFun := continuous_blendFamily shift (fun _ => first) continuous_shift
      continuous_const (fun _ _ => shift_mem) (fun n _ _ => first_mem n)
      (fun _ _ h t => exists_ne_zero_first h t) _ fun _ => rfl
    map_zero_left := fun z => Subtype.ext (funext fun i => by
      simp [firstHomotopy, blend, S, (shift_mem (level_spec z)).2]
      rfl)
    map_one_left := fun z => Subtype.ext (funext fun i => by
      simp [firstHomotopy, blend, P, (first_mem (level z)).2]
      rfl) }⟩
  exact (contractible_iff_id_nullhomotopic _).2 ⟨P, h₁.trans h₂⟩

/-- The infinite sphere is a universal free space of the circle. -/
theorem isUniversalFree : TopGSpace.IsUniversalFree Circle space :=
  ⟨isFreeCellComplex, contractibleSpace⟩

end TopGSpace.CircleUniversalSphere
