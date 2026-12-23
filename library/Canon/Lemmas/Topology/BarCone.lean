import Canon.Lemmas.Topology.BarEdge
import Mathlib.Topology.CompactOpen

/-!
# The classifying space of a monoid with an absorbing element

If a topological monoid `M` has an element `z` with `z * m = z` for all `m`, its classifying
space contracts to the base point: the chain `(m₁, …, mₙ)` over a point `t` of the `n`-simplex
is coned off by the chain `(z, m₁, …, mₙ)` over the points `(1 - s, s t)` of the
`(n + 1)`-simplex. So every map into the classifying space is joined to the constant map at
the base point (`Monoid.classifyingSpace.joined_const_of_mul_eq`).
-/

universe u

noncomputable section

open CategoryTheory Limits Opposite Simplicial unitInterval

namespace SimplexCategory

/-- The monotone map `[k + 1] → [n + 1]` that fixes `0` and is `θ` on the other positions. -/
def shift {k n : ℕ} (θ : ⦋k⦌ ⟶ ⦋n⦌) : ⦋k + 1⦌ ⟶ ⦋n + 1⦌ :=
  SimplexCategory.Hom.mk ⟨Fin.cases 0 fun i => (θ.toOrderHom i).succ, fun a b => by
    refine Fin.cases (fun _ => Fin.zero_le _) (fun a' => ?_) a
    refine Fin.cases (fun h => absurd h (by simp)) (fun b' h => ?_) b
    simpa using θ.toOrderHom.monotone (Fin.succ_le_succ_iff.1 h)⟩

/-- The map `shift θ` fixes `0`. -/
theorem shift_zero {k n : ℕ} (θ : ⦋k⦌ ⟶ ⦋n⦌) : (shift θ).toOrderHom 0 = 0 :=
  rfl

/-- The map `shift θ` sends the successor of `i` to the successor of `θ i`. -/
theorem shift_succ {k n : ℕ} (θ : ⦋k⦌ ⟶ ⦋n⦌) (i : Fin (k + 1)) :
    (shift θ).toOrderHom i.succ = (θ.toOrderHom i).succ :=
  rfl

end SimplexCategory

namespace Monoid

variable {M : Type u} [Monoid M]

namespace BarSimplex

/-- Two chains with the same entries are equal. -/
theorem ext_entry {n : ℕ} {x y : BarSimplex M n}
    (h : ∀ i j : Fin (n + 1), i ≤ j → x.entry i j = y.entry i j) : x = y :=
  CategoryTheory.Functor.ext (fun _ => rfl) (fun i j f => by
    refine Eq.trans ?_ (Category.id_comp _).symm
    refine Eq.trans ?_ (Category.comp_id _).symm
    have h' := h i j (leOfHom f)
    rw [entry_of_le x (leOfHom f), entry_of_le y (leOfHom f)] at h'
    exact MulOpposite.unop_injective h')

/-- The chain `(z, m₁, …, mₙ)` of an element `z` and a chain `(m₁, …, mₙ)`. -/
def cons (z : M) {n : ℕ} (x : BarSimplex M n) : BarSimplex M (n + 1) :=
  ComposableArrows.precomp (C := SingleObj Mᵐᵒᵖ) x (X := SingleObj.star _) (MulOpposite.op z)

/-- The entries of `cons z x` between two positions other than `0` are the entries of `x`. -/
theorem entry_cons_succ_succ (z : M) {n : ℕ} (x : BarSimplex M n) (i j : Fin (n + 1)) :
    (cons z x).entry i.succ j.succ = x.entry i j := by
  wlog hij : i ≤ j generalizing i j
  · rw [entry_comm, this j i (le_of_not_ge hij), entry_comm]
  rw [entry_of_le _ (Fin.succ_le_succ_iff.2 hij), entry_of_le x hij]
  rfl

/-- The first entry of the chain `cons z x` is `z`. -/
theorem entry_cons_zero_one (z : M) {n : ℕ} (x : BarSimplex M n) :
    (cons z x).entry 0 1 = z := by
  rw [entry_of_le _ (Fin.zero_le _)]
  rfl

/-- The entry of the chain `cons z x` from `0` to the successor of `j` is `z` times the entry of `x`
from `0` to `j`. -/
theorem entry_cons_zero_succ (z : M) {n : ℕ} (x : BarSimplex M n) (j : Fin (n + 1)) :
    (cons z x).entry 0 j.succ = z * x.entry 0 j := by
  rw [← entry_mul_entry (cons z x) (i := 0) (j := 1) (k := j.succ) (Fin.zero_le _)
    (by rw [← Fin.succ_zero_eq_one]; exact Fin.succ_le_succ_iff.2 (Fin.zero_le _)),
    entry_cons_zero_one, ← Fin.succ_zero_eq_one, entry_cons_succ_succ]

/-- The face of `(z, m₁, …, mₙ)` opposite the first vertex is `(m₁, …, mₙ)`. -/
theorem pull_δ_zero_cons (z : M) {n : ℕ} (x : BarSimplex M n) :
    pull (SimplexCategory.δ (0 : Fin (n + 2))) (cons z x) = x :=
  ext_entry fun i j _ => (entry_pull _ _ i j).trans (entry_cons_succ_succ z x i j)

/-- For an absorbing element `z`, the chain `(z, m₁, …, mₙ)` is pulled back along the shift of
a monotone map to the chain `z` followed by the pull-back of `(m₁, …, mₙ)`. -/
theorem pull_shift_cons {z : M} (hz : ∀ m, z * m = z) {k n : ℕ} (θ : ⦋k⦌ ⟶ ⦋n⦌)
    (x : BarSimplex M n) : pull (SimplexCategory.shift θ) (cons z x) = cons z (pull θ x) :=
  ext_entry fun a b => by
    rw [entry_pull]
    refine Fin.cases ?_ (fun a' => ?_) a
    · refine Fin.cases (fun _ => ?_) (fun b' _ => ?_) b
      · rw [entry_self, entry_self]
      · rw [SimplexCategory.shift_zero, SimplexCategory.shift_succ, entry_cons_zero_succ,
          entry_cons_zero_succ, hz, hz]
    · refine Fin.cases (fun h => absurd h (by simp)) (fun b' _ => ?_) b
      rw [SimplexCategory.shift_succ, SimplexCategory.shift_succ, entry_cons_succ_succ,
        entry_cons_succ_succ, entry_pull]

variable [TopologicalSpace M]

/-- For an absorbing element `z`, the chain `(z, m₁, …, mₙ)` depends continuously on the chain
`(m₁, …, mₙ)`. -/
theorem continuous_cons {z : M} (hz : ∀ m, z * m = z) {n : ℕ} :
    Continuous (cons z : BarSimplex M n → BarSimplex M (n + 1)) := by
  refine continuous_induced_rng.2 (continuous_pi fun p => ?_)
  obtain ⟨⟨i, j⟩, hij⟩ := p
  have key : (fun x : BarSimplex M n => chainComposites M (cons z x) ⟨(i, j), hij⟩) =
      fun x => MulOpposite.op ((cons z x).entry i j) :=
    funext fun x => by rw [entry_of_le _ hij]; rfl
  change Continuous fun x : BarSimplex M n => chainComposites M (cons z x) ⟨(i, j), hij⟩
  rw [key]
  refine MulOpposite.continuous_op.comp ?_
  revert hij
  refine Fin.cases ?_ (fun i' => ?_) i
  · refine Fin.cases (fun _ _ => ?_) (fun j' _ _ => ?_) j
    · simp only [entry_self]
      exact continuous_const
    · simp only [entry_cons_zero_succ, hz]
      exact continuous_const
  · refine Fin.cases (fun h => absurd h (by simp)) (fun j' _ _ => ?_) j
    simp only [entry_cons_succ_succ]
    exact continuous_entry i' j'

end BarSimplex

namespace classifyingSpace

open BarSimplex

/-- Two points of a simplex with the same coordinates are equal. -/
theorem ext_coord {n : ℕ} {t t' : SimplexCategory.toTop.{u}.obj ⦋n⦌}
    (h : ∀ i, coord t i = coord t' i) : t = t' :=
  ULift.ext _ _ (Subtype.ext (funext h))

/-- The point `(1 - s, s t₀, …, s tₙ)` of the `(n + 1)`-simplex: the point at time `s` of the
segment from the first vertex to the point `t` of the opposite face. -/
def conePoint {n : ℕ} (s : I) (t : SimplexCategory.toTop.{u}.obj ⦋n⦌) :
    SimplexCategory.toTop.{u}.obj ⦋n + 1⦌ :=
  ULift.up (show stdSimplex ℝ (Fin (n + 2)) from
    ⟨Fin.cases (1 - (s : ℝ)) fun i => s * coord t i,
      ⟨fun i => by
        refine Fin.cases ?_ (fun i' => ?_) i
        · simp only [Fin.cases_zero]
          exact sub_nonneg.2 s.2.2
        · simp only [Fin.cases_succ]
          exact mul_nonneg s.2.1
            (stdSimplex.zero_le (show stdSimplex ℝ (Fin (n + 1)) from t.down) i'),
      by
        rw [Fin.sum_univ_succ]
        simp only [Fin.cases_zero, Fin.cases_succ]
        rw [← Finset.mul_sum, sum_coord, mul_one, sub_add_cancel]⟩⟩)

/-- The first coordinate of `conePoint s t` is `1 - s`. -/
theorem coord_conePoint_zero {n : ℕ} (s : I) (t : SimplexCategory.toTop.{u}.obj ⦋n⦌) :
    coord (conePoint s t) 0 = 1 - s :=
  rfl

/-- The other coordinates of `conePoint s t` are those of `t` multiplied by `s`. -/
theorem coord_conePoint_succ {n : ℕ} (s : I) (t : SimplexCategory.toTop.{u}.obj ⦋n⦌)
    (i : Fin (n + 1)) : coord (conePoint s t) i.succ = s * coord t i := by
  change Fin.cases (motive := fun _ => ℝ) (1 - (s : ℝ)) (fun i => (s : ℝ) * coord t i) i.succ = _
  rw [Fin.cases_succ]

/-- The point `conePoint s t` is continuous in the pair `(s, t)`. -/
theorem continuous_conePoint {n : ℕ} :
    Continuous fun p : I × SimplexCategory.toTop.{u}.obj ⦋n⦌ => conePoint p.1 p.2 :=
  continuous_uliftUp.comp (Continuous.subtype_mk (continuous_pi fun i => by
    refine Fin.cases ?_ (fun i' => ?_) i
    · exact continuous_const.sub (continuous_subtype_val.comp continuous_fst)
    · exact (continuous_subtype_val.comp continuous_fst).mul
        ((continuous_coord i').comp continuous_snd)) _)

/-- The cone point of a pushed-forward point is the push-forward along the shifted map. -/
theorem conePoint_map {k n : ℕ} (θ : ⦋k⦌ ⟶ ⦋n⦌) (s : I)
    (t : SimplexCategory.toTop.{u}.obj ⦋k⦌) :
    (SimplexCategory.toTop.{u}.map (SimplexCategory.shift θ)).hom (conePoint s t) =
      conePoint s ((SimplexCategory.toTop.{u}.map θ).hom t) := by
  refine ext_coord fun j => ?_
  rw [coord_map, Finset.sum_filter, Fin.sum_univ_succ]
  refine Fin.cases ?_ (fun j' => ?_) j
  · rw [coord_conePoint_zero, if_pos (SimplexCategory.shift_zero θ), coord_conePoint_zero,
      Finset.sum_eq_zero, add_zero]
    intro i _
    rw [if_neg]
    rw [SimplexCategory.shift_succ]
    exact Fin.succ_ne_zero _
  · rw [coord_conePoint_succ, coord_map, Finset.sum_filter, Finset.mul_sum, if_neg, zero_add]
    · refine Finset.sum_congr rfl fun i _ => ?_
      rw [SimplexCategory.shift_succ, coord_conePoint_succ]
      by_cases h : θ.toOrderHom i = j'
      · rw [if_pos h, if_pos (congrArg Fin.succ h)]
      · rw [if_neg h, if_neg fun h' => h (Fin.succ_injective _ h'), mul_zero]
    · rw [SimplexCategory.shift_zero]
      exact (Fin.succ_ne_zero _).symm

/-- At time `1` the cone point is the point `t` of the face opposite the first vertex. -/
theorem conePoint_one {n : ℕ} (t : SimplexCategory.toTop.{u}.obj ⦋n⦌) :
    conePoint 1 t =
      (SimplexCategory.toTop.{u}.map (SimplexCategory.δ (0 : Fin (n + 2)))).hom t := by
  refine ext_coord fun j => ?_
  rw [coord_map, Finset.sum_filter]
  have hδ : ∀ i : Fin (n + 1), (SimplexCategory.δ (0 : Fin (n + 2))).toOrderHom i = i.succ :=
    fun i => rfl
  refine Fin.cases ?_ (fun j' => ?_) j
  · rw [coord_conePoint_zero, Finset.sum_eq_zero]
    · simp
    · intro i _
      rw [if_neg]
      rw [hδ]
      exact Fin.succ_ne_zero _
  · rw [coord_conePoint_succ, Finset.sum_eq_single j']
    · rw [if_pos (hδ j')]
      simp
    · intro i _ hi
      rw [if_neg]
      rw [hδ]
      exact fun h => hi (Fin.succ_injective _ h)
    · intro h
      exact absurd (Finset.mem_univ _) h

/-- At time `0` the cone point is the first vertex. -/
theorem conePoint_zero {n : ℕ} (t : SimplexCategory.toTop.{u}.obj ⦋n⦌) :
    conePoint 0 t = ULift.up (_root_.stdSimplex.vertex (0 : Fin (n + 2))) := by
  refine congrArg ULift.up (Subtype.ext (funext fun i => ?_))
  refine Fin.cases ?_ (fun i' => ?_) i
  · simp
  · simp [Fin.succ_ne_zero]

variable [TopologicalSpace M]

/-- The cone of the cell of a chain over an absorbing element respects the gluing rule. -/
theorem cell_cons_conePoint_map {z : M} (hz : ∀ m, z * m = z) {k n : ℕ} (θ : ⦋k⦌ ⟶ ⦋n⦌)
    (x : BarSimplex M n) (t : SimplexCategory.toTop.{u}.obj ⦋k⦌) (s : I) :
    cell (cons z (pull θ x)) (conePoint s t) =
      cell (cons z x) (conePoint s ((SimplexCategory.toTop.{u}.map θ).hom t)) := by
  rw [← pull_shift_cons hz, cell_map, conePoint_map]

/-- The cone on the pairs `(x, t)` of one dimension, as a continuous map to the paths of the
classifying space. -/
def coneHom {z : M} (hz : ∀ m, z * m = z) (n : SimplexCategory) :
    (((SimplexCategory.realizationBifunctor (𝟭 SimplexCategory)).obj (bar M)).obj (op n)).obj n ⟶
      TopCat.of C(I, classifyingSpace M) :=
  TopCat.ofHom (ContinuousMap.curry
    ⟨fun q : (BarSimplex M n.len × SimplexCategory.toTop.{u}.obj n) × I =>
      cell (cons z q.1.1) (conePoint (n := n.len) q.2 q.1.2),
    continuous_cell.comp (((continuous_cons hz).comp (continuous_fst.comp continuous_fst)).prodMk
      (continuous_conePoint.comp (continuous_snd.prodMk (continuous_snd.comp continuous_fst))))⟩)

/-- For an absorbing element `z`, the maps `coneHom hz` are compatible with the maps of the coend
that defines the realisation of the bar construction. -/
theorem coneHom_condition {z : M} (hz : ∀ m, z * m = z) ⦃i j : SimplexCategory⦄ (g : i ⟶ j) :
    (((SimplexCategory.realizationBifunctor (𝟭 SimplexCategory)).obj (bar M)).map g.op).app i ≫
        coneHom hz i =
      (((SimplexCategory.realizationBifunctor (𝟭 SimplexCategory)).obj (bar M)).obj (op j)).map g ≫
        coneHom hz j := by
  ext ⟨x, t⟩ s
  exact cell_cons_conePoint_map hz g x t s

/-- The contraction of the classifying space of a monoid with an absorbing element `z`: it
sends a point to a path from the base point to it. -/
def contraction {z : M} (hz : ∀ m, z * m = z) :
    C(classifyingSpace M, C(I, classifyingSpace M)) :=
  (coend.desc (coneHom hz) (coneHom_condition hz)).hom

/-- The contraction sends the point `cell x t` to the path `s ↦ cell (cons z x) (conePoint s t)`. -/
theorem contraction_cell {z : M} (hz : ∀ m, z * m = z) {n : ℕ} (x : BarSimplex M n)
    (t : SimplexCategory.toTop.{u}.obj ⦋n⦌) (s : I) :
    contraction hz (cell x t) s = cell (cons z x) (conePoint s t) :=
  congrArg (fun ψ => (ψ.hom ((x, t) : _ × _)) s)
    (coend.ι_desc (coneHom hz) (coneHom_condition hz) ⦋n⦌)

/-- The contraction path of every point starts at the base point. -/
theorem contraction_apply_zero {z : M} (hz : ∀ m, z * m = z) (p : classifyingSpace M) :
    contraction hz p 0 = base := by
  obtain ⟨n, x, t, rfl⟩ := exists_cell p
  rw [contraction_cell, conePoint_zero, ← toTop_map_const_default]
  exact cell_vertex _ 0 default

/-- The contraction path of a point `p` ends at `p`. -/
theorem contraction_apply_one {z : M} (hz : ∀ m, z * m = z) (p : classifyingSpace M) :
    contraction hz p 1 = p := by
  obtain ⟨n, x, t, rfl⟩ := exists_cell p
  rw [contraction_cell, conePoint_one, ← cell_map, pull_δ_zero_cons]

/-- Every map into the classifying space of a monoid with an absorbing element is joined, in
the space of maps, to the constant map at the base point. -/
theorem joined_const_of_mul_eq {z : M} (hz : ∀ m, z * m = z) {Y : Type*} [TopologicalSpace Y]
    (f : C(Y, classifyingSpace M)) : Joined (ContinuousMap.const Y base) f := by
  let F : C(I × Y, classifyingSpace M) :=
    ⟨fun q => contraction hz (f q.2) q.1,
      ((contraction hz).continuous.comp (f.continuous.comp continuous_snd)).eval
        continuous_fst⟩
  refine ⟨⟨F.curry, ?_, ?_⟩⟩
  · exact ContinuousMap.ext fun y => contraction_apply_zero hz (f y)
  · exact ContinuousMap.ext fun y => contraction_apply_one hz (f y)

/-- Every map into the classifying space of a monoid with an absorbing element is homotopic to
the constant map at the base point. -/
theorem homotopic_const_of_mul_eq {z : M} (hz : ∀ m, z * m = z) {Y : Type*}
    [TopologicalSpace Y] (f : C(Y, classifyingSpace M)) :
    ContinuousMap.Homotopic (ContinuousMap.const Y base) f :=
  ⟨{  toFun := fun q => contraction hz (f q.2) q.1
      continuous_toFun :=
        ((contraction hz).continuous.comp (f.continuous.comp continuous_snd)).eval continuous_fst
      map_zero_left := fun y => contraction_apply_zero hz (f y)
      map_one_left := fun y => contraction_apply_one hz (f y) }⟩

/-- The maps into the classifying space of a monoid with an absorbing element form a
path-connected space. -/
theorem pathConnectedSpace_continuousMap_of_mul_eq {z : M} (hz : ∀ m, z * m = z) (Y : Type*)
    [TopologicalSpace Y] : PathConnectedSpace C(Y, classifyingSpace M) :=
  ⟨⟨ContinuousMap.const Y base⟩, fun f g =>
    (joined_const_of_mul_eq hz f).symm.trans (joined_const_of_mul_eq hz g)⟩

end classifyingSpace

end Monoid

end
