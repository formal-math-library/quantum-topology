import Canon.AlgebraicTopology.Spectrum.THH.CyclicBar

/-!
# Cells of the classifying space of a topological monoid

The classifying space `Monoid.classifyingSpace M` is the realisation of the bar construction:
a quotient of the disjoint union of the products `Bₙ M × Δⁿ`. This file names the image
`Monoid.classifyingSpace.cell x t` of a pair `(x, t)` and proves what is needed to compute with
maps into and out of the classifying space:

* the gluing rule `cell_map`, and the fact that the cells cover (`exists_cell`);
* the base point `base`, the image of every vertex, and path-connectedness;
* the map `Monoid.classifyingSpaceMap f` of a continuous homomorphism `f`, computed on cells;
* for a continuous real function `φ` on `M`, the continuous function
  `Monoid.classifyingSpace.weight φ` that sends `|x, t|` to `∑ᵢⱼ tᵢ tⱼ φ (x_{i ∧ j, i ∨ j})`.
-/

universe u

noncomputable section

open CategoryTheory Limits Opposite Simplicial

namespace Monoid

section Chains

variable {M N : Type u} [Monoid M] [Monoid N]

/-- The chain `θ^* x` of a chain `x = (m₁, …, mₙ)` along a monotone map `θ : [k] → [n]`: its
entry from `a` to `b` is the product of the entries of `x` from `θ a` to `θ b`. -/
def BarSimplex.pull {k n : ℕ} (θ : ⦋k⦌ ⟶ ⦋n⦌) (x : BarSimplex M n) : BarSimplex M k :=
  ComposableArrows.whiskerLeft (C := SingleObj Mᵐᵒᵖ) x θ.toOrderHom.monotone.functor

/-- The chain `(f m₁, …, f mₙ)` of a chain `x = (m₁, …, mₙ)` under a monoid homomorphism. -/
def BarSimplex.push (f : M →* N) {n : ℕ} (x : BarSimplex M n) : BarSimplex N n :=
  ((SingleObj.mapHom _ _ (MonoidHom.op f)).mapComposableArrows n).obj x

/-- The entry of a chain `x = (m₁, …, mₙ)` between two positions `i` and `j`: the product
`m_{a+1} ⋯ m_b` for `a` the smaller and `b` the larger of the two. -/
def BarSimplex.entry {n : ℕ} (x : BarSimplex M n) (i j : Fin (n + 1)) : M :=
  MulOpposite.unop (chainComposites M x ⟨(min i j, max i j), min_le_max⟩)

/-- The empty chain, of length zero. -/
def BarSimplex.nil : BarSimplex M 0 :=
  ComposableArrows.mk₀ (SingleObj.star Mᵐᵒᵖ)

/-- The chain `(m)` of length one. -/
def BarSimplex.single (m : M) : BarSimplex M 1 :=
  ComposableArrows.mk₁ (C := SingleObj Mᵐᵒᵖ) (X₀ := SingleObj.star _) (X₁ := SingleObj.star _)
    (MulOpposite.op m)

namespace BarSimplex

/-- The composite of a chain from `c` to `d` depends only on the positions `c` and `d`, not on the
proof of `c ≤ d`. -/
theorem chainComposites_congr {n : ℕ} (x : BarSimplex M n) {c d c' d' : Fin (n + 1)}
    (hcd : c ≤ d) (hcd' : c' ≤ d') (hc : c = c') (hd : d = d') :
    chainComposites M x ⟨(c, d), hcd⟩ = chainComposites M x ⟨(c', d'), hcd'⟩ := by
  subst hc hd
  rfl

/-- The entry of a chain from a position to itself is `1`. -/
theorem entry_self {n : ℕ} (x : BarSimplex M n) (i : Fin (n + 1)) : x.entry i i = 1 := by
  have h : chainComposites M x ⟨(min i i, max i i), min_le_max⟩ = 1 :=
    (chainComposites_congr x min_le_max le_rfl (min_self i) (max_self i)).trans (x.map_id i)
  simp only [entry, h, MulOpposite.unop_one]

/-- The entry of a chain between two positions does not depend on their order. -/
theorem entry_comm {n : ℕ} (x : BarSimplex M n) (i j : Fin (n + 1)) :
    x.entry i j = x.entry j i :=
  congrArg MulOpposite.unop
    (chainComposites_congr x min_le_max min_le_max (min_comm i j) (max_comm i j))

/-- The entry of `pull θ x` between `a` and `b` is the entry of `x` between the images of `a` and
`b` under `θ`. -/
theorem entry_pull {k n : ℕ} (θ : ⦋k⦌ ⟶ ⦋n⦌) (x : BarSimplex M n) (a b : Fin (k + 1)) :
    (pull θ x).entry a b = x.entry (θ.toOrderHom a) (θ.toOrderHom b) :=
  congrArg MulOpposite.unop (chainComposites_congr x
    (θ.toOrderHom.monotone (min_le_max : min a b ≤ max a b)) min_le_max
    (θ.toOrderHom.monotone.map_min) (θ.toOrderHom.monotone.map_max))

/-- The entries of the image of a chain under a monoid homomorphism `f` are the images under `f` of
the entries of the chain. -/
theorem entry_push (f : M →* N) {n : ℕ} (x : BarSimplex M n) (i j : Fin (n + 1)) :
    (push f x).entry i j = f (x.entry i j) :=
  rfl

/-- The chain `single m` has the entry `m` between its two positions. -/
theorem entry_single (m : M) : (single m).entry 0 1 = m :=
  rfl

/-- A monoid homomorphism `f` sends the chain `single m` to the chain `single (f m)`. -/
theorem push_single (f : M →* N) (m : M) : push f (single m) = single (f m) :=
  ComposableArrows.ext₁ rfl rfl (by
    refine Eq.trans ?_ (Category.id_comp _).symm
    refine Eq.trans ?_ (Category.comp_id _).symm
    rfl)

/-- Pushing a chain along an isomorphism of monoids and then along its inverse returns the chain. -/
theorem push_symm_push (e : M ≃* N) {n : ℕ} (x : BarSimplex M n) :
    push e.symm.toMonoidHom (push e.toMonoidHom x) = x := by
  have h : e.symm.toMonoidHom.comp e.toMonoidHom = MonoidHom.id M := by
    ext m
    exact e.symm_apply_apply m
  exact (congrArg (fun f => push f x) h :
    push (e.symm.toMonoidHom.comp e.toMonoidHom) x = push (MonoidHom.id M) x)

/-- The chain of units under the trivial homomorphism is pulled back from the empty chain. -/
theorem push_one {n : ℕ} (x : BarSimplex M n) :
    push (1 : M →* N) x = pull (SimplexCategory.const ⦋n⦌ ⦋0⦌ 0) nil :=
  CategoryTheory.Functor.ext (fun _ => rfl) (fun i j f => by
    refine Eq.trans ?_ (Category.id_comp _).symm
    refine Eq.trans ?_ (Category.comp_id _).symm
    exact (nil.map_id 0).symm)

variable [TopologicalSpace M] [TopologicalSpace N]

/-- Each entry is a continuous function of the chain. -/
theorem continuous_entry {n : ℕ} (i j : Fin (n + 1)) :
    Continuous fun x : BarSimplex M n => x.entry i j :=
  MulOpposite.continuous_unop.comp ((continuous_apply _).comp
    (continuous_induced_dom (f := fun F : BarSimplex M n => chainComposites M F)))

/-- Pushing chains along a continuous monoid homomorphism is continuous. -/
theorem continuous_push (f : M →* N) (hf : Continuous f) {n : ℕ} :
    Continuous (push f (n := n)) :=
  continuous_induced_rng.2 (continuous_pi fun p =>
    MulOpposite.continuous_op.comp (hf.comp (MulOpposite.continuous_unop.comp
      ((continuous_apply p).comp
        (continuous_induced_dom (f := fun F : BarSimplex M _ => chainComposites M F))))))

end BarSimplex

end Chains

variable {M N P : Type u} [Monoid M] [Monoid N] [Monoid P]
  [TopologicalSpace M] [TopologicalSpace N] [TopologicalSpace P]

namespace classifyingSpace

open BarSimplex

/-- The point `|x, t|` of the classifying space: the image of a chain `x = (m₁, …, mₙ)` and a
point `t` of the `n`-simplex. -/
def cell {n : ℕ} (x : BarSimplex M n) (t : SimplexCategory.toTop.{u}.obj ⦋n⦌) :
    classifyingSpace M :=
  (coend.ι ((SimplexCategory.realizationBifunctor (𝟭 SimplexCategory)).obj (bar M)) ⦋n⦌).hom
    ((x, t) : _ × _)

/-- The cell map is continuous in the chain and the point together. -/
theorem continuous_cell {n : ℕ} :
    Continuous fun p : BarSimplex M n × SimplexCategory.toTop.{u}.obj ⦋n⦌ => cell p.1 p.2 :=
  (coend.ι ((SimplexCategory.realizationBifunctor (𝟭 SimplexCategory)).obj (bar M))
    ⦋n⦌).hom.continuous

/-- The gluing rule: `|θ^* x, t| = |x, θ_* t|` for a monotone map `θ : [k] → [n]`. -/
theorem cell_map {k n : ℕ} (θ : ⦋k⦌ ⟶ ⦋n⦌) (x : BarSimplex M n)
    (t : SimplexCategory.toTop.{u}.obj ⦋k⦌) :
    cell (pull θ x) t = cell x ((SimplexCategory.toTop.{u}.map θ).hom t) :=
  congrArg (fun φ => φ.hom ((x, t) : _ × _))
    (coend.condition ((SimplexCategory.realizationBifunctor (𝟭 SimplexCategory)).obj (bar M)) θ)

/-- Every point of the classifying space lies in a cell. -/
theorem exists_cell (p : classifyingSpace M) :
    ∃ (n : ℕ) (x : BarSimplex M n) (t : SimplexCategory.toTop.{u}.obj ⦋n⦌), cell x t = p := by
  let F := (SimplexCategory.realizationBifunctor (𝟭 SimplexCategory)).obj (bar M)
  obtain ⟨j, y, hy⟩ := Concrete.isColimit_exists_rep _
    (colimit.isColimit (multispanIndexCoend F).multispan) p
  rcases j with f | n
  · refine ⟨_, ((((multispanIndexCoend F).multispan).map (WalkingMultispan.Hom.fst f)).hom y).1,
      ((((multispanIndexCoend F).multispan).map (WalkingMultispan.Hom.fst f)).hom y).2,
      Eq.trans ?_ hy⟩
    exact congrArg (fun φ => φ.hom y)
      ((colimit.cocone (multispanIndexCoend F).multispan).w (WalkingMultispan.Hom.fst f))
  · exact ⟨n.len, y.1, y.2, hy⟩

/-- The base point of the classifying space: its only vertex. -/
def base : classifyingSpace M :=
  cell nil default

/-- A cell of dimension `0` is the base point. -/
theorem cell_zero (x : BarSimplex M 0) (t : SimplexCategory.toTop.{u}.obj ⦋0⦌) :
    cell x t = base := by
  have hx : x = nil :=
    ComposableArrows.ext₀ (F := x) (G := ComposableArrows.mk₀ (SingleObj.star Mᵐᵒᵖ)) rfl
  rw [hx, Subsingleton.elim t default]
  rfl

/-- Every vertex of every cell is the base point. -/
theorem cell_vertex {n : ℕ} (x : BarSimplex M n) (i : Fin (n + 1))
    (s : SimplexCategory.toTop.{u}.obj ⦋0⦌) :
    cell x ((SimplexCategory.toTop.{u}.map (SimplexCategory.const ⦋0⦌ ⦋n⦌ i)).hom s) = base :=
  (cell_map _ x s).symm.trans (cell_zero _ _)

/-- Every point of the classifying space is joined to the base point by a path. -/
theorem joined_base (p : classifyingSpace M) : Joined p base := by
  obtain ⟨n, x, t, rfl⟩ := exists_cell p
  rw [← cell_vertex x 0 default]
  exact (PathConnectedSpace.joined (X := SimplexCategory.toTop.{u}.obj ⦋n⦌) t _).map
    (f := fun s => cell x s)
    (continuous_cell.comp (Continuous.prodMk continuous_const continuous_id))

/-- The classifying space of a monoid with a topology is path-connected. -/
instance : PathConnectedSpace (classifyingSpace M) :=
  ⟨⟨base⟩, fun p q => (joined_base p).trans (joined_base q).symm⟩

/-- A chain of a monoid with one element is the only one of its length. -/
instance {n : ℕ} [Subsingleton M] : Subsingleton (BarSimplex M n) :=
  ⟨fun _ _ => CategoryTheory.Functor.ext (fun _ => Subsingleton.elim (α := PUnit) _ _)
    (fun _ _ _ => Subsingleton.elim (α := Mᵐᵒᵖ) _ _)⟩

/-- The classifying space of a monoid with one element is a point. -/
instance [Subsingleton M] : Subsingleton (classifyingSpace M) := by
  refine ⟨fun p q => ?_⟩
  have key : ∀ r : classifyingSpace M, r = base := fun r => by
    obtain ⟨n, x, t, rfl⟩ := exists_cell r
    have hx : x = pull (SimplexCategory.const ⦋n⦌ ⦋0⦌ 0) nil := Subsingleton.elim _ _
    rw [hx]
    exact (cell_map _ _ t).trans (cell_zero _ _)
  rw [key p, key q]

/-- Two functions on the classifying space that agree on all cells are equal. -/
theorem funext_cell {T : Type*} {f g : classifyingSpace M → T}
    (h : ∀ (n : ℕ) (x : BarSimplex M n) (t : SimplexCategory.toTop.{u}.obj ⦋n⦌),
      f (cell x t) = g (cell x t)) : f = g :=
  funext fun p => by
    obtain ⟨n, x, t, rfl⟩ := exists_cell p
    exact h n x t

/-- The coordinate `tᵢ` of a point `t` of the `n`-simplex. -/
def coord {n : ℕ} (t : SimplexCategory.toTop.{u}.obj ⦋n⦌) (i : Fin (n + 1)) : ℝ :=
  (show stdSimplex ℝ (Fin (n + 1)) from t.down).1 i

/-- Each coordinate is a continuous function on the simplex. -/
theorem continuous_coord {n : ℕ} (i : Fin (n + 1)) :
    Continuous fun t : SimplexCategory.toTop.{u}.obj ⦋n⦌ => coord t i :=
  (continuous_apply i).comp (continuous_subtype_val.comp
    (continuous_uliftDown (X := stdSimplex ℝ (Fin (n + 1)))))

/-- The coordinates of a point of the simplex add up to `1`. -/
theorem sum_coord {n : ℕ} (t : SimplexCategory.toTop.{u}.obj ⦋n⦌) : ∑ i, coord t i = 1 :=
  stdSimplex.sum_eq_one (show stdSimplex ℝ (Fin (n + 1)) from t.down)

/-- The coordinates of `θ_* t` are the sums of the coordinates of `t` over the fibres of `θ`. -/
theorem coord_map {k n : ℕ} (θ : ⦋k⦌ ⟶ ⦋n⦌) (t : SimplexCategory.toTop.{u}.obj ⦋k⦌)
    (j : Fin (n + 1)) :
    coord ((SimplexCategory.toTop.{u}.map θ).hom t) j =
      ∑ i with θ.toOrderHom i = j, coord t i := by
  change (FunOnFinite.linearMap ℝ ℝ θ.toOrderHom
    (show stdSimplex ℝ (Fin (k + 1)) from t.down).1) j = _
  rw [FunOnFinite.linearMap_apply_apply]
  rfl

/-- A sum against the coordinates of `θ_* t` is the sum against the coordinates of `t` of the
function pulled back along `θ`. -/
theorem sum_coord_map_mul {k n : ℕ} (θ : ⦋k⦌ ⟶ ⦋n⦌) (t : SimplexCategory.toTop.{u}.obj ⦋k⦌)
    (A : Fin (n + 1) → ℝ) :
    ∑ j, coord ((SimplexCategory.toTop.{u}.map θ).hom t) j * A j =
      ∑ i, coord t i * A (θ.toOrderHom i) := by
  rw [← Finset.sum_fiberwise (s := Finset.univ) (g := fun i => θ.toOrderHom i)
    (f := fun i => coord t i * A (θ.toOrderHom i))]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [coord_map, Finset.sum_mul]
  exact Finset.sum_congr rfl fun i hi => by rw [(Finset.mem_filter.1 hi).2]

/-- The weight of a pair `(x, t)` for a real function `φ` on the monoid: the sum over all pairs
of positions `i`, `j` of `tᵢ tⱼ φ (x_{i ∧ j, i ∨ j})`. -/
def weightCell (φ : M → ℝ) {n : ℕ} (x : BarSimplex M n)
    (t : SimplexCategory.toTop.{u}.obj ⦋n⦌) : ℝ :=
  ∑ i, coord t i * ∑ j, coord t j * φ (x.entry i j)

omit [TopologicalSpace M] in
/-- The weight respects the gluing rule. -/
theorem weightCell_map (φ : M → ℝ) {k n : ℕ} (θ : ⦋k⦌ ⟶ ⦋n⦌) (x : BarSimplex M n)
    (t : SimplexCategory.toTop.{u}.obj ⦋k⦌) :
    weightCell φ (pull θ x) t = weightCell φ x ((SimplexCategory.toTop.{u}.map θ).hom t) := by
  unfold weightCell
  rw [sum_coord_map_mul]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [sum_coord_map_mul]
  simp only [entry_pull]

/-- The weight `weightCell φ x t` is continuous in the pair `(x, t)`. -/
theorem continuous_weightCell (φ : C(M, ℝ)) {n : ℕ} :
    Continuous fun p : BarSimplex M n × SimplexCategory.toTop.{u}.obj ⦋n⦌ =>
      weightCell φ p.1 p.2 :=
  continuous_finsetSum _ fun i _ => ((continuous_coord i).comp continuous_snd).mul
    (continuous_finsetSum _ fun j _ => ((continuous_coord j).comp continuous_snd).mul
      (φ.continuous.comp ((continuous_entry i j).comp continuous_fst)))

/-- The weight on the pairs `(x, t)` of one dimension, as a continuous map to the real line (in
the universe of the monoid). -/
def weightHom (φ : C(M, ℝ)) (n : SimplexCategory) :
    (((SimplexCategory.realizationBifunctor (𝟭 SimplexCategory)).obj (bar M)).obj (op n)).obj n ⟶
      TopCat.of (ULift.{u} ℝ) :=
  TopCat.ofHom ⟨fun p => ULift.up (weightCell φ (n := n.len) p.1 p.2),
    continuous_uliftUp.comp (continuous_weightCell φ)⟩

/-- The maps `weightHom φ` are compatible with the maps of the coend that defines the realisation of
the bar construction. -/
theorem weightHom_condition (φ : C(M, ℝ)) ⦃i j : SimplexCategory⦄ (g : i ⟶ j) :
    (((SimplexCategory.realizationBifunctor (𝟭 SimplexCategory)).obj (bar M)).map g.op).app i ≫
        weightHom φ i =
      (((SimplexCategory.realizationBifunctor (𝟭 SimplexCategory)).obj (bar M)).obj (op j)).map g ≫
        weightHom φ j := by
  ext ⟨x, t⟩
  exact weightCell_map φ g x t

/-- The weight of a continuous real function `φ` on the monoid, a continuous real function on
the classifying space: `|x, t| ↦ ∑ᵢⱼ tᵢ tⱼ φ (x_{i ∧ j, i ∨ j})`. -/
def weight (φ : C(M, ℝ)) : C(classifyingSpace M, ℝ) :=
  (ContinuousMap.mk ULift.down continuous_uliftDown).comp
    (coend.desc (weightHom φ) (weightHom_condition φ)).hom

/-- The weight of `φ` at the point `cell x t` of the classifying space is `weightCell φ x t`. -/
theorem weight_cell (φ : C(M, ℝ)) {n : ℕ} (x : BarSimplex M n)
    (t : SimplexCategory.toTop.{u}.obj ⦋n⦌) : weight φ (cell x t) = weightCell φ x t :=
  congrArg (fun ψ => (ψ.hom ((x, t) : _ × _)).down)
    (coend.ι_desc (weightHom φ) (weightHom_condition φ) ⦋n⦌)

/-- The weight of `φ` at the base point is `φ 1`. -/
theorem weight_base (φ : C(M, ℝ)) : weight φ (base : classifyingSpace M) = φ 1 := by
  have h1 : coord (default : SimplexCategory.toTop.{u}.obj ⦋0⦌) 0 = 1 := by
    rw [← sum_coord (default : SimplexCategory.toTop.{u}.obj ⦋0⦌), Fin.sum_univ_one]
  have h2 : ∀ f : Fin (0 + 1) → ℝ, ∑ i, f i = f 0 := fun f => Fin.sum_univ_one f
  rw [base, weight_cell]
  simp only [weightCell, h2, h1, entry_self, one_mul]

/-- The barycentre of the `1`-simplex. -/
def mid : SimplexCategory.toTop.{u}.obj ⦋1⦌ :=
  ULift.up (show stdSimplex ℝ (Fin 2) from
    ⟨![1 / 2, 1 / 2], ⟨fun i => by fin_cases i <;> norm_num, by norm_num [Fin.sum_univ_two]⟩⟩)

/-- Both coordinates of the barycentre of the `1`-simplex are `1 / 2`. -/
theorem coord_mid (i : Fin 2) : coord mid.{u} i = 1 / 2 := by
  fin_cases i <;> rfl

/-- The weight at the middle of the edge of an element `m`: the mean of `φ 1` and `φ m`. -/
theorem weight_cell_single_mid (φ : C(M, ℝ)) (m : M) :
    weight φ (cell (single m) mid) = (φ 1 + φ m) / 2 := by
  rw [weight_cell]
  have h2 : ∀ f : Fin (1 + 1) → ℝ, ∑ i, f i = f 0 + f 1 := fun f => Fin.sum_univ_two f
  simp only [weightCell, h2, coord_mid, entry_self]
  rw [entry_comm (single m) 1 0, entry_single]
  ring

end classifyingSpace

open classifyingSpace BarSimplex

/-- The map of bar constructions of a continuous monoid homomorphism `f`: on chains,
`(m₁, …, mₙ) ↦ (f m₁, …, f mₙ)`. -/
def barMap (f : M →* N) (hf : Continuous f) : bar M ⟶ bar N where
  app _ := TopCat.ofHom ⟨push f, continuous_push f hf⟩
  naturality _ _ _ := rfl

/-- The map of classifying spaces `Bf : BM ⟶ BN` of a continuous monoid homomorphism `f`: the
realisation of `barMap f`. -/
def classifyingSpaceMap (f : M →* N) (hf : Continuous f) :
    classifyingSpace M ⟶ classifyingSpace N :=
  SimplicialObject.geometricRealization.map (barMap f hf)

/-- On cells, `Bf |x, t| = |f x, t|`. -/
theorem classifyingSpaceMap_cell (f : M →* N) (hf : Continuous f) {n : ℕ} (x : BarSimplex M n)
    (t : SimplexCategory.toTop.{u}.obj ⦋n⦌) :
    (classifyingSpaceMap f hf).hom (cell x t) = cell (push f x) t :=
  congrArg (fun ψ => ψ.hom ((x, t) : _ × _)) (coend.ι_map
    ((SimplexCategory.realizationBifunctor (𝟭 SimplexCategory)).map (barMap f hf)) ⦋n⦌)

/-- The map of classifying spaces of a continuous monoid homomorphism preserves the base point. -/
theorem classifyingSpaceMap_base (f : M →* N) (hf : Continuous f) :
    (classifyingSpaceMap f hf).hom base = base :=
  (classifyingSpaceMap_cell f hf _ _).trans (cell_zero _ _)

/-- `B` of the trivial homomorphism is constant at the base point. -/
theorem classifyingSpaceMap_one (h : Continuous (1 : M →* N)) (p : classifyingSpace M) :
    (classifyingSpaceMap (1 : M →* N) h).hom p = base := by
  obtain ⟨n, x, t, rfl⟩ := exists_cell p
  rw [classifyingSpaceMap_cell, push_one]
  exact (cell_map _ _ t).trans (cell_zero _ _)

/-- `B` of the inverse of a continuous isomorphism of monoids undoes `B` of the isomorphism. -/
theorem classifyingSpaceMap_symm_apply (e : M ≃* N) (he : Continuous e.toMonoidHom)
    (he' : Continuous e.symm.toMonoidHom) (p : classifyingSpace M) :
    (classifyingSpaceMap e.symm.toMonoidHom he').hom
      ((classifyingSpaceMap e.toMonoidHom he).hom p) = p := by
  obtain ⟨n, x, t, rfl⟩ := exists_cell p
  rw [classifyingSpaceMap_cell, classifyingSpaceMap_cell, push_symm_push]

/-- The map of bar constructions of the identity homomorphism is the identity. -/
theorem barMap_id : barMap (MonoidHom.id M) continuous_id = 𝟙 (bar M) := by
  ext n F
  rfl

/-- The map of bar constructions of a composite of continuous monoid homomorphisms is the composite
of their maps of bar constructions. -/
theorem barMap_comp (f : M →* N) (g : N →* P) (hf : Continuous f) (hg : Continuous g) :
    barMap (g.comp f) (hg.comp hf) = barMap f hf ≫ barMap g hg := by
  ext n F
  rfl

/-- `B` of the identity is the identity. -/
theorem classifyingSpaceMap_id :
    classifyingSpaceMap (MonoidHom.id M) continuous_id = 𝟙 (classifyingSpace M) :=
  (congrArg SimplicialObject.geometricRealization.map barMap_id).trans
    (SimplicialObject.geometricRealization.map_id (bar M))

/-- `B` of a composite is the composite. -/
theorem classifyingSpaceMap_comp (f : M →* N) (g : N →* P) (hf : Continuous f)
    (hg : Continuous g) :
    classifyingSpaceMap (g.comp f) (hg.comp hf) =
      classifyingSpaceMap f hf ≫ classifyingSpaceMap g hg :=
  (congrArg SimplicialObject.geometricRealization.map (barMap_comp f g hf hg)).trans
    (SimplicialObject.geometricRealization.map_comp (barMap f hf) (barMap g hg))

end Monoid

end
