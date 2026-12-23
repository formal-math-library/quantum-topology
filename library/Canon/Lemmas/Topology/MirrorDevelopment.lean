/-
The development of a space with mirrors.
-/
import Canon.Lemmas.GroupTheory.CoxeterExtension.Colouring
import Canon.Lemmas.GroupTheory.CoxeterExtension.Tree
import Mathlib.Topology.Algebra.ConstMulAction
import Mathlib.Topology.LocallyFinite

/-!
# The development of a space with mirrors

Closed sets of a space, the mirrors, are the vertices of a graph in which two mirrors through a
common point are adjacent.  The development glues a copy of the space, a chamber, for each element
of the right-angled Coxeter group of the graph, two copies of a point being the same when the
elements differ in the group of the mirrors through the point.  A group acting on the space and on
the mirrors extends to an action of the extension of the Coxeter group on the development, which
has translates of small neighbourhoods apart along the even subgroup.

## Main definitions

* `CoxeterExtension.MirrorSpace`: the development, with `CoxeterExtension.MirrorSpace.mk`;
* `CoxeterExtension.MirrorSpace.actHom`: the action of the extension.

## Main results

* `CoxeterExtension.MirrorSpace.isOpen_sheet`: the chambers at a point make a neighbourhood;
* `CoxeterExtension.MirrorSpace.eq_one_of_smul_sheet`: its even translates are apart.
-/

universe u v w

attribute [-simp] CoxeterMatrix.toCoxeterSystem_simple

noncomputable section

open Set Topology

namespace CoxeterExtension

variable {F : Type u} {W : Type w} (D : SimpleGraph F) (A : F → Set W)

/-- The mirrors through a point. -/
def mirrorsAt (x : W) : Set F := {a | x ∈ A a}

/-- The development: chambers glued along the mirrors. -/
abbrev MirrorSpace : Type max u w := Development D (mirrorsAt A)

/-- The topology of the development is that of the quotient of the disjoint chambers. -/
instance MirrorSpace.instTopologicalSpace [TopologicalSpace W] :
    TopologicalSpace (MirrorSpace D A) :=
  TopologicalSpace.coinduced (fun q : D.coxeterMatrix.Group × W => Development.cell q.1 q.2)
    (@instTopologicalSpaceProd _ _ ⊥ ‹_›)

namespace MirrorSpace

open Development

variable {D A}

/-- A chamber maps into the development continuously. -/
theorem continuous_cell [TopologicalSpace W] (c : D.coxeterMatrix.Group) :
    Continuous fun x : W => (cell c x : MirrorSpace D A) := by
  let : TopologicalSpace D.coxeterMatrix.Group := ⊥
  exact continuous_coinduced_rng.comp (Continuous.prodMk_right c)

/-- A set is open when it is open in every chamber. -/
theorem isOpen_iff [TopologicalSpace W] {s : Set (MirrorSpace D A)} :
    IsOpen s ↔ ∀ c : D.coxeterMatrix.Group, IsOpen ((fun x : W => (cell c x : MirrorSpace D A)) ⁻¹' s) := by
  let : TopologicalSpace D.coxeterMatrix.Group := ⊥
  have : DiscreteTopology D.coxeterMatrix.Group := ⟨rfl⟩
  refine ⟨fun h c => h.preimage (continuous_cell c), fun h => ?_⟩
  rw [isOpen_coinduced, isOpen_prod_iff]
  intro c x hx
  exact ⟨{c}, _, isOpen_discrete _, h c, rfl, hx, by rintro ⟨d, y⟩ ⟨rfl, hy⟩; exact hy⟩

/-- A map out of the development is continuous when it is so on every chamber. -/
theorem continuous_iff [TopologicalSpace W] {Y : Type*} [TopologicalSpace Y]
    {f : MirrorSpace D A → Y} :
    Continuous f ↔ ∀ c : D.coxeterMatrix.Group, Continuous fun x : W => f (cell c x) := by
  refine ⟨fun h c => h.comp (continuous_cell c), fun h => continuous_def.2 fun s hs => ?_⟩
  exact isOpen_iff.2 fun c => hs.preimage (h c)

/-- Every point is in a chamber. -/
theorem exists_cell (u : MirrorSpace D A) : ∃ c x, cell c x = u := by
  obtain ⟨⟨c, x⟩, rfl⟩ := Quotient.mk_surjective u
  exact ⟨c, x, rfl⟩

/-- The point of the space below a point of the development. -/
def point : MirrorSpace D A → W :=
  Quotient.lift Prod.snd fun (p q : D.coxeterMatrix.Group × W)
    (h : p.2 = q.2 ∧ p.1⁻¹ * q.1 ∈ setGroup D (mirrorsAt A p.2)) => h.1

/-- The point below a point of a chamber. -/
@[simp] theorem point_cell (c : D.coxeterMatrix.Group) (x : W) :
    point (cell c x : MirrorSpace D A) = x := rfl

/-- The point below depends continuously on the point. -/
theorem continuous_point [TopologicalSpace W] : Continuous (point : MirrorSpace D A → W) :=
  continuous_iff.2 fun _ => continuous_id

/-- The chambers at a point over a set make an open set when the set is open and the mirrors that
meet it pass through the point. -/
theorem isOpen_sheet [TopologicalSpace W] {O : Set W} (hO : IsOpen O) {x₀ : W}
    (hO₀ : ∀ x ∈ O, mirrorsAt A x ⊆ mirrorsAt A x₀) (c : D.coxeterMatrix.Group) :
    IsOpen {u : MirrorSpace D A | ∃ k ∈ setGroup D (mirrorsAt A x₀), ∃ x ∈ O,
      cell (c * k) x = u} := by
  refine isOpen_iff.2 fun d => ?_
  by_cases hd : c⁻¹ * d ∈ setGroup D (mirrorsAt A x₀)
  · convert hO using 1
    ext x
    refine ⟨?_, fun hx => ⟨_, hd, x, hx, by rw [mul_inv_cancel_left]⟩⟩
    rintro ⟨k, -, y, hy, he⟩
    exact (cell_eq_cell.1 he).1 ▸ hy
  · convert isOpen_empty using 1
    refine eq_empty_of_forall_notMem fun x => ?_
    rintro ⟨k, hk, y, hy, he⟩
    obtain ⟨rfl, hkd⟩ := cell_eq_cell.1 he
    refine hd ?_
    have := Subgroup.mul_mem _ hk (setGroup_mono D (hO₀ y hy) hkd)
    rwa [mul_inv_rev, mul_assoc, mul_inv_cancel_left] at this

/-- The closed mirrors of a locally finite family that meet a small neighbourhood of a point pass
through the point. -/
theorem exists_isOpen_mirrorsAt_subset [TopologicalSpace W] (hA : ∀ a, IsClosed (A a))
    (hfin : LocallyFinite A) (x₀ : W) :
    ∃ O, IsOpen O ∧ x₀ ∈ O ∧ ∀ x ∈ O, mirrorsAt A x ⊆ mirrorsAt A x₀ := by
  obtain ⟨O, hO, hOA⟩ := mem_nhds_iff.1 (hfin.iInter_compl_mem_nhds hA x₀) |>.imp
    fun O h => (⟨h.2, h.1⟩ : (IsOpen O ∧ x₀ ∈ O) ∧ _)
  refine ⟨O, hO.1, hO.2, fun x hx a ha => ?_⟩
  by_contra hna
  exact (mem_iInter₂.1 (hOA hx) a hna) ha

variable (hA : ∀ a b x, a ≠ b → x ∈ A a → x ∈ A b → D.Adj a b)
include hA

/-- The elements of the group of the mirrors through a point square to one. -/
theorem mul_self_of_mem_setGroup {x : W} {k : D.coxeterMatrix.Group}
    (hk : k ∈ setGroup D (mirrorsAt A x)) : k * k = 1 := by
  have hcomm : ∀ a ∈ D.coxeterMatrix.toCoxeterSystem.simple '' mirrorsAt A x,
      ∀ b ∈ D.coxeterMatrix.toCoxeterSystem.simple '' mirrorsAt A x, a * b = b * a := by
    rintro _ ⟨a, ha, rfl⟩ _ ⟨b, hb, rfl⟩
    rcases eq_or_ne a b with rfl | hab
    · rfl
    · exact (D.commute_simple (hA a b x hab ha hb)).eq
  have : IsMulCommutative (setGroup D (mirrorsAt A x)) := Subgroup.isMulCommutative_closure hcomm
  induction hk using Subgroup.closure_induction with
  | one => exact one_mul 1
  | mem a ha =>
    obtain ⟨a, -, rfl⟩ := ha
    exact CoxeterSystem.simple_mul_simple_self _ a
  | mul a b ha hb iha ihb =>
    have h : b * a = a * b :=
      congrArg Subtype.val (IsMulCommutative.is_comm.comm (⟨b, hb⟩ : setGroup D _) ⟨a, ha⟩)
    calc a * b * (a * b) = a * (b * a) * b := by group
      _ = a * a * (b * b) := by rw [h]; group
      _ = 1 := by rw [iha, ihb, one_mul]
  | inv a _ iha => rw [← mul_inv_rev, iha, inv_one]

/-- An even element of the group of the mirrors through a point is trivial. -/
theorem eq_one_of_mem_setGroup_of_even {K : Type*} [Finite K] {κ : F → K}
    (hκ : ∀ a b, D.Adj a b → κ a ≠ κ b) {x : W} {k : D.coxeterMatrix.Group}
    (hk : k ∈ setGroup D (mirrorsAt A x)) (he : ∀ i, D.colourSign κ i k = 1) : k = 1 :=
  eq_one_of_pow_eq_one_of_even hκ he (n := 2) two_ne_zero
    (by rw [pow_two, mul_self_of_mem_setGroup hA hk])

omit hA

section Action

variable {G : Type v} [Group G] [MulAction G F] [MulAction G W] (hD : IsInvariant G D)
  (hS : ∀ (g : G) {x : W} {a : F}, a ∈ mirrorsAt A x → g • a ∈ mirrorsAt A (g • x))
include hS

/-- The action of the extension on the development. -/
def actHom : Ext hD →* Equiv.Perm (MirrorSpace D A) := developmentHom hD hS

/-- The action on a point of a chamber. -/
theorem actHom_cell (z : Ext hD) (c : D.coxeterMatrix.Group) (x : W) :
    actHom hD hS z (cell c x) = cell (z.left * autHom hD z.right c) (z.right • x) := rfl

/-- The action is continuous. -/
theorem continuous_actHom [TopologicalSpace W] [ContinuousConstSMul G W] (z : Ext hD) :
    Continuous (actHom hD hS z) :=
  continuous_iff.2 fun c =>
    ((continuous_cell (z.left * autHom hD z.right c)).comp (continuous_const_smul z.right) :
      Continuous fun x : W => actHom hD hS z (cell c x))

include hA in
/-- **An even element that moves a sheet onto itself is trivial**, when the sheet is over a set
whose translates are apart. -/
theorem eq_one_of_smul_sheet {K : Type*} [Finite K] {κ : F → K}
    (hκ : ∀ a b, D.Adj a b → κ a ≠ κ b) (hcol : ∀ (g : G) a, κ (g • a) = κ a) {O : Set W} {x₀ : W}
    (hO₀ : ∀ x ∈ O, mirrorsAt A x ⊆ mirrorsAt A x₀)
    (hOG : ∀ g : G, ∀ x ∈ O, g • x ∈ O → g = 1) {z : Ext hD}
    (hz : z ∈ (colourHom hD κ hcol).ker) {c k k' : D.coxeterMatrix.Group}
    (hk : k ∈ setGroup D (mirrorsAt A x₀)) (hk' : k' ∈ setGroup D (mirrorsAt A x₀)) {x y : W}
    (hx : x ∈ O) (hy : y ∈ O) (he : actHom hD hS z (cell (c * k) x) = cell (c * k') y) : z = 1 := by
  rw [actHom_cell] at he
  obtain ⟨hxy, hmem⟩ := cell_eq_cell.1 he
  have hr : z.right = 1 := hOG _ x hx (hxy ▸ hy)
  rw [hxy, hr, map_one, MulAut.one_apply] at hmem
  -- `c⁻¹ * z.left * c` lies in the group at the point
  have hj : c⁻¹ * z.left * c ∈ setGroup D (mirrorsAt A x₀) := by
    have h := Subgroup.mul_mem _ (Subgroup.mul_mem _ hk'
      (Subgroup.inv_mem _ (setGroup_mono D (hO₀ y hy) hmem))) (Subgroup.inv_mem _ hk)
    simpa [mul_assoc, mul_inv_rev] using h
  have h1 := eq_one_of_mem_setGroup_of_even hA hκ hj fun i => by
    rw [map_mul, map_mul, map_inv, mul_right_comm, inv_mul_cancel, one_mul,
      ← colourHom_apply hD κ hcol, MonoidHom.mem_ker.1 hz, Pi.one_apply]
  have hl : z.left = 1 := by
    rw [mul_assoc, inv_mul_eq_one] at h1
    simpa using h1.symm
  exact SemidirectProduct.ext hl hr

end Action

end MirrorSpace

end CoxeterExtension

end
