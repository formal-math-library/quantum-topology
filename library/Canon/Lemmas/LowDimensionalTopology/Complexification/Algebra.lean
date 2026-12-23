/-
The algebraic group cut out by a matrix representation of a group.
-/
import Canon.Lemmas.AlgebraicGroup.GeneralLinearHopf
import Mathlib.Analysis.Complex.Basic
import Mathlib.RingTheory.HopfAlgebra.Quotient
import Mathlib.LinearAlgebra.TensorProduct.Basis

/-!
# The Zariski closure of a group of matrices

For a homomorphism `ρ : G →* Matrix (Fin N) (Fin N) ℂ` the functions on `GL_N` that vanish on the
image of `ρ` form a Hopf ideal.  The quotient is the coordinate ring of the Zariski closure of the
image, a Hopf algebra of finite type with a homomorphism from `G` to its points along which a
function is determined by its values.

## Main results

* `LowDimensionalTopology.Complexification.vanishingIdeal`: the ideal, a Hopf ideal.
* `LowDimensionalTopology.Complexification.toPoints`: the homomorphism to the points of the closure.
* `LowDimensionalTopology.Complexification.eval_injective`: the functions separate.
-/

noncomputable section

open Module.GeneralLinearBasis TensorProduct WithConv

namespace LowDimensionalTopology.Complexification

variable {G : Type*} [Group G] {N : ℕ} (ρ : G →* Matrix (Fin N) (Fin N) ℂ)

/-- An element of the group as a point of `GL_N`. -/
def glPoint : G →* WithConv (CoordRing ℂ N →ₐ[ℂ] ℂ) :=
  (pointsMulEquiv ℂ N ℂ).symm.toMonoidHom.comp ρ.toHomUnits

/-- A coordinate at a point of the group: an entry of `ρ g` or of `ρ g⁻¹`. -/
theorem glPoint_coord (g : G) (c : Bool) (i j : Fin N) :
    (glPoint ρ g).ofConv (Ideal.Quotient.mk _ (MvPolynomial.X (c, i, j))) =
      if c then ρ g⁻¹ i j else ρ g i j := by
  have h : points ℂ N ℂ (glPoint ρ g).ofConv = ρ.toHomUnits g := by
    rw [← pointsMulEquiv_apply]
    exact (pointsMulEquiv ℂ N ℂ).apply_symm_apply _
  rw [← Equiv.eq_symm_apply] at h
  rw [h, points_symm_apply]
  cases c
  · simp
  · simp only [↓reduceIte]
    rw [← map_inv]
    rfl

/-- The values of a function on `GL_N` at the points of the group. -/
def evalHom : CoordRing ℂ N →ₐ[ℂ] (G → ℂ) :=
  AlgHom.pi fun g => (glPoint ρ g).ofConv

/-- The values of a function, pointwise. -/
@[simp]
theorem evalHom_apply (x : CoordRing ℂ N) (g : G) : evalHom ρ x g = (glPoint ρ g).ofConv x :=
  rfl

/-- The functions on `GL_N` that vanish on the group. -/
def vanishingIdeal : Ideal (CoordRing ℂ N) :=
  RingHom.ker (evalHom ρ)

/-- Membership in the vanishing ideal. -/
theorem mem_vanishingIdeal {x : CoordRing ℂ N} :
    x ∈ vanishingIdeal ρ ↔ ∀ g, (glPoint ρ g).ofConv x = 0 :=
  RingHom.mem_ker.trans funext_iff

/-- The values of a coset on the group. -/
def evalQuotient : CoordRing ℂ N ⧸ (vanishingIdeal ρ).restrictScalars ℂ →ₗ[ℂ] (G → ℂ) :=
  Submodule.liftQ _ (evalHom ρ).toLinearMap fun _ hx => hx

/-- A coset is determined by its values on the group. -/
theorem evalQuotient_injective : Function.Injective (evalQuotient ρ) := by
  refine LinearMap.ker_eq_bot.1 ((Submodule.ker_liftQ _ _ _).trans ?_)
  rw [eq_bot_iff, Submodule.map_le_iff_le_comap, Submodule.comap_bot, Submodule.ker_mkQ]
  exact fun x hx => hx

/-- A tensor of two cosets is determined by its values at pairs of elements. -/
theorem eq_zero_of_forall_evalQuotient_pair
    (t : (CoordRing ℂ N ⧸ (vanishingIdeal ρ).restrictScalars ℂ) ⊗[ℂ]
      (CoordRing ℂ N ⧸ (vanishingIdeal ρ).restrictScalars ℂ))
    (h : ∀ g g' : G, TensorProduct.lift ((LinearMap.mul ℂ ℂ).compl₁₂
      (LinearMap.proj g ∘ₗ evalQuotient ρ) (LinearMap.proj g' ∘ₗ evalQuotient ρ)) t = 0) :
    t = 0 := by
  classical
  let b := Module.Free.chooseBasis ℂ (CoordRing ℂ N ⧸ (vanishingIdeal ρ).restrictScalars ℂ)
  obtain ⟨a, rfl⟩ := TensorProduct.eq_repr_basis_right b t
  have ha : a = 0 := by
    refine Finsupp.ext fun l => evalQuotient_injective ρ ?_
    rw [Finsupp.zero_apply, map_zero]
    funext g
    have h1 : ∑ m ∈ a.support, evalQuotient ρ (a m) g • b m = 0 := by
      refine evalQuotient_injective ρ ?_
      rw [map_zero, map_sum]
      funext g'
      have := h g g'
      simpa [Finsupp.sum, map_sum, Finset.sum_apply] using this
    by_cases hl : l ∈ a.support
    · exact linearIndependent_iff'.1 b.linearIndependent _ _ h1 l hl
    · simp [Finsupp.notMem_support_iff.1 hl]
  simp [ha]

/-- **The vanishing ideal of a group is a Hopf ideal.** -/
instance isHopfIdeal_vanishingIdeal : (vanishingIdeal ρ).IsHopfIdeal ℂ where
  counit_eq_zero x hx := by
    have h := (mem_vanishingIdeal ρ).1 hx 1
    rwa [map_one] at h
  map_mkQ_comul_eq_zero x hx := by
    refine eq_zero_of_forall_evalQuotient_pair ρ _ fun g g' => ?_
    have h := (mem_vanishingIdeal ρ).1 hx (g * g')
    rw [map_mul, AlgHom.convMul_apply] at h
    refine Eq.trans ?_ h
    induction Coalgebra.comul (R := ℂ) x using TensorProduct.induction_on with
    | zero => simp
    | add a b ha hb => simp only [map_add, ha, hb]
    | tmul a b => rfl
  antipode_mem x hx := by
    refine (mem_vanishingIdeal ρ).2 fun g => ?_
    have h := (mem_vanishingIdeal ρ).1 hx g⁻¹
    rw [map_inv] at h
    exact h

/-- The coordinate ring of the Zariski closure of a group of matrices. -/
def ClosureRing : Type := CoordRing ℂ N ⧸ vanishingIdeal ρ

instance : CommRing (ClosureRing ρ) :=
  inferInstanceAs (CommRing (CoordRing ℂ N ⧸ vanishingIdeal ρ))

instance : HopfAlgebra ℂ (ClosureRing ρ) :=
  inferInstanceAs (HopfAlgebra ℂ (CoordRing ℂ N ⧸ vanishingIdeal ρ))

/-- The restriction of functions on `GL_N` to the closure, a map of bialgebras. -/
def closureMk : CoordRing ℂ N →ₐc[ℂ] ClosureRing ρ :=
  Bialgebra.Quotient.mkBialgHom (R := ℂ) (vanishingIdeal ρ)

/-- The restriction map is onto. -/
theorem closureMk_surjective : Function.Surjective (closureMk ρ) :=
  Ideal.Quotient.mk_surjective

/-- The restriction map kills exactly the vanishing ideal. -/
theorem closureMk_eq_iff {x y : CoordRing ℂ N} :
    closureMk ρ x = closureMk ρ y ↔ x - y ∈ vanishingIdeal ρ :=
  Ideal.Quotient.eq

/-- The values of a function on the closure at an element of the group. -/
def evalPoint (g : G) : ClosureRing ρ →ₐ[ℂ] ℂ :=
  Ideal.Quotient.liftₐ _ (glPoint ρ g).ofConv fun _ hx => (mem_vanishingIdeal ρ).1 hx g

/-- The value of a restriction. -/
@[simp]
theorem evalPoint_closureMk (g : G) (x : CoordRing ℂ N) :
    evalPoint ρ g (closureMk ρ x) = (glPoint ρ g).ofConv x :=
  rfl

/-- A point of the closure is determined by the point of `GL_N` that it gives. -/
theorem points_ext {f f' : WithConv (ClosureRing ρ →ₐ[ℂ] ℂ)}
    (h : ∀ x, f.ofConv (closureMk ρ x) = f'.ofConv (closureMk ρ x)) : f = f' :=
  WithConv.ofConv_injective <| AlgHom.ext fun y => by
    obtain ⟨x, rfl⟩ := closureMk_surjective ρ y
    exact h x

/-- **The homomorphism from the group to the points of its closure.** -/
def toPoints : G →* WithConv (ClosureRing ρ →ₐ[ℂ] ℂ) where
  toFun g := toConv (evalPoint ρ g)
  map_one' := points_ext ρ fun x => by
    show (glPoint ρ 1).ofConv x = _
    rw [map_one]
    rfl
  map_mul' g g' := points_ext ρ fun x => by
    have h := AlgHom.convMul_comp_bialgHom_distrib (toConv (evalPoint ρ g))
      (toConv (evalPoint ρ g')) (closureMk ρ)
    refine Eq.trans ?_ (DFunLike.congr_fun h x).symm
    show (glPoint ρ (g * g')).ofConv x = _
    rw [map_mul]
    rfl

/-- The value of a restriction at the point of an element. -/
@[simp]
theorem toPoints_closureMk (g : G) (x : CoordRing ℂ N) :
    (toPoints ρ g).ofConv (closureMk ρ x) = (glPoint ρ g).ofConv x :=
  rfl

/-- The coordinates on the closure: the entries of `ρ g` and of `ρ g⁻¹`. -/
def coord (c : Bool) (i j : Fin N) : ClosureRing ρ :=
  closureMk ρ (Ideal.Quotient.mk _ (MvPolynomial.X (c, i, j)))

/-- The values of the coordinates. -/
theorem toPoints_coord (g : G) (c : Bool) (i j : Fin N) :
    (toPoints ρ g).ofConv (coord ρ c i j) = if c then ρ g⁻¹ i j else ρ g i j :=
  glPoint_coord ρ g c i j

/-- **A function on the closure is determined by its values on the group.** -/
theorem eval_injective :
    Function.Injective fun (f : ClosureRing ρ) (g : G) => (toPoints ρ g).ofConv f := by
  intro f f' h
  obtain ⟨x, rfl⟩ := closureMk_surjective ρ f
  obtain ⟨y, rfl⟩ := closureMk_surjective ρ f'
  refine (closureMk_eq_iff ρ).2 ((mem_vanishingIdeal ρ).2 fun g => ?_)
  rw [map_sub, sub_eq_zero]
  exact congrFun h g

/-- A function on the closure that vanishes on the group is zero. -/
theorem eq_zero_of_forall_toPoints {f : ClosureRing ρ} (h : ∀ g, (toPoints ρ g).ofConv f = 0) :
    f = 0 :=
  eval_injective ρ (funext fun g => by simp [h g])

/-- The coordinates generate the functions on the closure. -/
theorem adjoin_coord :
    Algebra.adjoin ℂ (Set.range fun p : Bool × Fin N × Fin N => coord ρ p.1 p.2.1 p.2.2) = ⊤ := by
  let π : EntryPoly ℂ N →ₐ[ℂ] ClosureRing ρ :=
    ((closureMk ρ : CoordRing ℂ N →ₐc[ℂ] ClosureRing ρ) :
      CoordRing ℂ N →ₐ[ℂ] ClosureRing ρ).comp (Ideal.Quotient.mkₐ ℂ _)
  have hπ : Function.Surjective π :=
    (closureMk_surjective ρ).comp Ideal.Quotient.mk_surjective
  rw [← (AlgHom.range_eq_top π).2 hπ, ← Algebra.map_top, ← MvPolynomial.adjoin_range_X,
    AlgHom.map_adjoin, ← Set.range_comp]
  rfl

/-- To prove a property of all functions on the closure, it is enough to prove it for constants
and coordinates and to keep it under sums and products. -/
theorem closureRing_induction {P : ClosureRing ρ → Prop} (f : ClosureRing ρ)
    (const : ∀ a : ℂ, P (a • 1)) (coord : ∀ c i j, P (coord ρ c i j))
    (add : ∀ x y, P x → P y → P (x + y)) (mul : ∀ x y, P x → P y → P (x * y)) : P f := by
  have hf : f ∈ Algebra.adjoin ℂ
      (Set.range fun p : Bool × Fin N × Fin N => Complexification.coord ρ p.1 p.2.1 p.2.2) :=
    adjoin_coord ρ ▸ Algebra.mem_top
  induction hf using Algebra.adjoin_induction with
  | mem x hx =>
    obtain ⟨⟨c, i, j⟩, rfl⟩ := hx
    exact coord c i j
  | algebraMap r =>
    rw [Algebra.algebraMap_eq_smul_one]
    exact const r
  | add x y _ _ hx hy => exact add x y hx hy
  | mul x y _ _ hx hy => exact mul x y hx hy

/-- The functions on the closure form an algebra of finite type. -/
instance finiteType_closureRing : Algebra.FiniteType ℂ (ClosureRing ρ) :=
  ⟨⟨(Set.finite_range fun p : Bool × Fin N × Fin N => coord ρ p.1 p.2.1 p.2.2).toFinset, by
    rw [Set.Finite.coe_toFinset]
    exact adjoin_coord ρ⟩⟩

end LowDimensionalTopology.Complexification
