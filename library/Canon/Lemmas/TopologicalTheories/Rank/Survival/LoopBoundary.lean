/-
Loops deep in the rational derived series as twisted boundaries.
-/
import Canon.Lemmas.TopologicalFour.InfiniteRank.Assembly.GaugePull
import Canon.Lemmas.TopologicalFour.InfiniteRank.Blanchfield.RationalDerivedSeries
import Canon.Lemmas.TopologicalFour.LTwoSignature.Gauge

/-!
# Loops deep in the rational derived series as twisted boundaries

A twisted chain is seen through its values on cochains, conjugate linear in the cochain.  For a
system that induces `φ`, the loops in the kernel of `φ` give such functionals, additive in the loop
modulo those of boundaries; so a loop with a power among the products of commutators of the kernel
has a multiple which bounds.  This is how the rational derived series is seen in the homology of a
covering.

## Main definitions

* `FarTopology.Rank.chainValue`: the values of a chain with coefficients in the group algebra.
* `FarTopology.Rank.boundaryFunctionals a n`: the values of the twisted boundaries.
* `FarTopology.Rank.loopValue γ`: the values of the lift of a loop.

## Main results

* `FarTopology.Rank.exists_smul_loopValue_mem`: a loop in the next term of the rational derived
  series after the kernel has a multiple which bounds.
-/

open CategoryTheory Simplicial Opposite AlgebraicTopology GroupRing SingularSimplex
open TopManifold TopManifold.IsEquivariantL2Signature TopologicalFour TopologicalFour.InfiniteRank
open SingularCochain (clampI clampI_coe clampI_zero clampI_one)
open scoped commutatorElement

noncomputable section

namespace FarTopology.Rank

variable {X : Type} [TopologicalSpace X] {Γ : Type} [Group Γ] {a : singularCochain X Γ 1} {n : ℕ}

/-- The values on cochains of a chain with coefficients in the group algebra, conjugate linear in
the cochain. -/
def chainValue (n : ℕ) : ((TopCat.toSSet.obj (TopCat.of X)) _⦋n⦌ →₀ MonoidAlgebra ℂ Γ) →+
    (singularCochain X (MonoidAlgebra ℂ Γ) n → MonoidAlgebra ℂ Γ) :=
  Finsupp.liftAddHom fun σ =>
    AddMonoidHom.mk' (fun r φ => adjointElement (φ σ) * r) fun r r' =>
      funext fun _ => mul_add _ r r'

/-- The value of a chain of one simplex. -/
@[simp] theorem chainValue_single (σ : (TopCat.toSSet.obj (TopCat.of X)) _⦋n⦌)
    (r : MonoidAlgebra ℂ Γ) (φ : singularCochain X (MonoidAlgebra ℂ Γ) n) :
    chainValue n (Finsupp.single σ r) φ = adjointElement (φ σ) * r :=
  congrFun (Finsupp.liftAddHom_apply_single _ σ r) φ

/-- The functionals on `n`-cochains that are values of twisted boundaries: the values of some
chain on the coboundary. -/
def boundaryFunctionals (a : singularCochain X Γ 1) (n : ℕ) :
    AddSubgroup (singularCochain X (MonoidAlgebra ℂ Γ) n → MonoidAlgebra ℂ Γ) :=
  (AddMonoidHom.mk' (fun c φ => chainValue (n + 1) c (equivariantCoboundary a φ)) fun c c' =>
    funext fun φ => by rw [map_add, Pi.add_apply, Pi.add_apply]).range

/-- A functional is that of a boundary exactly when some chain gives its values. -/
theorem mem_boundaryFunctionals
    {F : singularCochain X (MonoidAlgebra ℂ Γ) n → MonoidAlgebra ℂ Γ} :
    F ∈ boundaryFunctionals a n ↔
      ∃ c, ∀ φ, F φ = chainValue (n + 1) c (equivariantCoboundary a φ) := by
  simp only [boundaryFunctionals, AddMonoidHom.mem_range, AddMonoidHom.mk'_apply, funext_iff,
    eq_comm]

/-- The values of the lift of a loop, or of a path. -/
def loopValue {x y : X} (γ : Path x y) :
    singularCochain X (MonoidAlgebra ℂ Γ) 1 → MonoidAlgebra ℂ Γ :=
  fun φ => adjointElement (φ (ofPath γ))

/-- The twisted coboundary of a cochain of degree one on a triangle. -/
theorem equivariantCoboundary_tri {E : Type*} [AddCommGroup E] [Module ℝ E] [TopologicalSpace E]
    [ContinuousAdd E] [ContinuousSMul ℝ E] (φ : singularCochain X (MonoidAlgebra ℂ Γ) 1)
    (g : C(E, X)) (P Q R : E) :
    equivariantCoboundary a φ (tri g P Q R) =
      MonoidAlgebra.single (a (seg g P Q)) 1 * φ (seg g Q R) - φ (seg g P R) + φ (seg g P Q) := by
  have h2 : edgeValue a 0 1 (Fin.zero_le _) (tri g P Q R) = a (seg g P Q) := by
    rw [edgeValue, ← δ_two_tri g P Q R, SimplicialObject.δ_def]
    refine congrArg (fun f : ⦋1⦌ ⟶ ⦋2⦌ =>
      a ((TopCat.toSSet.obj (TopCat.of X)).map f.op (tri g P Q R)))
      (simplexHom_ext_val _ _ fun x => ?_)
    fin_cases x <;> rfl
  simp only [equivariantCoboundary, h2, δ_zero_tri]
  rw [Fin.sum_univ_succ, Fin.sum_univ_succ, Fin.sum_univ_zero, add_zero]
  rw [show ((Fin.succ 0).succ : Fin 3) = 2 from rfl, show (Fin.succ 0 : Fin 3) = 1 from rfl,
    δ_one_tri, δ_two_tri]
  simp
  abel

variable {x : X}

/-- A loop with value one followed by a loop is their sum up to a boundary. -/
theorem loopValue_trans_sub_mem (γ γ' : Path x x) (hγ : a (ofPath γ) = 1) :
    loopValue (Γ := Γ) (γ.trans γ') - (loopValue γ + loopValue γ') ∈ boundaryFunctionals a 1 := by
  have e1 : seg (γ.trans γ').extend (0 : ℝ) (1 / 2) = ofPath γ :=
    seg_eq_ofPath _ _ _ γ fun t => by
      rw [Path.extend_trans_of_le_half _ _ (by simp only [smul_eq_mul]; nlinarith [t.2.1, t.2.2]),
        ← Path.extend_apply γ t.2]
      congr 1
      simp only [smul_eq_mul]
      ring
  have e2 : seg (γ.trans γ').extend (1 / 2 : ℝ) 1 = ofPath γ' :=
    seg_eq_ofPath _ _ _ γ' fun t => by
      rw [Path.extend_trans_of_half_le _ _ (by simp only [smul_eq_mul]; nlinarith [t.2.1, t.2.2]),
        ← Path.extend_apply γ' t.2]
      congr 1
      simp only [smul_eq_mul]
      ring
  refine mem_boundaryFunctionals.2
    ⟨Finsupp.single (tri (γ.trans γ').extend (0 : ℝ) (1 / 2) 1) (-1), fun φ => ?_⟩
  rw [chainValue_single, equivariantCoboundary_tri, e1, e2, hγ, ← MonoidAlgebra.one_def, one_mul]
  simp only [Pi.sub_apply, Pi.add_apply, loopValue, adjointElement_add, adjointElement_sub,
    mul_neg_one]
  rw [show seg (γ.trans γ').extend (0 : ℝ) 1 = ofPath (γ.trans γ') from rfl]
  abel

/-- Homotopic loops with value one differ by a boundary. -/
theorem loopValue_sub_mem_of_homotopic (ha : IsGroupCocycle a) {γ γ' : Path x x}
    (h : γ.Homotopic γ') (hγ : a (ofPath γ) = 1) :
    loopValue (Γ := Γ) γ - loopValue γ' ∈ boundaryFunctionals a 1 := by
  obtain ⟨F⟩ := h
  let H : C(ℝ × ℝ, X) := F.toContinuousMap.comp (clampI.prodMap clampI)
  have hH : ∀ p : ℝ × ℝ, H p = F (clampI p.1, clampI p.2) := fun p => rfl
  have h1 : seg H (0, 0) (0, 1) = ofPath γ := seg_eq_ofPath H _ _ γ fun t => by
    rw [show (1 - (t : ℝ)) • ((0 : ℝ), (0 : ℝ)) + (t : ℝ) • ((0 : ℝ), (1 : ℝ)) = (0, (t : ℝ)) by
      ext <;> simp, hH, clampI_zero, clampI_coe]
    exact F.apply_zero t
  have h2 : seg H (1, 0) (1, 1) = ofPath γ' := seg_eq_ofPath H _ _ γ' fun t => by
    rw [show (1 - (t : ℝ)) • ((1 : ℝ), (0 : ℝ)) + (t : ℝ) • ((1 : ℝ), (1 : ℝ)) = (1, (t : ℝ)) by
      ext <;> simp, hH, clampI_one, clampI_coe]
    exact F.apply_one t
  have h3 : seg H (0, 0) (1, 0) = ofPath (Path.refl x) :=
    seg_eq_ofPath H _ _ (Path.refl x) fun t => by
      rw [show (1 - (t : ℝ)) • ((0 : ℝ), (0 : ℝ)) + (t : ℝ) • ((1 : ℝ), (0 : ℝ)) = ((t : ℝ), 0) by
        ext <;> simp, hH, clampI_zero, clampI_coe]
      exact F.source t
  have h4 : seg H (0, 1) (1, 1) = ofPath (Path.refl x) :=
    seg_eq_ofPath H _ _ (Path.refl x) fun t => by
      rw [show (1 - (t : ℝ)) • ((0 : ℝ), (1 : ℝ)) + (t : ℝ) • ((1 : ℝ), (1 : ℝ)) = ((t : ℝ), 1) by
        ext <;> simp, hH, clampI_one, clampI_coe]
      exact F.target t
  have hr : a (ofPath (Path.refl x)) = 1 :=
    Twisted.IsCocycle.ofPath_refl (isCocycle_of_isGroupCocycle ha) x
  refine mem_boundaryFunctionals.2
    ⟨Finsupp.single (tri H (0, 0) (0, 1) (1, 1)) 1 - Finsupp.single (tri H (0, 0) (1, 0) (1, 1)) 1,
      fun φ => ?_⟩
  rw [map_sub, Pi.sub_apply, Pi.sub_apply, chainValue_single, chainValue_single,
    equivariantCoboundary_tri,
    equivariantCoboundary_tri, h1, h2, h3, h4, hγ, hr]
  simp only [loopValue, ← MonoidAlgebra.one_def, one_mul, mul_one,
    adjointElement_add, adjointElement_sub]
  abel

/-- **A loop in the next term bounds rationally.** The system induces `φ`; a loop whose class has
a positive power among the products of commutators of the kernel of `φ` has a positive multiple
that is the value of a boundary. -/
theorem exists_smul_loopValue_mem (ha : IsGroupCocycle a) {φ : FundamentalGroup X x →* Γ}
    (hφ : ∀ γ : Path x x, a (ofPath γ) = (φ (FundamentalGroup.fromPath ⟦γ⟧))⁻¹) (γ : Path x x)
    {k : ℕ} (hk : FundamentalGroup.fromPath ⟦γ⟧ ^ k ∈ ⁅φ.ker, φ.ker⁆)
    (hγ : FundamentalGroup.fromPath ⟦γ⟧ ∈ φ.ker) :
    k • loopValue (Γ := Γ) γ ∈ boundaryFunctionals a 1 := by
  have hrep : ∀ (g : φ.ker) (δ : Path x x), FundamentalGroup.fromPath ⟦δ⟧ =
    (g : FundamentalGroup X x)
      → a (ofPath δ) = 1 := fun g δ h => by
    rw [hφ, h, MonoidHom.mem_ker.1 g.2, inv_one]
  let rep : φ.ker → Path x x := fun g =>
    Quotient.out (FundamentalGroup.toPath (g : FundamentalGroup X x))
  have hout : ∀ g : φ.ker,
      FundamentalGroup.fromPath ⟦rep g⟧ = (g : FundamentalGroup X x) := fun g =>
    Quotient.out_eq _
  let L : φ.ker →* Multiplicative
      ((singularCochain X (MonoidAlgebra ℂ Γ) 1 → MonoidAlgebra ℂ Γ) ⧸ boundaryFunctionals a 1) :=
    MonoidHom.mk' (fun g => Multiplicative.ofAdd (QuotientAddGroup.mk (loopValue (rep g))))
      fun g g' => by
        rw [← ofAdd_add, ← QuotientAddGroup.mk_add]
        refine congrArg Multiplicative.ofAdd ((QuotientAddGroup.eq_iff_sub_mem).2 ?_)
        have hh : (rep (g * g')).Homotopic ((rep g').trans (rep g)) := by
          refine Quotient.exact (?_ : (⟦rep (g * g')⟧ : Path.Homotopic.Quotient x x) = _)
          have h1 : (⟦rep (g * g')⟧ : Path.Homotopic.Quotient x x) = _ := hout (g * g')
          rw [h1, Subgroup.coe_mul, ← hout g, ← hout g', FundamentalGroup.mul_def]
          rfl
        have := add_mem
          (loopValue_sub_mem_of_homotopic ha hh (hrep _ _ (hout _)))
          (loopValue_trans_sub_mem (rep g') (rep g) (hrep _ _ (hout _)))
        convert this using 1
        abel
  have hL : L (⟨_, hγ⟩ ^ k) = 1 := by
    refine Abelianization.commutator_subset_ker L ?_
    have h := hk
    rw [← Subgroup.map_subtype_commutator] at h
    obtain ⟨y, hy, hyk⟩ := h
    obtain rfl : y = (⟨_, hγ⟩ : φ.ker) ^ k := Subtype.ext
      (hyk.trans (SubgroupClass.coe_pow (⟨_, hγ⟩ : φ.ker) k).symm)
    exact hy
  have hL' : L ⟨_, hγ⟩ =
      Multiplicative.ofAdd (QuotientAddGroup.mk (loopValue (Γ := Γ) γ)) := by
    refine congrArg Multiplicative.ofAdd ((QuotientAddGroup.eq_iff_sub_mem).2 ?_)
    have hh : (rep ⟨_, hγ⟩).Homotopic γ := Quotient.exact (hout ⟨_, hγ⟩)
    exact loopValue_sub_mem_of_homotopic ha hh (hrep _ _ (hout _))
  rw [map_pow, hL', ← ofAdd_nsmul, ← QuotientAddGroup.mk_nsmul] at hL
  exact (QuotientAddGroup.eq_zero_iff _).1 hL

/-- The same for a system with values in the quotient by a term of the rational derived series. -/
theorem exists_smul_loopValue_mem_of_rationalDerivedSeries (ha : IsGroupCocycle a) {i : ℕ}
    {φ : FundamentalGroup X x →* Γ}
    (hker : φ.ker = rationalDerivedSeries (FundamentalGroup X x) i)
    (hφ : ∀ γ : Path x x, a (ofPath γ) = (φ (FundamentalGroup.fromPath ⟦γ⟧))⁻¹) (γ : Path x x)
    (hγ : FundamentalGroup.fromPath ⟦γ⟧ ∈ rationalDerivedSeries (FundamentalGroup X x) (i + 1)) :
    ∃ k : ℕ, 0 < k ∧ k • loopValue (Γ := Γ) γ ∈ boundaryFunctionals a 1 := by
  obtain ⟨hm, k, hk, h⟩ := mem_rationalDerivedSeries_succ.1 hγ
  rw [← hker] at hm h
  exact ⟨k, hk, exists_smul_loopValue_mem ha hφ γ h hm⟩

end FarTopology.Rank

end
