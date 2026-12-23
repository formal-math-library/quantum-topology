/-
Linear independence of the group-like generators of a quantum group, and its grading by the
lattice of its torus part.
-/
import Canon.Lemmas.QuantumGroup.TriangularDecomposition
import Canon.Lemmas.QuantumGroup.HighestWeight.InducedLift
import Canon.QuantumGroup.Grading
import Mathlib.LinearAlgebra.Finsupp.VectorSpace
import Mathlib.RingTheory.GradedAlgebra.Basic
import Mathlib.Algebra.MonoidAlgebra.Basic

/-!
# The generators `K μ` of `U_q(𝔤)` are linearly independent

For every field `k`, every unit `q` and every root datum `R` on a group `Λ`, the elements
`K μ`, `μ : Λ`, of the quantum group are linearly independent (`Uq.linearIndependent_K`).  So the
subalgebra they generate is the group algebra of `Λ`, and in particular `K μ ≠ K ν` for
`μ ≠ ν` and `K μ ≠ 0`.

The proof lets `U_q(𝔤)` act on the module induced from the group algebra of `Λ`, on which the
raising operators act by zero (`Uq.groupRep`): there `K μ` moves the basis vector of `ν` at the
empty word to that of `μ + ν`.

# The parts `Uq.gradedPart` form a grading

The defining relations are homogeneous when `E i` is given the degree `α_i = R.root i` in `Λ`,
`F i` the degree `-α_i` and `K μ` the degree `0`.  So there is an algebra map `Uq.degreeHom`
from `U_q(𝔤)` to its polynomial algebra over `Λ` placing each generator at its degree.  The
part `Uq.gradedPart k q R μ` consists of the elements it places at `μ`
(`Uq.mem_gradedPart_iff`), and these parts make `U_q(𝔤)` a graded algebra
(`Uq.nonempty_gradedAlgebra_gradedPart`).
-/

noncomputable section

namespace QuantumGroup

open AddMonoidAlgebra

section qSerreSingle

variable {k : Type*} [CommRing k] {A : Type*} [Ring A] [Algebra k A] {M : Type*}
  [AddCommMonoid M]

/-- The quantum Serre element of two one-term elements `x` at `a` and `y` at `b` of the algebra
`A[M]` is the quantum Serre element of `x` and `y`, placed at `n • a + b`. -/
theorem qSerre_single (v : kˣ) (n : ℕ) (a b : M) (x y : A) :
    qSerre k v n (single a x : AddMonoidAlgebra A M) (single b y)
      = single (n • a + b) (qSerre k v n x y) := by
  have h : ∀ z : A, (single (n • a + b) z : AddMonoidAlgebra A M)
      = lsingle (R := k) (n • a + b) z := fun z => rfl
  unfold qSerre
  rw [h, map_sum]
  refine Finset.sum_congr rfl fun l hl => ?_
  have hl' : l ≤ n := Nat.lt_succ_iff.mp (Finset.mem_range.mp hl)
  rw [single_pow, single_pow, single_mul_single, single_mul_single, map_smul, lsingle_apply]
  congr 2
  rw [add_right_comm, ← add_nsmul, Nat.sub_add_cancel hl']

end qSerreSingle

namespace Uq

open Triangular

variable {I : Type*} {Λ : Type*} [AddCommGroup Λ]
variable (k : Type*) [Field k] (q : kˣ) {C : CartanDatum I} (R : LatticeDatum C Λ)

/-- The action of `U_q(𝔤)` on the module induced from the group algebra of `Λ` with trivial
action of the raising operators. -/
def groupRep [DecidableEq I] : Uq k q R →ₐ[k] Module.End k (TriMod (serreDatum k q R) k) :=
  liftOfIsRep (isRep_triMod (serreDatum k q R) (fun _ => (0 : k)) fun i j hij => by
    obtain ⟨m, hm⟩ : ∃ m, (serreDatum k q R).n i j = m + 1 := by
      refine Nat.exists_eq_succ_of_ne_zero ?_
      show C.serreExp i j ≠ 0
      unfold CartanDatum.serreExp
      have := C.cartan_nonpos i j hij
      omega
    simp [SerreDatum.serre, hm, serreTwists_succ])

/-- In the module `TriMod` over the ground field, `K μ` moves the basis vector of `ν` at the
empty word to that of `μ + ν`. -/
theorem groupRep_K_apply [DecidableEq I] (μ ν : Λ) :
    groupRep k q R (K k q R μ)
        (Submodule.Quotient.mk (Finsupp.single [] (Finsupp.single ν (1 : k))))
      = Submodule.Quotient.mk (Finsupp.single [] (Finsupp.single (μ + ν) (1 : k))) := by
  rw [groupRep, liftOfIsRep_K, indK_mk, gOp_single, borel_g_single]
  simp

/-- The group-like generators `K μ` of the quantum group are linearly independent. -/
theorem linearIndependent_K : LinearIndependent k (K k q R) := by
  classical
  let ev : Uq k q R →ₗ[k] (Λ →₀ k) :=
    vacCoeff (serreDatum k q R) (Λ →₀ k) ∘ₗ
      LinearMap.applyₗ (Submodule.Quotient.mk (Finsupp.single [] (Finsupp.single 0 (1 : k)))) ∘ₗ
      (groupRep k q R).toLinearMap
  have hev : ∀ μ, ev (K k q R μ) = Finsupp.single μ 1 := by
    intro μ
    show vacCoeff (serreDatum k q R) (Λ →₀ k) (groupRep k q R (K k q R μ) _) = _
    rw [groupRep_K_apply, vacCoeff_mk, add_zero, Finsupp.single_eq_same]
  refine LinearIndependent.of_comp ev ?_
  have : ev ∘ K k q R = fun μ => Finsupp.single μ (1 : k) := funext hev
  rw [this]
  exact Finsupp.linearIndependent_single_one k Λ

/-- The group-like generators `K μ` are pairwise different. -/
theorem K_injective : Function.Injective (K k q R) :=
  (linearIndependent_K k q R).injective

/-- The group-like generators `K μ` are not zero. -/
theorem K_ne_zero (μ : Λ) : K k q R μ ≠ 0 :=
  (linearIndependent_K k q R).ne_zero μ

/-- The algebra map from `U_q(𝔤)` to its polynomial algebra over the group `Λ` that records
degrees: it sends `E i` to `E i` at the simple root `α_i = R.root i`, `F i` to `F i` at `-α_i`
and `K μ` to `K μ` at `0`. -/
def degreeHom : Uq k q R →ₐ[k] AddMonoidAlgebra (Uq k q R) Λ :=
  lift (fun i => single (R.root i) (E k q R i))
    (fun i => single (-R.root i) (F k q R i))
    (fun μ => single 0 (K k q R μ))
    (by rw [K_zero, one_def])
    (fun μ ν => by rw [single_mul_single, add_zero, K_mul_K])
    (fun μ i => by
      rw [single_mul_single, single_mul_single, smul_single, zero_add, add_zero, K_mul_E])
    (fun μ i => by
      rw [single_mul_single, single_mul_single, smul_single, zero_add, add_zero, K_mul_F])
    (fun i => by
      rw [single_mul_single, single_mul_single, add_neg_cancel, neg_add_cancel, ← single_sub,
        ← single_sub, smul_single, E_mul_F_sub])
    (fun i j hij => by rw [single_mul_single, single_mul_single, add_comm, E_mul_F_comm hij])
    (fun i j hij => by rw [qSerre_single, qSerre_E hij, single_zero])
    (fun i j hij => by rw [qSerre_single, qSerre_F hij, single_zero])

/-- The degree map on the generator `E i`. -/
@[simp]
theorem degreeHom_E (i : I) :
    degreeHom k q R (E k q R i) = single (R.root i) (E k q R i) :=
  lift_E ..

/-- The degree map on the generator `F i`. -/
@[simp]
theorem degreeHom_F (i : I) :
    degreeHom k q R (F k q R i) = single (-R.root i) (F k q R i) :=
  lift_F ..

/-- The degree map on the generator `K μ`. -/
@[simp]
theorem degreeHom_K (μ : Λ) : degreeHom k q R (K k q R μ) = single 0 (K k q R μ) :=
  lift_K ..

/-- The degree map places a product of generators at the sum of their degrees. -/
theorem degreeHom_prod_generator (l : List (I ⊕ I ⊕ Λ)) :
    degreeHom k q R (l.map (generator k q R)).prod
      = single (l.map (symbolDegree R)).sum (l.map (generator k q R)).prod := by
  induction l with
  | nil => rw [List.map_nil, List.prod_nil, map_one, List.map_nil, List.sum_nil, one_def]
  | cons s l ih =>
    rw [List.map_cons, List.prod_cons, map_mul, ih, List.map_cons, List.sum_cons]
    rcases s with i | i | μ <;> simp [generator, symbolDegree, single_mul_single]

/-- The degree map places the homogeneous elements of degree `μ` at `μ`. -/
theorem degreeHom_of_mem {μ : Λ} {x : Uq k q R} (hx : x ∈ gradedPart k q R μ) :
    degreeHom k q R x = single μ x := by
  induction hx using Submodule.span_induction with
  | mem x hx =>
    obtain ⟨l, rfl, rfl⟩ := hx
    exact degreeHom_prod_generator k q R l
  | zero => rw [map_zero, single_zero]
  | add x y _ _ hx hy => rw [map_add, hx, hy, single_add]
  | smul a x _ hx => rw [map_smul, hx, smul_single]

/-- `E i` is homogeneous of degree the simple root `α_i`. -/
theorem E_mem_gradedPart (i : I) : E k q R i ∈ gradedPart k q R (R.root i) :=
  Submodule.subset_span ⟨[Sum.inl i], by simp [symbolDegree], by simp [generator]⟩

/-- `F i` is homogeneous of degree `-α_i`. -/
theorem F_mem_gradedPart (i : I) : F k q R i ∈ gradedPart k q R (-R.root i) :=
  Submodule.subset_span ⟨[Sum.inr (Sum.inl i)], by simp [symbolDegree], by simp [generator]⟩

/-- `K μ` is homogeneous of degree `0`. -/
theorem K_mem_gradedPart (μ : Λ) : K k q R μ ∈ gradedPart k q R 0 :=
  Submodule.subset_span ⟨[Sum.inr (Sum.inr μ)], by simp [symbolDegree], by simp [generator]⟩

/-- The homogeneous parts multiply: they form a graded monoid. -/
instance gradedPart_gradedMonoid : SetLike.GradedMonoid (gradedPart k q R) where
  one_mem := Submodule.subset_span ⟨[], rfl, rfl⟩
  mul_mem := by
    intro μ ν x y hx hy
    have h : Submodule.map₂ (LinearMap.mul k (Uq k q R)) (gradedPart k q R μ)
        (gradedPart k q R ν) ≤ gradedPart k q R (μ + ν) := by
      unfold gradedPart
      rw [Submodule.map₂_span_span, Submodule.span_le]
      rintro _ ⟨_, ⟨l₁, rfl, rfl⟩, _, ⟨l₂, rfl, rfl⟩, rfl⟩
      refine Submodule.subset_span ⟨l₁ ++ l₂, ?_, ?_⟩
      · rw [List.map_append, List.sum_append]
      · rw [List.map_append, List.prod_append]
        rfl
    exact h (Submodule.apply_mem_map₂ _ hx hy)

/-- Every coefficient of the degree map is homogeneous of the degree it sits at. -/
theorem coeff_degreeHom_mem (x : Uq k q R) (γ : Λ) :
    (degreeHom k q R x).coeff γ ∈ gradedPart k q R γ := by
  classical
  have key : ∀ (δ : Λ) (y : Uq k q R), y ∈ gradedPart k q R δ →
      ∀ γ, (single δ y : AddMonoidAlgebra (Uq k q R) Λ).coeff γ ∈ gradedPart k q R γ := by
    intro δ y hy γ
    rw [coeff_single, Finsupp.single_apply]
    split_ifs with h
    · exact h ▸ hy
    · exact zero_mem _
  revert γ
  refine induction_on
    (P := fun x => ∀ γ, (degreeHom k q R x).coeff γ ∈ gradedPart k q R γ) x ?_ ?_ ?_ ?_ ?_ ?_
  · intro r γ
    rw [AlgHom.commutes, coe_algebraMap]
    exact key 0 _ (SetLike.algebraMap_mem_graded _ r) γ
  · intro i γ
    rw [degreeHom_E]
    exact key _ _ (E_mem_gradedPart k q R i) γ
  · intro i γ
    rw [degreeHom_F]
    exact key _ _ (F_mem_gradedPart k q R i) γ
  · intro μ γ
    rw [degreeHom_K]
    exact key _ _ (K_mem_gradedPart k q R μ) γ
  · intro x y hx hy γ
    rw [map_add, coeff_add, Finsupp.add_apply]
    exact add_mem (hx γ) (hy γ)
  · intro x y hx hy γ
    rw [map_mul, coeff_mul]
    refine Submodule.sum_mem _ fun a _ => Submodule.sum_mem _ fun b _ => ?_
    show (if a + b = γ then (degreeHom k q R x).coeff a * (degreeHom k q R y).coeff b else 0)
      ∈ gradedPart k q R γ
    split_ifs with h
    · exact h ▸ SetLike.mul_mem_graded (hx a) (hy b)
    · exact zero_mem _

/-- The homogeneous part of degree `μ` consists of the elements that the degree map places
at `μ`. -/
theorem mem_gradedPart_iff {μ : Λ} {x : Uq k q R} :
    x ∈ gradedPart k q R μ ↔ degreeHom k q R x = single μ x := by
  refine ⟨degreeHom_of_mem k q R, fun h => ?_⟩
  have h2 := coeff_degreeHom_mem k q R x μ
  rwa [h, coeff_single, Finsupp.single_eq_same] at h2

/-- Forgetting the degrees in the degree map gives back the element. -/
theorem mapDomain_zero_degreeHom (x : Uq k q R) :
    mapDomain (0 : Λ → Λ) (degreeHom k q R x) = single 0 x := by
  have h : (mapDomainAlgHom k (Uq k q R) (0 : Λ →+ Λ)).comp (degreeHom k q R)
      = singleZeroAlgHom := by
    refine hom_ext (fun i => ?_) (fun i => ?_) fun μ => ?_
    · simp [mapDomainAlgHom_apply, mapDomain_single]
    · simp [mapDomainAlgHom_apply, mapDomain_single]
    · simp [mapDomainAlgHom_apply, mapDomain_single]
  exact DFunLike.congr_fun h x

/-- Every element of `U_q(𝔤)` is the sum of the coefficients of its image under the degree
map, its homogeneous components. -/
theorem sum_coeff_degreeHom (x : Uq k q R) :
    ((degreeHom k q R x).coeff.sum fun _ y => y) = x := by
  have h := congrArg (fun f : AddMonoidAlgebra (Uq k q R) Λ => f.coeff 0)
    (mapDomain_zero_degreeHom k q R x)
  simp only [coeff_single, Finsupp.single_eq_same] at h
  refine Eq.trans ?_ h
  simp [mapDomain, Finsupp.mapDomain, Finsupp.sum_apply]

/-- The `k`-linear projection of `U_q(𝔤)` to its homogeneous part of degree `γ`: the coefficient
at `γ` of the degree map. -/
def degreeProj (γ : Λ) : Uq k q R →ₗ[k] Uq k q R where
  toFun x := (degreeHom k q R x).coeff γ
  map_add' x y := by rw [map_add, coeff_add, Finsupp.add_apply]
  map_smul' c x := by rw [map_smul, coeff_smul, Finsupp.smul_apply, RingHom.id_apply]

/-- The projection to degree `γ` fixes the homogeneous elements of degree `γ` and kills those
of the other degrees. -/
theorem degreeProj_of_mem [DecidableEq Λ] {δ : Λ} {x : Uq k q R}
    (hx : x ∈ gradedPart k q R δ) (γ : Λ) :
    degreeProj k q R γ x = if δ = γ then x else 0 := by
  show (degreeHom k q R x).coeff γ = _
  rw [degreeHom_of_mem k q R hx, coeff_single, Finsupp.single_apply]

/-- The homogeneous parts of `U_q(𝔤)` are independent. -/
theorem iSupIndep_gradedPart : iSupIndep (gradedPart k q R) := by
  classical
  refine iSupIndep_of_dfinsupp_lsum_injective _ fun m m' h => ?_
  have hγ : ∀ (γ : Λ) (m : Π₀ γ, gradedPart k q R γ), degreeProj k q R γ
      (DFinsupp.lsum ℕ (fun i => (gradedPart k q R i).subtype) m) = m γ := by
    intro γ m
    induction m using DFinsupp.induction with
    | h0 => simp
    | ha δ y f _ _ ih =>
      rw [map_add, map_add, ih, DFinsupp.lsum_single, DFinsupp.add_apply, Submodule.coe_add,
        Submodule.subtype_apply, degreeProj_of_mem k q R y.2]
      congr 1
      by_cases hδ : δ = γ
      · subst hδ
        simp
      · simp [hδ]
  ext γ
  rw [← hγ γ m, ← hγ γ m', h]

/-- The homogeneous parts of `U_q(𝔤)` span it. -/
theorem iSup_gradedPart_eq_top : iSup (gradedPart k q R) = ⊤ := by
  refine eq_top_iff.mpr fun x _ => ?_
  rw [← sum_coeff_degreeHom k q R x]
  exact Submodule.sum_mem _ fun γ _ =>
    Submodule.mem_iSup_of_mem γ (coeff_degreeHom_mem k q R x γ)

/-- The parts `Uq.gradedPart` make `U_q(𝔤)` a graded algebra over the group `Λ`: they multiply,
they are independent and they span. -/
theorem nonempty_gradedAlgebra_gradedPart [DecidableEq Λ] :
    Nonempty (GradedAlgebra (gradedPart k q R)) :=
  ⟨{ toGradedMonoid := gradedPart_gradedMonoid k q R
     toDecomposition := (DirectSum.isInternal_submodule_of_iSupIndep_of_iSup_eq_top
       (iSupIndep_gradedPart k q R) (iSup_gradedPart_eq_top k q R)).chooseDecomposition }⟩

end Uq

end QuantumGroup

end
