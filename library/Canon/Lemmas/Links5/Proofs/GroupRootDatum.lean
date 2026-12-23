/-
The root datum of a reductive group, as defined and as used in the proofs.
-/
import Canon.Bridge.Proofs.DrinfeldCategory.Extension
import Canon.Bridge.Proofs.DrinfeldCategory.RootDatum
import Canon.Bridge.Proofs.QuantumLie.Datum
import Canon.Lemmas.FurtherNotions.MathlibLinks.ReductiveRootDatum
import Canon.Lemmas.QuantumGroup.ReductiveLieAlgebraSerre
import Canon.Published5.GroupRootDatum

/-!
# The root datum of a reductive group, as defined and as used in the proofs

`Published5.IsRootDatumOf` says that a root datum and a form on its weights are those of a reductive
group with a maximal torus and an invariant form. The proofs about the quantum group and the
Drinfeld category of a group use `Bridge.FormalRep.IsGroupMatch`, a list of the properties that they
need. The two notions agree as follows.

* The root datum of a reductive group is a match in the sense of the proofs: the homomorphism from
  Serre's Lie algebra is the one given by the Chevalley generators.
* A match whose weights are all the characters of the torus comes from the root datum of the group,
  with the same simple roots, simple coroots and Chevalley generators. The notion of the proofs
  allows fewer weights, and any symmetrisers of the Cartan matrix.

## Main results

* `Links5.isGroupMatch_of_isRootDatumOf`
* `Links5.exists_isRootDatumOf`
-/

noncomputable section

open LinearAlgebraicGroup QuantumGroup Bridge.FormalRep Lie.SplitReductive

open scoped TensorProduct

open Canon.SerreAlgebra (genE genF genH IsSerreFamily)

namespace Links5

attribute [local instance 100] LieRing.ofAssociativeRing

section Sum

variable {I : Type*} [DecidableEq I] {A : Matrix I I ℤ} {g : Type*} [LieRing g] [LieAlgebra ℂ g]
  (Ψ : Matrix.ToLieAlgebra ℂ A →ₗ⁅ℂ⁆ g) {H : Submodule ℂ g}

/-- The image of Serre's Lie algebra and a commutative subspace that normalises it span a Lie
subalgebra. -/
theorem lie_mem_range_sup (hH : ∀ x ∈ H, ∀ y ∈ H, ⁅x, y⁆ = 0)
    (hE : ∀ x ∈ H, ∀ i, ⁅x, Ψ (genE ℂ A i)⁆ ∈ Ψ.range)
    (hF : ∀ x ∈ H, ∀ i, ⁅x, Ψ (genF ℂ A i)⁆ ∈ Ψ.range) {x y : g}
    (hx : x ∈ Ψ.range.toSubmodule ⊔ H) (hy : y ∈ Ψ.range.toSubmodule ⊔ H) :
    ⁅x, y⁆ ∈ Ψ.range.toSubmodule ⊔ H := by
  have hN : ∀ x ∈ H, ∀ a, ⁅x, Ψ a⁆ ∈ Ψ.range := fun x hx a => by
    let S : LieSubalgebra ℂ (Matrix.ToLieAlgebra ℂ A) :=
      { Ψ.range.toSubmodule.comap ((LieAlgebra.ad ℂ g x).comp (Ψ : _ →ₗ[ℂ] g)) with
        lie_mem' := fun {a b} ha hb => by
          have ha' : ⁅x, Ψ a⁆ ∈ Ψ.range := ha
          have hb' : ⁅x, Ψ b⁆ ∈ Ψ.range := hb
          change ⁅x, Ψ ⁅a, b⁆⁆ ∈ Ψ.range
          rw [LieHom.map_lie, leibniz_lie]
          exact add_mem (Ψ.range.lie_mem ha' (Ψ.mem_range_self b))
            (Ψ.range.lie_mem (Ψ.mem_range_self a) hb') }
    exact Canon.SerreAlgebra.eq_top_of_genE_genF_mem A S (hE x hx) (hF x hx) a
  obtain ⟨_, ⟨a, rfl⟩, u, hu, rfl⟩ := Submodule.mem_sup.1 hx
  obtain ⟨_, ⟨b, rfl⟩, v, hv, rfl⟩ := Submodule.mem_sup.1 hy
  refine Submodule.mem_sup_left ?_
  change ⁅Ψ a + u, Ψ b + v⁆ ∈ Ψ.range
  rw [add_lie, lie_add, lie_add, hH u hu v hv, add_zero, ← lie_skew (Ψ a) v]
  exact add_mem (add_mem (Ψ.range.lie_mem (Ψ.mem_range_self a) (Ψ.mem_range_self b))
    (neg_mem (hN v hv a))) (hN u hu b)

end Sum

section Serre

variable {I : Type} [Fintype I] [DecidableEq I] {Λ : Type} [AddCommGroup Λ] [Module.Free ℤ Λ]
  [Module.Finite ℤ Λ] (D : ReductiveDatum I Λ)

/-- The root datum of the proofs. -/
abbrev proofDatum : Canon.RootDatum D.cartan.toOther Λ :=
  D.cartan.rootDatum D.root D.coroot D.coroot_root

omit [DecidableEq I] in
/-- The Chevalley generators satisfy Serre's relations. -/
theorem isSerreFamily_generators : IsSerreFamily (Matrix.of D.cartan.toOther.a) (D.lieAlgebra ℂ)
    (fun i => ReductiveDatum.lieAlgebra.h D ℂ (D.coroot i)) (ReductiveDatum.lieAlgebra.e D ℂ)
    (ReductiveDatum.lieAlgebra.f D ℂ) where
  lie_H_H i j := ReductiveDatum.lieAlgebra.lie_h_h D ℂ _ _
  lie_E_F_self i := ReductiveDatum.lieAlgebra.lie_e_f D ℂ i
  lie_E_F_ne i j hij := ReductiveDatum.lieAlgebra.lie_e_f_of_ne D ℂ hij
  lie_H_E i j := by
    rw [ReductiveDatum.lieAlgebra.lie_h_e, D.coroot_root, Int.cast_smul_eq_zsmul]
    rfl
  lie_H_F i j := by
    rw [ReductiveDatum.lieAlgebra.lie_h_f, D.coroot_root, Int.cast_smul_eq_zsmul]
    rfl
  serre_E i j := by
    rcases eq_or_ne i j with rfl | hij
    · rw [lie_self]
      exact Function.iterate_fixed (lie_zero _) _
    have h := ReductiveDatum.lieAlgebra.serre_e D ℂ hij
    rw [ReductiveDatum.lieAlgebra.serreExp_eq _ hij, pow_succ, Module.End.mul_apply,
      Module.End.pow_apply] at h
    exact h
  serre_F i j := by
    rcases eq_or_ne i j with rfl | hij
    · rw [lie_self]
      exact Function.iterate_fixed (lie_zero _) _
    have h := ReductiveDatum.lieAlgebra.serre_f D ℂ hij
    rw [ReductiveDatum.lieAlgebra.serreExp_eq _ hij, pow_succ, Module.End.mul_apply,
      Module.End.pow_apply] at h
    exact h

/-- Serre's Lie algebra of the Cartan matrix maps to the Lie algebra of the root datum. -/
def serreHom : D.cartan.toOther.lieAlgebra ℂ →ₗ⁅ℂ⁆ D.lieAlgebra ℂ :=
  Canon.SerreAlgebra.lift (k := ℂ) (isSerreFamily_generators D)

variable {D} {A : Matrix I I ℤ} {σ : Matrix.ToLieAlgebra ℂ A →ₗ⁅ℂ⁆ D.lieAlgebra ℂ}

/-- The Lie algebra of a root datum is the sum of the image of Serre's Lie algebra and of the span
of the coweights. -/
theorem mem_range_sup_span_h
    (hE : ∀ i, σ (genE ℂ A i) = ReductiveDatum.lieAlgebra.e D ℂ i)
    (hF : ∀ i, σ (genF ℂ A i) = ReductiveDatum.lieAlgebra.f D ℂ i) (x : D.lieAlgebra ℂ) :
    x ∈ σ.range.toSubmodule ⊔ Submodule.span ℂ (Set.range (ReductiveDatum.lieAlgebra.h D ℂ)) := by
  have hlie : ∀ {x y}, x ∈ σ.range.toSubmodule ⊔ Submodule.span ℂ
      (Set.range (ReductiveDatum.lieAlgebra.h D ℂ)) → y ∈ σ.range.toSubmodule ⊔ Submodule.span ℂ
      (Set.range (ReductiveDatum.lieAlgebra.h D ℂ)) → ⁅x, y⁆ ∈ σ.range.toSubmodule ⊔
      Submodule.span ℂ (Set.range (ReductiveDatum.lieAlgebra.h D ℂ)) := by
    refine lie_mem_range_sup σ (fun x hx y hy => ?_) (fun x hx i => ?_) fun x hx i => ?_
    · induction hx, hy using Submodule.span_induction₂ with
      | mem_mem x y hx hy =>
        obtain ⟨μ, rfl⟩ := hx
        obtain ⟨ν, rfl⟩ := hy
        exact ReductiveDatum.lieAlgebra.lie_h_h D ℂ μ ν
      | zero_left => exact zero_lie _
      | zero_right => exact lie_zero _
      | add_left x y z _ _ _ hx hy => rw [add_lie, hx, hy, add_zero]
      | add_right x y z _ _ _ hx hy => rw [lie_add, hx, hy, add_zero]
      | smul_left c x y _ _ h => rw [smul_lie, h, smul_zero]
      | smul_right c x y _ _ h => rw [lie_smul, h, smul_zero]
    · induction hx using Submodule.span_induction with
      | mem x hx =>
        obtain ⟨μ, rfl⟩ := hx
        exact ⟨(μ (D.root i) : ℂ) • genE ℂ A i, by
          rw [LieHom.coe_toLinearMap, map_smul, hE, ReductiveDatum.lieAlgebra.lie_h_e]⟩
      | zero => rw [zero_lie]; exact zero_mem _
      | add x y _ _ hx hy => rw [add_lie]; exact add_mem hx hy
      | smul c x _ h => rw [smul_lie]; exact σ.range.smul_mem c h
    · induction hx using Submodule.span_induction with
      | mem x hx =>
        obtain ⟨μ, rfl⟩ := hx
        exact ⟨-((μ (D.root i) : ℂ) • genF ℂ A i), by
          rw [LieHom.coe_toLinearMap, map_neg, map_smul, hF, ReductiveDatum.lieAlgebra.lie_h_f]⟩
      | zero => rw [zero_lie]; exact zero_mem _
      | add x y _ _ hx hy => rw [add_lie]; exact add_mem hx hy
      | smul c x _ h => rw [smul_lie]; exact σ.range.smul_mem c h
  let K : LieSubalgebra ℂ (D.lieAlgebra ℂ) :=
    { σ.range.toSubmodule ⊔ Submodule.span ℂ (Set.range (ReductiveDatum.lieAlgebra.h D ℂ)) with
      lie_mem' := hlie }
  exact ReductiveDatum.lieAlgebra.mem_of_generators D ℂ K
    (fun μ => Submodule.mem_sup_right (Submodule.subset_span ⟨μ, rfl⟩))
    (fun i => Submodule.mem_sup_left ⟨_, hE i⟩) (fun i => Submodule.mem_sup_left ⟨_, hF i⟩) x

end Serre

section Torus

variable {Λ : Type} [AddCommGroup Λ] [Module.Free ℤ Λ] [Module.Finite ℤ Λ] {M : Type*}
  [AddCommGroup M] [Module ℂ M]

/-- Vectors with prescribed integer values on a spanning lattice of linear forms span. -/
theorem mem_span_of_coweights {d : Λ →+ Module.Dual ℂ M}
    (hd : Submodule.span ℂ (Set.range d) = ⊤) {t : (Λ →+ ℤ) → M}
    (ht : ∀ μ x, d x (t μ) = μ x) (v : M) : v ∈ Submodule.span ℂ (Set.range t) := by
  let B := Module.Free.chooseBasis ℤ Λ
  have e : v = ∑ j, d (B j) v • t (B.coord j).toAddMonoidHom := by
    rw [← sub_eq_zero]
    refine (Module.forall_dual_apply_eq_zero_iff ℂ _).1 fun l => ?_
    have hl : l ∈ Submodule.span ℂ (Set.range d) := by rw [hd]; trivial
    induction hl using Submodule.span_induction with
    | mem l hl =>
      obtain ⟨x, rfl⟩ := hl
      have hx : d x v = ∑ j, (B.repr x j : ℂ) * d (B j) v := by
        conv_lhs => rw [← B.sum_repr x, map_sum, LinearMap.sum_apply]
        exact Finset.sum_congr rfl fun j _ => by
          rw [map_zsmul, LinearMap.smul_apply, zsmul_eq_mul]
      rw [map_sub, hx, map_sum, sub_eq_zero]
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [map_smul, ht, smul_eq_mul, mul_comm]
      rfl
    | zero => rfl
    | add a b _ _ ha hb => rw [LinearMap.add_apply, ha, hb, add_zero]
    | smul c a _ ha => rw [LinearMap.smul_apply, ha, smul_zero]
  rw [e]
  exact Submodule.sum_mem _ fun j _ =>
    Submodule.smul_mem _ _ (Submodule.subset_span (Set.mem_range_self _))

omit [Module.Free ℤ Λ] [Module.Finite ℤ Λ] in
/-- Vectors on which spanning linear forms agree are equal. -/
theorem eq_of_weights {d : Λ →+ Module.Dual ℂ M} (hd : Submodule.span ℂ (Set.range d) = ⊤) {x y : M}
    (h : ∀ l, d l x = d l y) : x = y := by
  refine sub_eq_zero.1 ((Module.forall_dual_apply_eq_zero_iff ℂ _).1 fun l => ?_)
  have e : Module.Dual.eval ℂ M (x - y) = 0 := LinearMap.ext_on hd fun _ ⟨l, hl⟩ => by
    rw [← hl, Module.Dual.eval_apply, map_sub, h, sub_self]
    rfl
  exact LinearMap.congr_fun e l

omit [Module.Finite ℤ Λ] in
/-- Weights with dual coweights are different linear forms. -/
theorem injective_of_coweights {d : Λ →+ Module.Dual ℂ M} {t : (Λ →+ ℤ) → M}
    (ht : ∀ μ x, d x (t μ) = μ x) : Function.Injective d := by
  refine (injective_iff_map_eq_zero d).2 fun x hx => ?_
  refine (Module.Free.chooseBasis ℤ Λ).forall_coord_eq_zero_iff.1 fun j => ?_
  have := ht ((Module.Free.chooseBasis ℤ Λ).coord j).toAddMonoidHom x
  rw [hx, LinearMap.zero_apply] at this
  exact_mod_cast this.symm

omit [Module.Finite ℤ Λ] in
/-- Weights with dual coweights are independent over the complex numbers. -/
theorem injective_liftBaseChange_of_coweights {d : Λ →+ Module.Dual ℂ M} {t : (Λ →+ ℤ) → M}
    (ht : ∀ μ x, d x (t μ) = μ x) : Function.Injective (d.toIntLinearMap.liftBaseChange ℂ) := by
  refine (injective_iff_map_eq_zero _).2 fun z hz => ?_
  let B := Module.Free.chooseBasis ℤ Λ
  let C := Algebra.TensorProduct.basis ℂ B
  refine C.ext_elem fun j => ?_
  have e : ∀ z, d.toIntLinearMap.liftBaseChange ℂ z (t (B.coord j).toAddMonoidHom) =
      C.coord j z := fun z => by
    induction z using TensorProduct.induction_on with
    | zero => simp
    | tmul c x => simp [C, ht]
    | add a b ha hb => rw [map_add, LinearMap.add_apply, ha, hb, map_add]
  rw [map_zero, Finsupp.zero_apply, ← Module.Basis.coord_apply, ← e, hz, LinearMap.zero_apply]

/-- A form on a lattice as a bilinear map. -/
def latticeBilin (b : Λ →+ Λ →+ ℂ) : Λ →ₗ[ℤ] Λ →ₗ[ℤ] ℂ :=
  LinearMap.mk₂ ℤ (fun x y => b x y) (fun x x' y => by simp) (fun c x y => by simp)
    (fun x y y' => by simp) fun c x y => by simp

end Torus

section Match

variable {n : Type} [Fintype n] [DecidableEq n] {I : Type} [Fintype I] [DecidableEq I] {Λ : Type}
  [AddCommGroup Λ] [Module.Free ℤ Λ] [Module.Finite ℤ Λ] {G T : Subgroup (GL n ℂ)}
  {κ : LinearMap.BilinForm ℂ (lieAlgebra G)} {D : ReductiveDatum I Λ}
  {d : Λ →+ Module.Dual ℂ (lieSubalgebra G T)} {φ : D.lieAlgebra ℂ →ₗ⁅ℂ⁆ lieAlgebra G}
  {b : Λ →+ Λ →+ ℂ}

omit [Fintype I] [DecidableEq I] [Module.Free ℤ Λ] [Module.Finite ℤ Λ] in
/-- A vector that spanning elements of the torus scale by a linear form is a root vector. -/
theorem lie_eq_of_coweights {t : (Λ →+ ℤ) → lieSubalgebra G T}
    (ht : ∀ x, x ∈ Submodule.span ℂ (Set.range t)) {A : lieAlgebra G}
    {β : Module.Dual ℂ (lieSubalgebra G T)}
    (h : ∀ μ, ⁅(t μ : lieAlgebra G), A⁆ = β (t μ) • A) (x : lieSubalgebra G T) :
    ⁅(x : lieAlgebra G), A⁆ = β x • A := by
  induction ht x using Submodule.span_induction with
  | mem x hx =>
    obtain ⟨μ, rfl⟩ := hx
    exact h μ
  | zero => simp
  | add a b _ _ ha hb =>
    rw [map_add, add_smul, ← ha, ← hb, ← add_lie]
    rfl
  | smul c a _ ha =>
    rw [map_smul, smul_assoc, ← ha, ← smul_lie]
    rfl

omit [DecidableEq I] in
/-- A combination of coweights is determined by its image, which is in the Lie algebra of the
torus. -/
theorem exists_coweight_sum {t : (Λ →+ ℤ) → lieSubalgebra G T}
    (ht : ∀ μ, φ (ReductiveDatum.lieAlgebra.h D ℂ μ) = t μ) (htd : ∀ μ x, d x (t μ) = μ x)
    {y : D.lieAlgebra ℂ}
    (hy : y ∈ Submodule.span ℂ (Set.range (ReductiveDatum.lieAlgebra.h D ℂ))) :
    ∃ v : lieSubalgebra G T, φ y = v ∧ y = ∑ j, d (Module.Free.chooseBasis ℤ Λ j) v •
      ReductiveDatum.lieAlgebra.h D ℂ ((Module.Free.chooseBasis ℤ Λ).coord j).toAddMonoidHom := by
  induction hy using Submodule.span_induction with
  | mem y hy =>
    obtain ⟨μ, rfl⟩ := hy
    refine ⟨t μ, ht μ, ?_⟩
    simp_rw [htd, ← ReductiveDatum.lieAlgebra.h_zsmul, ← ReductiveDatum.lieAlgebra.hHom_apply]
    rw [← map_sum]
    refine congrArg _ (AddMonoidHom.ext fun x => ?_)
    conv_lhs => rw [← (Module.Free.chooseBasis ℤ Λ).sum_repr x, map_sum]
    rw [AddMonoidHom.finsetSum_apply]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [map_zsmul, smul_eq_mul, mul_comm]
    rfl
  | zero => exact ⟨0, map_zero φ, by simp⟩
  | add x y _ _ hx hy =>
    obtain ⟨v, hv, ex⟩ := hx
    obtain ⟨w, hw, ey⟩ := hy
    refine ⟨v + w, by rw [map_add, hv, hw]; rfl, ?_⟩
    conv_lhs => rw [ex, ey, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun j _ => by rw [map_add, add_smul]
  | smul c x _ h =>
    obtain ⟨v, hv, ex⟩ := h
    refine ⟨c • v, by rw [map_smul, hv]; rfl, ?_⟩
    conv_lhs => rw [ex, Finset.smul_sum]
    exact Finset.sum_congr rfl fun j _ => by rw [map_smul, smul_assoc]

/-- **The root datum of a reductive group is one in the sense of the proofs.** -/
theorem isGroupMatch_of_isRootDatumOf (h : Published5.IsRootDatumOf G T κ D d φ b)
    (hG : IsReductive G) (hT : IsMaximalTorus G T) (hnd : κ.Nondegenerate) (hsym : κ.IsSymm)
    (hinv : κ.lieInvariant (lieAlgebra G)) :
    IsGroupMatch G T κ (proofDatum D) (latticeBilin b) d (φ.comp (serreHom D)) := by
  have hΨ := Canon.SerreAlgebra.lift_gen (k := ℂ) (isSerreFamily_generators D)
  have hE : ∀ i, φ.comp (serreHom D) (genE ℂ (Matrix.of D.cartan.toOther.a) i) =
      φ (ReductiveDatum.lieAlgebra.e D ℂ i) := fun i => congrArg φ (hΨ i).2.1
  have hF : ∀ i, φ.comp (serreHom D) (genF ℂ (Matrix.of D.cartan.toOther.a) i) =
      φ (ReductiveDatum.lieAlgebra.f D ℂ i) := fun i => congrArg φ (hΨ i).2.2
  have S := hT.isDatum hG hnd hsym hinv
  obtain ⟨P, hP⟩ := hT.1.2.2
  have hspan : Submodule.span ℂ (Set.range d) = ⊤ := by
    rw [← span_characterLattice G hP hT.1.1, ← h.range_weight, AddMonoidHom.coe_range]
  choose t ht htd using h.apply_h
  have hmem := mem_span_of_coweights hspan htd
  have hH : ∀ i, φ.comp (serreHom D) (genH ℂ (Matrix.of D.cartan.toOther.a) i) =
      t (D.coroot i) := fun i => (congrArg φ (hΨ i).1).trans (ht _)
  have hlE : ∀ (i : I) (x : lieSubalgebra G T),
      ⁅(x : lieAlgebra G), φ (ReductiveDatum.lieAlgebra.e D ℂ i)⁆ =
        d (D.root i) x • φ (ReductiveDatum.lieAlgebra.e D ℂ i) := fun i x =>
    lie_eq_of_coweights hmem (fun μ => by
      rw [← ht, ← LieHom.map_lie, ReductiveDatum.lieAlgebra.lie_h_e, map_smul, htd]) x
  have hlF : ∀ (i : I) (x : lieSubalgebra G T),
      ⁅(x : lieAlgebra G), φ (ReductiveDatum.lieAlgebra.f D ℂ i)⁆ =
        -d (D.root i) x • φ (ReductiveDatum.lieAlgebra.f D ℂ i) := fun i x =>
    lie_eq_of_coweights hmem (β := -d (D.root i)) (fun μ => by
      rw [← ht, ← LieHom.map_lie, ReductiveDatum.lieAlgebra.lie_h_f, map_neg, map_smul,
        LinearMap.neg_apply, htd, neg_smul]) x
  refine
    { reductive := ⟨D.cartan.isFiniteType_toOther D.isFiniteType, inferInstance, inferInstance⟩
      injective := injective_of_coweights htd
      span_range := hspan
      genH_mem := fun i => by rw [hH]; exact (t _).2
      apply_genH := fun i l => (congrArg (d l) (Subtype.ext (hH i))).trans (htd _ l)
      lie_genE := fun i x => by rw [hE]; exact hlE i x
      lie_genF := fun i x => by rw [hF, hlF, neg_smul]; rfl
      abelian := S.abelian
      exists_add := fun A => ?_
      bijective := ?_
      bijective_torus := S.bijective_restrict
      symm := hsym
      invariant := hinv
      form := h.form_apply
      form_reflection := fun i x y => ?_
      form_injective := ?_ }
  · obtain ⟨x, rfl⟩ := h.bijective.2 A
    obtain ⟨_, ⟨a, rfl⟩, y, hy, rfl⟩ :=
      Submodule.mem_sup.1 (mem_range_sup_span_h (fun i => (hΨ i).2.1) (fun i => (hΨ i).2.2) x)
    obtain ⟨v, hv, -⟩ := exists_coweight_sum ht htd hy
    exact ⟨a, v, by rw [← hv, map_add]; rfl⟩
  · have hi : Function.Injective κ :=
      (injective_iff_map_eq_zero κ).2 fun x hx => hnd.1 x fun y => by simp [hx]
    exact ⟨hi, (LinearMap.injective_iff_surjective_of_finrank_eq_finrank
      Subspace.dual_finrank_eq.symm).1 hi⟩
  · have hb : ∀ x y, latticeBilin b x y = (lieSubalgebra G T).dualForm κ (d x) (d y) :=
      h.form_apply
    have he : t (D.coroot i) =
        κ (φ (ReductiveDatum.lieAlgebra.e D ℂ i)) (φ (ReductiveDatum.lieAlgebra.f D ℂ i)) •
          S.dualVec (d (D.root i)) := Subtype.ext <| by
      refine Eq.trans ?_ (S.lie_eq (mem_rootVectors.2 (hlE i)) (mem_rootVectors.2 (hlF i)))
      rw [← LieHom.map_lie, ReductiveDatum.lieAlgebra.lie_e_f, ht]
    have hL : ∀ y, κ (φ (ReductiveDatum.lieAlgebra.e D ℂ i))
        (φ (ReductiveDatum.lieAlgebra.f D ℂ i)) * latticeBilin b (D.root i) y =
          1 * (D.coroot i y : ℂ) := fun y => by
      rw [one_mul, ← htd, he, map_smul, smul_eq_mul, ← S.dualForm_eq, S.dualForm_comm, hb]
    have hr : D.coroot i (D.root i) = 2 := by rw [D.coroot_root, D.cartan.cartan_diag]
    rw [Canon.RootDatum.reflection_apply, Canon.RootDatum.reflection_apply]
    refine apply_reflection_eq (c := (D.coroot i).toIntLinearMap) _ (fun y => ?_) (fun h0 => ?_)
      hL hr x y
    · rw [hb, hb, S.dualForm_comm]
    · have := hL (D.root i)
      rw [h0, hr] at this
      norm_num at this
  · have hb : ∀ z m, (latticeBilin b).liftBaseChange ℂ z m =
        (lieSubalgebra G T).dualForm κ (d.toIntLinearMap.liftBaseChange ℂ z) (d m) :=
      fun z m => by
      induction z using TensorProduct.induction_on with
      | zero => simp
      | tmul c l => simp [latticeBilin, h.form_apply]
      | add a b ha hb => simp [map_add, ha, hb]
    refine (injective_iff_map_eq_zero _).2 fun z hz =>
      (injective_iff_map_eq_zero _).1 (injective_liftBaseChange_of_coweights htd) z ?_
    have h0 : (lieSubalgebra G T).dualForm κ (d.toIntLinearMap.liftBaseChange ℂ z) = 0 :=
      LinearMap.ext_on hspan fun _ ⟨m, hm⟩ => by rw [← hm, ← hb, hz]; rfl
    refine LinearMap.ext fun x => ?_
    obtain ⟨l, rfl⟩ : ∃ l, S.dualVec l = x :=
      (LinearEquiv.ofBijective _ S.bijective_restrict).symm.surjective x
    rw [← S.dualForm_eq, h0]
    rfl

end Match

section Converse

variable {n : Type} [Fintype n] [DecidableEq n] {I : Type} [Fintype I] {Λ : Type}
  [AddCommGroup Λ] [Module.Free ℤ Λ] [Module.Finite ℤ Λ]

/-- A root datum of finite type of the proofs has the simple roots and coroots of a reductive
datum. -/
theorem exists_reductiveDatum {C : Canon.CartanDatum I} (hC : C.IsFiniteType)
    (R : Canon.RootDatum C Λ) : ∃ D : ReductiveDatum I Λ, (∀ i j, D.cartan.cartan i j = C.a i j) ∧
      D.root = R.root ∧ ∀ i, D.coroot i = (R.coroot i).toAddMonoidHom := by
  let C₀ : QuantumGroup.CartanDatum I :=
    { cartan := Matrix.of C.a
      d := C.d
      cartan_diag := C.a_self
      cartan_nonpos := fun _ _ h => C.a_nonpos h
      d_pos := C.d_pos
      symm := C.symmetrizable }
  have h₀ : C₀.IsFiniteType := fun x hx => by
    have := hC.2 (Finsupp.equivFunOnFinite.symm x) fun h => hx <| by
      rw [← Finsupp.equivFunOnFinite.apply_symm_apply x, h]
      rfl
    rwa [show C = C₀.toOther from rfl, C₀.form_toOther_self] at this
  obtain ⟨C', h, hf, hn⟩ :=
    FurtherNotions.QuantumGroup.CartanDatum.IsFiniteType.exists_isNormalized h₀
  exact ⟨⟨C', hf, hn, R.root, fun i => (R.coroot i).toAddMonoidHom, fun i j => by
    rw [h]; exact R.coroot_root i j⟩, fun i j => by rw [h]; rfl, rfl, fun i => rfl⟩

variable [DecidableEq I] {G T : Subgroup (GL n ℂ)} {κ : LinearMap.BilinForm ℂ (lieAlgebra G)}
  {C : Canon.CartanDatum I} {R : Canon.RootDatum C Λ} {B : Λ →ₗ[ℤ] Λ →ₗ[ℤ] ℂ}
  {d : Λ →+ Module.Dual ℂ (lieSubalgebra G T)} {Ψ : C.lieAlgebra ℂ →ₗ⁅ℂ⁆ lieAlgebra G}

omit [Fintype I] [Module.Free ℤ Λ] [Module.Finite ℤ Λ] in
/-- Every coweight is an element of the Lie algebra of the torus. -/
theorem exists_coweights (h : IsGroupMatch G T κ R B d Ψ) :
    ∃ t : (Λ →+ ℤ) → lieSubalgebra G T, ∀ μ x, d x (t μ) = μ x := by
  have : FiniteDimensional ℂ (lieSubalgebra G T) :=
    inferInstanceAs (Module.Finite ℂ (lieSubalgebra G T).toSubmodule)
  let F := d.toIntLinearMap.liftBaseChange ℂ
  have hB : ∀ z m, B.liftBaseChange ℂ z m = (lieSubalgebra G T).dualForm κ (F z) (d m) :=
    fun z m => by
    induction z using TensorProduct.induction_on with
    | zero => simp
    | tmul c l => simp [F, h.form]
    | add a b ha hb => simp [map_add, ha, hb]
  have hF : Function.Bijective F := by
    refine ⟨(injective_iff_map_eq_zero _).2 fun z hz => ?_, LinearMap.range_eq_top.1 ?_⟩
    · refine (injective_iff_map_eq_zero _).1 h.form_injective z (LinearMap.ext fun m => ?_)
      rw [hB, hz, map_zero]
      rfl
    · rw [eq_top_iff, ← h.span_range, Submodule.span_le]
      rintro _ ⟨x, rfl⟩
      exact ⟨1 ⊗ₜ x, by simp [F]⟩
  refine ⟨fun μ => (Module.evalEquiv ℂ (lieSubalgebra G T)).symm
    ((((Int.castAddHom ℂ).comp μ).toIntLinearMap.liftBaseChange ℂ).comp
      ((LinearEquiv.ofBijective F hF).symm : _ →ₗ[ℂ] _)), fun μ x => ?_⟩
  have e : (LinearEquiv.ofBijective F hF).symm (d x) = 1 ⊗ₜ x := by
    rw [LinearEquiv.symm_apply_eq]
    simp [F]
  rw [← Module.Dual.eval_apply, ← Module.evalEquiv_toLinearMap]
  simp [e]

/-- **A root datum of the group in the sense of the proofs, whose weights are all the characters of
the torus, is the root datum of the group.** -/
theorem exists_isRootDatumOf (h : IsGroupMatch G T κ R B d Ψ)
    (hd : d.range = characterLattice G T) {b : Λ →+ Λ →+ ℂ} (hb : ∀ x y, b x y = B x y) :
    ∃ (D : ReductiveDatum I Λ) (φ : D.lieAlgebra ℂ →ₗ⁅ℂ⁆ lieAlgebra G),
      Published5.IsRootDatumOf G T κ D d φ b ∧ D.root = R.root ∧
        (∀ i, D.coroot i = (R.coroot i).toAddMonoidHom) ∧
        (∀ i, φ (ReductiveDatum.lieAlgebra.e D ℂ i) = Ψ (genE ℂ (Matrix.of C.a) i)) ∧
        ∀ i, φ (ReductiveDatum.lieAlgebra.f D ℂ i) = Ψ (genF ℂ (Matrix.of C.a) i) := by
  obtain ⟨D, ha, hr, hcr⟩ := exists_reductiveDatum h.reductive.finiteType R
  obtain ⟨t, ht⟩ := exists_coweights h
  have hgen := Canon.SerreAlgebra.isSerreFamily_gen (k := ℂ) (A := Matrix.of C.a)
  let t' : (Λ →+ ℤ) →+ lieAlgebra G := AddMonoidHom.mk' (fun μ => (t μ : lieAlgebra G))
    fun μ ν => congrArg Subtype.val (eq_of_weights (x := t (μ + ν)) (y := t μ + t ν) h.span_range
      fun l => by rw [map_add, ht, ht, ht, AddMonoidHom.add_apply, Int.cast_add])
  have hH : ∀ i, Ψ (genH ℂ (Matrix.of C.a) i) = t (D.coroot i) := fun i =>
    congrArg Subtype.val (eq_of_weights h.span_range (x := ⟨_, h.genH_mem i⟩) fun l => by
      rw [h.apply_genH, ht, hcr]
      rfl)
  let φ := ReductiveDatum.lieAlgebra.lift D t' (fun i => Ψ (genE ℂ (Matrix.of C.a) i))
    (fun i => Ψ (genF ℂ (Matrix.of C.a) i)) (fun μ ν => h.abelian _ _)
    (fun μ i => (h.lie_genE i (t μ)).trans (by rw [ht, hr]))
    (fun μ i => (h.lie_genF i (t μ)).trans (by rw [ht, hr]))
    (fun i => by
      rw [← LieHom.map_lie, hgen.lie_E_F_self, hH]
      rfl)
    (fun i j hij => by rw [← LieHom.map_lie, hgen.lie_E_F_ne i j hij, map_zero])
    (fun i j hij => by
      have := hgen.serre_E i j
      rw [← ReductiveDatum.map_ad_pow, ReductiveDatum.lieAlgebra.serreExp_eq _ hij, pow_succ,
        Module.End.mul_apply, Module.End.pow_apply, ha]
      exact (congrArg Ψ this).trans (map_zero Ψ))
    (fun i j hij => by
      have := hgen.serre_F i j
      rw [← ReductiveDatum.map_ad_pow, ReductiveDatum.lieAlgebra.serreExp_eq _ hij, pow_succ,
        Module.End.mul_apply, Module.End.pow_apply, ha]
      exact (congrArg Ψ this).trans (map_zero Ψ))
  have he : ∀ i, φ (ReductiveDatum.lieAlgebra.e D ℂ i) = Ψ (genE ℂ (Matrix.of C.a) i) :=
    ReductiveDatum.lieAlgebra.lift_e _ _ _ _ _ _ _ _ _ _
  have hf : ∀ i, φ (ReductiveDatum.lieAlgebra.f D ℂ i) = Ψ (genF ℂ (Matrix.of C.a) i) :=
    ReductiveDatum.lieAlgebra.lift_f _ _ _ _ _ _ _ _ _ _
  have hh : ∀ μ, φ (ReductiveDatum.lieAlgebra.h D ℂ μ) = t μ :=
    ReductiveDatum.lieAlgebra.lift_h _ _ _ _ _ _ _ _ _ _
  refine ⟨D, φ,
    { range_weight := hd
      bijective := ?_
      apply_h := fun μ => ⟨t μ, hh μ, ht μ⟩
      form_apply := fun x y => (hb x y).trans (h.form x y) }, hr, hcr, he, hf⟩
  have hfam : IsSerreFamily (Matrix.of C.a) (D.lieAlgebra ℂ)
      (fun i => ReductiveDatum.lieAlgebra.h D ℂ (D.coroot i)) (ReductiveDatum.lieAlgebra.e D ℂ)
      (ReductiveDatum.lieAlgebra.f D ℂ) := by
    rw [show Matrix.of C.a = Matrix.of D.cartan.toOther.a from
      Matrix.ext fun i j => (ha i j).symm]
    exact isSerreFamily_generators D
  let σ := Canon.SerreAlgebra.lift (k := ℂ) hfam
  have hσ := Canon.SerreAlgebra.lift_gen (k := ℂ) hfam
  let K : LieSubalgebra ℂ (C.lieAlgebra ℂ) :=
    { LinearMap.eqLocus (φ.comp σ : C.lieAlgebra ℂ →ₗ[ℂ] lieAlgebra G)
        (Ψ : C.lieAlgebra ℂ →ₗ[ℂ] lieAlgebra G) with
      lie_mem' := fun {a b} ha hb => by
        have ha' : φ (σ a) = Ψ a := ha
        have hb' : φ (σ b) = Ψ b := hb
        change φ (σ ⁅a, b⁆) = Ψ ⁅a, b⁆
        rw [LieHom.map_lie, LieHom.map_lie, LieHom.map_lie, ha', hb'] }
  have hφσ : ∀ a, φ (σ a) = Ψ a := Canon.SerreAlgebra.eq_top_of_genE_genF_mem (Matrix.of C.a) K
    (fun i => (congrArg φ (hσ i).2.1).trans (he i))
    fun i => (congrArg φ (hσ i).2.2).trans (hf i)
  refine ⟨(injective_iff_map_eq_zero φ).2 fun x hx => ?_, fun A => ?_⟩
  · obtain ⟨_, ⟨a, rfl⟩, y, hy, rfl⟩ :=
      Submodule.mem_sup.1 (mem_range_sup_span_h (fun i => (hσ i).2.1) (fun i => (hσ i).2.2) x)
    obtain ⟨v, hv, -⟩ := exists_coweight_sum hh ht hy
    have hav : Ψ a = -v := eq_neg_of_add_eq_zero_left <| by
      rw [← hx, map_add, ← hv, ← hφσ]
      rfl
    have hspan := Canon.SerreAlgebra.mem_span_genH_of_lie_eq_zero h.reductive.finiteType
      fun i => (injective_iff_map_eq_zero Ψ).1 h.injective_hom _
        (h.map_lie_genH_eq_zero (hav ▸ neg_mem v.2) i)
    have hmem : σ a + y ∈ Submodule.span ℂ (Set.range (ReductiveDatum.lieAlgebra.h D ℂ)) := by
      refine add_mem ?_ hy
      have hle : Submodule.span ℂ (Set.range (genH ℂ (Matrix.of C.a))) ≤ (Submodule.span ℂ
          (Set.range (ReductiveDatum.lieAlgebra.h D ℂ))).comap (σ : _ →ₗ[ℂ] D.lieAlgebra ℂ) :=
        Submodule.span_le.2 <| by
          rintro _ ⟨i, rfl⟩
          exact Submodule.subset_span ⟨D.coroot i, (hσ i).1.symm⟩
      exact hle hspan
    obtain ⟨w, hw, e⟩ := exists_coweight_sum hh ht hmem
    have hw0 : w = 0 := Subtype.ext (hw.symm.trans hx)
    refine e.trans (Finset.sum_eq_zero fun j _ => ?_)
    rw [hw0, map_zero, zero_smul]
  · obtain ⟨a, x, rfl⟩ := h.exists_add A
    refine φ.range.add_mem ⟨σ a, hφσ a⟩ ?_
    have hle : Submodule.span ℂ (Set.range t) ≤ φ.range.toSubmodule.comap
        ((lieSubalgebra G T).incl : lieSubalgebra G T →ₗ[ℂ] lieAlgebra G) :=
      Submodule.span_le.2 <| by
        rintro _ ⟨μ, rfl⟩
        exact ⟨_, hh μ⟩
    exact hle (mem_span_of_coweights h.span_range ht x)

end Converse

end Links5
