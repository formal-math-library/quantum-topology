import Canon.Other.Proofs.Lemmas.Algebra.Lie.CompleteReducibility
import Canon.Other.Proofs.Lemmas.QuantumGroup.DrinfeldCategory.LieAction
import Canon.Other.Proofs.Lemmas.QuantumGroup.Exchange.LeadingCoefficient
import Canon.Other.Proofs.Lemmas.QuantumGroup.Formal.ClassicalEnveloping
import Canon.Other.Proofs.Lemmas.QuantumGroup.Formal.ExtremalFamily
import Canon.Other.Proofs.Lemmas.QuantumGroup.HalfAlgebra.ParameterOne
import Canon.Other.Proofs.Lemmas.QuantumGroup.LongestWord

/-!
# Simple weight representations at parameter one

Over a field of characteristic zero a weight representation at the parameter one is a module of
Serre's Lie algebra, hence completely reducible, and in finite type a dominant weight has a simple
one with the properties `IsHighest`: the constant term of the lattice in the simple module of the
quantum group. So the leading coefficients of singular vectors are bijective at `q = 1` as well.

## Main definitions

* `Canon.WeightRepresentation.serreAction`: the action of Serre's Lie algebra.

## Main results

* `Canon.WeightRepresentation.exists_isHighest_one`
-/

noncomputable section

open Finsupp CategoryTheory

namespace Canon

attribute [local instance 100] LieRing.ofAssociativeRing

universe u

variable {I : Type} {D : CartanDatum I} {k : Type u} [Field k]

namespace SerreAlgebra

variable [DecidableEq I] [CharZero k] {M : Type*} [AddCommGroup M] [Module k M]
  [FiniteDimensional k M]

/-- An invariant subspace inside the span of the lowerings of a vector on which the `h i` are
scalars is zero unless it contains the vector. -/
theorem eq_bot_of_le_lowered (hD : D.IsFiniteType)
    (π : D.lieAlgebra k →ₗ⁅k⁆ Module.End k M) {v : M} {μ : I → k}
    (hμ : ∀ i, π (genH k (Matrix.of D.a) i) v = μ i • v) {N : Submodule k M}
    (hN : ∀ x, ∀ n ∈ N, π x n ∈ N)
    (hgen : ∀ S : Submodule k M, v ∈ S →
      (∀ i, ∀ x ∈ S, π (genF k (Matrix.of D.a) i) x ∈ S) → N ≤ S)
    (hv : v ∉ N) : N = ⊥ := by
  have := hD.1
  cases nonempty_fintype I
  have := finiteDimensional (k := k) hD
  have := isKilling (k := k) hD
  obtain ⟨c, hc⟩ := exists_vecMul_cartan (K := k) hD fun _ => 1
  set T : Module.End k M := π (∑ j, c j • genH k (Matrix.of D.a) j) with hT
  have hTv : T v = (∑ j, c j * μ j) • v := by
    simp [hT, LinearMap.sum_apply, hμ, smul_smul, Finset.sum_smul]
  set a := ∑ j, c j * μ j
  have hcomm : ∀ (i : I) (x : M), T (π (genF k (Matrix.of D.a) i) x) =
      π (genF k (Matrix.of D.a) i) (T x) - π (genF k (Matrix.of D.a) i) x := fun i x => by
    have hb : ⁅∑ j, c j • genH k (Matrix.of D.a) j, genF k (Matrix.of D.a) i⁆ =
        -genF k (Matrix.of D.a) i := by
      simp only [sum_lie, smul_lie, (isSerreFamily_gen (k := k) (A := Matrix.of D.a)).lie_H_F,
        Matrix.of_apply, ← Int.cast_smul_eq_zsmul k, smul_neg, smul_smul, Finset.sum_neg_distrib,
        ← Finset.sum_smul, hc i, one_smul]
    have h := LinearMap.congr_fun (π.map_lie (∑ j, c j • genH k (Matrix.of D.a) j)
      (genF k (Matrix.of D.a) i)) x
    rw [hb, map_neg] at h
    simp only [LinearMap.neg_apply, LieRing.of_associative_ring_bracket, LinearMap.sub_apply,
      Module.End.mul_apply, ← hT] at h
    rw [eq_sub_iff_add_eq'] at h
    rw [← h, sub_eq_add_neg]
  let R : Submodule k M := ⨆ (r : k) (_ : r ≠ a), T.eigenspace r
  have hle : N ≤ Submodule.span k {v} ⊔ R := by
    have hroot : ∀ m : ℕ, a - (m + 1 : ℕ) ≠ a := fun m =>
      mt sub_eq_self.1 (Nat.cast_ne_zero.2 m.succ_ne_zero)
    refine (hgen (Submodule.span k {v} ⊔ ⨆ m : ℕ, T.eigenspace (a - (m + 1 : ℕ)))
      (Submodule.mem_sup_left (Submodule.mem_span_singleton_self v)) fun i x hx => ?_).trans
        (sup_le_sup le_rfl (iSup_le fun m => le_iSup₂_of_le _ (hroot m) le_rfl))
    refine (sup_le (Submodule.span_le.2 ?_) (iSup_le fun m y hy => ?_) :
      Submodule.span k {v} ⊔ ⨆ m : ℕ, T.eigenspace (a - (m + 1 : ℕ)) ≤
        (Submodule.span k {v} ⊔ ⨆ m : ℕ, T.eigenspace (a - (m + 1 : ℕ))).comap
          (π (genF k (Matrix.of D.a) i))) hx
    · rw [Set.singleton_subset_iff, SetLike.mem_coe, Submodule.mem_comap]
      refine Submodule.mem_sup_right (Submodule.mem_iSup_of_mem 0 ?_)
      rw [Module.End.mem_eigenspace_iff, hcomm, hTv, map_smul]
      simp [sub_smul]
    · rw [Submodule.mem_comap]
      refine Submodule.mem_sup_right (Submodule.mem_iSup_of_mem (m + 1) ?_)
      rw [Module.End.mem_eigenspace_iff] at hy ⊢
      rw [hcomm, hy, map_smul]
      push_cast
      simp [sub_smul, add_smul]
      abel
  obtain ⟨C, hNC, hC⟩ := Whitehead.exists_isCompl_invariant π N hN
  obtain ⟨n, hn, c', hc', rfl⟩ := Submodule.mem_sup.1
    (hNC.sup_eq_top ▸ Submodule.mem_top : v ∈ N ⊔ C)
  have hTn : T n = a • n := by
    have h1 : T n - a • n = -(T c' - a • c') := by
      rw [map_add, smul_add] at hTv
      rw [neg_sub, sub_eq_sub_iff_add_eq_add, hTv, add_comm (a • c')]
    refine sub_eq_zero.1 ((Submodule.mem_bot k).1 (hNC.inf_eq_bot ▸
      ⟨sub_mem (hN _ _ hn) (N.smul_mem a hn), ?_⟩))
    rw [h1]
    exact neg_mem (sub_mem (hC _ _ hc') (C.smul_mem a hc'))
  obtain ⟨s, hs, r, hr, e⟩ := Submodule.mem_sup.1 (hle hn)
  obtain ⟨b, rfl⟩ := Submodule.mem_span_singleton.1 hs
  have hr0 : r = 0 := by
    refine (Submodule.mem_bot k).1 ((disjoint_iff_inf_le.1
      (T.eigenspaces_iSupIndep a)) ⟨?_, hr⟩)
    rw [← eq_sub_iff_add_eq'] at e
    rw [SetLike.mem_coe, Module.End.mem_eigenspace_iff, e, map_sub, map_smul, hTn, hTv, smul_sub,
      smul_comm]
  rw [hr0, add_zero] at e
  rcases eq_or_ne b 0 with rfl | hb
  · rw [zero_smul] at e
    subst e
    rw [zero_add] at hgen
    refine le_bot_iff.1 fun x hx => hNC.inf_eq_bot ▸ ⟨hx, hgen C hc' (fun i y hy => hC _ _ hy) hx⟩
  · refine absurd ?_ hv
    rw [← inv_smul_smul₀ hb (n + c'), e]
    exact N.smul_mem _ hn

end SerreAlgebra

namespace WeightRepresentation

open QuantumGroup RootDatum.TriangularModel SerreAlgebra

variable [DecidableEq I]

/-- The action of Serre's Lie algebra on a weight representation at parameter one over a field. -/
def serreAction (V : WeightRepresentation D.weightLattice (1 : kˣ)) :
    D.lieAlgebra k →ₗ⁅k⁆ Module.End k V.space :=
  SerreAlgebra.lift (isSerreFamily V)

/-- The values of the action on the generators. -/
theorem serreAction_gen (V : WeightRepresentation D.weightLattice (1 : kˣ)) (i : I) :
    serreAction V (genH k (Matrix.of D.a) i) = V.weightScalar (fun μ => (μ i : k)) ∧
      serreAction V (genE k (Matrix.of D.a) i) = V.E i ∧
        serreAction V (genF k (Matrix.of D.a) i) = V.F i :=
  SerreAlgebra.lift_gen (isSerreFamily V) i

/-- A subspace stable under the `E i` and `F i` is stable under the Lie algebra. -/
theorem serreAction_mem {M : Type*} [AddCommGroup M] [Module k M]
    (π : D.lieAlgebra k →ₗ⁅k⁆ Module.End k M) {N : Submodule k M}
    (hE : ∀ i, ∀ n ∈ N, π (genE k (Matrix.of D.a) i) n ∈ N)
    (hF : ∀ i, ∀ n ∈ N, π (genF k (Matrix.of D.a) i) n ∈ N) (x : D.lieAlgebra k) :
    ∀ n ∈ N, π x n ∈ N := by
  refine eq_top_of_genE_genF_mem _
    ({ carrier := {x | ∀ n ∈ N, π x n ∈ N}
       add_mem' := fun {a b} ha hb n hn => by simpa using add_mem (ha n hn) (hb n hn)
       zero_mem' := fun n _ => by simp
       smul_mem' := fun r a ha n hn => by simpa using N.smul_mem r (ha n hn)
       lie_mem' := fun {a b} ha hb n hn => by
         simpa [LieRing.of_associative_ring_bracket] using
           sub_mem (ha _ (hb n hn)) (hb _ (ha n hn)) } :
      LieSubalgebra k (D.lieAlgebra k)) hE hF x

section Field

variable {q : kˣ} (V : WeightRepresentation D.weightLattice q)

omit [DecidableEq I] in
/-- An element of degree `η` lowers weights by `η`. -/
theorem lower_mem {η : I →₀ ℤ} {y : Pos D q} (hy : y ∈ Pos.degreePart D q η) {μ : I → ℤ}
    {v : V.space} (hv : v ∈ V.weightSpace μ) :
    V.lower y v ∈ V.weightSpace (μ - D.weightLattice.rootHom η) := by
  induction hy using Submodule.span_induction with
  | mem x hx =>
    obtain ⟨w, rfl, rfl⟩ := hx
    induction w with
    | nil => simpa using hv
    | cons i w ih =>
      simpa [lower_theta, sub_sub, add_comm] using V.F_mem i _ _ ih
  | zero => simp
  | add a b _ _ ha hb => simpa using add_mem ha hb
  | smul c a _ ha => simpa using Submodule.smul_mem _ c ha

omit [DecidableEq I] in
/-- The component of weight `μ` of a lowered vector. -/
theorem weightProj_lower_mem (hD : D.IsFiniteType) {l : I → ℤ} {v : V.space}
    (hv : v ∈ V.weightSpace l) (y : Pos D q) (η : I →₀ ℤ) :
    V.weightProj (l - D.weightLattice.rootHom η) (V.lower y v) =
      V.lower (Pos.degreeProj D q η y) v := by
  refine LinearMap.congr_fun (Pos.linearMap_ext_degree
    (f := V.weightProj (l - D.weightLattice.rootHom η) ∘ₗ LinearMap.applyₗ v ∘ₗ
      V.lower.toLinearMap)
    (g := LinearMap.applyₗ v ∘ₗ V.lower.toLinearMap ∘ₗ Pos.degreeProj D q η) fun ν x hx => ?_) y
  have h := V.lower_mem hx hv
  rcases eq_or_ne ν η with rfl | hne
  · simp [Pos.degreeProj_of_mem hx, V.weightProj_self h]
  · simp [Pos.degreeProj_of_mem_ne hx hne,
      V.weightProj_ne (fun e => hne (hD.rootHom_injective (sub_right_injective e))) h]

end Field

variable [CharZero k]

omit [CharZero k] [DecidableEq I] in
/-- A scalar of the weight on a lowered vector is a lowering of it. -/
theorem exists_weightScalar_lower (c : (I → ℤ) → k) (l : I → ℤ) (y : Pos D (1 : kˣ)) :
    ∃ y', ∀ (V : WeightRepresentation D.weightLattice (1 : kˣ)), ∀ x ∈ V.weightSpace l,
      V.weightScalar c (V.lower y x) = V.lower y' x := by
  obtain ⟨s, hs⟩ := Pos.exists_sum_degreeProj y
  refine ⟨∑ η ∈ s, c (l - D.weightLattice.rootHom η) • Pos.degreeProj D (1 : kˣ) η y,
    fun V x hx => ?_⟩
  conv_lhs => rw [← hs]
  simp only [map_sum, map_smul, LinearMap.sum_apply, LinearMap.smul_apply]
  exact Finset.sum_congr rfl fun η _ =>
    V.weightScalar_apply _ (V.lower_mem (Pos.degreeProj_mem η y) hx)

omit [CharZero k] in
/-- An `E i` turns a lowering of a singular vector of weight `l` into another one, uniformly in
the representation. -/
theorem exists_E_lower (l : I → ℤ) (i : I) (y : Pos D (1 : kˣ)) :
    ∃ y', ∀ (V : WeightRepresentation D.weightLattice (1 : kˣ)), ∀ x ∈ V.weightSpace l,
      (∀ j, V.E j x = 0) → V.E i (V.lower y x) = V.lower y' x := by
  suffices key : ∀ y₀ : Pos D (1 : kˣ),
      (∀ i, ∃ y', ∀ (V : WeightRepresentation D.weightLattice (1 : kˣ)), ∀ x ∈ V.weightSpace l,
        (∀ j, V.E j x = 0) → V.E i (V.lower y₀ x) = V.lower y' x) →
      ∀ i, ∃ y', ∀ (V : WeightRepresentation D.weightLattice (1 : kˣ)), ∀ x ∈ V.weightSpace l,
        (∀ j, V.E j x = 0) → V.E i (V.lower (y * y₀) x) = V.lower y' x by
    simpa using key 1 (fun j => ⟨0, fun V x _ hE => by simpa using hE j⟩) i
  induction y using Pos.induction with
  | algebraMap r =>
    intro y₀ h i
    obtain ⟨y', hy'⟩ := h i
    exact ⟨r • y', fun V x hx hE => by simp [← Algebra.smul_def, hy' V x hx hE]⟩
  | mul a b ha hb =>
    intro y₀ h
    simpa only [mul_assoc] using ha _ (hb y₀ h)
  | add a b ha hb =>
    intro y₀ h i
    obtain ⟨y₁, h₁⟩ := ha y₀ h i
    obtain ⟨y₂, h₂⟩ := hb y₀ h i
    exact ⟨y₁ + y₂, fun V x hx hE => by
      simp only [add_mul, map_add, LinearMap.add_apply, h₁ V x hx hE, h₂ V x hx hE]⟩
  | theta j =>
    intro y₀ h i
    obtain ⟨y', hy'⟩ := h i
    rcases eq_or_ne i j with rfl | hne
    · obtain ⟨y'', hy''⟩ := exists_weightScalar_lower (k := k) (fun μ => (μ i : k)) l y₀
      refine ⟨theta D (1 : kˣ) i * y' + y'', fun V x hx hE => ?_⟩
      have e := LinearMap.congr_fun ((serreAction V).map_lie (genE k (Matrix.of D.a) i)
        (genF k (Matrix.of D.a) i)) (V.lower y₀ x)
      rw [(isSerreFamily_gen (k := k) (A := Matrix.of D.a)).lie_E_F_self, (serreAction_gen V i).1,
        (serreAction_gen V i).2.1, (serreAction_gen V i).2.2, hy'' V x hx] at e
      simp only [LieRing.of_associative_ring_bracket, LinearMap.sub_apply, Module.End.mul_apply,
        hy' V x hx hE] at e
      simp only [map_mul, map_add, Module.End.mul_apply, LinearMap.add_apply, lower_theta]
      rw [e]
      abel
    · refine ⟨theta D (1 : kˣ) j * y', fun V x hx hE => ?_⟩
      have e := LinearMap.congr_fun (V.E_F_ne i j hne) (V.lower y₀ x)
      simp only [Module.End.mul_apply] at e
      simp only [map_mul, Module.End.mul_apply, lower_theta, e, hy' V x hx hE]

variable {l : I → ℤ}

/-- A vector generating through the `F i`, killed by the `E i`, has the universal property. -/
theorem exists_hom_of_generated (hD : D.IsFiniteType)
    {L W : WeightRepresentation D.weightLattice (1 : kˣ)} {v : L.space} {x : W.space}
    (hv : v ∈ L.weightSpace l) (hE : ∀ i, L.E i v = 0) (hv0 : v ≠ 0)
    (hgen : ∀ z, ∃ y, L.lower y v = z) (hx : x ∈ W.weightSpace l) (hxE : ∀ i, W.E i x = 0) :
    ∃ f : L ⟶ W, f.toLinearMap v = x := by
  let π : D.lieAlgebra k →ₗ⁅k⁆ Module.End k (L.space × W.space) :=
    (LinearMap.prodMapAlgHom k L.space W.space).toLieHom.comp
      ((serreAction L).prod (serreAction W))
  have hπ : ∀ z p, π z p = (serreAction L z p.1, serreAction W z p.2) := fun _ _ => rfl
  let Φ : Pos D (1 : kˣ) →ₗ[k] L.space × W.space :=
    (LinearMap.applyₗ v ∘ₗ L.lower.toLinearMap).prod (LinearMap.applyₗ x ∘ₗ W.lower.toLinearMap)
  have hΦ : ∀ y, Φ y = (L.lower y v, W.lower y x) := fun _ => rfl
  set N := LinearMap.range Φ ⊓ LinearMap.ker (LinearMap.fst k L.space W.space) with hN
  have hker : ∀ y, L.lower y v = 0 → W.lower y x = 0 := by
    intro y hy
    suffices h : N = ⊥ by
      have : Φ y ∈ N := ⟨⟨y, rfl⟩, by simp [hΦ, hy]⟩
      rw [h, Submodule.mem_bot, hΦ, Prod.mk_eq_zero] at this
      exact this.2
    refine SerreAlgebra.eq_bot_of_le_lowered hD π (v := (v, x)) (μ := fun i => (l i : k))
      (fun i => by
        simp [hπ, (serreAction_gen L i).1, (serreAction_gen W i).1, L.weightScalar_apply _ hv,
          W.weightScalar_apply _ hx])
      (serreAction_mem π (fun i n hn => ?_) fun i n hn => ?_) (fun S hvS hS => ?_) ?_
    · obtain ⟨⟨y, rfl⟩, h0⟩ := hn
      obtain ⟨y', hy'⟩ := exists_E_lower (k := k) l i y
      refine ⟨⟨y', ?_⟩, ?_⟩
      · rw [hπ, (serreAction_gen L i).2.1, (serreAction_gen W i).2.1, hΦ, hΦ, hy' L v hv hE,
          hy' W x hx hxE]
      · simp only [SetLike.mem_coe, LinearMap.mem_ker, LinearMap.fst_apply] at h0 ⊢
        rw [hπ, (serreAction_gen L i).2.1, h0, map_zero]
    · obtain ⟨⟨y, rfl⟩, h0⟩ := hn
      refine ⟨⟨theta D (1 : kˣ) i * y, ?_⟩, ?_⟩
      · rw [hπ, (serreAction_gen L i).2.2, (serreAction_gen W i).2.2, hΦ, hΦ]
        simp [lower_theta]
      · simp only [SetLike.mem_coe, LinearMap.mem_ker, LinearMap.fst_apply] at h0 ⊢
        rw [hπ, (serreAction_gen L i).2.2, h0, map_zero]
    · rintro - ⟨⟨y, rfl⟩, -⟩
      suffices ∀ y₀, Φ y₀ ∈ S → Φ (y * y₀) ∈ S by simpa using this 1 (by simpa [hΦ] using hvS)
      induction y using Pos.induction with
      | algebraMap r =>
        intro y₀ h
        rw [← Algebra.smul_def, map_smul]
        exact S.smul_mem r h
      | theta j =>
        intro y₀ h
        have := hS j _ h
        rwa [hπ, (serreAction_gen L j).2.2, (serreAction_gen W j).2.2, hΦ, ← lower_theta,
          ← lower_theta, ← Module.End.mul_apply, ← Module.End.mul_apply, ← map_mul,
          ← map_mul] at this
      | mul a b ha hb =>
        intro y₀ h
        rw [mul_assoc]
        exact ha _ (hb _ h)
      | add a b ha hb =>
        intro y₀ h
        rw [add_mul, map_add]
        exact add_mem (ha _ h) (hb _ h)
    · exact fun h => hv0 (by simpa using h.2)
  let A : Pos D (1 : kˣ) →ₗ[k] L.space := LinearMap.applyₗ v ∘ₗ L.lower.toLinearMap
  let f : L.space →ₗ[k] W.space :=
    (LinearMap.ker A).liftQ (LinearMap.applyₗ x ∘ₗ W.lower.toLinearMap) (fun y hy => hker y hy) ∘ₗ
      (A.quotKerEquivOfSurjective hgen).symm.toLinearMap
  have hf : ∀ y, f (L.lower y v) = W.lower y x := fun y => by
    have e : (A.quotKerEquivOfSurjective hgen).symm (L.lower y v) = Submodule.Quotient.mk y :=
      (LinearEquiv.symm_apply_eq _).2 rfl
    rw [LinearMap.comp_apply, LinearEquiv.coe_coe, e]
    rfl
  refine ⟨⟨f, fun μ z hz => ?_, fun i z => ?_, fun i z => ?_⟩, by simpa using hf 1⟩
  · obtain ⟨y, rfl⟩ := hgen z
    obtain ⟨s, hs⟩ := Pos.exists_sum_degreeProj y
    rw [← L.weightProj_self hz, ← hs, map_sum, LinearMap.sum_apply, map_sum, map_sum]
    refine sum_mem fun η _ => ?_
    have hy := Pos.degreeProj_mem (D := D) η y
    rcases eq_or_ne (l - D.weightLattice.rootHom η) μ with rfl | hne
    · rw [L.weightProj_self (L.lower_mem hy hv), hf]
      exact W.lower_mem hy hx
    · rw [L.weightProj_ne hne (L.lower_mem hy hv), map_zero]
      exact zero_mem _
  · obtain ⟨y, rfl⟩ := hgen z
    obtain ⟨y', hy'⟩ := exists_E_lower (k := k) l i y
    rw [hy' L v hv hE, hf, hf, hy' W x hx hxE]
  · obtain ⟨y, rfl⟩ := hgen z
    rw [← lower_theta L i, ← Module.End.mul_apply, ← map_mul, hf, hf, map_mul,
      Module.End.mul_apply, lower_theta]

open FormalQuantumGroup in
/-- In finite type, over a field of characteristic zero, a dominant weight has its simple
representation at parameter one. -/
theorem exists_isHighest_one (hD : D.IsFiniteType) (hl : D.weightLattice.IsDominant l) :
    ∃ (L : WeightRepresentation D.weightLattice (1 : kˣ)) (v : L.space) (φ : L.space →ₗ[k] k),
      IsHighest L l v φ := by
  classical
  have := hD.1
  cases nonempty_fintype I
  obtain ⟨w, hw⟩ := hD.exists_isLongestWord
  obtain ⟨n, Λ, top, hΛ⟩ := exists_extremalLattice (k := k) (c := 1) (D := D)
    (d := fun i => Units.mk0 (D.d i : k) (Nat.cast_ne_zero.2 (D.d_pos i).ne')) hD one_ne_zero
    (fun i => by simp) hw fun i => (l i).toNat
  have htop : Λ.weight top = l := funext fun i => by
    rw [hΛ.weight_top i]
    have := hl i
    simp [CartanDatum.weightLattice] at this
    omega
  set ρ := Λ.toMatrixRep.classicalRep with hρ
  have hch := D.chevalleyRelations_classical k
  have hρH : ∀ i u t, ρ (Classical.H D.a k i) u t = (Λ.weight t i : k) * u t := Λ.classicalRep_H
  let P : (I → ℤ) → Submodule k (Fin n → k) := fun μ =>
    ⨅ t ∈ {t | Λ.weight t ≠ μ}, LinearMap.ker (LinearMap.proj t)
  have hP : ∀ {μ u}, u ∈ P μ ↔ ∀ t, Λ.weight t ≠ μ → u t = 0 := fun {μ u} => by simp [P]
  have heig : ∀ {μ u}, (∀ i, ρ (Classical.H D.a k i) u = (μ i : k) • u) → u ∈ P μ :=
    fun {μ u} h => hP.2 fun t ht => by
      obtain ⟨i, hi⟩ := Function.ne_iff.1 ht
      have e := congrFun (h i) t
      rw [hρH, Pi.smul_apply, smul_eq_mul, mul_eq_mul_right_iff] at e
      exact e.resolve_left fun e' => hi (Int.cast_injective e')
  have hPH : ∀ {μ u}, u ∈ P μ → ∀ i, ρ (Classical.H D.a k i) u = (μ i : k) • u :=
    fun {μ u} hu i => funext fun t => by
      rw [hρH, Pi.smul_apply, smul_eq_mul]
      by_cases ht : Λ.weight t = μ
      · rw [ht]
      · simp [hP.1 hu t ht]
  have hshift : ∀ (x : Classical D.a k) (β : I → ℤ),
      (∀ i, Classical.H D.a k i * x - x * Classical.H D.a k i = (β i : k) • x) →
      ∀ μ, ∀ u ∈ P μ, ρ x u ∈ P (μ + β) := fun x β hx μ u hu => heig fun i => by
    have e := congrArg (fun z => ρ z u) (hx i)
    simp only [map_sub, map_mul, map_smul, LinearMap.sub_apply, LinearMap.smul_apply,
      Module.End.mul_apply, sub_eq_iff_eq_add] at e
    rw [e, hPH hu i, map_smul, ← add_smul, Pi.add_apply, Int.cast_add, add_comm]
  have hEmem : ∀ i μ, ∀ u ∈ P μ, ρ (Classical.E D.a k i) u ∈ P (μ + D.weightLattice.root i) :=
    fun i => hshift _ _ fun j => by
      simpa [CartanDatum.weightLattice] using Classical.ad_H_E (a := D.a) (k := k) j i
  have hFmem : ∀ i μ, ∀ u ∈ P μ, ρ (Classical.F D.a k i) u ∈ P (μ - D.weightLattice.root i) := by
    intro i μ u hu
    rw [sub_eq_add_neg]
    refine hshift _ _ (fun j => ?_) μ u hu
    simpa [CartanDatum.weightLattice] using Classical.ad_H_F (a := D.a) (k := k) j i
  let L : WeightRepresentation D.weightLattice (1 : kˣ) :=
    { space := Fin n → k
      weightSpace := P
      weightSpace_indep := fun μ => disjoint_iff_inf_le.2 fun u ⟨hu, hu'⟩ => funext fun t => by
        by_cases ht : Λ.weight t = μ
        · exact (iSup₂_le fun ν hν z hz => LinearMap.mem_ker.2 (hP.1 hz t (ht ▸ hν.symm)) :
            ⨆ (ν) (_ : ν ≠ μ), P ν ≤ LinearMap.ker (LinearMap.proj t)) hu'
        · exact hP.1 hu t ht
      iSup_weightSpace := eq_top_iff.2 fun u _ => by
        rw [← Finset.univ_sum_single u]
        refine sum_mem fun t _ => Submodule.mem_iSup_of_mem (Λ.weight t) (hP.2 fun s hs => ?_)
        exact Pi.single_eq_of_ne (fun e => hs (by rw [e])) _
      E := fun i => ρ (Classical.E D.a k i)
      F := fun i => ρ (Classical.F D.a k i)
      E_mem := hEmem
      F_mem := hFmem
      E_F_self := fun i μ u hu => by
        have e := congrArg (fun z => ρ z u) (Classical.ad_E_F_self (a := D.a) (k := k) i)
        simp only [ExpAdjoint.adjoint_apply, map_sub, map_mul, LinearMap.sub_apply,
          Module.End.mul_apply, hPH hu i] at e
        rw [e, one_pow, qInt_unit_one]
        rfl
      E_F_ne := fun i j h => by
        have e := congrArg ρ (Classical.ad_E_F_ne (a := D.a) (k := k) h)
        rwa [ExpAdjoint.adjoint_apply, map_sub, map_mul, map_mul, map_zero, sub_eq_zero] at e
      serre_E := fun i j h => by
        rw [D.quantumSerre_one, ← ExpAdjoint.map_adjoint_pow ρ, Classical.serre_E h, map_zero]
      serre_F := fun i j h => by
        rw [D.quantumSerre_one, ← ExpAdjoint.map_adjoint_pow ρ, Classical.serre_F h, map_zero] }
  let v : L.space := Pi.single top 1
  let φ : L.space →ₗ[k] k := LinearMap.proj top
  have hv : v ∈ L.weightSpace l := hP.2 fun t ht =>
    Pi.single_eq_of_ne (fun e => ht (by rw [e, htop])) _
  have hE : ∀ i, L.E i v = 0 := fun i => funext fun t => by
    refine hP.1 (hEmem i l v hv) t fun e => ?_
    obtain ⟨η, hη, e'⟩ := hΛ.weight_below t
    rw [e, htop] at e'
    have h0 : η + single i 1 = 0 := hD.rootHom_injective (by
      rw [map_add, RootDatum.rootHom_single, one_smul, map_zero]
      linear_combination (norm := module) e')
    have h1 := congrArg (fun z : I →₀ ℤ => z i) h0
    have h2 : 0 ≤ η i := hη i
    simp at h1
    omega
  have hφv : φ v = 1 := Pi.single_eq_same (M := fun _ : Fin n => k) top 1
  have hφne : ∀ μ, μ ≠ l → ∀ x ∈ L.weightSpace μ, φ x = 0 := fun μ hμ x hx =>
    hP.1 hx top fun e => hμ (e.symm.trans htop)
  have hlower : L.lower = ρ.comp (Pos.negClassical D k) := Pos.hom_ext fun i => by
    rw [lower_theta, AlgHom.comp_apply, Pos.negClassical_theta]
  have hgen : ∀ z, ∃ y, L.lower y v = z := by
    intro z
    have hz : z ∈ Submodule.span k (Set.range fun u : List I => fun a =>
        PowerSeries.coeff 0 (Λ.action (u.map freeF).prod) a top) :=
      (Λ.span_constantCoeff_word_eq_top hΛ.span_words) ▸ Submodule.mem_top
    induction hz using Submodule.span_induction with
    | mem x hx =>
      obtain ⟨u, rfl⟩ := hx
      refine ⟨(u.map (theta D (1 : kˣ))).prod, ?_⟩
      have e : Pos.negClassical D k (u.map (theta D (1 : kˣ))).prod =
          Classical.mk D.a k (u.map freeF).prod := by
        rw [map_list_prod, map_list_prod, List.map_map, List.map_map]
        exact congrArg List.prod (List.map_congr_left fun i _ => Pos.negClassical_theta i)
      rw [hlower, AlgHom.comp_apply, e]
      funext a
      change Λ.toMatrixRep.classicalRep _ (Pi.single top 1) a = _
      rw [MatrixRep.classicalRep_mk, Matrix.mulVec_single_one]
      rfl
    | zero => exact ⟨0, by simp⟩
    | add a b _ _ ha hb =>
      obtain ⟨ya, rfl⟩ := ha
      obtain ⟨yb, rfl⟩ := hb
      exact ⟨ya + yb, by simp⟩
    | smul r a _ ha =>
      obtain ⟨ya, rfl⟩ := ha
      exact ⟨r • ya, by simp⟩
  have hv0 : v ≠ 0 := fun e => by simp [e] at hφv
  -- the functionals `φ ∘ raise y` have no common kernel
  let N : Submodule k L.space := ⨅ y, LinearMap.ker (φ ∘ₗ L.raise y)
  have memN : ∀ {x}, x ∈ N ↔ ∀ y, φ (L.raise y x) = 0 := fun {x} => by simp [N]
  have hNs : ∀ (c : (I → ℤ) → k), ∀ x ∈ N, L.weightScalar c x ∈ N := fun c x hx =>
    memN.2 fun y => by
    obtain ⟨s, hs⟩ := Pos.exists_sum_degreeProj y
    rw [← hs, map_sum, LinearMap.sum_apply, map_sum]
    refine Finset.sum_eq_zero fun η _ => ?_
    have e : φ ∘ₗ L.raise (Pos.degreeProj D (1 : kˣ) η y) ∘ₗ L.weightScalar c =
        c (l - D.weightLattice.rootHom η) • (φ ∘ₗ L.raise (Pos.degreeProj D (1 : kˣ) η y)) :=
      L.ext_weight fun μ z hz => by
        rcases eq_or_ne (μ + D.weightLattice.rootHom η) l with e | e
        · simp [L.weightScalar_apply _ hz, show μ = l - D.weightLattice.rootHom η from
            eq_sub_of_add_eq e]
        · simp [L.weightScalar_apply _ hz,
            hφne _ e _ (L.raise_mem (Pos.degreeProj_mem η y) hz)]
    have := LinearMap.congr_fun e x
    simp only [LinearMap.comp_apply, LinearMap.smul_apply, memN.1 hx, smul_zero] at this
    exact this
  have hNE : ∀ i, ∀ x ∈ N, L.E i x ∈ N := fun i x hx => memN.2 fun y => by
    simpa [raise_theta] using memN.1 hx (y * theta D (1 : kˣ) i)
  have hφF : ∀ i x, φ (L.F i x) = 0 := fun i x => by
    refine LinearMap.congr_fun (L.ext_weight (f := φ ∘ₗ L.F i) (g := 0) fun μ z hz => ?_) x
    rcases eq_or_ne (μ - D.weightLattice.root i) l with e | e
    · have hz0 : z = 0 := funext fun t => hP.1 hz t fun et => by
        obtain ⟨η, hη, e'⟩ := hΛ.weight_below t
        rw [et, htop] at e'
        have h0 : η + single i 1 = 0 := hD.rootHom_injective (by
          rw [map_add, RootDatum.rootHom_single, one_smul, map_zero]
          linear_combination (norm := module) e' - e)
        have h1 := congrArg (fun z : I →₀ ℤ => z i) h0
        have h2 : 0 ≤ η i := hη i
        simp at h1
        omega
      simp [hz0]
    · exact hφne _ e _ (L.F_mem i μ z hz)
  have hNF : ∀ i, ∀ x ∈ N, L.F i x ∈ N := by
    suffices key : ∀ y, ∀ i, ∀ x ∈ N, φ (L.raise y (L.F i x)) = 0 from
      fun i x hx => memN.2 fun y => key y i x hx
    intro y
    suffices H : ∀ y₀, (∀ i, ∀ x ∈ N, φ (L.raise y₀ (L.F i x)) = 0) →
        ∀ i, ∀ x ∈ N, φ (L.raise (y₀ * y) (L.F i x)) = 0 by
      simpa using H 1 fun i x _ => by simpa using hφF i x
    induction y using Pos.induction with
    | algebraMap r =>
      intro y₀ h i x hx
      simp [← Algebra.commutes, ← Algebra.smul_def, h i x hx]
    | mul a b ha hb =>
      intro y₀ h
      rw [← mul_assoc]
      exact hb _ (ha y₀ h)
    | add a b ha hb =>
      intro y₀ h i x hx
      simp only [mul_add, map_add, LinearMap.add_apply, ha y₀ h i x hx, hb y₀ h i x hx, add_zero]
    | theta j =>
      intro y₀ h i x hx
      rw [map_mul, Module.End.mul_apply, raise_theta]
      rcases eq_or_ne j i with rfl | hne
      · have e := LinearMap.congr_fun ((serreAction L).map_lie (genE k (Matrix.of D.a) j)
          (genF k (Matrix.of D.a) j)) x
        rw [(isSerreFamily_gen (k := k) (A := Matrix.of D.a)).lie_E_F_self,
          (serreAction_gen L j).1, (serreAction_gen L j).2.1, (serreAction_gen L j).2.2] at e
        simp only [LieRing.of_associative_ring_bracket, LinearMap.sub_apply,
          Module.End.mul_apply] at e
        rw [sub_eq_iff_eq_add.1 e.symm, map_add, map_add, h j _ (hNE j x hx),
          memN.1 (hNs _ x hx) y₀, add_zero]
      · have e := LinearMap.congr_fun (L.E_F_ne j i hne) x
        simp only [Module.End.mul_apply] at e
        rw [e, h i _ (hNE j x hx)]
  have hsep : ∀ x, (∀ y, φ (L.raise y x) = 0) → x = 0 := fun x hx => by
    suffices hbot : N = ⊥ by simpa [hbot] using memN.2 hx
    refine SerreAlgebra.eq_bot_of_le_lowered hD (serreAction L) (v := v) (μ := fun i => (l i : k))
      (fun i => by simp [(serreAction_gen L i).1, L.weightScalar_apply _ hv])
      (serreAction_mem _ (fun i n hn => (serreAction_gen L i).2.1 ▸ hNE i n hn)
        fun i n hn => (serreAction_gen L i).2.2 ▸ hNF i n hn) (fun S hvS hS z hz => ?_)
      fun h => by simpa [hφv] using memN.1 h 1
    clear hz
    obtain ⟨y, rfl⟩ := hgen z
    suffices ∀ u ∈ S, L.lower y u ∈ S from this v hvS
    induction y using Pos.induction with
    | algebraMap r => intro u hu; simpa [Module.algebraMap_end_apply] using S.smul_mem r hu
    | theta j => intro u hu; rw [lower_theta, ← (serreAction_gen L j).2.2]; exact hS j u hu
    | mul a b ha hb => intro u hu; rw [map_mul]; exact ha _ (hb u hu)
    | add a b ha hb => intro u hu; simpa using add_mem (ha u hu) (hb u hu)
  refine ⟨L, v, φ, ⟨hv, hE, hφv, hφne, hsep, fun η y hy hle hx => ?_,
    fun W x hx hxE => exists_hom_of_generated hD hv hE hv0 hgen hx hxE, hgen⟩⟩
  have hsurj : ∀ z ∈ L.weightSpace (l - D.weightLattice.rootHom η),
      ∃ y ∈ Pos.degreePart D (1 : kˣ) η, L.lower y v = z := fun z hz => by
    obtain ⟨y', rfl⟩ := hgen z
    exact ⟨_, Pos.degreeProj_mem η y', by
      rw [← L.weightProj_lower_mem hD hv, L.weightProj_self hz]⟩
  refine eq_zero_of_apply_raise L hD hφne hsep (fun z hz e => ?_) hsurj
    (fun z hz => L.lower_mem hz hv) hy hx
  let ψ : Pos.degreePart D (1 : kˣ) η →ₗ[k] L.weightSpace (l - D.weightLattice.rootHom η) :=
    LinearMap.codRestrict _ (LinearMap.applyₗ v ∘ₗ L.lower.toLinearMap ∘ₗ
      (Pos.degreePart D (1 : kˣ) η).subtype) fun z => L.lower_mem z.2 hv
  have hψ : Function.Surjective ψ := fun z => by
    obtain ⟨y', hy', e⟩ := hsurj z z.2
    exact ⟨⟨y', hy'⟩, Subtype.ext e⟩
  have hcard : Module.finrank k (L.weightSpace (l - D.weightLattice.rootHom η)) =
      Nat.card {m : Fin w.length → ℕ // ∑ r, m r • D.wordRoot w r = η} := by
    rw [← hΛ.card_weight η fun i => (hle i).trans (Int.self_le_toNat _), htop]
    let e : L.weightSpace (l - D.weightLattice.rootHom η) ≃ₗ[k]
        ({t // Λ.weight t = l - D.weightLattice.rootHom η} → k) :=
      { toFun := fun u t => u.1 t
        map_add' := fun _ _ => rfl
        map_smul' := fun _ _ => rfl
        invFun := fun g => ⟨fun t => if h : Λ.weight t = l - D.weightLattice.rootHom η then
          g ⟨t, h⟩ else 0, hP.2 fun t ht => dif_neg ht⟩
        left_inv := fun u => Subtype.ext (funext fun t => by
          by_cases h : Λ.weight t = l - D.weightLattice.rootHom η
          · exact dif_pos h
          · exact (dif_neg h).trans (hP.1 u.2 t h).symm)
        right_inv := fun g => funext fun t => dif_pos t.2 }
    rw [e.finrank_eq, Module.finrank_fintype_fun_eq_card, Nat.card_eq_fintype_card]
  have hinj : Function.Injective ψ :=
    (LinearMap.injective_iff_surjective_of_finrank_eq_finrank (le_antisymm
      ((Pos.finrank_degreePart_one_le hD hw η).trans hcard.ge)
      (LinearMap.finrank_le_finrank_of_surjective hψ))).2 hψ
  exact congrArg Subtype.val ((map_eq_zero_iff ψ hinj).1 (Subtype.ext e : ψ ⟨z, hz⟩ = 0))

end WeightRepresentation

end Canon
