import Canon.Lemmas.Comodule.CoeffSpan
import Canon.Lemmas.Comodule.Tannaka.MonoidalEndomorphism
import Canon.Lemmas.SatakeTheory.PinningPart2.CommutingDistributions
import Canon.Lemmas.ClassicalLanglands.ReductiveGroup.Borel.Decomposition
import Canon.Lemmas.RootDatum.RepresentativeAlgebra.LieAlgebra
import Canon.Lemmas.SatakeTheory.PrincipalCentralizer.RepresentationBound
import Mathlib.LinearAlgebra.RootSystem.Finite.Nondegenerate

/-!
# A distribution in commuting derivations is known on the lowest vectors

Let `v n` be vectors of representations such that `v (n + 1)` goes to `v n ⊗ w` under maps of
representations. If commuting point derivations move `w` independently, a distribution in the
algebra they generate that kills every `v n` is zero, and so acts by zero on every representation.
For the part of positive degree of the centraliser of the principal nilpotent of a pinned group a
vector of least degree is moved independently as soon as its weight is non-zero on every component
of the Dynkin diagram; it need not be regular.

## Main results

* `SatakeTheory.eq_zero_of_forall_act_eq_zero`: the separation by a chain of vectors.
* `SatakeTheory.eq_zero_of_centralizer_lowest_eq_zero`: the centraliser is free on such a vector.
-/

noncomputable section

open CategoryTheory HopfAlgebra Module RootPairing WithConv
open scoped TensorProduct

universe u w

namespace SatakeTheory

attribute [local instance 100] LieRing.ofAssociativeRing
attribute [local instance 50] LieAlgebra.toModule

variable {k : Type u} [Field k] [CharZero k] {H : Type u} [CommRing H] [HopfAlgebra k H]

/-- **Commuting distributions are known on a chain of vectors.** -/
theorem eq_zero_of_forall_act_eq_zero {σ : Type w} (δ : σ → PointDerivation k H)
    (hcomm : ∀ i j, Commute (toConv (PointDerivation.toForm k H (δ i)))
      (toConv (PointDerivation.toForm k H (δ j))))
    (W : FDComod k H) (w : W)
    (hind : LinearIndependent k fun i : Option σ =>
      i.elim w fun i => PointDerivation.differential W (δ i) w)
    (V : ℕ → FDComod k H) (v : ∀ n, V n) (hv0 : v 0 ≠ 0)
    (ι : ∀ n, V (n + 1) ⟶ FDComod.tensorObj (V n) W)
    (hι : ∀ n, FDComod.Hom.toLinearMap (ι n) (v (n + 1)) = v n ⊗ₜ[k] w)
    {u : WithConv (H →ₗ[k] k)}
    (hu : u ∈ Algebra.adjoin k (Set.range fun i => toConv (PointDerivation.toForm k H (δ i))))
    (h : ∀ n, FDComod.act u.ofConv (V n) (v n) = 0) : u = 0 := by
  classical
  obtain ⟨f₀, hf₀⟩ := Module.Projective.exists_dual_ne_zero k hv0
  let c := FDComod.coeffMap (V 0) ((f₀ (v 0))⁻¹ • f₀) (v 0)
  let b := Basis.extend hind.linearIndepOn_id
  have hb : ∀ i : Option σ, ∃ f : W →ₗ[k] k, ∀ j : Option σ,
      f (j.elim w fun j => PointDerivation.differential W (δ j) w) =
        Pi.single (M := fun _ => k) i 1 j := fun i => by
    refine ⟨b.coord ⟨_, Basis.subset_extend _ ⟨i, rfl⟩⟩, fun j => ?_⟩
    have hbj : b ⟨_, Basis.subset_extend _ ⟨j, rfl⟩⟩ =
        j.elim w fun j => PointDerivation.differential W (δ j) w := Basis.extend_apply_self _ _
    rw [← hbj, Basis.coord_apply, Basis.repr_self, Finsupp.single_apply]
    rw [Pi.single_apply]
    simp only [Subtype.mk.injEq, hind.injective.eq_iff]
  choose f hf using hb
  let a : σ → H := fun i => FDComod.coeffMap W (f (some i)) w
  refine eq_zero_of_forall_apply_prod (δ := δ) hcomm a (fun i => ?_) (fun i j => ?_) (c := c) ?_ hu
    fun l => ?_
  · rw [FDComod.counit_coeffMap]
    simpa using hf (some i) none
  · rw [← FDComod.apply_act]
    have := hf (some j) (some i)
    simp only [Pi.single_apply, Option.some.injEq] at this ⊢
    exact this
  · rw [FDComod.counit_coeffMap, LinearMap.smul_apply, smul_eq_mul, inv_mul_cancel₀ hf₀]
  · suffices key : ∀ l : List σ, ∃ F : V l.length →ₗ[k] k, ∀ φ : H →ₗ[k] k,
        φ (c * (l.map a).prod) = F (FDComod.act φ (V l.length) (v l.length)) by
      obtain ⟨F, hF⟩ := key l
      rw [hF, h, map_zero]
    intro l
    induction l with
    | nil => exact ⟨(f₀ (v 0))⁻¹ • f₀, fun φ => by simp [c, ← FDComod.apply_act]⟩
    | cons i l ih =>
      obtain ⟨F, hF⟩ := ih
      refine ⟨LinearMap.mul' k k ∘ₗ TensorProduct.map F (f (some i)) ∘ₗ
        FDComod.Hom.toLinearMap (ι l.length), fun φ => ?_⟩
      have hc : c * (l.map a).prod = FDComod.coeffMap (V l.length) F (v l.length) := by
        refine sub_eq_zero.1 ((Module.forall_dual_apply_eq_zero_iff (R := k) _).1 fun φ => ?_)
        rw [map_sub, hF, FDComod.apply_act, sub_self]
      rw [List.map_cons, List.prod_cons, mul_left_comm, hc, mul_comm, ← FDComod.coeffMap_tensor,
        ← FDComod.apply_act, ← hι]
      exact (congrArg _ (LinearMap.congr_fun (FDComod.act_comm φ (ι l.length)) _)).symm

omit [CharZero k] in
/-- Acting by a product. -/
theorem act_mul_apply (u u' : WithConv (H →ₗ[k] k)) (V : FDComod k H) (x : V) :
    FDComod.act (u * u').ofConv V x = FDComod.act u.ofConv V (FDComod.act u'.ofConv V x) :=
  (LinearMap.congr_fun (FDComod.act_comp_act u.ofConv u'.ofConv V) x).symm

omit [CharZero k] in
/-- A functional killed by the derivations in `S` contracts a tensor factor compatibly with the
algebra they generate. -/
theorem contract_act_of_comp_eq_zero {S : Set (PointDerivation k H)} (M W : FDComod k H)
    {f : W →ₗ[k] k} (hf : ∀ ξ ∈ S, f ∘ₗ PointDerivation.differential W ξ = 0)
    {u : WithConv (H →ₗ[k] k)}
    (hu : u ∈ Algebra.adjoin k (PointDerivation.toConvLieHom k H '' S))
    (z : M.carrier ⊗[k] W.carrier) :
    TensorProduct.rid k M (f.lTensor M (FDComod.act u.ofConv (M.tensorObj W) z)) =
      FDComod.act u.ofConv M (TensorProduct.rid k M (f.lTensor M z)) := by
  induction hu using Algebra.adjoin_induction generalizing z with
  | mem v hv =>
    obtain ⟨ξ, hξ, rfl⟩ := hv
    show TensorProduct.rid k M (f.lTensor M ((M.tensorObj W).lieAction ξ z)) =
      M.lieAction ξ (TensorProduct.rid k M (f.lTensor M z))
    rw [FDComod.lieAction_tensorObj]
    induction z using TensorProduct.induction_on with
    | zero => simp
    | add a c ha hc => simp only [map_add, ha, hc]
    | tmul p q =>
      have h0 : f (W.lieAction ξ q) = 0 := LinearMap.congr_fun (hf ξ hξ) q
      simp [LinearMap.add_apply, h0]
  | algebraMap r =>
    show TensorProduct.rid k M
        (f.lTensor M ((M.tensorObj W).toRightComodule.convAction (algebraMap k _ r) z)) =
      M.toRightComodule.convAction (algebraMap k _ r) _
    simp only [AlgHom.commutes, Module.algebraMap_end_apply, map_smul]
  | add v v' _ _ hv hv' =>
    simp only [ofConv_add, FDComod.act_add, LinearMap.add_apply, map_add, hv, hv']
  | mul v v' _ _ hv hv' =>
    rw [act_mul_apply, act_mul_apply, hv, hv']

variable {X : Type u} [AddCommGroup X] {ι : Type u} {Y : Type u} [AddCommGroup Y]
  {R : RootDatum ι X Y}

/-- A positive root vector moves a vector of weight `ν`, below which there is no weight, unless
`ν` pairs to zero with its coroot. -/
theorem corootMap_eq_zero_of_lieAction_rootVec_eq_zero {φ : H →ₐc[k] AddMonoidAlgebra k X}
    [Module.Free ℤ X] (F : RootDecomposition φ R) (V : FDComod k H) {ν : X} {v : V}
    (hv : v ∈ FDComod.weightSpace φ V ν) (hv0 : v ≠ 0) {i : ι}
    (hlow : FDComod.weightSpace φ V (ν - R.root i) = ⊥)
    (h : V.lieAction (F.rootVec i) v = 0) : corootMap k R i ν = 0 := by
  have hf : V.lieAction (F.rootVec (R.reflectionPerm i i)) v = 0 := by
    have hmem : V.lieAction (F.rootVec (R.reflectionPerm i i)) v ∈
        FDComod.weightSpace φ V (ν + R.root (R.reflectionPerm i i)) :=
      V.mem_weightSpace_of_forall_torusLie fun l => by
        rw [TriangularFrame.lieAction_torusLie_apply V l (F.lie_torus l _) hv, map_add]
    rwa [root_reflectionPerm, RootPairing.reflection_apply_self, ← sub_eq_add_neg, hlow,
      Submodule.mem_bot] at hmem
  have hh := TriangularFrame.lieAction_lie_apply V (F.rootVec i)
    (F.rootVec (R.reflectionPerm i i)) v
  rw [F.lie_neg, V.lieAction_torusLie_of_mem hv, hf, map_zero, h, map_zero, sub_zero,
    smul_eq_zero] at hh
  exact hh.resolve_right hv0

variable [Fintype ι] [R.IsReduced] {b : R.Base}

/-- The vectors of positive degree for `2ρ^∨` are combinations of positive root vectors. -/
theorem mem_rootSpan_of_mem_iSup_rhoEigenspace {φ : H →ₐc[k] AddMonoidAlgebra k X}
    [Module.Free ℤ X] (F : RootDecomposition φ R) {ξ : PointDerivation k H}
    (hξ : ξ ∈ ⨆ m : ℕ, rhoEigenspace φ (twoRhoCheckMap k b) ((2 * (m + 1) : ℕ) : k)) :
    ξ ∈ F.rootSpan {i | b.IsPos i} := by
  classical
  set t := twoRhoCheckMap k b
  refine (iSup_le fun m η hη => ?_ :
    ⨆ m : ℕ, rhoEigenspace φ t ((2 * (m + 1) : ℕ) : k) ≤ _) hξ
  obtain ⟨l, c, rfl⟩ := F.exists_eq_add_sum η
  set d : k := ((2 * (m + 1) : ℕ) : k)
  have hη' : ⁅torusLie φ t, torusLie φ l + ∑ i, c i • F.rootVec i⁆ =
      d • (torusLie φ l + ∑ i, c i • F.rootVec i) := Module.End.mem_eigenspace_iff.1 hη
  have hd : d ≠ 0 := Nat.cast_ne_zero.2 (by omega)
  obtain ⟨hl, hc⟩ := F.eq_zero_of_torusLie_add_sum_eq_zero (l := d • l)
    (c := fun i => c i * (d - t (R.root i))) (by
      have h0 := sub_eq_zero.2 hη'.symm
      rw [lie_add, lie_torusLie_torusLie, zero_add, lie_sum, smul_add, Finset.smul_sum,
        add_sub_assoc, ← Finset.sum_sub_distrib] at h0
      rw [← torusLieHom_apply, map_smul, torusLieHom_apply]
      refine Eq.trans ?_ h0
      refine congrArg _ (Finset.sum_congr rfl fun i _ => ?_)
      rw [lie_smul, F.lie_torus, smul_smul, smul_smul, ← sub_smul, mul_sub, mul_comm (c i) d])
  rw [← torusLieHom_apply, map_smul, torusLieHom_apply, smul_eq_zero] at hl
  rw [hl.resolve_left hd, zero_add]
  refine sum_mem fun i _ => ?_
  by_cases hci : c i = 0
  · rw [hci, zero_smul]
    exact Submodule.zero_mem _
  refine Submodule.smul_mem _ _ (F.rootVec_mem_rootSpan (b.isPos_iff.2 ?_))
  have e := sub_eq_zero.1 ((mul_eq_zero.1 (congrFun hc i)).resolve_left hci)
  rw [show t (R.root i) = ((2 * b.height i : ℤ) : k) from twoRhoCheckMap_root i,
    show d = (((2 * (m + 1) : ℕ) : ℤ) : k) from (Int.cast_natCast _).symm] at e
  have := Int.cast_injective (α := k) e
  push_cast at this
  omega

omit [CharZero k] in
/-- Below a weight of least degree for `2ρ^∨` there is no weight. -/
theorem weightSpace_sub_root_eq_bot (φ : H →ₐc[k] AddMonoidAlgebra k X)
    (V : FDComod k H) {ν : X}
    (hmin : ∀ χ, FDComod.weightSpace φ V χ ≠ ⊥ →
      R.toLinearMap ν b.flip.twoRho ≤ R.toLinearMap χ b.flip.twoRho)
    {i : ι} (hi : b.IsPos i) : FDComod.weightSpace φ V (ν - R.root i) = ⊥ := by
  by_contra h
  obtain ⟨f, -, -, hf⟩ := b.exists_root_eq_sum_int i
  have hroot : R.toLinearMap (R.root i) b.flip.twoRho = 2 * b.height i := by
    rw [Base.height_eq_sum hf, hf, map_sum, LinearMap.sum_apply, Finset.mul_sum]
    refine Finset.sum_congr rfl fun j hj => ?_
    rw [map_zsmul, LinearMap.smul_apply, b.toLinearMap_root_twoRho_flip hj, smul_eq_mul, mul_comm]
  have h' := hmin _ h
  rw [map_sub, LinearMap.sub_apply, hroot] at h'
  have := b.isPos_iff.1 hi
  omega

variable [Module.Free ℤ X]

omit [Module.Free ℤ X] [R.IsReduced] in
/-- A vector of least degree is no image of a positive degree: some functional is `1` at it and
kills those images. -/
theorem exists_dual_lowest (φ : H →ₐc[k] AddMonoidAlgebra k X) (V : FDComod k H) {ν : X} {v : V}
    (hv : v ∈ FDComod.weightSpace φ V ν) (hv0 : v ≠ 0)
    (hmin : ∀ χ, FDComod.weightSpace φ V χ ≠ ⊥ →
      R.toLinearMap ν b.flip.twoRho ≤ R.toLinearMap χ b.flip.twoRho) :
    ∃ f : V →ₗ[k] k, f v = 1 ∧
      ∀ ξ ∈ ⨆ m : ℕ, rhoEigenspace φ (twoRhoCheckMap k b) ((2 * (m + 1) : ℕ) : k),
        f ∘ₗ PointDerivation.differential V ξ = 0 := by
  set t := twoRhoCheckMap k b
  let T := (V.lieAction (torusLie φ t) : End k V)
  let N : Submodule k V := ⨆ (c : k) (_ : c ≠ t ν), T.eigenspace c
  have hvN : v ∉ N := fun h => hv0 (Submodule.disjoint_def.1
    (Module.End.eigenspaces_iSupIndep T (t ν)) v
    (Module.End.mem_eigenspace_iff.2 (V.lieAction_torusLie_of_mem hv t)) h)
  obtain ⟨f, hf, hfN⟩ := Submodule.exists_dual_map_eq_bot_of_notMem hvN inferInstance
  refine ⟨(f v)⁻¹ • f, inv_mul_cancel₀ hf, fun ξ hξ => ?_⟩
  induction hξ using Submodule.iSup_induction' with
  | zero => simp
  | add a c _ _ ha hc => rw [map_add, LinearMap.comp_add, ha, hc, add_zero]
  | mem m ξ hξ =>
    refine LinearMap.ext fun x => ?_
    have hx : x ∈ ⨆ χ, FDComod.weightSpace φ V χ := by rw [FDComod.iSup_weightSpace]; trivial
    induction hx using Submodule.iSup_induction' with
    | zero => rw [map_zero, LinearMap.zero_apply]
    | add a c _ _ ha hc => rw [map_add, map_add, ha, hc]
    | mem χ x hx =>
      by_cases hx0 : x = 0
      · rw [hx0, map_zero, map_zero]
      have hm : V.lieAction ξ x ∈ N := by
        refine Submodule.mem_iSup_of_mem (t χ + ((2 * (m + 1) : ℕ) : k))
          (Submodule.mem_iSup_of_mem (fun e => ?_) (Module.End.mem_eigenspace_iff.2
            (TriangularFrame.lieAction_torusLie_apply V t (Module.End.mem_eigenspace_iff.1 hξ) hx)))
        have hle := hmin χ ((Submodule.ne_bot_iff _).2 ⟨x, hx, hx0⟩)
        have he : ((R.toLinearMap χ b.flip.twoRho + 2 * (m + 1) : ℤ) : k) =
            (R.toLinearMap ν b.flip.twoRho : ℤ) := by
          rw [show (R.toLinearMap ν b.flip.twoRho : k) = t ν from rfl, ← e]
          push_cast
          rfl
        have := Int.cast_injective (α := k) he
        omega
      have h0 : f (V.lieAction ξ x) = 0 := by
        rw [← Submodule.mem_bot k, ← hfN]
        exact ⟨_, hm, rfl⟩
      exact mul_eq_zero_of_right _ h0

variable [IsAlgClosed k] [Module.Finite ℤ X]
  [ConnectedSpace (PrimeSpectrum H)] [Algebra.FiniteType k H] {P : Pinning k H X}

omit [R.IsReduced] in
/-- **The positive part of the centraliser acts freely on a vector of least degree whose weight
is antidominant and not zero on any component of the Dynkin diagram.** The roots of a vector that
kills it avoid the simple roots where the weight is not zero, and avoiding `α_j` it commutes with
the coroot of `α_j`, so its roots avoid the neighbours of `α_j`. -/
theorem eq_zero_of_centralizer_lowest_eq_zero (hH : IsReductive k H)
    (hR : P.HasBasedRootDatum R b) (V : FDComod k H) {ν : X} {v : V}
    (hv : v ∈ FDComod.weightSpace P.torus V ν) (hv0 : v ≠ 0)
    (hmin : ∀ χ, FDComod.weightSpace P.torus V χ ≠ ⊥ →
      R.toLinearMap ν b.flip.twoRho ≤ R.toLinearMap χ b.flip.twoRho)
    (hanti : ∀ j ∈ b.support, R.coroot' j ν ≤ 0)
    (hreach : ∀ J : Set ι, (∀ j ∈ b.support, R.coroot' j ν ≠ 0 → j ∈ J) →
      (∀ i ∈ b.support, ∀ j ∈ b.support, i ∈ J → R.pairing i j ≠ 0 → j ∈ J) →
      ∀ j ∈ b.support, j ∈ J)
    {ξ : PointDerivation k H} (hξ : ξ ∈ principalCentralizer P)
    (hpos : ξ ∈ ⨆ m : ℕ, rhoEigenspace P.torus (twoRhoCheckMap k b) ((2 * (m + 1) : ℕ) : k))
    (h : PointDerivation.differential V ξ v = 0) : ξ = 0 := by
  classical
  obtain ⟨hred, ι₀, _, R₀, _, ⟨F₀⟩⟩ := SatakeCategory.exists_rootDecomposition_pinning hH hR
  obtain ⟨T, hT, -⟩ := P.exists_triangularFrame_borel F₀ hR
  obtain ⟨F⟩ := RootDecomposition.exists_ofHasBasedRootDatum F₀ hR
  obtain ⟨c, hc, rfl⟩ := (Finsupp.mem_span_image_iff_linearCombination k).1
    (mem_rootSpan_of_mem_iSup_rhoEigenspace F hpos)
  choose f hsupp hsign hf using fun i => b.exists_root_eq_sum_int i
  -- the coordinates of the roots of `ξ`
  have hfpos : ∀ i ∈ c.support, ∀ j, 0 ≤ f i j := fun i hi => by
    refine ((hsign i).resolve_right fun hn => ?_).le
    have hh := b.isPos_iff.1 (hc hi)
    rw [Base.height_eq_sum (hf i)] at hh
    exact hh.not_ge (Finset.sum_nonpos fun j _ => hn.le j)
  have huniq : ∀ {a a' : ι → ℤ}, ∑ j ∈ b.support, a j • R.root j = ∑ j ∈ b.support, a' j • R.root j →
      ∀ j ∈ b.support, a j = a' j := fun {a a'} hsum j hj => sub_eq_zero.1
    (linearIndepOn_finset_iff.1 b.linearIndepOn_root (fun j => a j - a' j)
      (by simp only [sub_smul, Finset.sum_sub_distrib, hsum, sub_self]) j hj)
  -- `ξ` kills `v` root by root
  have hν : ∀ i ∈ c.support, R.coroot' i ν = 0 := by
    intro i hi
    rw [FDComod.differential_eq_lieAction, Finsupp.linearCombination_apply, Finsupp.sum, map_sum,
      LinearMap.sum_apply] at h
    have h1 := (iSupIndep_iff_finsetSum_eq_zero_imp_eq_zero _).1
      ((FDComod.iSupIndep_weightSpace P.torus V).comp
        (f := fun i => ν + R.root i) fun i j e => R.root.injective (add_left_cancel e))
      c.support _ (fun i _ => by
        rw [map_smul, LinearMap.smul_apply]
        exact Submodule.smul_mem _ _ (V.mem_weightSpace_of_forall_torusLie fun l => by
          rw [TriangularFrame.lieAction_torusLie_apply V l (F.lie_torus l i) hv, map_add])) h i hi
    rw [map_smul, LinearMap.smul_apply, smul_eq_zero] at h1
    have := corootMap_eq_zero_of_lieAction_rootVec_eq_zero F V hv hv0
      (weightSpace_sub_root_eq_bot P.torus V hmin (hc hi))
      (h1.resolve_left (Finsupp.mem_support_iff.1 hi))
    rwa [corootMap_apply, Int.cast_eq_zero] at this
  let J : Set ι := {j | ∀ i ∈ c.support, f i j = 0}
  suffices hall : ∀ j ∈ b.support, j ∈ J by
    refine (Finsupp.linearCombination_apply _ _).trans (Finset.sum_eq_zero fun i hi => ?_)
    exact absurd ((hf i).trans (Finset.sum_eq_zero fun j hj => by rw [hall j hj i hi, zero_smul]))
      (R.ne_zero i)
  refine hreach J (fun j hj hjν i hi => ?_) fun j hj l hl hjJ hjl i hi => ?_
  · -- by the invariant form the weight is non-zero on no root of `ξ`
    have hsum : R.RootForm (R.root i) (R.root i) * R.coroot' i ν =
        ∑ q ∈ b.support, f i q * (R.RootForm (R.root q) (R.root q) * R.coroot' q ν) := by
      have key : ∀ q, R.RootForm (R.root q) (R.root q) * R.coroot' q ν =
          2 • R.toLinearMap ν (R.Polarization (R.root q)) := fun q => by
        rw [← smul_eq_mul, ← map_nsmul, ← R.rootForm_self_smul_coroot, map_smul]
        rfl
      simp only [key]
      rw [hf i, map_sum, map_sum, Finset.smul_sum]
      exact Finset.sum_congr rfl fun q _ => by
        rw [map_zsmul, map_zsmul, smul_eq_mul, mul_smul_comm]
    rw [hν i hi, mul_zero, eq_comm] at hsum
    have hB : ∀ q, 0 < R.RootForm (R.root q) (R.root q) := fun q =>
      R.rootForm_pos_of_ne_zero (Submodule.subset_span (Set.mem_range_self q)) (R.ne_zero q)
    have hz := (Finset.sum_eq_zero_iff_of_nonpos fun q hq => mul_nonpos_of_nonneg_of_nonpos
      (hfpos i hi q) (mul_nonpos_of_nonneg_of_nonpos (hB q).le (hanti q hq))).1 hsum j hj
    exact (mul_eq_zero.1 hz).resolve_right (mul_ne_zero (hB j).ne' hjν)
  -- avoiding `α_j` the vector commutes with both vectors of `α_j`
  let ξ := Finsupp.linearCombination k F.rootVec c
  have hξsum : ξ = ∑ i ∈ c.support, c i • F.rootVec i := Finsupp.linearCombination_apply _ _
  have hfξ : ⁅T.f ⟨j, hj⟩, ξ⁆ = 0 := by
    rw [hξsum, lie_sum]
    refine Finset.sum_eq_zero fun i hi => ?_
    rw [lie_smul]
    suffices h0 : ⁅T.f ⟨j, hj⟩, F.rootVec i⁆ = 0 by rw [h0, smul_zero]
    by_contra h0
    have hw := lie_torusLie_lie (φ := P.torus) (x := -R.root j) (y := R.root i)
      (fun l => (T.lie_torus_f l ⟨j, hj⟩).trans (by rw [map_neg])) (fun l => F.lie_torus l i)
    have hrw : ∑ q ∈ b.support, (f i q - if q = j then 1 else 0) • R.root q =
        -R.root j + R.root i := by
      simp only [sub_smul, Finset.sum_sub_distrib, ← hf i, ite_smul, one_smul, zero_smul,
        Finset.sum_ite_eq', if_pos hj]
      abel
    rcases F.eigen_cases h0 hw with ⟨he, -⟩ | ⟨q, hq, -⟩
    · have := huniq (a' := 0) ((hrw.trans he).trans (by simp)) j hj
      simp [hjJ i hi] at this
    · have hco := huniq (((hf q).symm.trans hq).trans hrw.symm)
      have hqj : f q j < 0 := by rw [hco j hj, hjJ i hi]; simp
      have hneg : f q < 0 := (hsign q).resolve_left fun hp => (hp.le j).not_gt hqj
      refine R.ne_zero i ((hf i).trans (Finset.sum_eq_zero fun p hp => ?_))
      rcases eq_or_ne p j with rfl | hpj
      · rw [hjJ i hi, zero_smul]
      have := hneg.le p
      rw [hco p hp, if_neg hpj, sub_zero] at this
      rw [le_antisymm this (hfpos i hi p)]
      exact zero_smul ℤ _
  have heξ : ⁅T.e ⟨j, hj⟩, ξ⁆ = 0 := by
    obtain ⟨l, hl⟩ := RootPairing.Base.exists_addMonoidHom_root (P := R) (b := b) (k := k)
      fun q => if q = ⟨j, hj⟩ then 1 else 0
    have he : ⁅torusLie P.torus l, P.principalNilpotent⁆ = T.e ⟨j, hj⟩ := by
      rw [LanglandsSatake.principalNilpotent_eq_sum_rootVector P hR, ← hT, lie_sum,
        Finset.sum_eq_single ⟨j, hj⟩ (fun q _ hq => by
          rw [T.lie_torus_e, hl, if_neg hq, zero_smul]) (by simp),
        T.lie_torus_e, hl, if_pos rfl, one_smul]
    have hlξ : ⁅torusLie P.torus l, ξ⁆ = 0 := by
      rw [hξsum, lie_sum]
      refine Finset.sum_eq_zero fun i hi => ?_
      rw [lie_smul, F.lie_torus, hf i, map_sum, Finset.sum_eq_zero, zero_smul, smul_zero]
      intro q hq
      rw [map_zsmul, hl ⟨q, hq⟩]
      rcases eq_or_ne q j with rfl | hqj
      · rw [hjJ i hi, zero_smul]
      · rw [if_neg (fun e => hqj (congrArg Subtype.val e)), smul_zero]
    have h2 : ⁅P.principalNilpotent, ξ⁆ = 0 := LinearMap.mem_ker.1 hξ
    have h3 := congrArg (fun z => ⁅torusLie P.torus l, z⁆) h2
    rwa [leibniz_lie, he, hlξ, lie_zero, add_zero, lie_zero] at h3
  have hh : ∑ i, (c i * corootMap k R j (R.root i)) • F.rootVec i = 0 := by
    have h0 : ⁅torusLie P.torus (corootMap k R j), ξ⁆ = 0 := by
      rw [show torusLie P.torus (corootMap k R j) = ⁅T.e ⟨j, hj⟩, T.f ⟨j, hj⟩⁆ by
        rw [T.lie_e_f, if_pos rfl], lie_lie, hfξ, heξ, lie_zero, lie_zero, sub_self]
    rw [show ξ = ∑ i, c i • F.rootVec i from (Finsupp.linearCombination_apply _ _).trans
      (Finsupp.sum_fintype _ _ fun _ => zero_smul k _), lie_sum] at h0
    refine Eq.trans ?_ h0
    exact Finset.sum_congr rfl fun q _ => by rw [lie_smul, F.lie_torus, smul_smul]
  have hij := congrFun (F.eq_zero_of_torusLie_add_sum_eq_zero (l := 0)
    (by rw [hh, add_zero, ← torusLieHom_apply, map_zero])).2 i
  rw [Pi.zero_apply, mul_eq_zero, or_iff_right (Finsupp.mem_support_iff.1 hi), corootMap_apply,
    Int.cast_eq_zero, hf i, map_sum] at hij
  have hnp : ∀ q ∈ b.support, R.coroot' j (f i q • R.root q) ≤ 0 := fun q hq => by
    rw [map_zsmul, R.root_coroot'_eq_pairing, smul_eq_mul]
    rcases eq_or_ne q j with rfl | hqj
    · rw [hjJ i hi, zero_mul]
    refine mul_nonpos_of_nonneg_of_nonpos (hfpos i hi q) ?_
    simpa [← R.algebraMap_pairingIn ℤ] using b.pairingIn_le_zero_of_ne hqj hq hj
  have := (Finset.sum_eq_zero_iff_of_nonpos hnp).1 hij l hl
  rw [map_zsmul, R.root_coroot'_eq_pairing, smul_eq_mul, mul_eq_zero] at this
  exact this.resolve_right fun e => hjl (R.pairing_eq_zero_iff.1 e)

omit [R.IsReduced] in
/-- **Independent positive vectors of the centraliser move such a vector independently.** -/
theorem linearIndependent_option_lowest (hH : IsReductive k H)
    (hR : P.HasBasedRootDatum R b) (V : FDComod k H) {ν : X} {v : V}
    (hv : v ∈ FDComod.weightSpace P.torus V ν) (hv0 : v ≠ 0)
    (hmin : ∀ χ, FDComod.weightSpace P.torus V χ ≠ ⊥ →
      R.toLinearMap ν b.flip.twoRho ≤ R.toLinearMap χ b.flip.twoRho)
    (hanti : ∀ j ∈ b.support, R.coroot' j ν ≤ 0)
    (hreach : ∀ J : Set ι, (∀ j ∈ b.support, R.coroot' j ν ≠ 0 → j ∈ J) →
      (∀ i ∈ b.support, ∀ j ∈ b.support, i ∈ J → R.pairing i j ≠ 0 → j ∈ J) →
      ∀ j ∈ b.support, j ∈ J)
    {σ : Type w} {δ : σ → PointDerivation k H} (hδ : ∀ i, δ i ∈ principalCentralizer P ⊓
      ⨆ m : ℕ, rhoEigenspace P.torus (twoRhoCheckMap k b) ((2 * (m + 1) : ℕ) : k))
    (hind : LinearIndependent k δ) :
    LinearIndependent k fun i : Option σ =>
      i.elim v fun i => PointDerivation.differential V (δ i) v := by
  obtain ⟨hred, -⟩ := SatakeCategory.exists_rootDecomposition_pinning hH hR
  obtain ⟨f, hf, hfξ⟩ := exists_dual_lowest P.torus V hv hv0 hmin
  let ev : PointDerivation k H →ₗ[k] V :=
    (LinearMap.applyₗ v).comp (PointDerivation.differential V).toLinearMap
  refine linearIndependent_option.2 ⟨hind.map (f := ev) (Submodule.disjoint_def.2 fun ξ hξ h0 => ?_),
    fun hmem => ?_⟩
  · obtain ⟨h1, h2⟩ := Submodule.span_le.2 (Set.range_subset_iff.2 hδ) hξ
    exact eq_zero_of_centralizer_lowest_eq_zero hH hR V hv hv0 hmin hanti hreach h1 h2 h0
  · have h := (Submodule.span_le (p := LinearMap.ker f)).2 (Set.range_subset_iff.2 fun i =>
      LinearMap.mem_ker.2 (LinearMap.congr_fun (hfξ _ (hδ i).2) v)) hmem
    exact one_ne_zero (hf.symm.trans (LinearMap.mem_ker.1 h))

end SatakeTheory

end
