import Canon.Lemmas.SatakeTheory.Package.SatakeTheory.PinningPart2.Distributions
import Canon.Lemmas.SatakeTheory.Package.SatakeTheory.PinningPart2.LowestVectorSeparation
import Canon.Lemmas.SatakeTheory.Package.SatakeTheory.PrincipalCentralizer.Commutative

/-!
# Families that agree with the centraliser on the lowest vectors of a cofinal family

Fix in each class of weights modulo the root lattice a vector and tensor it repeatedly with one
vector `w` of least degree, of a weight in the root lattice that is antidominant and not zero on
any component of the Dynkin diagram. A natural family of endomorphisms that acts on each class of
irreducible representations by the algebra of the centraliser of the principal nilpotent and kills
one of these vectors kills the shorter ones of its class; if it kills all of them it is zero. So a
class of the affine Grassmannian that acts as a vector of the centraliser on the lowest vectors of
a cofinal family acts as it everywhere.

## Main results

* `SatakeTheory.exists_torusLie_add_positive`: the centraliser is a central torus part and a
  positive one.
* `SatakeTheory.TopFamily.apply_eq_zero_of_le`: killing passes to shorter vectors.
* `SatakeTheory.TopFamily.eq_zero_of_forall_apply_eq_zero`: the separation.
-/

noncomputable section

open CategoryTheory HopfAlgebra Module RootPairing WithConv

open scoped TensorProduct

universe u v

namespace SatakePackage.SatakeTheory

open _root_.SatakeTheory

open SatakePackage

attribute [local instance 100] LieRing.ofAssociativeRing

attribute [local instance 50] LieAlgebra.toModule

variable {k : Type u} [Field k] [CharZero k] [IsAlgClosed k] {H : Type u} [CommRing H]
  [HopfAlgebra k H] {X : Type u} [AddCommGroup X] [Module.Free ℤ X] [Module.Finite ℤ X]
  [ConnectedSpace (PrimeSpectrum H)] [Algebra.FiniteType k H] {ι : Type u} [Fintype ι]
  {Y : Type u} [AddCommGroup Y] {R : RootDatum ι X Y} {b : R.Base} {P : Pinning k H X}

/-- The positive part of the centraliser of the principal nilpotent. -/
abbrev positiveCentralizer (P : Pinning k H X) (b : R.Base) :
    Submodule k (PointDerivation k H) :=
  principalCentralizer P ⊓
    ⨆ m : ℕ, rhoEigenspace P.torus (twoRhoCheckMap k b) ((2 * (m + 1) : ℕ) : k)

/-- **A vector of the centraliser is a central torus vector and one of positive degree.** -/
theorem exists_torusLie_add_positive (hH : IsReductive k H) (hR : P.HasBasedRootDatum R b)
    {ξ : PointDerivation k H} (hξ : ξ ∈ principalCentralizer P) :
    ∃ l : X →+ k, (∀ x ∈ AddSubgroup.closure (R.root '' b.support), l x = 0) ∧
      ξ - torusLie P.torus l ∈ positiveCentralizer P b := by
  classical
  obtain ⟨hzero, -⟩ := rhoEigenspace_zero_and_iSup hH hR
  obtain ⟨_, ι₀, _, R₀, _, ⟨F₁⟩⟩ := SatakeCategory.exists_rootDecomposition_pinning hH hR
  obtain ⟨T, hT, -⟩ := P.exists_triangularFrame_borel F₁ hR
  set t := twoRhoCheckMap k b
  obtain ⟨c, hc, hsum⟩ := (Submodule.mem_iSup_iff_exists_finsupp _ ξ).1
    (centralizer_principalNilpotent_le hH hR hξ)
  obtain ⟨l, hl⟩ : c 0 ∈ LinearMap.range (torusLieHom P.torus) := by
    rw [← hzero]
    simpa using hc 0
  rw [torusLieHom_apply] at hl
  have hpos : ξ - torusLie P.torus l ∈
      ⨆ m : ℕ, rhoEigenspace P.torus t ((2 * (m + 1) : ℕ) : k) := by
    rw [hl, ← hsum, Finsupp.sum]
    by_cases h0 : 0 ∈ c.support
    · rw [← Finset.sum_erase_add _ _ h0, add_sub_cancel_right]
      refine sum_mem fun m hm => ?_
      obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (Finset.ne_of_mem_erase hm)
      exact Submodule.mem_iSup_of_mem m (hc _)
    · rw [Finsupp.notMem_support_iff.1 h0, sub_zero]
      refine sum_mem fun m hm => ?_
      obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (fun h : m = 0 => h0 (h ▸ hm))
      exact Submodule.mem_iSup_of_mem m (hc _)
  have hte : ⁅torusLie P.torus t, P.principalNilpotent⁆ = (2 : k) • P.principalNilpotent :=
    (principal_degree hH hR).1
  have htl : ⁅P.principalNilpotent, torusLie P.torus l⁆ = 0 := by
    -- its bracket with the principal nilpotent has degree two, that of the rest a higher one
    have h1 : ⁅P.principalNilpotent, torusLie P.torus l⁆ ∈ rhoEigenspace P.torus t 2 := by
      refine Module.End.mem_eigenspace_iff.2 ?_
      show ⁅torusLie P.torus t, ⁅P.principalNilpotent, torusLie P.torus l⁆⁆ = _
      rw [leibniz_lie, hte, lie_torusLie_torusLie, lie_zero, add_zero, smul_lie]
    have h2 : ⁅P.principalNilpotent, torusLie P.torus l⁆ ∈
        ⨆ (c : k) (_ : c ≠ 2), rhoEigenspace P.torus t c := by
      have h : ⁅P.principalNilpotent, torusLie P.torus l⁆ =
          -⁅P.principalNilpotent, ξ - torusLie P.torus l⁆ := by
        rw [lie_sub, show ⁅P.principalNilpotent, ξ⁆ = 0 from LinearMap.mem_ker.1 hξ, zero_sub,
          neg_neg]
      rw [h]
      refine neg_mem ?_
      have hm : ⁅P.principalNilpotent, ξ - torusLie P.torus l⁆ ∈
          (⨆ m : ℕ, rhoEigenspace P.torus t ((2 * (m + 1) : ℕ) : k)).map
            (LieModule.toEnd k _ _ P.principalNilpotent) := ⟨_, hpos, rfl⟩
      rw [Submodule.map_iSup] at hm
      refine (SetLike.le_def.1 (iSup_le fun m => ?_)) hm
      rintro _ ⟨η, hη, rfl⟩
      refine Submodule.mem_iSup_of_mem (((2 * (m + 1) : ℕ) : k) + 2)
        (Submodule.mem_iSup_of_mem ?_ ?_)
      · rw [ne_eq, add_eq_right, Nat.cast_eq_zero]
        omega
      · refine Module.End.mem_eigenspace_iff.2 ?_
        show ⁅torusLie P.torus t, ⁅P.principalNilpotent, η⁆⁆ = _
        rw [leibniz_lie, hte, smul_lie,
          show ⁅torusLie P.torus t, η⁆ = _ from Module.End.mem_eigenspace_iff.1 hη, lie_smul,
          ← add_smul, add_comm]
        rfl
    exact Submodule.disjoint_def.1 (Module.End.eigenspaces_iSupIndep _ 2) _ h1 h2
  have hroot : ∀ i : b.support, l (R.root i) = 0 := by
    intro i
    have he : P.principalNilpotent = ∑ i, T.e i := by
      rw [LanglandsSatake.principalNilpotent_eq_sum_rootVector P hR, hT]
    have h : ⁅⁅torusLie P.torus l, P.principalNilpotent⁆, T.f i⁆ = 0 := by
      rw [← lie_skew (torusLie P.torus l), htl, neg_zero, zero_lie]
    rw [he, lie_sum, sum_lie, Finset.sum_eq_single i (fun j _ hj => by
      rw [T.lie_torus_e, smul_lie, T.lie_e_f, if_neg hj, smul_zero]) (by simp),
      T.lie_torus_e, smul_lie, T.lie_e_f, if_pos rfl, smul_eq_zero] at h
    refine h.resolve_right fun h0 => ?_
    have h2 := DFunLike.congr_fun (torusLieHom_injective P.torus T.surjective
      (a₁ := corootMap k R i) (a₂ := 0) (by rw [map_zero]; exact h0)) (R.root i)
    rw [corootMap_apply, AddMonoidHom.zero_apply, Int.cast_eq_zero] at h2
    simp at h2
  refine ⟨l, fun x hx => ?_, ⟨(principalCentralizer P).sub_mem hξ (LinearMap.mem_ker.2 htl),
    hpos⟩⟩
  induction hx using AddSubgroup.closure_induction with
  | mem y hy =>
    obtain ⟨i, hi, rfl⟩ := hy
    exact hroot ⟨i, hi⟩
  | zero => exact map_zero l
  | add y z _ _ hy hz => rw [map_add, hy, hz, add_zero]
  | neg y _ hy => rw [map_neg, hy, neg_zero]

/-- In a class modulo the root lattice the centraliser acts by the algebra of its positive part. -/
theorem exists_adjoin_positive_act_eq (hH : IsReductive k H) (hR : P.HasBasedRootDatum R b)
    (x₀ : X) {u : WithConv (H →ₗ[k] k)} (hu : u ∈ centralizerAlgebra P) :
    ∃ u' ∈ Algebra.adjoin k (PointDerivation.toConvLieHom k H '' positiveCentralizer P b),
      ∀ (V : FDComod k H) (χ : X), ∀ x ∈ FDComod.weightSpace P.torus V χ,
        χ - x₀ ∈ AddSubgroup.closure (R.root '' b.support) →
          FDComod.act u.ofConv V x = FDComod.act u'.ofConv V x := by
  have hc := Algebra.isMulCommutative_adjoin k
    (s := PointDerivation.toConvLieHom k H '' principalCentralizer P) (by
      rintro _ ⟨ξ, hξ, rfl⟩ _ ⟨η, hη, rfl⟩
      refine sub_eq_zero.1 ?_
      rw [← Ring.lie_def, ← LieHom.map_lie, lie_eq_zero_of_mem_principalCentralizer hH hR hξ hη,
        map_zero])
  have hle : Algebra.adjoin k (PointDerivation.toConvLieHom k H '' positiveCentralizer P b) ≤
      centralizerAlgebra P := Algebra.adjoin_mono (Set.image_mono fun _ h => h.1)
  induction hu using Algebra.adjoin_induction with
  | mem v hv =>
    obtain ⟨ξ, hξ, rfl⟩ := hv
    obtain ⟨l, hl, hpos⟩ := exists_torusLie_add_positive hH hR hξ
    refine ⟨l x₀ • 1 + PointDerivation.toConvLieHom k H (ξ - torusLie P.torus l),
      add_mem (Subalgebra.smul_mem _ (one_mem _) _) (Algebra.subset_adjoin ⟨_, hpos, rfl⟩),
      fun V χ x hx hχ => ?_⟩
    have hlχ : l χ = l x₀ := sub_eq_zero.1 (by rw [← map_sub]; exact hl _ hχ)
    show V.lieAction ξ x = V.toRightComodule.convAction (_ + _) x
    rw [map_add, map_smul, map_one, LinearMap.add_apply, LinearMap.smul_apply,
      Module.End.one_apply, ← hlχ, ← V.lieAction_torusLie_of_mem hx l]
    show _ = _ + V.lieAction (ξ - torusLie P.torus l) x
    rw [map_sub, LinearMap.sub_apply, add_sub_cancel]
  | algebraMap r => exact ⟨_, Subalgebra.algebraMap_mem _ r, fun _ _ _ _ _ => rfl⟩
  | add v v' _ _ hv hv' =>
    obtain ⟨a, ha, hva⟩ := hv
    obtain ⟨a', ha', hva'⟩ := hv'
    refine ⟨a + a', add_mem ha ha', fun V χ x hx hχ => ?_⟩
    rw [ofConv_add, ofConv_add, FDComod.act_add, FDComod.act_add, LinearMap.add_apply,
      LinearMap.add_apply, hva V χ x hx hχ, hva' V χ x hx hχ]
  | mul v v' hv₀ _ hv hv' =>
    obtain ⟨a, ha, hva⟩ := hv
    obtain ⟨a', ha', hva'⟩ := hv'
    refine ⟨a' * a, mul_mem ha' ha, fun V χ x hx hχ => ?_⟩
    rw [act_mul_apply, hva' V χ x hx hχ, ← act_mul_apply, setLike_mul_comm hv₀ (hle ha'),
      act_mul_apply, hva V χ x hx hχ, ← act_mul_apply]

/-- On the weight vectors of each class a natural family acting on irreducible representations by
the centraliser acts by the algebra of its positive part. -/
theorem exists_adjoin_positive_apply_eq (hH : IsReductive k H)
    (hR : P.HasBasedRootDatum R b) (T : ∀ V : FDComod k H, Module.End k V)
    (hnat : ∀ {V W : FDComod k H} (f : V ⟶ W),
      FDComod.Hom.toLinearMap f ∘ₗ T V = T W ∘ₗ FDComod.Hom.toLinearMap f)
    (hact : ∀ x₀ : X, ∃ u ∈ centralizerAlgebra P,
      ∀ (V : FDComod k H) [Simple V] (χ : X), FDComod.weightSpace P.torus V χ ≠ ⊥ →
        χ - x₀ ∈ AddSubgroup.closure (R.root '' b.support) → T V = FDComod.act u.ofConv V)
    (x₀ : X) :
    ∃ u' ∈ Algebra.adjoin k (PointDerivation.toConvLieHom k H '' positiveCentralizer P b),
      ∀ (V : FDComod k H) (χ : X), ∀ x ∈ FDComod.weightSpace P.torus V χ,
        χ - x₀ ∈ AddSubgroup.closure (R.root '' b.support) →
          T V x = FDComod.act u'.ofConv V x := by
  classical
  obtain ⟨u, hu, hTu⟩ := hact x₀
  obtain ⟨u', hu', huu'⟩ := exists_adjoin_positive_act_eq hH hR x₀ hu
  refine ⟨u', hu', fun W χ y hy hχ => ?_⟩
  rw [← huu' W χ y hy hχ]
  obtain ⟨n, S, bc, hS, ⟨hbc⟩, ⟨e⟩⟩ := hH.isSemisimple_comod.isSemisimpleObject W
  let D := T W - FDComod.act u.ofConv W
  suffices hD : D y = 0 from sub_eq_zero.1 hD
  have hid : ∑ i, (e.hom ≫ bc.π i) ≫ (bc.ι i ≫ e.inv) = 𝟙 W := by
    rw [Finset.sum_congr rfl fun i _ => show (e.hom ≫ bc.π i) ≫ (bc.ι i ≫ e.inv) =
        e.hom ≫ (bc.π i ≫ bc.ι i) ≫ e.inv by simp only [Category.assoc],
      ← Preadditive.comp_sum, ← Preadditive.sum_comp, Limits.IsBilimit.total hbc,
      Category.id_comp, e.hom_inv_id]
  have hy' := LinearMap.congr_fun (congrArg FDComod.Hom.toLinearMap hid) y
  rw [FDComod.toLinearMap_sum, LinearMap.sum_apply] at hy'
  rw [show y = (FDComod.Hom.toLinearMap (𝟙 W)) y from rfl, ← hy', map_sum]
  refine Finset.sum_eq_zero fun i _ => ?_
  set y' := FDComod.Hom.toLinearMap (e.hom ≫ bc.π i) y
  show D (FDComod.Hom.toLinearMap (bc.ι i ≫ e.inv) y') = 0
  by_cases hy0 : y' = 0
  · rw [hy0, map_zero, map_zero]
  have := hS i
  have hTS := hTu (S i) χ ((Submodule.ne_bot_iff _).2
    ⟨y', SatakeCategory.map_mem_weightSpace P.torus _ hy, hy0⟩) hχ
  simp only [D, LinearMap.sub_apply, sub_eq_zero]
  refine (LinearMap.congr_fun (hnat (bc.ι i ≫ e.inv)) y').symm.trans ?_
  rw [hTS]
  exact LinearMap.congr_fun (FDComod.act_comm u.ofConv (bc.ι i ≫ e.inv)) y'

/-- A vector `w` of least degree of weight `ν` in the root lattice, antidominant and non-zero on
every component of the Dynkin diagram, and in each class a sequence of vectors, each going to its
predecessor tensored with `w`. -/
structure TopFamily (P : Pinning k H X) (b : R.Base) where
  /-- The indices of the sequences. -/
  Idx : Type v
  /-- The representation of `w`. -/
  W : FDComod k H
  /-- The weight of `w`. -/
  ν : X
  /-- The vector to tensor with. -/
  w : W
  w_ne_zero : w ≠ 0
  w_mem : w ∈ FDComod.weightSpace P.torus W ν
  le_degree : ∀ χ, FDComod.weightSpace P.torus W χ ≠ ⊥ →
    R.toLinearMap ν b.flip.twoRho ≤ R.toLinearMap χ b.flip.twoRho
  antidominant : ∀ j ∈ b.support, R.coroot' j ν ≤ 0
  reach : ∀ J : Set ι, (∀ j ∈ b.support, R.coroot' j ν ≠ 0 → j ∈ J) →
    (∀ i ∈ b.support, ∀ j ∈ b.support, i ∈ J → R.pairing i j ≠ 0 → j ∈ J) →
    ∀ j ∈ b.support, j ∈ J
  mem_closure : ν ∈ AddSubgroup.closure (R.root '' b.support)
  /-- The class of each sequence. -/
  base : Idx → X
  exists_base : ∀ x : X, ∃ q, base q - x ∈ AddSubgroup.closure (R.root '' b.support)
  /-- The representations. -/
  obj : Idx → ℕ → FDComod k H
  /-- The vectors. -/
  vec : ∀ q n, obj q n
  vec_mem : ∀ q n, vec q n ∈ FDComod.weightSpace P.torus (obj q n) (base q + n • ν)
  vec_ne_zero : ∀ q, vec q 0 ≠ 0
  exists_step : ∀ q n, ∃ f : obj q (n + 1) ⟶ (obj q n).tensorObj W,
    FDComod.Hom.toLinearMap f (vec q (n + 1)) = vec q n ⊗ₜ[k] w

variable (A : TopFamily P b) (hH : IsReductive k H) (hR : P.HasBasedRootDatum R b)
  {T : ∀ V : FDComod k H, Module.End k V}
  (hnat : ∀ {V W : FDComod k H} (f : V ⟶ W),
    FDComod.Hom.toLinearMap f ∘ₗ T V = T W ∘ₗ FDComod.Hom.toLinearMap f)
  (hact : ∀ x₀ : X, ∃ u ∈ centralizerAlgebra P,
    ∀ (V : FDComod k H) [Simple V] (χ : X), FDComod.weightSpace P.torus V χ ≠ ⊥ →
      χ - x₀ ∈ AddSubgroup.closure (R.root '' b.support) → T V = FDComod.act u.ofConv V)

include hH hR hnat hact

/-- **Killing a vector of a sequence is killing the shorter ones.** -/
theorem TopFamily.apply_eq_zero_of_le {q : A.Idx} {M N : ℕ}
    (h : T (A.obj q M) (A.vec q M) = 0) (hNM : N ≤ M) : T (A.obj q N) (A.vec q N) = 0 := by
  obtain ⟨u, hu, hTu⟩ := exists_adjoin_positive_apply_eq hH hR T hnat hact (A.base q)
  have hcl : ∀ n : ℕ, A.base q + n • A.ν - A.base q ∈
      AddSubgroup.closure (R.root '' b.support) := fun n => by
    rw [add_sub_cancel_left]
    exact nsmul_mem A.mem_closure n
  rw [hTu _ _ _ (A.vec_mem q N) (hcl N)]
  rw [hTu _ _ _ (A.vec_mem q M) (hcl M)] at h
  obtain ⟨f, hf, hfξ⟩ := exists_dual_lowest P.torus A.W A.w_mem A.w_ne_zero A.le_degree
  induction hNM using Nat.decreasingInduction with
  | self => exact h
  | of_succ n _ ih =>
    obtain ⟨g, hg⟩ := A.exists_step q n
    have h1 : FDComod.act u.ofConv ((A.obj q n).tensorObj A.W) (A.vec q n ⊗ₜ[k] A.w) = 0 := by
      rw [← hg]
      refine (LinearMap.congr_fun (FDComod.act_comm u.ofConv g) _).symm.trans ?_
      rw [LinearMap.comp_apply, ih, map_zero]
    have h2 := contract_act_of_comp_eq_zero (A.obj q n) A.W (fun ξ hξ => hfξ ξ hξ.2) hu
      (A.vec q n ⊗ₜ[k] A.w)
    rw [h1, map_zero, map_zero, LinearMap.lTensor_tmul, TensorProduct.rid_tmul, hf, one_smul]
      at h2
    exact h2.symm

/-- **A family that kills all the vectors is zero.** -/
theorem TopFamily.eq_zero_of_forall_apply_eq_zero
    (h : ∀ q n, T (A.obj q n) (A.vec q n) = 0) (V : FDComod k H) : T V = 0 := by
  classical
  refine LinearMap.ext fun z => ?_
  have hz : z ∈ ⨆ χ, FDComod.weightSpace P.torus V χ := by rw [FDComod.iSup_weightSpace]; trivial
  induction hz using Submodule.iSup_induction' with
  | zero => simp
  | add a c _ _ ha hc => rw [map_add, map_add, ha, hc]
  | mem χ x hx =>
    obtain ⟨q, hq⟩ := A.exists_base χ
    obtain ⟨u, hu, hTu⟩ := exists_adjoin_positive_apply_eq hH hR T hnat hact (A.base q)
    -- a basis of the positive part
    let e := Module.finBasis k (positiveCentralizer P b)
    let δ := fun i => (e i : PointDerivation k H)
    have hgen : Algebra.adjoin k (PointDerivation.toConvLieHom k H '' positiveCentralizer P b) ≤
        Algebra.adjoin k (Set.range fun i => toConv (PointDerivation.toForm k H (δ i))) := by
      refine Algebra.adjoin_le ?_
      rintro _ ⟨η, hη, rfl⟩
      have h := congrArg (fun z : positiveCentralizer P b =>
        PointDerivation.toConvLieHom k H z.1) (e.sum_repr ⟨η, hη⟩)
      simp only [Submodule.coe_sum, Submodule.coe_smul, map_sum, map_smul] at h
      rw [← h]
      exact sum_mem fun i _ => Subalgebra.smul_mem _
        (Algebra.subset_adjoin (Set.mem_range_self (f := fun i =>
          toConv (PointDerivation.toForm k H (δ i))) i)) _
    have hcomm : ∀ i j, Commute (toConv (PointDerivation.toForm k H (δ i)))
        (toConv (PointDerivation.toForm k H (δ j))) := fun i j => by
      rw [← PointDerivation.toConvLieHom_apply, ← PointDerivation.toConvLieHom_apply]
      refine sub_eq_zero.1 ?_
      rw [← Ring.lie_def, ← LieHom.map_lie,
        lie_eq_zero_of_mem_principalCentralizer hH hR (e i).2.1 (e j).2.1, map_zero]
    choose g hg using A.exists_step q
    have hu0 : u = 0 := eq_zero_of_forall_act_eq_zero δ hcomm A.W A.w
      (linearIndependent_option_lowest hH hR A.W A.w_mem A.w_ne_zero A.le_degree A.antidominant
        A.reach (fun i => (e i).2) (e.linearIndependent.map'
          (positiveCentralizer P b).subtype (Submodule.ker_subtype _)))
      (A.obj q) (A.vec q) (A.vec_ne_zero q) g hg (hgen hu) fun n => by
        rw [← hTu _ _ _ (A.vec_mem q n) (by
          rw [add_sub_cancel_left]
          exact nsmul_mem A.mem_closure n), h q n]
    rw [hTu V χ x hx (by simpa using neg_mem hq), hu0]
    exact congrFun (congrArg DFunLike.coe (map_zero V.toRightComodule.convAction)) x

end SatakePackage.SatakeTheory

end
