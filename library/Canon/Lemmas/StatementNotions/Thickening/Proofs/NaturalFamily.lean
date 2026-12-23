/-
Natural families of operators that commute with the small quantum group.
-/
import Canon.Lemmas.StatementNotions.AzumayaFibre.Central
import Canon.Lemmas.StatementNotions.AzumayaFibre.Proofs.LoopDerivation
import Canon.Lemmas.StatementNotions.AzumayaFibre.Proofs.Resolution
import Canon.Lemmas.StatementNotions.SurfaceRelations.ReductiveGroup

/-!
# Natural families that commute with the small quantum group

Operators on the objects of finite rank that commute with all maps and with the small quantum group
act on the pull-back of an irreducible representation of the classical group by a scalar: an exact
sequence of the representation gives a derivation at the counit of the De Concini–Kac form, which
has none.  So a point derivation that acts through such a family is central in the Lie algebra.

## Main results

* `StatementNotions.Thickening.eq_zero_of_map_mul`: the derivations at the counit.
* `StatementNotions.Thickening.eq_zero_of_commute_rep`: the point derivations.
-/

open TensorProduct QuantumGroup ReductiveDatum envelopingAlgebra AffineGroup
open ChainFactorization ShortProofs.GoodLocus
open HopfAlgebra (PointDerivation)
open ChainFactorization.IsFrobeniusMap (pullFree)

noncomputable section

namespace StatementNotions.Thickening

open SmallHopf AzumayaFibre SurfaceRelations

/-- The action on the tensor product with the trivial representation. -/
private theorem tensorRep_counit {k H V : Type*} [Field k] [Ring H] [HopfAlgebra k H]
    [AddCommGroup V] [Module k V] (ρ : H →ₐ[k] Module.End k V) (h : H) :
    Hopf.tensorRep ρ ((Algebra.ofId k (Module.End k k)).comp (Bialgebra.counitAlgHom k H)) h =
      (ρ h).rTensor k := by
  have e (t : H ⊗[k] H) : Module.endTensorEndAlgHom (R := k) (S := k) (A := k)
      (Algebra.TensorProduct.map ρ ((Algebra.ofId k (Module.End k k)).comp
        (Bialgebra.counitAlgHom k H)) t) =
      (ρ (TensorProduct.rid k _ (Coalgebra.counit.lTensor _ t))).rTensor k := by
    induction t using TensorProduct.induction_on with
    | zero => simp
    | add x y hx hy => simp only [map_add, hx, hy, LinearMap.rTensor_add]
    | tmul x y =>
      rw [LinearMap.lTensor_tmul, TensorProduct.rid_tmul, map_smul, LinearMap.rTensor_smul]
      exact TensorProduct.ext' fun v w => tmul_smul (Coalgebra.counit (R := k) y) (ρ x v) w
  refine (e _).trans ?_
  rw [RingHom.coe_coe, Bialgebra.comulAlgHom_apply, Coalgebra.lTensor_counit_comul,
    TensorProduct.rid_tmul, one_smul]

variable {I : Type} [Fintype I] {Λ : Type} [AddCommGroup Λ] [Module.Free ℤ Λ] [Module.Finite ℤ Λ]
  {G : ReductiveDatum I Λ} {q : ℂˣ} [hq : Fact (G.IsFrobeniusOrder q)]

open Uq.deConciniKacSpecialization in
/-- The De Concini–Kac form has no derivations at its counit. -/
theorem eq_zero_of_map_mul [DecidableEq I] {N : Type*} [AddCommGroup N] [Module ℂ N]
    {δ : Uq.deConciniKacSpecialization ℂ G.cartan q →ₗ[ℂ] N} (hδ : ∀ y z, δ (y * z) =
      Uq.counitSpec ℂ G.cartan q z • δ y + Uq.counitSpec ℂ G.cartan q y • δ z) : δ = 0 := by
  have h1 : δ 1 = 0 := by
    have h := hδ 1 1
    rwa [mul_one, map_one (Uq.counitSpec ℂ G.cartan q), one_smul, left_eq_add] at h
  have hq2 (i : I) :
      q ^ (RootDatum.rootLattice G.cartan).pairing i (Finsupp.single i 1) ≠ 1 := fun h => by
    refine isGoodValue.sub_inv_ne_zero (C := G.cartan) (ζ := q) i (sub_eq_zero.2 ?_)
    rw [Units.val_inj, eq_inv_iff_mul_eq_one, ← h, ← pow_add, ← zpow_natCast]
    simp [RootDatum.rootLattice, G.cartan.cartan_diag, mul_two]
  have hc {c : ℂˣ} (hc : c ≠ 1) {x : N} (h : x = (c : ℂ) • x) : x = 0 := by
    have h' : ((c : ℂ) - 1) • x = 0 := by rw [sub_smul, one_smul, ← h, sub_self]
    exact (smul_eq_zero.1 h').resolve_left (sub_ne_zero.2 (Units.val_eq_one.not.2 hc))
  have hE (i : I) : δ (E ℂ G.cartan q i) = 0 := by
    have h := congrArg δ (K_mul_E ℂ G.cartan q (Finsupp.single i 1) i)
    rw [hδ, map_smul, hδ, Uq.counitSpec_K, Uq.counitSpec_E, zero_smul, zero_add, one_smul,
      add_zero] at h
    exact hc (hq2 i) h
  have hF (i : I) : δ (F ℂ G.cartan q i) = 0 := by
    have h := congrArg δ (K_mul_F ℂ G.cartan q (Finsupp.single i 1) i)
    rw [hδ, map_smul, hδ, Uq.counitSpec_K, Uq.counitSpec_F, zero_smul, zero_add, one_smul,
      add_zero, zpow_neg] at h
    exact hc (inv_ne_one.2 (hq2 i)) h
  have hK (μ ν : I →₀ ℤ) : δ (K ℂ G.cartan q (μ + ν)) =
      δ (K ℂ G.cartan q μ) + δ (K ℂ G.cartan q ν) := by
    rw [← (K_relations ℂ G.cartan q).2, hδ, Uq.counitSpec_K, Uq.counitSpec_K, one_smul, one_smul]
  let f : (I →₀ ℤ) →+ N := AddMonoidHom.mk' (fun μ => δ (K ℂ G.cartan q μ)) hK
  have hf : f = 0 := by
    refine Finsupp.addHom_ext' fun i => AddMonoidHom.ext_int ?_
    have h := congrArg δ (E_mul_F_sub ℂ G.cartan q i)
    simp only [map_smul, map_sub, hδ, hE, hF, smul_zero, add_zero, sub_zero] at h
    have h' : f ((RootDatum.rootLattice G.cartan).root i) =
      -f ((RootDatum.rootLattice G.cartan).root i) := by
      rw [← map_neg]
      exact sub_eq_zero.1 h
    rw [eq_neg_iff_add_eq_zero, ← two_smul ℂ] at h'
    exact (smul_eq_zero.1 h').resolve_left two_ne_zero
  let S : Subalgebra ℂ (Uq.deConciniKacSpecialization ℂ G.cartan q) :=
    { LinearMap.ker δ with
      mul_mem' := fun {a b} (ha : δ a = 0) (hb : δ b = 0) =>
        show δ (a * b) = 0 by rw [hδ, ha, hb, smul_zero, smul_zero, add_zero]
      one_mem' := h1
      algebraMap_mem' := fun c => show δ _ = 0 by
        rw [Algebra.algebraMap_eq_smul_one, map_smul, h1, smul_zero] }
  have hS : S = ⊤ := by
    rw [eq_top_iff, ← adjoin_eq_top ℂ G.cartan q]
    refine Algebra.adjoin_le ?_
    rintro x ((⟨i, rfl⟩ | ⟨i, rfl⟩) | ⟨μ, rfl⟩)
    exacts [hE i, hF i, DFunLike.congr_fun hf μ]
  exact LinearMap.ext fun x => (hS.ge Algebra.mem_top : x ∈ S)

/-- Operators that commute with Serre's Lie algebra on an irreducible representation commute with
all elements of the enveloping algebra. -/
theorem commute_of_serreMap [DecidableEq I] {L : ClassicalRep G ℂ} [Module.Finite ℂ L.V]
    (hL : Hopf.IsIrreducibleRep L.ρ) {a : Module.End ℂ L.V}
    (ha : ∀ x, Commute a (L.ρ (ι G ℂ (serreMap G x)))) (u : G.envelopingAlgebra ℂ) :
    Commute a (L.ρ u) := by
  have : Nontrivial L.V := hL.1
  have hz {z : G.lieAlgebra ℂ} (hz : ∀ x : G.lieAlgebra ℂ, ⁅x, z⁆ = 0) :
      Commute a (L.ρ (ι G ℂ z)) := by
    obtain ⟨c, hc⟩ := Module.End.exists_eigenvalue (L.ρ (ι G ℂ z))
    have h := (hL.2 ((L.ρ (ι G ℂ z)).eigenspace c) fun b v hv => by
      rw [Module.End.mem_eigenspace_iff] at hv ⊢
      rw [← Module.End.mul_apply, ← map_mul, QuantumReduction.ι_mul_comm hz, map_mul,
        Module.End.mul_apply, hv, map_smul]).resolve_left hc
    have h' : L.ρ (ι G ℂ z) = algebraMap ℂ _ c := LinearMap.ext fun v =>
      Module.End.mem_eigenspace_iff.1 (h.ge Submodule.mem_top)
    rw [h']
    exact (Algebra.commutes c a).symm
  let T : Subalgebra ℂ (G.envelopingAlgebra ℂ) := (Subalgebra.centralizer ℂ {a}).comap L.ρ
  have hT {u : G.envelopingAlgebra ℂ} : u ∈ T ↔ Commute a (L.ρ u) := by
    simp [T, Subalgebra.mem_centralizer_iff, commute_iff_eq]
  let S : LieSubalgebra ℂ (G.lieAlgebra ℂ) :=
    { (Subalgebra.toSubmodule T).comap (ιLinear G ℂ) with
      lie_mem' := fun {x y} (hx : ι G ℂ x ∈ T) (hy : ι G ℂ y ∈ T) => by
        change ι G ℂ ⁅x, y⁆ ∈ T
        rw [ι_lie]
        exact sub_mem (mul_mem hx hy) (mul_mem hy hx) }
  have hS (x) : serreMap G x ∈ S := hT.2 (ha x)
  have hgen (i : I) := Canon.SerreAlgebra.lift_gen (k := ℂ) G.isSerreFamily_lieAlgebra i
  have h : Algebra.adjoin ℂ (LinearMap.range (ιLinear G ℂ) : Set (G.envelopingAlgebra ℂ)) ≤ T := by
    refine Algebra.adjoin_le ?_
    rintro _ ⟨x, rfl⟩
    refine lieAlgebra.mem_of_generators G ℂ S (fun μ => ?_) (fun i => ?_) (fun i => ?_) x
    · obtain ⟨c, hc⟩ := QuantumReduction.exists_central_sub G μ
      rw [← sub_add_cancel (lieAlgebra.h G ℂ μ) (∑ i, c i • lieAlgebra.h G ℂ (G.coroot i))]
      exact add_mem (hT.2 (hz hc)) (sum_mem fun i _ => S.smul_mem _ ((hgen i).1 ▸ hS _))
    · exact (hgen i).2.1 ▸ hS _
    · exact (hgen i).2.2 ▸ hS _
  rw [adjoin_range_ιLinear] at h
  exact hT.1 (h Algebra.mem_top)

/-- Natural operators that commute with the small quantum group commute with Serre's Lie algebra on
irreducible representations. -/
theorem apply_serreMap_eq [DecidableEq I] {ξ : ∀ V : FreeLusztigRep G ℂ q, Module.End ℂ V.obj.V}
    (hξ : ∀ {V W : FreeLusztigRep G ℂ q} (f : V ⟶ W), f.hom.1 ∘ₗ ξ V = ξ W ∘ₗ f.hom.1)
    (hu : ∀ V h, Commute (ξ V) (rep V h)) {L : ClassicalRep G ℂ} [Module.Finite ℂ L.V]
    (hL : Hopf.IsIrreducibleRep L.ρ) (x : Matrix.ToLieAlgebra ℂ G.cartan.cartan) (v : L.V) :
    ξ (pullFree hq.1 L) (L.ρ (ι G ℂ (serreMap G x)) v) =
      L.ρ (ι G ℂ (serreMap G x)) (ξ (pullFree hq.1 L) v) := by
  obtain ⟨w, hw⟩ := G.isFiniteType.exists_isLongestWord
  obtain ⟨b, hb⟩ := exists_basis_resolution (q := q) hw
  obtain ⟨V', V, β, α, γ, s, d, hβ, hβα, hαγ, hs, hd, hdα, hdf⟩ := hb L hL
  let a : Module.End ℂ L.V := ξ (pullFree hq.1 L)
  have hN {V V' : FreeLusztigRep G ℂ q} (f : V ⟶ V') :
      f.hom.1.rTensor ℂ ∘ₗ (ξ V).rTensor ℂ = (ξ V').rTensor ℂ ∘ₗ f.hom.1.rTensor ℂ := by
    rw [← LinearMap.rTensor_comp, hξ, LinearMap.rTensor_comp]
  have hX (V : FreeLusztigRep G ℂ q) (h : SmallHopf G q) :
      Commute ((ξ V).rTensor ℂ) (Hopf.tensorRep (rep V) ((Algebra.ofId ℂ (Module.End ℂ ℂ)).comp
        (Bialgebra.counitAlgHom ℂ (SmallHopf G q))) h) := by
    rw [tensorRep_counit, commute_iff_eq, ← LinearMap.rTensor_mul, (hu V h).eq,
      LinearMap.rTensor_mul]
  have hβε (y : Uq.deConciniKacSpecialization ℂ G.cartan q) :
      rep V' (specToSmallHopf G q y) ∘ₗ β.hom.1 = Uq.counitSpec ℂ G.cartan q y • β.hom.1 := by
    rw [← comp_rep, ← counit_specToSmallHopf]
    refine LinearMap.ext fun v => ?_
    have hv := rep_apply_of_mem_smallInvariants (V := pullFree hq.1 L) (v := v)
      ((IsFrobeniusMap.smallInvariants_pullFree hq.1 L).ge Submodule.mem_top)
      (specToSmallHopf G q y)
    exact (congrArg β.hom.1 hv).trans (map_smul _ _ _)
  have key (j) : a * L.ρ (ι G ℂ (serreMap G (b j))) = L.ρ (ι G ℂ (serreMap G (b j))) * a := by
    refine LinearMap.ext fun v => Module.eval_apply_injective ℂ <| LinearMap.ext fun η => ?_
    obtain ⟨δ, hδ, hδf⟩ := exists_derivation (Uq.comulSpec G.isFiniteType isGoodValue)
      (Uq.counitSpec ℂ G.cartan q)
      (DFunLike.congr_fun (Uq.counitSpec_rTensor G.isFiniteType isGoodValue)) (specToSmallHopf G q)
      comul_specToSmallHopf _ (rep V) (rep V') hβ hβα hαγ (LinearMap.ext hs) hβε (comp_rep α) hd
      hdα (hN β).symm (hN α) (hN γ) (hX V) (hX V') v η
    have h0 : δ = 0 := eq_zero_of_map_mul fun y z => by
      rw [hδ, AlgHom.comp_apply, AlgHom.comp_apply, Algebra.ofId_apply, Algebra.ofId_apply,
        ← Algebra.commutes, ← Algebra.smul_def, ← Algebra.smul_def, ← counit_specToSmallHopf,
        ← counit_specToSmallHopf]
      rfl
    have h : δ _ = η (a (L.ρ (ι G ℂ (serreMap G (b j))) v) -
      L.ρ (ι G ℂ (serreMap G (b j))) (a v)) • (1 : Module.End ℂ ℂ) :=
      hδf (centralParameter G q w j) (L.ρ (ι G ℂ (serreMap G (b j))))
      (lTensor_comulSpec_of_mem_lCenter hw (centralParameter_mem_lCenter hw j))
      (specToSmallHopf_centralParameter hw j) (LinearMap.ext (hdf j))
    rw [h0, LinearMap.zero_apply, eq_comm, smul_eq_zero, or_iff_left one_ne_zero, map_sub] at h
    exact sub_eq_zero.1 h
  let f : Matrix.ToLieAlgebra ℂ G.cartan.cartan →ₗ[ℂ] Module.End ℂ L.V :=
    L.ρ.toLinearMap ∘ₗ ιLinear G ℂ ∘ₗ (serreMap G).toLinearMap
  have hf : LinearMap.mulLeft ℂ a ∘ₗ f = LinearMap.mulRight ℂ a ∘ₗ f := b.ext key
  exact LinearMap.congr_fun (LinearMap.congr_fun hf x) v

/-- **Natural operators that commute with the small quantum group** act on the pull-backs through no
point derivation that kills the characters. -/
theorem eq_zero_of_commute_rep {ξ : ∀ V : FreeLusztigRep G ℂ q, Module.End ℂ V.obj.V}
    (hξ : ∀ {V W : FreeLusztigRep G ℂ q} (f : V ⟶ W), f.hom.1 ∘ₗ ξ V = ξ W ∘ₗ f.hom.1)
    (hu : ∀ V h, Commute (ξ V) (rep V h)) {δ : PointDerivation ℂ (ClassicalFunctions G)}
    (hδ : ∀ (L : ClassicalRep G ℂ) [Module.Finite ℂ L.V] (v : L.V) (φ : Module.Dual ℂ L.V),
      PointDerivation.toForm ℂ _ δ (ClassicalFunctions.coeff L v φ) = φ (ξ (pullFree hq.1 L) v))
    (hχ : ∀ χ : ClassicalFunctions G, IsGroupLikeElem ℂ χ → PointDerivation.toForm ℂ _ δ χ = 0) :
    δ = 0 := by
  classical
  have := finiteType_classicalFunctions G
  have := isDomain_classicalFunctions G
  refine eq_zero_of_mem_center (SatakeCategory.isReductive_of_isActSemisimple
    (isActSemisimple_of_hasStableComplements (hasStableComplements_classicalFunctions G)))
    (fun y => ?_) hχ
  have h (L : ClassicalRep G ℂ) [Module.Finite ℂ L.V] (hL : Hopf.IsIrreducibleRep L.ρ)
      (a : Module.End ℂ L.V) (ha : ∀ v φ, φ (a v) =
        PointDerivation.toForm ℂ _ δ (ClassicalFunctions.coeff L v φ)) (u) :
      Commute a (L.ρ u) := by
    have e : a = ξ (pullFree hq.1 L) := LinearMap.ext fun v =>
      Module.eval_apply_injective ℂ <| LinearMap.ext fun φ => (ha v φ).trans (hδ L v φ)
    refine commute_of_serreMap hL (fun x => LinearMap.ext fun v => ?_) u
    rw [e]
    exact apply_serreMap_eq hξ hu hL x v
  refine PointDerivation.ext fun f => ?_
  refine span_coeffAt (LinearMap.eqLocus _ _) (fun M hM φ v => ?_) f
  let L := toClassicalRep G M hM
  have : Module.Finite ℂ L.V := inferInstanceAs (Module.Finite ℂ M.V)
  obtain ⟨u, hu⟩ := exists_apply_coeff_eq (PointDerivation.toForm ℂ _ δ) L
  obtain ⟨c, hc⟩ := exists_apply_coeff_eq (PointDerivation.toForm ℂ _ y) L
  have h1 := commute_of_forall_irreducible (fun L _ hL a ha => h L hL a ha c) L hu
  refine (PointDerivation.toForm_lie y δ (ClassicalFunctions.coeff L v φ)).trans
    ((sub_eq_zero.2 ((convMul_apply_coeff hc hu v φ).trans (Eq.trans ?_
      (convMul_apply_coeff hu hc v φ).symm))).trans (LinearMap.congr_fun (map_zero _) _).symm)
  exact congrArg φ (LinearMap.congr_fun h1.eq v).symm

end StatementNotions.Thickening

end
