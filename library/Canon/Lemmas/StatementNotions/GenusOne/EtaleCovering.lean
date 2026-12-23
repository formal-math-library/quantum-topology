/-
The functions on a covering group are étale.
-/
import Canon.Lemmas.Hopf.FDRepSemisimple
import Canon.Lemmas.RingTheory.EtaleQuotient
import Canon.Lemmas.StatementNotions.CommutingPairs.Frame
import Canon.Lemmas.StatementNotions.GenusOne.TriangularRigidity

/-!
# The functions on a covering group

Let the weight lattice of a connected reductive group have finite index in that of another one with
the same root vectors. Then the second group is a covering of the first one: the enveloping algebras
are the same, and the characters of the quotient of the lattices are central points, which act
freely by translations. The functions on the first group are the invariants, so the functions on the
covering are étale over them.

## Main results

* `StatementNotions.GenusOne.exists_covering_homs`: the enveloping algebras.
* `StatementNotions.GenusOne.IsWeightTorus.surjective`: the torus of the weights is closed.
* `StatementNotions.GenusOne.exists_etale_covering`: the covering is finite and étale.
-/

open AffineGroup ChainFactorization QuantumGroup ReductiveDatum envelopingAlgebra
  ShortProofs.GoodLocus WithConv

attribute [local instance 100] LieRing.ofAssociativeRing

noncomputable section

namespace StatementNotions.GenusOne

/-- **Translations have no fixed points**: a point that is not the identity stays so over every
nonzero quotient. -/
theorem span_sub_translate_eq_top {k H : Type*} [Field k] [CommRing H] [HopfAlgebra k H]
    {z : Points k H k} (hz : z ≠ 1) : Ideal.span (Set.range fun a =>
      a - (Points.of (AlgHom.id k H) * Points.map (Algebra.ofId k H) z).hom a) = ⊤ := by
  by_contra hJ
  generalize hJ' : Ideal.span (Set.range fun a =>
      a - (Points.of (AlgHom.id k H) * Points.map (Algebra.ofId k H) z).hom a) = J at hJ
  have := Ideal.Quotient.nontrivial_iff.2 hJ
  let q := Ideal.Quotient.mkₐ k J
  have h1 : Points.map q (Points.of (AlgHom.id k H)) =
      Points.map q (Points.of (AlgHom.id k H) * Points.map (Algebra.ofId k H) z) :=
    Points.ext fun a => Ideal.Quotient.eq.2 (hJ' ▸ Ideal.subset_span ⟨a, rfl⟩)
  rw [map_mul, left_eq_mul] at h1
  refine hz (Points.ext fun a => (algebraMap k (H ⧸ J)).injective ?_)
  exact congrArg (fun g => g.hom a) h1

variable {I : Type} [Fintype I] {Λ M : Type} [AddCommGroup Λ] [Module.Free ℤ Λ]
  [Module.Finite ℤ Λ] [AddCommGroup M] [Module.Free ℤ M] [Module.Finite ℤ M]

/-- Homomorphisms of Lie algebras with the same Cartan matrix. -/
theorem exists_lieHom_covering {G : ReductiveDatum I Λ} {G' : ReductiveDatum I M}
    (hC : G'.cartan = G.cartan) (c : ℂ) (g : Λ →+ M)
    (hroot : ∀ i (μ : M →+ ℤ), c * μ (g (G.root i)) = μ (G'.root i))
    (hcoroot : ∀ i, c • lieAlgebra.h G ℂ ((G'.coroot i).comp g) = lieAlgebra.h G ℂ (G.coroot i)) :
    ∃ φ : G'.lieAlgebra ℂ →ₗ⁅ℂ⁆ G.lieAlgebra ℂ,
      (∀ i, φ (lieAlgebra.e G' ℂ i) = lieAlgebra.e G ℂ i) ∧
      (∀ i, φ (lieAlgebra.f G' ℂ i) = lieAlgebra.f G ℂ i) ∧
      ∀ μ, φ (lieAlgebra.h G' ℂ μ) = c • lieAlgebra.h G ℂ (μ.comp g) := by
  let h' : (M →+ ℤ) →+ G.lieAlgebra ℂ :=
    AddMonoidHom.mk' (fun μ => c • lieAlgebra.h G ℂ (μ.comp g)) fun μ ν => by
      rw [AddMonoidHom.add_comp, lieAlgebra.h_add, smul_add]
  have hh (μ) : h' μ = c • lieAlgebra.h G ℂ (μ.comp g) := rfl
  refine ⟨lieAlgebra.lift G' h' (lieAlgebra.e G ℂ) (lieAlgebra.f G ℂ) (fun μ ν => ?_)
    (fun μ i => ?_) (fun μ i => ?_) (fun i => ?_) (fun i j hij => ?_) (fun i j hij => ?_)
    (fun i j hij => ?_), fun i => ?_, fun i => ?_, fun μ => ?_⟩
  · rw [hh, hh, smul_lie, lie_smul, lieAlgebra.lie_h_h, smul_zero, smul_zero]
  · rw [hh, smul_lie, lieAlgebra.lie_h_e, smul_smul, AddMonoidHom.comp_apply, hroot]
  · rw [hh, smul_lie, lieAlgebra.lie_h_f, smul_neg, smul_smul, AddMonoidHom.comp_apply, hroot]
  · exact (lieAlgebra.lie_e_f G ℂ i).trans (hcoroot i).symm
  · exact lieAlgebra.lie_e_f_of_ne G ℂ hij
  · rw [hC]
    exact lieAlgebra.serre_e G ℂ hij
  · rw [hC]
    exact lieAlgebra.serre_f G ℂ hij
  · exact lieAlgebra.lift_e _ _ _ _ _ _ _ _ _ _ i
  · exact lieAlgebra.lift_f _ _ _ _ _ _ _ _ _ _ i
  · exact lieAlgebra.lift_h _ _ _ _ _ _ _ _ _ _ μ

/-- Homomorphisms of enveloping algebras with the same Cartan matrix. -/
theorem exists_bialgHom_covering {G : ReductiveDatum I Λ} {G' : ReductiveDatum I M}
    (hC : G'.cartan = G.cartan) (c : ℂ) (g : Λ →+ M)
    (hroot : ∀ i (μ : M →+ ℤ), c * μ (g (G.root i)) = μ (G'.root i))
    (hcoroot : ∀ i, c • lieAlgebra.h G ℂ ((G'.coroot i).comp g) = lieAlgebra.h G ℂ (G.coroot i)) :
    ∃ π : G'.envelopingAlgebra ℂ →ₐc[ℂ] G.envelopingAlgebra ℂ,
      (∀ i, π (ι G' ℂ (lieAlgebra.e G' ℂ i)) = ι G ℂ (lieAlgebra.e G ℂ i)) ∧
      (∀ i, π (ι G' ℂ (lieAlgebra.f G' ℂ i)) = ι G ℂ (lieAlgebra.f G ℂ i)) ∧
      ∀ μ, π (ι G' ℂ (lieAlgebra.h G' ℂ μ)) = c • ι G ℂ (lieAlgebra.h G ℂ (μ.comp g)) := by
  obtain ⟨φ, he, hf, hh⟩ := exists_lieHom_covering hC c g hroot hcoroot
  let π : G'.envelopingAlgebra ℂ →ₐ[ℂ] G.envelopingAlgebra ℂ :=
    lift G' ℂ ((UniversalEnvelopingAlgebra.ι ℂ).comp φ)
  have hπ (x) : π (ι G' ℂ x) = ι G ℂ (φ x) := lift_ι G' ℂ _ x
  refine ⟨BialgHom.ofAlgHom π ?_ ?_, fun i => ?_, fun i => ?_, fun μ => ?_⟩
  · refine AlgHom.ext_of_adjoin_eq_top (adjoin_range_ιLinear G' ℂ) ?_
    rintro _ ⟨x, rfl⟩
    rw [ιLinear_apply, AlgHom.comp_apply, hπ, Bialgebra.counitAlgHom_apply,
      Bialgebra.counitAlgHom_apply, counit_ι, counit_ι]
  · refine AlgHom.ext_of_adjoin_eq_top (adjoin_range_ιLinear G' ℂ) ?_
    rintro _ ⟨x, rfl⟩
    rw [ιLinear_apply, AlgHom.comp_apply, AlgHom.comp_apply, hπ, Bialgebra.comulAlgHom_apply,
      Bialgebra.comulAlgHom_apply, comul_ι, comul_ι, map_add, Algebra.TensorProduct.map_tmul,
      Algebra.TensorProduct.map_tmul, hπ, map_one]
  · exact (hπ _).trans (congrArg _ (he i))
  · exact (hπ _).trans (congrArg _ (hf i))
  · exact (hπ _).trans ((congrArg _ (hh μ)).trans (map_smul (ιLinear G ℂ) _ _))

/-- Homomorphisms out of the enveloping algebra that agree on the generators. -/
theorem algHom_ext_generators {G : ReductiveDatum I Λ} {B : Type*} [Ring B] [Algebra ℂ B]
    {φ ψ : G.envelopingAlgebra ℂ →ₐ[ℂ] B}
    (he : ∀ i, φ (ι G ℂ (lieAlgebra.e G ℂ i)) = ψ (ι G ℂ (lieAlgebra.e G ℂ i)))
    (hf : ∀ i, φ (ι G ℂ (lieAlgebra.f G ℂ i)) = ψ (ι G ℂ (lieAlgebra.f G ℂ i)))
    (hh : ∀ μ, φ (ι G ℂ (lieAlgebra.h G ℂ μ)) = ψ (ι G ℂ (lieAlgebra.h G ℂ μ))) : φ = ψ := by
  let j : G.lieAlgebra ℂ →ₗ⁅ℂ⁆ G.envelopingAlgebra ℂ := UniversalEnvelopingAlgebra.ι ℂ
  have h : φ.toLieHom.comp j = ψ.toLieHom.comp j := lieAlgebra.hom_ext G ℂ hh he hf
  refine AlgHom.ext_of_adjoin_eq_top (adjoin_range_ιLinear G ℂ) ?_
  rintro _ ⟨x, rfl⟩
  exact LieHom.congr_fun h x

variable {G : ReductiveDatum I Λ} {G' : ReductiveDatum I M}

/-- **The enveloping algebras of a group and of its covering** are isomorphic. -/
theorem exists_covering_homs (hC : G'.cartan = G.cartan) {f : Λ →+ M}
    (hf : Function.Injective f) (hroot : ∀ i, f (G.root i) = G'.root i)
    (hcoroot : ∀ i x, G'.coroot i (f x) = G.coroot i x) {N : ℕ} (hN : 0 < N)
    (hM : ∀ y, N • y ∈ f.range) :
    ∃ (π : G'.envelopingAlgebra ℂ →ₐc[ℂ] G.envelopingAlgebra ℂ)
      (σ : G.envelopingAlgebra ℂ →ₐc[ℂ] G'.envelopingAlgebra ℂ),
      (∀ i, π (ι G' ℂ (lieAlgebra.e G' ℂ i)) = ι G ℂ (lieAlgebra.e G ℂ i)) ∧
      (∀ i, π (ι G' ℂ (lieAlgebra.f G' ℂ i)) = ι G ℂ (lieAlgebra.f G ℂ i)) ∧
      (∀ μ, π (ι G' ℂ (lieAlgebra.h G' ℂ μ)) = ι G ℂ (lieAlgebra.h G ℂ (μ.comp f))) ∧
      (∀ ν, ∃ μ : M →+ ℤ, (∀ x, μ (f x) = N * ν x) ∧
        σ (ι G ℂ (lieAlgebra.h G ℂ ν)) = (N : ℂ)⁻¹ • ι G' ℂ (lieAlgebra.h G' ℂ μ)) ∧
      (∀ x, σ (π x) = x) ∧ ∀ x, π (σ x) = x := by
  have hN' : (N : ℂ) ≠ 0 := Nat.cast_ne_zero.2 hN.ne'
  choose g hg using hM
  let g' : M →+ Λ := AddMonoidHom.mk' g fun x y => hf (by rw [map_add, hg, hg, hg, smul_add])
  have hg' (y) : f (g' y) = N • y := hg y
  have hfg (x) : g' (f x) = N • x := hf (by rw [hg', map_nsmul])
  obtain ⟨π, hπe, hπf, hπh⟩ := exists_bialgHom_covering hC 1 f
    (fun i μ => by rw [one_mul, hroot]) fun i => by
      rw [one_smul]
      exact congrArg _ (AddMonoidHom.ext (hcoroot i))
  obtain ⟨σ, hσe, hσf, hσh⟩ := exists_bialgHom_covering hC.symm (N : ℂ)⁻¹ g'
    (fun i μ => by
      rw [← hroot, hfg, map_nsmul, nsmul_eq_mul, Int.cast_mul, Int.cast_natCast,
        inv_mul_cancel_left₀ hN']) fun i => by
      have h : (G.coroot i).comp g' = (N : ℤ) • G'.coroot i := AddMonoidHom.ext fun y => by
        rw [AddMonoidHom.comp_apply, ← hcoroot, hg', map_nsmul, natCast_zsmul]
        rfl
      rw [h, lieAlgebra.h_zsmul, Int.cast_natCast, inv_smul_smul₀ hN']
  replace hπh (μ) : π (ι G' ℂ (lieAlgebra.h G' ℂ μ)) = ι G ℂ (lieAlgebra.h G ℂ (μ.comp f)) :=
    (hπh μ).trans (one_smul ℂ _)
  let π' : G'.envelopingAlgebra ℂ →ₐ[ℂ] G.envelopingAlgebra ℂ := π
  let σ' : G.envelopingAlgebra ℂ →ₐ[ℂ] G'.envelopingAlgebra ℂ := σ
  refine ⟨π, σ, hπe, hπf, hπh, fun ν => ⟨ν.comp g', fun x => ?_, hσh ν⟩, fun x => ?_, fun x => ?_⟩
  · rw [AddMonoidHom.comp_apply, hfg, map_nsmul, nsmul_eq_mul]
  · refine AlgHom.congr_fun (φ₁ := σ'.comp π') (φ₂ := AlgHom.id ℂ _)
      (algHom_ext_generators (fun i => ?_) (fun i => ?_) fun μ => ?_) x
    · exact (congrArg σ (hπe i)).trans (hσe i)
    · exact (congrArg σ (hπf i)).trans (hσf i)
    · have h : (μ.comp f).comp g' = (N : ℤ) • μ := AddMonoidHom.ext fun y => by
        rw [AddMonoidHom.comp_apply, AddMonoidHom.comp_apply, hg', map_nsmul, ← natCast_zsmul]
        rfl
      refine (congrArg σ (hπh μ)).trans ((hσh _).trans ?_)
      rw [h, lieAlgebra.h_zsmul, Int.cast_natCast, ← ιLinear_apply, map_smul,
        inv_smul_smul₀ hN']
      rfl
  · refine AlgHom.congr_fun (φ₁ := π'.comp σ') (φ₂ := AlgHom.id ℂ _)
      (algHom_ext_generators (fun i => ?_) (fun i => ?_) fun μ => ?_) x
    · exact (congrArg π (hσe i)).trans (hπe i)
    · exact (congrArg π (hσf i)).trans (hπf i)
    · have h : (μ.comp g').comp f = (N : ℤ) • μ := AddMonoidHom.ext fun y => by
        rw [AddMonoidHom.comp_apply, AddMonoidHom.comp_apply, hfg, map_nsmul, ← natCast_zsmul]
        rfl
      refine (congrArg π (hσh μ)).trans ((map_smul π _ _).trans ?_)
      rw [hπh, h, lieAlgebra.h_zsmul, Int.cast_natCast, ← ιLinear_apply, map_smul,
        inv_smul_smul₀ hN']
      rfl

/-- Weights of the group are weights of its covering. -/
theorem mem_weightSpace_comp {π : G'.envelopingAlgebra ℂ →ₐ[ℂ] G.envelopingAlgebra ℂ} {f : Λ →+ M}
    (hπ : ∀ μ, π (ι G' ℂ (lieAlgebra.h G' ℂ μ)) = ι G ℂ (lieAlgebra.h G ℂ (μ.comp f)))
    {V : Type*} [AddCommGroup V] [Module ℂ V] {ρ : G.envelopingAlgebra ℂ →ₐ[ℂ] Module.End ℂ V}
    {x : Λ} {v : V} (hv : v ∈ weightSpace G ℂ ρ x) : v ∈ weightSpace G' ℂ (ρ.comp π) (f x) :=
  mem_weightSpace.2 fun μ => by
    rw [AlgHom.comp_apply, hπ, mem_weightSpace.1 hv, AddMonoidHom.comp_apply]

/-- A representation of the group is one of its covering. -/
theorem isGroupRep_comp {π : G'.envelopingAlgebra ℂ →ₐ[ℂ] G.envelopingAlgebra ℂ} {f : Λ →+ M}
    (hπ : ∀ μ, π (ι G' ℂ (lieAlgebra.h G' ℂ μ)) = ι G ℂ (lieAlgebra.h G ℂ (μ.comp f)))
    {V : Hopf.FDRep ℂ (G.envelopingAlgebra ℂ)} (hV : isGroupRep G V) :
    isGroupRep G' { V := V.V, ρ := V.ρ.comp π } :=
  eq_top_iff.2 (hV.ge.trans (iSup_le fun x _ hv =>
    Submodule.mem_iSup_of_mem (f x) (mem_weightSpace_comp hπ hv)))

/-- **Coefficients of vectors with weights of the group** are functions on the group. -/
theorem exists_functional_eq {π : G'.envelopingAlgebra ℂ →ₐ[ℂ] G.envelopingAlgebra ℂ}
    {σ : G.envelopingAlgebra ℂ →ₐ[ℂ] G'.envelopingAlgebra ℂ} {f : Λ →+ M} {N : ℕ} (hN : 0 < N)
    (hroot : ∀ i, f (G.root i) = G'.root i)
    (hσ : ∀ ν, ∃ μ : M →+ ℤ, (∀ x, μ (f x) = N * ν x) ∧
      σ (ι G ℂ (lieAlgebra.h G ℂ ν)) = (N : ℂ)⁻¹ • ι G' ℂ (lieAlgebra.h G' ℂ μ))
    (hσπ : ∀ x, σ (π x) = x) {V : Hopf.FDRep ℂ (G'.envelopingAlgebra ℂ)} (hV : isGroupRep G' V)
    (ψ : Module.Dual ℂ V.V) {x : Λ} {v : V.V} (hv : v ∈ weightSpace G' ℂ V.ρ (f x)) :
    ∃ b : ClassicalFunctions G, ∀ a, functional G b (π a) = functional G' (coeffAt hV ψ v) a := by
  have hN' : (N : ℂ) ≠ 0 := Nat.cast_ne_zero.2 hN.ne'
  let W : Submodule ℂ V.V := ⨆ x, weightSpace G' ℂ V.ρ (f x)
  have hle (x) : weightSpace G' ℂ V.ρ (f x) ≤ W := le_iSup (fun x => weightSpace G' ℂ V.ρ (f x)) x
  have hW : V.IsStable W := fun a w hw => by
    refine map_mem_of_generators V.ρ W (fun μ w hw => ?_) (fun i w hw => ?_) (fun i w hw => ?_) a hw
    · refine (iSup_le fun x z hz => ?_ : W ≤ W.comap (V.ρ (ι G' ℂ (lieAlgebra.h G' ℂ μ)))) hw
      rw [Submodule.mem_comap, mem_weightSpace.1 hz]
      exact W.smul_mem _ (hle x hz)
    · refine (iSup_le fun x z hz => ?_ : W ≤ W.comap (V.ρ (ι G' ℂ (lieAlgebra.e G' ℂ i)))) hw
      refine hle (x + G.root i) ?_
      rw [map_add, hroot]
      exact ι_e_mem_weightSpace V.ρ i hz
    · refine (iSup_le fun x z hz => ?_ : W ≤ W.comap (V.ρ (ι G' ℂ (lieAlgebra.f G' ℂ i)))) hw
      refine hle (x - G.root i) ?_
      rw [map_sub, hroot]
      exact ι_f_mem_weightSpace V.ρ i hz
  let T : Hopf.FDRep ℂ (G.envelopingAlgebra ℂ) :=
    { V := W, ρ := (Hopf.FDRep.subRep V W hW).comp σ }
  have hT : isGroupRep G T := by
    refine eq_top_iff.2 fun w _ => ?_
    have h : W ≤ (⨆ x, weightSpace G ℂ T.ρ x).map W.subtype := iSup_le fun x z hz => by
      refine ⟨⟨z, hle x hz⟩, Submodule.mem_iSup_of_mem x (mem_weightSpace.2 fun ν => ?_), rfl⟩
      obtain ⟨μ, hμ, hμ'⟩ := hσ ν
      refine Subtype.ext ?_
      change V.ρ (σ (ι G ℂ (lieAlgebra.h G ℂ ν))) z = (ν x : ℂ) • z
      rw [hμ', map_smul, LinearMap.smul_apply, mem_weightSpace.1 hz, hμ, smul_smul, Int.cast_mul,
        Int.cast_natCast, inv_mul_cancel_left₀ hN']
    obtain ⟨z, hz, hzw⟩ := h w.2
    rwa [← Subtype.ext (a1 := z) (a2 := w) hzw]
  refine ⟨coeffAt hT (ψ ∘ₗ W.subtype) ⟨v, hle x hv⟩, fun a => ?_⟩
  change ψ (V.ρ (σ (π a)) v) = ψ (V.ρ a v)
  rw [hσπ]

/-- The coefficients in bases of weight vectors span. -/
theorem mem_of_weightBasis (S : Submodule ℂ (ClassicalFunctions G))
    (hS : ∀ V (hV : isGroupRep G V) (n : ℕ) (e : Module.Basis (Fin n) ℂ V.V) (w : Fin n → Λ),
      (∀ i, e i ∈ weightSpace G ℂ V.ρ (w i)) → ∀ i j, coeffAt hV (e.coord i) (e j) ∈ S)
    (a : ClassicalFunctions G) : a ∈ S := span_coeffAt S (fun V hV ψ v => by
  obtain ⟨n, e, w, he, -⟩ := exists_weightBasis hV
  rw [coeffAt_eq_sum hV e]
  exact sum_mem fun j _ => sum_mem fun i _ => S.smul_mem _ (hS V hV n e w he i j)) a

/-- **Translation by a point of the torus** multiplies the coefficients of weight vectors. -/
theorem translate_torus_coeffAt {φ : ClassicalFunctions G →ₐc[ℂ] AddMonoidAlgebra ℂ Λ}
    (hφ : IsWeightTorus G φ) (c : Multiplicative Λ →* ℂ) {V : Hopf.FDRep ℂ (G.envelopingAlgebra ℂ)}
    (hV : isGroupRep G V) {n : ℕ} (e : Module.Basis (Fin n) ℂ V.V) {w : Fin n → Λ}
    (he : ∀ i, e i ∈ weightSpace G ℂ V.ρ (w i)) (i j : Fin n) :
    (Points.of (AlgHom.id ℂ (ClassicalFunctions G)) * Points.map (Algebra.ofId ℂ _)
      (Points.of ((AddMonoidAlgebra.lift ℂ ℂ Λ c).comp φ.toAlgHom))).hom
        (coeffAt hV (e.coord i) (e j)) = c (.ofAdd (w j)) • coeffAt hV (e.coord i) (e j) := by
  have h (l : Fin n) : (AddMonoidAlgebra.lift ℂ ℂ Λ c).comp φ.toAlgHom
      (coeffAt hV (e.coord l) (e j)) = if l = j then c (.ofAdd (w j)) else 0 := by
    change AddMonoidAlgebra.lift ℂ ℂ Λ c (φ _) = _
    rw [hφ V hV _ (w j) _ (he j), AddMonoidAlgebra.lift_single, Module.Basis.coord_apply,
      Module.Basis.repr_self, Finsupp.single_apply, ite_smul, one_smul, zero_smul]
    exact if_congr eq_comm rfl rfl
  rw [Points.mul_hom, AlgHom.comp_apply, AlgHom.comp_apply, Bialgebra.comulAlgHom_apply]
  refine (congrArg _ (congrArg _ ((isComatrix_coeffAt hV e).1 i j))).trans ?_
  rw [map_sum, map_sum, Finset.sum_eq_single j (fun l _ hl => ?_) fun hj => ?_]
  · rw [Algebra.TensorProduct.map_tmul, Algebra.TensorProduct.lmul'_apply_tmul]
    change coeffAt hV (e.coord i) (e j) * algebraMap ℂ _ ((AddMonoidAlgebra.lift ℂ ℂ Λ c).comp
      φ.toAlgHom (coeffAt hV (e.coord j) (e j))) = _
    rw [h, if_pos rfl, mul_comm, ← Algebra.smul_def]
  · rw [Algebra.TensorProduct.map_tmul, Algebra.TensorProduct.lmul'_apply_tmul]
    change _ * algebraMap ℂ _ ((AddMonoidAlgebra.lift ℂ ℂ Λ c).comp
      φ.toAlgHom (coeffAt hV (e.coord l) (e j))) = _
    rw [h, if_neg hl, map_zero, mul_zero]
  · exact absurd (Finset.mem_univ j) hj

/-- The torus of the weights is a closed subgroup. -/
theorem IsWeightTorus.surjective {φ : ClassicalFunctions G →ₐc[ℂ] AddMonoidAlgebra ℂ Λ}
    (hφ : IsWeightTorus G φ) : Function.Surjective φ := by
  classical
  obtain ⟨φ', hφ', ⟨F⟩⟩ := CommutingPairs.exists_triangularFrame G
  have h (a) : φ a = φ' a := LinearMap.mem_eqLocus.1 (mem_of_weightBasis (LinearMap.eqLocus
    (φ : _ →ₗ[ℂ] AddMonoidAlgebra ℂ Λ) (φ' : _ →ₗ[ℂ] AddMonoidAlgebra ℂ Λ))
      (fun V hV n e w he i j => LinearMap.mem_eqLocus.2
        ((hφ V hV _ _ _ (he j)).trans (hφ' V hV _ _ _ (he j)).symm)) a)
  intro b
  obtain ⟨a, rfl⟩ := F.surjective b
  exact ⟨a, h a⟩

/-- **The functions on a covering group** are finite and étale over those of the group. -/
theorem exists_etale_covering {G : ReductiveDatum I Λ} {G' : ReductiveDatum I M}
    (hC : G'.cartan = G.cartan) {f : Λ →+ M} (hf : Function.Injective f)
    (hroot : ∀ i, f (G.root i) = G'.root i) (hcoroot : ∀ i x, G'.coroot i (f x) = G.coroot i x)
    {N : ℕ} (hN : 0 < N) (hM : ∀ y, N • y ∈ f.range)
    {φ : ClassicalFunctions G →ₐc[ℂ] AddMonoidAlgebra ℂ Λ} (hφ : IsWeightTorus G φ)
    {φ' : ClassicalFunctions G' →ₐc[ℂ] AddMonoidAlgebra ℂ M} (hφ' : IsWeightTorus G' φ') :
    ∃ (π : G'.envelopingAlgebra ℂ →ₐ[ℂ] G.envelopingAlgebra ℂ)
      (ι : ClassicalFunctions G →ₐc[ℂ] ClassicalFunctions G'),
      (∀ i, π (envelopingAlgebra.ι G' ℂ (lieAlgebra.e G' ℂ i)) =
        envelopingAlgebra.ι G ℂ (lieAlgebra.e G ℂ i)) ∧
      (∀ i, π (envelopingAlgebra.ι G' ℂ (lieAlgebra.f G' ℂ i)) =
        envelopingAlgebra.ι G ℂ (lieAlgebra.f G ℂ i)) ∧
      (∀ μ : M →+ ℤ, π (envelopingAlgebra.ι G' ℂ (lieAlgebra.h G' ℂ μ)) =
        envelopingAlgebra.ι G ℂ (lieAlgebra.h G ℂ (μ.comp f))) ∧
      (∀ (a : ClassicalFunctions G) x, (ι a).1.ofConv x = a.1.ofConv (π x)) ∧
      (∀ a, φ' (ι a) = AddMonoidAlgebra.mapDomain f (φ a)) ∧
      (ι : ClassicalFunctions G →+* ClassicalFunctions G').Finite ∧
      (ι : ClassicalFunctions G →+* ClassicalFunctions G').Etale := by
  obtain ⟨π, σ, hπe, hπf, hπh, hσh, hσπ, hπσ⟩ := exists_covering_homs hC hf hroot hcoroot hN hM
  let π' : G'.envelopingAlgebra ℂ →ₐ[ℂ] G.envelopingAlgebra ℂ := π
  let σ' : G.envelopingAlgebra ℂ →ₐ[ℂ] G'.envelopingAlgebra ℂ := σ
  have hmem (a : ClassicalFunctions G) : toConv (functional G a ∘ₗ
      (π : G'.envelopingAlgebra ℂ →ₗ[ℂ] G.envelopingAlgebra ℂ)) ∈
        Hopf.FDRep.coeffSubalgebra (isGroupRep G') := by
    let S : Submodule ℂ (ClassicalFunctions G) :=
      (Hopf.FDRep.coeffSubalgebra (isGroupRep G')).toSubmodule.comap
        ((WithConv.linearEquiv ℂ _).symm.toLinearMap ∘ₗ LinearMap.lcomp ℂ ℂ
          (π : G'.envelopingAlgebra ℂ →ₗ[ℂ] G.envelopingAlgebra ℂ) ∘ₗ functional G)
    exact span_coeffAt S (fun V hV ψ v => Hopf.FDRep.toConv_coeff_mem_coeffSpan
      (isGroupRep_comp (π := π') hπh hV) v ψ) a
  let j : ClassicalFunctions G →ₐc[ℂ] ClassicalFunctions G' :=
    BialgHom.ofAlgHom (Hopf.DualSubalgebra.pullback π hmem)
      (AlgHom.ext fun a => congrArg (functional G a) (map_one π))
      (AlgHom.ext fun a => Hopf.DualSubalgebra.map_pullback_comul _ _
        (Hopf.FDRep.isClosed_coeffSubalgebra (isGroupRep_dual G'))
        (Hopf.FDRep.isClosed_coeffSubalgebra (isGroupRep_dual G)) a)
  have hjc {V : Hopf.FDRep ℂ (G.envelopingAlgebra ℂ)} (hV : isGroupRep G V)
      (ψ : Module.Dual ℂ V.V) (v : V.V) :
      j (coeffAt hV ψ v) = coeffAt (isGroupRep_comp (π := π') hπh hV) ψ v := rfl
  refine ⟨π', j, hπe, hπf, hπh, fun _ _ => rfl, fun a => ?_, ?_⟩
  · refine LinearMap.mem_eqLocus.1 (mem_of_weightBasis (LinearMap.eqLocus
      ((φ' : _ →ₗ[ℂ] AddMonoidAlgebra ℂ M) ∘ₗ (j : _ →ₗ[ℂ] ClassicalFunctions G'))
      ((AddMonoidAlgebra.mapDomainAlgHom ℂ ℂ f).toLinearMap ∘ₗ
        (φ : _ →ₗ[ℂ] AddMonoidAlgebra ℂ Λ))) (fun V hV n e w he i k => ?_) a)
    refine LinearMap.mem_eqLocus.2 ?_
    change φ' (j (coeffAt hV _ _)) = AddMonoidAlgebra.mapDomain f (φ (coeffAt hV _ _))
    rw [hφ V hV _ (w k) _ (he k), AddMonoidAlgebra.mapDomain_single, hjc]
    exact hφ' _ _ _ (f (w k)) _ (mem_weightSpace_comp hπh (he k))
  · classical
    let _ := (j : ClassicalFunctions G →+* ClassicalFunctions G').toAlgebra
    have hfg : Module.Finite ℤ (M ⧸ f.range) := .of_surjective
      (QuotientAddGroup.mk' f.range).toIntLinearMap (QuotientAddGroup.mk'_surjective _)
    have : Finite (M ⧸ f.range) := Module.finite_of_fg_torsion _ fun y => by
      obtain ⟨y, rfl⟩ := QuotientAddGroup.mk_surjective y
      refine ⟨⟨N, mem_nonZeroDivisors_of_ne_zero (Int.natCast_ne_zero.2 hN.ne')⟩, ?_⟩
      change (N : ℤ) • (y : M ⧸ f.range) = 0
      rw [natCast_zsmul, ← QuotientAddGroup.mk_nsmul]
      exact (QuotientAddGroup.eq_zero_iff _).2 (hM y)
    have := Fintype.ofFinite (M ⧸ f.range)
    let c (χ : AddChar (M ⧸ f.range) ℂ) : Multiplicative M →* ℂ :=
      χ.toMonoidHom.comp (AddMonoidHom.toMultiplicative (QuotientAddGroup.mk' f.range))
    have hc (χ y) : c χ (.ofAdd y) = χ (y : M ⧸ f.range) := rfl
    let t (χ : AddChar (M ⧸ f.range) ℂ) : ClassicalFunctions G' →ₐ[ℂ] ClassicalFunctions G' :=
      (Points.of (AlgHom.id ℂ (ClassicalFunctions G')) * Points.map (Algebra.ofId ℂ _)
        (Points.of ((AddMonoidAlgebra.lift ℂ ℂ M (c χ)).comp φ'.toAlgHom))).hom
    have ht (χ) {V} (hV : isGroupRep G' V) {n : ℕ} (e : Module.Basis (Fin n) ℂ V.V) {w : Fin n → M}
        (he : ∀ i, e i ∈ weightSpace G' ℂ V.ρ (w i)) (i k) :
        t χ (coeffAt hV (e.coord i) (e k)) =
          χ (w k : M ⧸ f.range) • coeffAt hV (e.coord i) (e k) :=
      translate_torus_coeffAt hφ' (c χ) hV e he i k
    have htj (χ b) : t χ (j b) = j b := by
      refine LinearMap.mem_eqLocus.1 (mem_of_weightBasis (LinearMap.eqLocus
        ((t χ).toLinearMap ∘ₗ (j : _ →ₗ[ℂ] ClassicalFunctions G'))
        (j : _ →ₗ[ℂ] ClassicalFunctions G')) (fun V hV n e w he i k => ?_) b)
      refine LinearMap.mem_eqLocus.2 ?_
      refine (ht χ (isGroupRep_comp (π := π') hπh hV) e
        (fun i => mem_weightSpace_comp hπh (he i)) i k).trans ?_
      have h0 : ((f (w k) : M) : M ⧸ f.range) = 0 := (QuotientAddGroup.eq_zero_iff _).2 ⟨_, rfl⟩
      rw [h0, AddChar.map_zero_eq_one, one_smul]
      rfl
    let T (χ : AddChar (M ⧸ f.range) ℂ) :
        ClassicalFunctions G' →ₐ[ClassicalFunctions G] ClassicalFunctions G' :=
      { t χ with commutes' := htj χ }
    refine Algebra.finite_and_etale_of_free T (z₀ := 0) (AlgHom.ext fun a => ?_) (fun a b hab => ?_)
      (fun a => ?_) fun χ hχ => ?_
    · refine LinearMap.mem_eqLocus.1 (mem_of_weightBasis (LinearMap.eqLocus
        (t 0).toLinearMap LinearMap.id) (fun V hV n e w he i k => LinearMap.mem_eqLocus.2 ?_) a)
      exact (ht 0 hV e he i k).trans (one_smul ℂ _)
    · refine functional_injective G (LinearMap.ext fun x => ?_)
      rw [← hπσ x]
      exact LinearMap.congr_fun (congrArg (functional G') hab) (σ x)
    · let j' : ClassicalFunctions G →ₗ[ℂ] ClassicalFunctions G' := j
      suffices h : a ∈ (LinearMap.range j').comap (∑ χ, (t χ).toLinearMap) by
        rw [Submodule.mem_comap, LinearMap.sum_apply] at h
        exact h
      refine mem_of_weightBasis _ (fun V hV n e w he i k => ?_) a
      rw [Submodule.mem_comap, LinearMap.sum_apply]
      have h (χ) : (t χ).toLinearMap (coeffAt hV (e.coord i) (e k)) =
        χ (w k : M ⧸ f.range) • coeffAt hV (e.coord i) (e k) := ht χ hV e he i k
      rw [Finset.sum_congr rfl fun χ _ => h χ, ← Finset.sum_smul, AddChar.sum_apply_eq_ite]
      split_ifs with hw
      · obtain ⟨x, hx⟩ := (QuotientAddGroup.eq_zero_iff _).1 hw
        obtain ⟨b, hb⟩ := exists_functional_eq (π := π') (σ := σ') hN hroot hσh hσπ hV (e.coord i)
          (v := e k) (hx ▸ he k)
        exact (LinearMap.range j').smul_mem _
          ⟨b, functional_injective G' (LinearMap.ext hb)⟩
      · rw [zero_smul]
        exact zero_mem _
    · refine span_sub_translate_eq_top (z := Points.of
        ((AddMonoidAlgebra.lift ℂ ℂ M (c χ)).comp φ'.toAlgHom)) fun h => hχ ?_
      refine DFunLike.ext _ _ fun y => ?_
      obtain ⟨y, rfl⟩ := QuotientAddGroup.mk_surjective y
      obtain ⟨a, ha⟩ := hφ'.surjective (AddMonoidAlgebra.single y 1)
      have h1 : AddMonoidAlgebra.lift ℂ ℂ M (c χ) (φ' a) = Coalgebra.counit (R := ℂ) a :=
        congrArg (fun g => g.hom a) h
      rw [← CoalgHomClass.counit_comp_apply φ' a, ha, AddMonoidAlgebra.lift_single, one_smul, hc,
        AddMonoidAlgebra.counit_single] at h1
      exact h1

end StatementNotions.GenusOne
