/-
Simple finite-dimensional highest weight representations of the restricted quantum group.
-/
import Canon.Hopf.Irreducible
import Canon.Lemmas.Tilting.General.HighestWeight
import Canon.Lemmas.Tilting.TypeOneDecomposition
import Canon.Lemmas.Tilting.Ribbon.WeylLattice
import Canon.Lemmas.QuantumGroup.RestrictedCharacter

/-!
# Simple highest weight representations

Let `U` be the restricted quantum group of the root lattice of a Cartan datum of finite type at a
unit of a field of characteristic zero, and `ρ` an irreducible finite-dimensional representation
with a highest vector `v` of weight `x`: a nonzero vector of weight `x` killed by all
`E_i^(r)`, `r ≠ 0`.

* `QuantumGroup.RestrictedUq.exists_surjective_weylModule_of_irreducible`: `x` is dominant and
  `ρ` is a quotient of the Weyl module of `x`.
* `QuantumGroup.RestrictedUq.sub_mem_closure_of_irreducible`,
  `QuantumGroup.RestrictedUq.weightSpace_eq_span_of_irreducible`,
  `QuantumGroup.RestrictedUq.eq_of_highest_of_irreducible`: its weights lie below `x`, the weight
  space of `x` is the line of `v`, and `x` is the only weight with a highest vector.
* `QuantumGroup.RestrictedUq.exists_linearEquiv_of_irreducible`,
  `QuantumGroup.RestrictedUq.exists_irreducible_of_isDominant`: for every dominant weight there
  is one such representation up to isomorphism.
-/

noncomputable section

namespace QuantumGroup.RestrictedUq

open Tilting

variable {I : Type*} [Fintype I] {C : CartanDatum I} {k : Type*} [Field k] [Algebra ℚ k] {ζ : kˣ}
  {V W : Type*} [AddCommGroup V] [Module k V] [AddCommGroup W] [Module k W]
  {ρ : RestrictedUq (RootDatum.rootLattice C) k ζ →ₐ[k] Module.End k V}
  {σ : RestrictedUq (RootDatum.rootLattice C) k ζ →ₐ[k] Module.End k W}
  {x y : I → ℤ} {v : V}

section Highest

variable (hC : C.IsFiniteType) [Module.Finite k V] (hirr : Hopf.IsIrreducibleRep ρ)
  (hv : v ∈ weightSpace ρ x) (hv0 : v ≠ 0)
  (hE : ∀ i (r : ℕ), r ≠ 0 → ρ (E (RootDatum.rootLattice C) k ζ i r) v = 0)
include hC hirr hv hv0 hE

/-- An irreducible representation with a highest vector of weight `x` is a quotient of the Weyl
module of highest weight `x`, which is dominant. -/
theorem exists_surjective_weylModule_of_irreducible :
    C.IsDominant x ∧ ∃ f : WeylModule C k ζ x →ₗ[k] V,
      Hopf.IsRepHom (WeylModule.action C k ζ x) ρ f ∧ Function.Surjective f ∧
        f (WeylModule.highestWeightVector C k ζ x) = v := by
  obtain ⟨hdom, f, hf, hfv⟩ := isDominant_and_exists_isRepHom_weylModule C ζ hC hv hv0 hE
  refine ⟨hdom, f, hf, ?_, hfv⟩
  rcases hirr.2 (LinearMap.range f) (by rintro a _ ⟨w, rfl⟩; exact ⟨_, hf.apply a w⟩) with h | h
  · exact absurd ((Submodule.mem_bot k).1 (h ▸ (⟨_, hfv⟩ : v ∈ LinearMap.range f))) hv0
  · exact LinearMap.range_eq_top.1 h

/-- The weights of such a representation lie below its highest weight. -/
theorem sub_mem_closure_of_irreducible (hy : weightSpace ρ y ≠ ⊥) :
    x - y ∈ AddSubmonoid.closure (Set.range C.simpleRoot) := by
  obtain ⟨-, f, hf, hs, -⟩ := exists_surjective_weylModule_of_irreducible hC hirr hv hv0 hE
  exact WeylModule.sub_mem_closure_of_weightSpace_ne_bot C ζ
    (weightSpace_ne_bot_of_surjective hf hs (WeylModule.isTypeOne C k ζ x) hy)

/-- The weight space of the highest weight is the line of the highest vector. -/
theorem weightSpace_eq_span_of_irreducible : weightSpace ρ x = Submodule.span k {v} := by
  obtain ⟨hdom, f, hf, hs, hfv⟩ := exists_surjective_weylModule_of_irreducible hC hirr hv hv0 hE
  rw [← (WeylModule.isTypeOne C k ζ x).map_weightSpace_eq hf hs x,
    (weightSpace_weylModule_self C ζ hC hdom).1, Submodule.map_span, Set.image_singleton, hfv]

/-- Only the highest weight has a highest vector. -/
theorem eq_of_highest_of_irreducible {w : V} (hw : w ∈ weightSpace ρ y) (hw0 : w ≠ 0)
    (hEw : ∀ i (r : ℕ), r ≠ 0 → ρ (E (RootDatum.rootLattice C) k ζ i r) w = 0) : y = x :=
  (hC.eq_of_sub_mem_closure
    (sub_mem_closure_of_irreducible hC hirr hv hv0 hE ((Submodule.ne_bot_iff _).2 ⟨w, hw, hw0⟩))
    (sub_mem_closure_of_irreducible hC hirr hw hw0 hEw
      ((Submodule.ne_bot_iff _).2 ⟨v, hv, hv0⟩))).symm

end Highest

omit [Algebra ℚ k] in
/-- An invariant subspace of a Weyl module that misses the highest weight vector lies in the sum
of the other weight spaces. -/
theorem le_iSup_of_highestWeightVector_notMem (hC : C.IsFiniteType) (hx : C.IsDominant x)
    {N : Submodule k (WeylModule C k ζ x)}
    (hN : ∀ u, ∀ w ∈ N, WeylModule.action C k ζ x u w ∈ N)
    (hv : WeylModule.highestWeightVector C k ζ x ∉ N) :
    N ≤ ⨆ y : {y : I → ℤ // y ≠ x}, weightSpace (WeylModule.action C k ζ x) y := by
  classical
  intro w hw
  have htop : ⨆ z, weightSpace (WeylModule.action C k ζ x) z = ⊤ := WeylModule.isTypeOne C k ζ x
  obtain ⟨c, hc, hsum⟩ := (Submodule.mem_iSup_iff_exists_finsupp _ _).1
    (htop ▸ Submodule.mem_top : w ∈ ⨆ z, weightSpace (WeylModule.action C k ζ x) z)
  have hsum' : ∑ z ∈ c.support, c z = w := hsum
  have hmem := mem_of_sum_weightSpace_mem (WeylModule.action C k ζ x) N (fun j u hu => by
    rcases j with i | ⟨i, t⟩ <;> exact hN _ u hu) c.support c (fun z _ => hc z) (hsum'.symm ▸ hw)
  rw [← hsum']
  refine Submodule.sum_mem _ fun z hz => ?_
  by_cases hzx : z = x
  · subst hzx
    obtain ⟨a, ha⟩ := Submodule.mem_span_singleton.1
      ((weightSpace_weylModule_self C ζ hC hx).1 ▸ hc z)
    rcases eq_or_ne a 0 with rfl | h0
    · rw [← ha, zero_smul]
      exact Submodule.zero_mem _
    · exact absurd ((N.smul_mem_iff h0).1 (ha ▸ hmem z hz)) hv
  · exact Submodule.mem_iSup_of_mem ⟨z, hzx⟩ (hc z)

omit [Algebra ℚ k] in
/-- The highest weight vector is not in the sum of the other weight spaces. -/
theorem highestWeightVector_notMem_iSup (hC : C.IsFiniteType) (hx : C.IsDominant x) :
    WeylModule.highestWeightVector C k ζ x ∉
      ⨆ y : {y : I → ℤ // y ≠ x}, weightSpace (WeylModule.action C k ζ x) y :=
  fun h => (weightSpace_weylModule_self C ζ hC hx).2 (Submodule.disjoint_def.1
    ((WeylModule.isTypeOne C k ζ x).isCompl_weightSpace x).disjoint _
    (WeylModule.highestWeightVector_mem_weightSpace C k ζ x) h)

/-- Two irreducible finite-dimensional representations with highest vectors of the same weight
are isomorphic. -/
theorem exists_linearEquiv_of_irreducible (hC : C.IsFiniteType) [Module.Finite k V]
    [Module.Finite k W] {w : W} (hρ : Hopf.IsIrreducibleRep ρ) (hσ : Hopf.IsIrreducibleRep σ)
    (hv : v ∈ weightSpace ρ x) (hv0 : v ≠ 0)
    (hEv : ∀ i (r : ℕ), r ≠ 0 → ρ (E (RootDatum.rootLattice C) k ζ i r) v = 0)
    (hw : w ∈ weightSpace σ x) (hw0 : w ≠ 0)
    (hEw : ∀ i (r : ℕ), r ≠ 0 → σ (E (RootDatum.rootLattice C) k ζ i r) w = 0) :
    ∃ e : V ≃ₗ[k] W, Hopf.IsRepHom ρ σ e.toLinearMap := by
  obtain ⟨hx, f, hf, hfs, hfv⟩ := exists_surjective_weylModule_of_irreducible hC hρ hv hv0 hEv
  obtain ⟨-, g, hg, hgs, hgw⟩ := exists_surjective_weylModule_of_irreducible hC hσ hw hw0 hEw
  set T := WeylModule.action C k ζ x
  set v₀ := WeylModule.highestWeightVector C k ζ x
  have hkf : ∀ u, ∀ z ∈ LinearMap.ker f, T u z ∈ LinearMap.ker f := fun u z hz => by
    rw [LinearMap.mem_ker] at hz ⊢
    rw [hf.apply, hz, map_zero]
  have hkg : ∀ u, ∀ z ∈ LinearMap.ker g, T u z ∈ LinearMap.ker g := fun u z hz => by
    rw [LinearMap.mem_ker] at hz ⊢
    rw [hg.apply, hz, map_zero]
  have hLf := le_iSup_of_highestWeightVector_notMem hC hx hkf (fun h => hv0 (hfv ▸ h))
  have hLg := le_iSup_of_highestWeightVector_notMem hC hx hkg (fun h => hw0 (hgw ▸ h))
  have hker : LinearMap.ker f = LinearMap.ker g := by
    have key : ∀ N : Submodule k (WeylModule C k ζ x), (∀ u, ∀ z ∈ N, T u z ∈ N) →
        N ≤ ⨆ y : {y : I → ℤ // y ≠ x}, weightSpace T y → N ≤ LinearMap.ker f := by
      intro N hN hNL z hz
      rcases hρ.2 (N.map f) (by rintro a _ ⟨z, hz, rfl⟩; exact ⟨_, hN a z hz, hf.apply a z⟩)
        with h | h
      · exact LinearMap.mem_ker.2 ((Submodule.mem_bot k).1 (h ▸ Submodule.mem_map_of_mem hz))
      · obtain ⟨z', hz', hzv⟩ := (h ▸ Submodule.mem_top : v ∈ N.map f)
        refine absurd ?_ (highestWeightVector_notMem_iSup (ζ := ζ) hC hx)
        have hd : v₀ - z' ∈ LinearMap.ker f := by
          rw [LinearMap.mem_ker, map_sub, hzv, hfv, sub_self]
        simpa using Submodule.add_mem _ (hLf hd) (hNL hz')
    refine le_antisymm (fun z hz => ?_) (key _ hkg hLg)
    rcases hσ.2 ((LinearMap.ker f).map g)
      (by rintro a _ ⟨z, hz, rfl⟩; exact ⟨_, hkf a z hz, hg.apply a z⟩) with h | h
    · exact LinearMap.mem_ker.2 ((Submodule.mem_bot k).1 (h ▸ Submodule.mem_map_of_mem hz))
    · obtain ⟨z', hz', hzw⟩ := (h ▸ Submodule.mem_top : w ∈ (LinearMap.ker f).map g)
      refine absurd ?_ (highestWeightVector_notMem_iSup (ζ := ζ) hC hx)
      have hd : v₀ - z' ∈ LinearMap.ker g := by
        rw [LinearMap.mem_ker, map_sub, hzw, hgw, sub_self]
      simpa using Submodule.add_mem _ (hLg hd) (hLf hz')
  let e : V ≃ₗ[k] W := (f.quotKerEquivOfSurjective hfs).symm.trans
    ((Submodule.quotEquivOfEq _ _ hker).trans (g.quotKerEquivOfSurjective hgs))
  have he : ∀ z, e (f z) = g z := fun z => by
    have h1 : (f.quotKerEquivOfSurjective hfs).symm (f z) = Submodule.Quotient.mk z := by
      rw [LinearEquiv.symm_apply_eq, LinearMap.quotKerEquivOfSurjective_apply_mk]
    simp [e, h1, Submodule.quotEquivOfEq_mk]
  refine ⟨e, fun a => LinearMap.ext fun u => ?_⟩
  obtain ⟨z, rfl⟩ := hfs u
  simp only [LinearMap.comp_apply, LinearEquiv.coe_coe]
  rw [← hf.apply, he, he, hg.apply]

omit [Algebra ℚ k] in
/-- For every dominant weight there is an irreducible finite-dimensional representation of
type 1 with a highest vector of that weight. -/
theorem exists_irreducible_of_isDominant (hC : C.IsFiniteType) (ζ : kˣ) {x : I → ℤ}
    (hx : C.IsDominant x) :
    ∃ (m : ℕ) (σ : RestrictedUq (RootDatum.rootLattice C) k ζ →ₐ[k] Module.End k (Fin m → k))
      (w : Fin m → k), Hopf.IsIrreducibleRep σ ∧ IsTypeOne σ ∧ w ≠ 0 ∧ w ∈ weightSpace σ x ∧
        ∀ i (r : ℕ), r ≠ 0 → σ (E (RootDatum.rootLattice C) k ζ i r) w = 0 := by
  have hfin : Module.Finite k (WeylModule C k ζ x) := finite_weylModule C hC ζ hx
  set L := ⨆ y : {y : I → ℤ // y ≠ x}, weightSpace (WeylModule.action C k ζ x) y
  set v₀ := WeylModule.highestWeightVector C k ζ x
  let M : Submodule (RestrictedUq (RootDatum.rootLattice C) k ζ) (WeylModule C k ζ x) :=
    { carrier := {z | ∀ u : RestrictedUq (RootDatum.rootLattice C) k ζ, u • z ∈ L}
      add_mem' := fun {a b} ha hb u => by rw [smul_add]; exact L.add_mem (ha u) (hb u)
      zero_mem' := fun u => by rw [smul_zero]; exact L.zero_mem
      smul_mem' := fun c z hz u => by rw [smul_smul]; exact hz _ }
  let τ : RestrictedUq (RootDatum.rootLattice C) k ζ →ₐ[k]
      Module.End k (WeylModule C k ζ x ⧸ M) := Algebra.lsmul k k (WeylModule C k ζ x ⧸ M)
  let π : WeylModule C k ζ x →ₗ[k] WeylModule C k ζ x ⧸ M := M.mkQ.restrictScalars k
  have hπ : Hopf.IsRepHom (WeylModule.action C k ζ x) τ π := fun u =>
    LinearMap.ext fun z => map_smul M.mkQ u z
  have hπs : Function.Surjective π := Submodule.mkQ_surjective M
  have hv₀ : π v₀ ≠ 0 := fun h => highestWeightVector_notMem_iSup hC hx
    (one_smul (RestrictedUq (RootDatum.rootLattice C) k ζ) v₀ ▸
      (Submodule.Quotient.mk_eq_zero M).1 h 1)
  have hirr : Hopf.IsIrreducibleRep τ := by
    refine ⟨⟨⟨π v₀, 0, hv₀⟩⟩, fun P hP => ?_⟩
    have hN : ∀ u, ∀ z ∈ P.comap π, WeylModule.action C k ζ x u z ∈ P.comap π := fun u z hz => by
      rw [Submodule.mem_comap, hπ.apply]
      exact hP u _ hz
    by_cases hmem : v₀ ∈ P.comap π
    · refine Or.inr (eq_top_iff.2 fun p _ => ?_)
      obtain ⟨z, rfl⟩ := hπs p
      obtain ⟨u, rfl⟩ := Submodule.mem_span_singleton.1
        (WeylModule.span_highestWeightVector C k ζ x ▸ Submodule.mem_top :
          z ∈ Submodule.span (RestrictedUq (RootDatum.rootLattice C) k ζ) {v₀})
      exact hN u v₀ hmem
    · refine Or.inl ((Submodule.eq_bot_iff _).2 fun p hp => ?_)
      obtain ⟨z, rfl⟩ := hπs p
      exact (Submodule.Quotient.mk_eq_zero M).2 fun u =>
        le_iSup_of_highestWeightVector_notMem hC hx hN hmem (hN u z hp)
  have : Module.Finite k (WeylModule C k ζ x ⧸ M) := Module.Finite.of_surjective π hπs
  let e := (Module.finBasis k (WeylModule C k ζ x ⧸ M)).equivFun
  let σ := (e.conjAlgEquiv k).toAlgHom.comp τ
  have he : Hopf.IsRepHom τ σ e.toLinearMap := fun u => LinearMap.ext fun z => by simp [σ]
  refine ⟨_, σ, e (π v₀), ⟨⟨⟨e (π v₀), 0, fun h => hv₀ (e.map_eq_zero_iff.1 h)⟩⟩, fun P hP => ?_⟩,
    IsTypeOne.of_surjective he e.surjective
      (IsTypeOne.of_surjective hπ hπs (WeylModule.isTypeOne C k ζ x)),
    fun h => hv₀ (e.map_eq_zero_iff.1 h),
    map_weightSpace_le he x ⟨_, map_weightSpace_le hπ x
      ⟨v₀, WeylModule.highestWeightVector_mem_weightSpace C k ζ x, rfl⟩, rfl⟩,
    fun i r hr => ?_⟩
  · rcases hirr.2 (P.comap e.toLinearMap) (fun u z hz => by
        rw [Submodule.mem_comap, he.apply]; exact hP u _ hz) with h | h
    · exact Or.inl (Submodule.comap_injective_of_surjective e.surjective
        (h.trans (by rw [Submodule.comap_bot, LinearEquiv.ker])))
    · exact Or.inr (Submodule.comap_injective_of_surjective e.surjective
        (h.trans (Submodule.comap_top _).symm))
  · change σ _ (e.toLinearMap (π v₀)) = 0
    rw [← he.apply, ← hπ.apply, ← WeylModule.smul_eq_action,
      WeylModule.E_smul_highestWeightVector C k ζ x i hr, map_zero, map_zero]

end QuantumGroup.RestrictedUq

end
