/-
The linkage principle for the restricted quantum group at a root of unity: Weyl filtrations of
indecomposable tilting modules, homomorphisms between Weyl modules, and the Weyl modules of the
alcove.
-/
import Canon.Lemmas.Tilting.General.MaximalWeight
import Canon.Lemmas.Tilting.General.WeylNontrivial
import Canon.Lemmas.Tilting.Linkage.CentralEnd
import Canon.Lemmas.Tilting.Linkage.CentralExists
import Canon.Lemmas.Tilting.Linkage.FundamentalDomain
import Canon.Lemmas.Tilting.Linkage.OrbitSums
import Canon.Lemmas.Tilting.Ribbon.WeylLattice
import Canon.Lemmas.QuantumGroup.RestrictedCrossRelations
import Canon.Tilting.Category

/-!
# The linkage principle

Let `C` be a Cartan datum of finite type, `s` a unit of a field `k` of characteristic zero,
`ζ = s ^ D` with `D` the determinant of the Cartan matrix, and `ℓ` the order of `ζ ^ 2`.  Two
weights are linked at `ℓ` when they are conjugate under the Weyl group and the translations
`∑ i, c i • α_i` with `ℓ ∣ c i * d i`, for the action shifted by `ρ`
(`QuantumGroup.CartanDatum.IsLinkedAt`).

For every dominant weight `ν` the double braiding with the Weyl module of highest weight `ν`
gives an endomorphism of every finite-dimensional representation of type 1, natural in the
representation, which multiplies a vector of a maximal weight `x` by a scalar `χ_ν(x)`; the
scalars `χ_ν(x)`, `ν` dominant, determine the linkage class of `x` among the weights that
differ from `x` by an element of the root lattice.  Hence:

* `Tilting.isLinkedAt_of_isRepHom_weylModule`: if the Weyl module of highest weight `y` maps
  nontrivially to a finite-dimensional quotient of the Weyl module of highest weight `x`, then
  `y` is linked to `x`;
* `Tilting.eq_bot_or_eq_top_of_mem_alcove`: the Weyl module of a weight of the Weyl alcove is
  a simple module;
* `Tilting.hasFiltration_weylModule_isLinkedAt_of_isIndecomposableTilting`: the Weyl modules in
  a Weyl filtration of an indecomposable tilting module of highest weight `x` have highest
  weights linked to `x`.
-/

universe u

namespace Tilting

open QuantumGroup CategoryTheory

section Weyl

variable {I : Type*} [Fintype I] (C : CartanDatum I) {k : Type u} [Field k] [Algebra ℚ k]
  (ζ : kˣ)

omit [Algebra ℚ k] in
/-- In finite type no weight of a Weyl module lies above its highest weight. -/
theorem eq_of_weightSpace_weylModule_ne_bot (hC : C.IsFiniteType) {x y : I → ℤ}
    (hy : RestrictedUq.weightSpace (WeylModule.action C k ζ x) y ≠ ⊥)
    (hyx : y - x ∈ AddSubmonoid.closure (Set.range C.simpleRoot)) : y = x :=
  hC.eq_of_sub_mem_closure hyx (WeylModule.sub_mem_closure_of_weightSpace_ne_bot C ζ hy)

omit [Fintype I] [Algebra ℚ k] in
/-- Every vector of a Weyl module is the image of the highest weight vector under an element
of the restricted quantum group. -/
theorem exists_action_highestWeightVector_eq (x : I → ℤ) (w : WeylModule C k ζ x) :
    ∃ a, WeylModule.action C k ζ x a (WeylModule.highestWeightVector C k ζ x) = w := by
  have hw : w ∈ Submodule.span (RestrictedUq (RootDatum.rootLattice C) k ζ)
      {WeylModule.highestWeightVector C k ζ x} := by
    rw [WeylModule.span_highestWeightVector]
    exact Submodule.mem_top
  exact Submodule.mem_span_singleton.mp hw

end Weyl

section Linkage

variable {I : Type*} [Fintype I] [DecidableEq I] (C : CartanDatum I) {k : Type u} [Field k]
  [Algebra ℚ k] (s : kˣ)

/-- Let `Y` be a finite-dimensional quotient of the Weyl module of a dominant highest weight
`x`.  If the Weyl module of a dominant highest weight `y` maps nontrivially to `Y`, then `y` is
linked to `x`: the central operators act on both Weyl modules by scalars, which agree, and the
scalars for all dominant weights separate the linkage classes. -/
theorem isLinkedAt_of_isRepHom_weylModule (hC : C.IsFiniteType) {x y : I → ℤ}
    (hx : C.IsDominant x) (hy : C.IsDominant y)
    {Y : Type*} [AddCommGroup Y] [Module k Y] [Module.Finite k Y]
    {τ : RestrictedUq (RootDatum.rootLattice C) k (s ^ C.index) →ₐ[k] Module.End k Y}
    {g : WeylModule C k (s ^ C.index) x →ₗ[k] Y}
    (hg : Hopf.IsRepHom (WeylModule.action C k (s ^ C.index) x) τ g)
    (hgs : Function.Surjective g)
    {f : WeylModule C k (s ^ C.index) y →ₗ[k] Y}
    (hf : Hopf.IsRepHom (WeylModule.action C k (s ^ C.index) y) τ f) (hf0 : f ≠ 0) :
    C.IsLinkedAt (orderOf ((s ^ C.index) ^ 2)) x y := by
  have := finite_weylModule C hC (s ^ C.index) hx
  have := finite_weylModule C hC (s ^ C.index) hy
  have hfv : f (WeylModule.highestWeightVector C k (s ^ C.index) y) ≠ 0 := by
    intro h0
    apply hf0
    ext w
    obtain ⟨a, rfl⟩ := exists_action_highestWeightVector_eq C (s ^ C.index) y w
    rw [hf.apply, h0, map_zero]
    rfl
  have hwy : RestrictedUq.weightSpace τ y ≠ ⊥ :=
    (Submodule.ne_bot_iff _).2 ⟨_, RestrictedUq.map_weightSpace_le hf y
      ⟨_, WeylModule.highestWeightVector_mem_weightSpace C k (s ^ C.index) y, rfl⟩, hfv⟩
  have hwx := RestrictedUq.weightSpace_ne_bot_of_surjective hg hgs
    (WeylModule.isTypeOne C k (s ^ C.index) x) hwy
  obtain ⟨β, -, hβ⟩ := C.mem_closure_range_simpleRoot_iff.1
    (WeylModule.sub_mem_closure_of_weightSpace_ne_bot C (s ^ C.index) hwx)
  refine isLinkedAt_of_finsum_weylGroup_eq C s hC ⟨β, hβ⟩
    (finsum_weylGroup_eq_of_forall_finsum_eq C s hC fun ν hν => ?_)
  obtain ⟨z, hnat, hval⟩ := exists_central_operator C s hC hν
  exact (centralEnd_scalar_eq_of_isRepHom z hnat _ hval
    (WeylModule.isTypeOne C k (s ^ C.index) x)
    (WeylModule.highestWeightVector_mem_weightSpace C k (s ^ C.index) x)
    (fun y' h1 h2 => eq_of_weightSpace_weylModule_ne_bot C (s ^ C.index) hC h1 h2)
    (exists_action_highestWeightVector_eq C (s ^ C.index) x)
    (WeylModule.isTypeOne C k (s ^ C.index) y)
    (WeylModule.highestWeightVector_mem_weightSpace C k (s ^ C.index) y)
    (fun y' h1 h2 => eq_of_weightSpace_weylModule_ne_bot C (s ^ C.index) hC h1 h2)
    (exists_action_highestWeightVector_eq C (s ^ C.index) y) hg hgs hf hf0).symm

/-- The Weyl module of a weight of the Weyl alcove is a simple module (both cases of the
alcove): a nonzero submodule has a vector of a maximal weight `y`, which is the image of a
homomorphism from the Weyl module of highest weight `y`; so `y` is dominant, linked to `x` and
below `x`, hence `y = x`, and the submodule contains the highest weight vector. -/
theorem eq_bot_or_eq_top_of_mem_alcove (hC : C.IsSimple) {x : I → ℤ}
    (hx : x ∈ C.alcove (orderOf ((s ^ C.index) ^ 2)))
    (N : Submodule (RestrictedUq (RootDatum.rootLattice C) k (s ^ C.index))
      (WeylModule C k (s ^ C.index) x)) : N = ⊥ ∨ N = ⊤ := by
  have hfin : C.IsFiniteType := hC.1
  have hxd : C.IsDominant x := by
    unfold CartanDatum.alcove at hx
    split_ifs at hx
    · exact hx.2.2.1
    · exact hx.2.2.1
  by_cases hN : N = ⊥
  · exact Or.inl hN
  right
  have := finite_weylModule C hfin (s ^ C.index) hxd
  have : Module.Finite k N :=
    Module.Finite.of_injective (N.subtype.restrictScalars k) N.injective_subtype
  have : Nontrivial N := Submodule.nontrivial_iff_ne_bot.2 hN
  let σN : RestrictedUq (RootDatum.rootLattice C) k (s ^ C.index) →ₐ[k] Module.End k N :=
    Algebra.lsmul k k N
  have hι : Hopf.IsRepHom σN (WeylModule.action C k (s ^ C.index) x)
      (N.subtype.restrictScalars k) := fun a => LinearMap.ext fun w => rfl
  have hσN : RestrictedUq.IsTypeOne σN :=
    RestrictedUq.IsTypeOne.of_injective hι N.injective_subtype
      (WeylModule.isTypeOne C k (s ^ C.index) x)
  obtain ⟨y, hy, hmax⟩ := exists_maximal_weight_of_isFiniteType C (s ^ C.index) hfin hσN
  obtain ⟨v, hv, hv0⟩ := (Submodule.ne_bot_iff _).1 hy
  have hE : ∀ i (r : ℕ), r ≠ 0 →
      σN (RestrictedUq.E (RootDatum.rootLattice C) k (s ^ C.index) i r) v = 0 := by
    intro i r hr
    by_contra hne
    have hmem := RestrictedUq.E_apply_mem_weightSpace_add hv i r
    have hsub : (fun l => y l + C.cartan l i * (r : ℤ)) - y ∈
        AddSubmonoid.closure (Set.range C.simpleRoot) := by
      have h1 : (fun l => y l + C.cartan l i * (r : ℤ)) - y = r • C.simpleRoot i := by
        funext l
        simp only [Pi.sub_apply, Pi.smul_apply, CartanDatum.simpleRoot, nsmul_eq_mul]
        ring
      rw [h1]
      exact AddSubmonoid.nsmul_mem _ (AddSubmonoid.subset_closure (Set.mem_range_self i)) r
    have heq := congrFun (hmax _ ((Submodule.ne_bot_iff _).2 ⟨_, hmem, hne⟩) hsub) i
    simp only [C.cartan_diag] at heq
    omega
  obtain ⟨hyd, f, hf, hfv⟩ := isDominant_and_exists_isRepHom_weylModule C (s ^ C.index) hfin
    hv hv0 hE
  have hlink : C.IsLinkedAt (orderOf ((s ^ C.index) ^ 2)) x y :=
    isLinkedAt_of_isRepHom_weylModule C s hfin hxd hyd
      (τ := WeylModule.action C k (s ^ C.index) x) (g := LinearMap.id) (Hopf.IsRepHom.id _)
      Function.surjective_id (f := (N.subtype.restrictScalars k) ∘ₗ f) (hι.comp hf)
      fun h0 => hv0 (Subtype.ext (by
        have h1 := LinearMap.congr_fun h0 (WeylModule.highestWeightVector C k (s ^ C.index) y)
        rw [LinearMap.comp_apply, hfv] at h1
        exact h1))
  have hvx : (v : WeylModule C k (s ^ C.index) x) ∈
      RestrictedUq.weightSpace (WeylModule.action C k (s ^ C.index) x) y :=
    RestrictedUq.map_weightSpace_le hι y ⟨v, hv, rfl⟩
  have hle : x - y ∈ AddSubmonoid.closure (Set.range C.simpleRoot) :=
    WeylModule.sub_mem_closure_of_weightSpace_ne_bot C (s ^ C.index)
      ((Submodule.ne_bot_iff _).2 ⟨v, hvx, fun h0 => hv0 (Subtype.ext h0)⟩)
  obtain rfl : y = x := CartanDatum.IsLinkedAt.eq_of_mem_alcove C hC hlink hx hyd hle
  rw [WeylModule.weightSpace_self_eq_span C (s ^ C.index) hfin y] at hvx
  obtain ⟨c, hc⟩ := Submodule.mem_span_singleton.1 hvx
  have hc0 : c ≠ 0 := by
    rintro rfl
    rw [zero_smul] at hc
    exact hv0 (Subtype.ext hc.symm)
  have hmem : WeylModule.highestWeightVector C k (s ^ C.index) y ∈ N := by
    have h1 : WeylModule.highestWeightVector C k (s ^ C.index) y =
        c⁻¹ • (v : WeylModule C k (s ^ C.index) y) := by
      rw [← hc, smul_smul, inv_mul_cancel₀ hc0, one_smul]
    rw [h1]
    exact N.smul_of_tower_mem c⁻¹ v.2
  rw [eq_top_iff, ← WeylModule.span_highestWeightVector C k (s ^ C.index) y]
  exact Submodule.span_le.2 (Set.singleton_subset_iff.2 hmem)

/-- **Linkage for tilting modules.**  An indecomposable tilting module of highest weight `x`
has a filtration by Weyl modules whose highest weights are dominant and linked to `x`: every
Weyl filtration of it is one. -/
theorem hasFiltration_weylModule_isLinkedAt_of_isIndecomposableTilting (hC : C.IsFiniteType)
    {x : I → ℤ}
    {M : Hopf.FDRep k (RestrictedUq (RootDatum.rootLattice C) k (s ^ C.index))}
    (h : IsIndecomposableTilting C (s ^ C.index) x M) :
    letI : Module (RestrictedUq (RootDatum.rootLattice C) k (s ^ C.index)) M.V :=
      Module.compHom M.V M.ρ.toRingHom
    HasFiltration (RestrictedUq (RootDatum.rootLattice C) k (s ^ C.index))
      (fun y : {y : I → ℤ // C.IsDominant y ∧
          C.IsLinkedAt (orderOf ((s ^ C.index) ^ 2)) x y} =>
        WeylModule C k (s ^ C.index) y.1) M.V := by
  let _ : Module (RestrictedUq (RootDatum.rootLattice C) k (s ^ C.index)) M.V :=
    Module.compHom M.V M.ρ.toRingHom
  have : IsScalarTower k (RestrictedUq (RootDatum.rootLattice C) k (s ^ C.index)) M.V :=
    ⟨fun c a v => by
      change M.ρ (c • a) v = c • M.ρ a v
      rw [map_smul, LinearMap.smul_apply]⟩
  obtain ⟨⟨hT1, ⟨n, F, h0, htop, hmono, hstep⟩, -⟩, ⟨-, hind⟩, hxw, hle⟩ := h
  refine ⟨n, F, h0, htop, hmono, fun j => ?_⟩
  obtain ⟨y, ⟨e⟩⟩ := hstep j
  refine ⟨⟨y.1, y.2, ?_⟩, ⟨e⟩⟩
  have := finite_weylModule C hC (s ^ C.index) y.2
  obtain ⟨m, hm, hm0⟩ := (Submodule.ne_bot_iff _).1 hxw
  have hmax : ∀ y' : I → ℤ, RestrictedUq.weightSpace M.ρ y' ≠ ⊥ →
      y' - x ∈ AddSubmonoid.closure (Set.range C.simpleRoot) → y' = x := fun y' hy' h' =>
    hC.eq_of_sub_mem_closure h' (hle y' hy')
  let π : F j.succ →ₗ[k] WeylModule C k (s ^ C.index) y.1 :=
    (e.toLinearMap ∘ₗ ((F j.castSucc).submoduleOf (F j.succ)).mkQ).restrictScalars k
  have hπ : Hopf.IsRepHom (Algebra.lsmul k k (F j.succ) :
      RestrictedUq (RootDatum.rootLattice C) k (s ^ C.index) →ₐ[k] Module.End k (F j.succ))
      (WeylModule.action C k (s ^ C.index) y.1) π := fun a => LinearMap.ext fun b =>
    (e.toLinearMap ∘ₗ ((F j.castSucc).submoduleOf (F j.succ)).mkQ).map_smul a b
  have hπs : Function.Surjective π := e.surjective.comp (Submodule.mkQ_surjective _)
  have hker : ∀ b : F j.succ, π b = 0 ↔ (b : M.V) ∈ F j.castSucc := fun b => by
    show e (Submodule.Quotient.mk b) = 0 ↔ _
    rw [e.map_eq_zero_iff, Submodule.Quotient.mk_eq_zero]
    rfl
  have hfinB : Module.Finite k (F j.succ) :=
    Module.Finite.of_injective ((F j.succ).subtype.restrictScalars k) (F j.succ).injective_subtype
  have hι : Hopf.IsRepHom (Algebra.lsmul k k (F j.succ) :
      RestrictedUq (RootDatum.rootLattice C) k (s ^ C.index) →ₐ[k] Module.End k (F j.succ)) M.ρ
      ((F j.succ).subtype.restrictScalars k) := fun a => LinearMap.ext fun w => rfl
  have hB := RestrictedUq.IsTypeOne.of_injective hι (F j.succ).injective_subtype hT1
  have hwy : RestrictedUq.weightSpace M.ρ y.1 ≠ ⊥ :=
    RestrictedUq.weightSpace_ne_bot_of_injective hι (F j.succ).injective_subtype
      (RestrictedUq.weightSpace_ne_bot_of_surjective hπ hπs hB
        ((Submodule.ne_bot_iff _).2 ⟨_,
          WeylModule.highestWeightVector_mem_weightSpace C k (s ^ C.index) y.1,
          (WeylModule.highestWeightVector_ne_zero_of_isDominant C (s ^ C.index) hC y.2)⟩))
  obtain ⟨β, -, hβ⟩ := C.mem_closure_range_simpleRoot_iff.1 (hle y.1 hwy)
  refine isLinkedAt_of_finsum_weylGroup_eq C s hC ⟨β, hβ⟩
    (finsum_weylGroup_eq_of_forall_finsum_eq C s hC fun ν hν => ?_)
  obtain ⟨z, hnat, hval⟩ := exists_central_operator C s hC hν
  exact (centralEnd_scalar_eq_of_subquotient z hnat _ hval (X := M.V) hT1
    (fun e hee => (hind ⟨e.restrictScalars k, fun a => LinearMap.ext fun v => e.map_smul a v⟩
      (Hopf.FDRep.hom_ext (LinearMap.ext fun v => LinearMap.congr_fun hee v))).imp
      (fun h0 => LinearMap.ext fun v => LinearMap.congr_fun (congrArg Subtype.val h0) v)
      fun h1 => LinearMap.ext fun v => LinearMap.congr_fun (congrArg Subtype.val h1) v)
    hm hm0 hmax (WeylModule.isTypeOne C k (s ^ C.index) y.1)
    (WeylModule.highestWeightVector_mem_weightSpace C k (s ^ C.index) y.1)
    (WeylModule.highestWeightVector_ne_zero_of_isDominant C (s ^ C.index) hC y.2)
    (fun y' h1 h2 => eq_of_weightSpace_weylModule_ne_bot C (s ^ C.index) hC h1 h2)
    (exists_action_highestWeightVector_eq C (s ^ C.index) y.1) (hmono j) hπ hπs hker).symm

end Linkage

end Tilting
