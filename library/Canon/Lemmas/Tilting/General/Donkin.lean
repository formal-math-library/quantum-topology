/-
Donkin's criterion: a finite-dimensional module of type 1 over the restricted quantum group of a
Cartan datum of finite type all of whose extensions by duals of Weyl modules split has a Weyl
filtration.
-/
import Canon.Lemmas.Tilting.General.Costandard
import Canon.Lemmas.Tilting.General.ExtensionUniverse
import Canon.Lemmas.Tilting.General.MaximalWeight
import Canon.Lemmas.Tilting.General.RelativeProjective
import Canon.Lemmas.Tilting.General.Weights

/-!
# Donkin's criterion for Weyl filtrations

Let `U` be the restricted quantum group of a Cartan datum of finite type at a unit `ζ` of a
field `k` of characteristic zero, and write `y ≤ x` for two weights when `x - y` is a sum of
simple roots.

* `Tilting.hasWeylFiltration_of_forall_extensionsSplit`: a finite-dimensional `U`-module of
  type 1 all of whose extensions by the duals of the Weyl modules of dominant highest weights
  split has a Weyl filtration.

The proof is by induction on the dimension of the module `M`.  Among the maximal weights of the
nonzero quotients of `M` take a minimal one, `x`
(`Tilting.exists_minimal_maximal_weight_quotient`).  Then `M` has no nonzero homomorphism to a
module whose weights lie strictly below a weight `y ≤ x`
(`Tilting.eq_zero_of_forall_weight_lt`), and therefore all extensions of `M` by a
finite-dimensional module of type 1 with weights strictly below `x` split
(`Tilting.extensionsSplit_of_forall_weight_lt`): such a module is built from submodules of
costandard modules, which are duals of Weyl modules.  The quotient of `M` with maximal weight
`x` maps to the costandard module of `x`, the image of this map lies in the image of the Weyl
module of highest weight `x`, whose kernel there has weights strictly below `x`, and so the map
lifts to a surjection of `M` onto the Weyl module.  Its kernel inherits the hypothesis
(`Tilting.ExtensionsSplit.ker_of_surjective_weylModule_of`) and has smaller dimension.
-/

universe u

namespace QuantumGroup.CartanDatum

variable {I : Type*} [Fintype I] {C : CartanDatum I}

/-- For a Cartan datum of finite type, a finite nonempty set of weights has a minimal element
for the order by sums of simple roots. -/
theorem IsFiniteType.exists_minimal_of_finite (hC : C.IsFiniteType) {s : Set (I → ℤ)}
    (hs : s.Finite) (hne : s.Nonempty) :
    ∃ x ∈ s, ∀ y ∈ s, x - y ∈ AddSubmonoid.closure (Set.range C.simpleRoot) → y = x := by
  induction s, hs using Set.Finite.induction_on with
  | empty => exact absurd hne Set.not_nonempty_empty
  | @insert a t _ _ ih =>
    rcases t.eq_empty_or_nonempty with rfl | ht
    · exact ⟨a, Set.mem_insert a _, fun y hy _ => by simpa using hy⟩
    · obtain ⟨x, hx, hmin⟩ := ih ht
      by_cases hxa : x - a ∈ AddSubmonoid.closure (Set.range C.simpleRoot) ∧ a ≠ x
      · refine ⟨a, Set.mem_insert a t, fun y hy hay => ?_⟩
        rcases Set.mem_insert_iff.1 hy with rfl | hy
        · rfl
        · have h1 : x - y ∈ AddSubmonoid.closure (Set.range C.simpleRoot) := by
            have := add_mem hxa.1 hay
            rwa [sub_add_sub_cancel] at this
          rw [hmin y hy h1] at hay ⊢
          exact hC.eq_of_sub_mem_closure hxa.1 hay
      · refine ⟨x, Set.mem_insert_of_mem a hx, fun y hy hxy => ?_⟩
        rcases Set.mem_insert_iff.1 hy with rfl | hy
        · by_contra hne'
          exact hxa ⟨hxy, hne'⟩
        · exact hmin y hy hxy

end QuantumGroup.CartanDatum

namespace Tilting

open QuantumGroup

variable {I : Type*} [Fintype I] {C : CartanDatum I} {k : Type u} [Field k] {ζ : kˣ}

section Quotient

variable {T : Type*} [AddCommGroup T] [Module k T]
  [Module (RestrictedUq (RootDatum.rootLattice C) k ζ) T]
  [IsScalarTower k (RestrictedUq (RootDatum.rootLattice C) k ζ) T]

omit [Fintype I] in
/-- Let `T` be a module of type 1 whose weights lie below a weight `x` of multiplicity one.
The weights of the quotient of `T` by a submodule that contains a nonzero vector of weight `x`
lie strictly below `x`. -/
theorem sub_mem_closure_and_ne_of_weightSpace_quotient_ne_bot
    (hT : RestrictedUq.IsTypeOne (C := C) (ζ := ζ) (Algebra.lsmul k k T)) {x : I → ℤ}
    (hfr : Module.finrank k
      (RestrictedUq.weightSpace (C := C) (ζ := ζ) (Algebra.lsmul k k T) x) = 1)
    (hwt : ∀ z : I → ℤ, RestrictedUq.weightSpace (C := C) (ζ := ζ) (Algebra.lsmul k k T) z ≠ ⊥ →
      x - z ∈ AddSubmonoid.closure (Set.range C.simpleRoot))
    (R : Submodule (RestrictedUq (RootDatum.rootLattice C) k ζ) T) {n : T}
    (hn : n ∈ RestrictedUq.weightSpace (C := C) (ζ := ζ) (Algebra.lsmul k k T) x) (hn0 : n ≠ 0)
    (hnR : n ∈ R) {z : I → ℤ}
    (hz : RestrictedUq.weightSpace (C := C) (ζ := ζ) (Algebra.lsmul k k (T ⧸ R)) z ≠ ⊥) :
    x - z ∈ AddSubmonoid.closure (Set.range C.simpleRoot) ∧ z ≠ x := by
  obtain ⟨q, hq, hq0⟩ := (Submodule.ne_bot_iff _).1 hz
  rw [← hT.map_weightSpace_eq (f := R.mkQ.restrictScalars k)
    (fun a => LinearMap.ext fun w => rfl) (Submodule.mkQ_surjective R) z] at hq
  obtain ⟨w, hw, rfl⟩ := hq
  have hw0 : w ≠ 0 := fun h0 => hq0 (by rw [h0, map_zero])
  refine ⟨hwt z ((Submodule.ne_bot_iff _).2 ⟨w, hw, hw0⟩), ?_⟩
  rintro rfl
  obtain ⟨a, ha⟩ := (finrank_eq_one_iff_of_nonzero' (⟨n, hn⟩ : RestrictedUq.weightSpace
    (C := C) (ζ := ζ) (Algebra.lsmul k k T) z) (fun h0 => hn0 (congrArg Subtype.val h0))).1 hfr
    ⟨w, hw⟩
  have h1 : a • n = w := congrArg Subtype.val ha
  refine hq0 ((Submodule.Quotient.mk_eq_zero R).2 ?_)
  rw [← h1]
  exact R.smul_of_tower_mem a hnR

end Quotient

section Minimal

variable {M : Type u} [AddCommGroup M] [Module k M]
  [Module (RestrictedUq (RootDatum.rootLattice C) k ζ) M]
  [IsScalarTower k (RestrictedUq (RootDatum.rootLattice C) k ζ) M] [Module.Finite k M]

/-- Among the maximal weights of the quotients of a nonzero finite-dimensional module of type 1
there is a minimal one. -/
theorem exists_minimal_maximal_weight_quotient (hC : C.IsFiniteType) [Nontrivial M]
    (hM : RestrictedUq.IsTypeOne (C := C) (ζ := ζ) (Algebra.lsmul k k M)) :
    ∃ (x : I → ℤ) (N : Submodule (RestrictedUq (RootDatum.rootLattice C) k ζ) M),
      RestrictedUq.weightSpace (C := C) (ζ := ζ) (Algebra.lsmul k k (M ⧸ N)) x ≠ ⊥ ∧
      (∀ z : I → ℤ,
        RestrictedUq.weightSpace (C := C) (ζ := ζ) (Algebra.lsmul k k (M ⧸ N)) z ≠ ⊥ →
        z - x ∈ AddSubmonoid.closure (Set.range C.simpleRoot) → z = x) ∧
      ∀ (N' : Submodule (RestrictedUq (RootDatum.rootLattice C) k ζ) M) (y : I → ℤ),
        RestrictedUq.weightSpace (C := C) (ζ := ζ) (Algebra.lsmul k k (M ⧸ N')) y ≠ ⊥ →
        (∀ z : I → ℤ,
          RestrictedUq.weightSpace (C := C) (ζ := ζ) (Algebra.lsmul k k (M ⧸ N')) z ≠ ⊥ →
          z - y ∈ AddSubmonoid.closure (Set.range C.simpleRoot) → z = y) →
        x - y ∈ AddSubmonoid.closure (Set.range C.simpleRoot) → y = x := by
  let Λ : Set (I → ℤ) := {y | ∃ N : Submodule (RestrictedUq (RootDatum.rootLattice C) k ζ) M,
    RestrictedUq.weightSpace (C := C) (ζ := ζ) (Algebra.lsmul k k (M ⧸ N)) y ≠ ⊥ ∧
    ∀ z : I → ℤ,
      RestrictedUq.weightSpace (C := C) (ζ := ζ) (Algebra.lsmul k k (M ⧸ N)) z ≠ ⊥ →
      z - y ∈ AddSubmonoid.closure (Set.range C.simpleRoot) → z = y}
  have hfin : Λ.Finite := by
    refine (RestrictedUq.finite_setOf_weightSpace_ne_bot (C := C) (ζ := ζ)
      (Algebra.lsmul k k M)).subset ?_
    rintro y ⟨N, hy, -⟩
    exact RestrictedUq.weightSpace_ne_bot_of_surjective (f := N.mkQ.restrictScalars k)
      (fun a => LinearMap.ext fun w => rfl) (Submodule.mkQ_surjective N) hM hy
  have hne : Λ.Nonempty := by
    have hsurj := Submodule.mkQ_surjective
      (⊥ : Submodule (RestrictedUq (RootDatum.rootLattice C) k ζ) M)
    have hq : RestrictedUq.IsTypeOne (C := C) (ζ := ζ) (Algebra.lsmul k k
        (M ⧸ (⊥ : Submodule (RestrictedUq (RootDatum.rootLattice C) k ζ) M))) :=
      RestrictedUq.IsTypeOne.of_surjective (f := (⊥ : Submodule
        (RestrictedUq (RootDatum.rootLattice C) k ζ) M).mkQ.restrictScalars k)
        (fun a => LinearMap.ext fun w => rfl) hsurj hM
    have hnt : Nontrivial (M ⧸ (⊥ : Submodule (RestrictedUq (RootDatum.rootLattice C) k ζ) M)) :=
      Submodule.Quotient.nontrivial_iff.2 bot_ne_top
    have hfinq : Module.Finite k
        (M ⧸ (⊥ : Submodule (RestrictedUq (RootDatum.rootLattice C) k ζ) M)) :=
      Module.Finite.of_surjective ((⊥ : Submodule
        (RestrictedUq (RootDatum.rootLattice C) k ζ) M).mkQ.restrictScalars k) hsurj
    obtain ⟨y, hy, hmax⟩ := exists_maximal_weight_of_isFiniteType C ζ hC hq
    exact ⟨y, ⊥, hy, hmax⟩
  obtain ⟨x, ⟨N, hx, hmax⟩, hmin⟩ := hC.exists_minimal_of_finite hfin hne
  exact ⟨x, N, hx, hmax, fun N' y hy hymax hxy => hmin y ⟨N', hy, hymax⟩ hxy⟩

/-- Let `x` be minimal among the maximal weights of the quotients of a finite-dimensional module
`M` of type 1.  Every homomorphism from `M` to a module whose weights lie strictly below a
weight `y` below `x` is zero: a maximal weight of its image would be a maximal weight of a
quotient of `M` strictly below `x`. -/
theorem eq_zero_of_forall_weight_lt (hC : C.IsFiniteType)
    (hM : RestrictedUq.IsTypeOne (C := C) (ζ := ζ) (Algebra.lsmul k k M)) {x : I → ℤ}
    (hmin : ∀ (N : Submodule (RestrictedUq (RootDatum.rootLattice C) k ζ) M) (y : I → ℤ),
      RestrictedUq.weightSpace (C := C) (ζ := ζ) (Algebra.lsmul k k (M ⧸ N)) y ≠ ⊥ →
      (∀ z : I → ℤ,
        RestrictedUq.weightSpace (C := C) (ζ := ζ) (Algebra.lsmul k k (M ⧸ N)) z ≠ ⊥ →
        z - y ∈ AddSubmonoid.closure (Set.range C.simpleRoot) → z = y) →
      x - y ∈ AddSubmonoid.closure (Set.range C.simpleRoot) → y = x)
    {y : I → ℤ} (hy : x - y ∈ AddSubmonoid.closure (Set.range C.simpleRoot))
    {Q : Type*} [AddCommGroup Q] [Module k Q]
    [Module (RestrictedUq (RootDatum.rootLattice C) k ζ) Q]
    [IsScalarTower k (RestrictedUq (RootDatum.rootLattice C) k ζ) Q]
    (hQ : ∀ z : I → ℤ,
      RestrictedUq.weightSpace (C := C) (ζ := ζ) (Algebra.lsmul k k Q) z ≠ ⊥ →
      y - z ∈ AddSubmonoid.closure (Set.range C.simpleRoot) ∧ z ≠ y)
    (φ : M →ₗ[RestrictedUq (RootDatum.rootLattice C) k ζ] Q) : φ = 0 := by
  by_contra hφ
  have hnt : Nontrivial (M ⧸ LinearMap.ker φ) :=
    Submodule.Quotient.nontrivial_iff.2 fun h0 => hφ (LinearMap.ker_eq_top.1 h0)
  have hsurj := Submodule.mkQ_surjective (LinearMap.ker φ)
  have hfin : Module.Finite k (M ⧸ LinearMap.ker φ) :=
    Module.Finite.of_surjective ((LinearMap.ker φ).mkQ.restrictScalars k) hsurj
  have hq : RestrictedUq.IsTypeOne (C := C) (ζ := ζ)
      (Algebra.lsmul k k (M ⧸ LinearMap.ker φ)) :=
    RestrictedUq.IsTypeOne.of_surjective (f := (LinearMap.ker φ).mkQ.restrictScalars k)
      (fun a => LinearMap.ext fun w => rfl) hsurj hM
  obtain ⟨z, hz, hzmax⟩ := exists_maximal_weight_of_isFiniteType C ζ hC hq
  let ι : M ⧸ LinearMap.ker φ →ₗ[RestrictedUq (RootDatum.rootLattice C) k ζ] Q :=
    (LinearMap.ker φ).liftQ φ le_rfl
  have hι : Function.Injective ι :=
    LinearMap.ker_eq_bot.1 (Submodule.ker_liftQ_eq_bot (LinearMap.ker φ) φ le_rfl le_rfl)
  have hιrep : Hopf.IsRepHom (A := RestrictedUq (RootDatum.rootLattice C) k ζ)
      (Algebra.lsmul k k (M ⧸ LinearMap.ker φ)) (Algebra.lsmul k k Q) (ι.restrictScalars k) :=
    fun a => LinearMap.ext fun w => ι.map_smul a w
  obtain ⟨h1, h2⟩ := hQ z (RestrictedUq.weightSpace_ne_bot_of_injective hιrep hι hz)
  have h3 : x - z ∈ AddSubmonoid.closure (Set.range C.simpleRoot) := by
    have := add_mem hy h1
    rwa [sub_add_sub_cancel] at this
  rw [hmin _ z hz hzmax h3] at h1 h2
  exact h2 (hC.eq_of_sub_mem_closure hy h1)

variable [Algebra ℚ k]

/-- Let `M` be a finite-dimensional module of type 1 whose extensions by the duals of the Weyl
modules split, and let `x` be minimal among the maximal weights of the quotients of `M`.  Then
the extensions of `M` by every finite-dimensional module `S` of type 1 whose weights lie
strictly below `x` split.  By induction on the dimension of `S`: a vector of a maximal weight
`y` of `S` is mapped injectively to a costandard module, the dual of a Weyl module; `M` has no
nonzero homomorphism to the cokernel of this map, whose weights lie strictly below `y`. -/
theorem extensionsSplit_of_forall_weight_lt (hC : C.IsFiniteType)
    (hM : RestrictedUq.IsTypeOne (C := C) (ζ := ζ) (Algebra.lsmul k k M))
    (h : ∀ z : I → ℤ, C.IsDominant z → ExtensionsSplit.{u} C ζ M (DualWeylModule C k ζ z))
    {x : I → ℤ}
    (hmin : ∀ (N : Submodule (RestrictedUq (RootDatum.rootLattice C) k ζ) M) (y : I → ℤ),
      RestrictedUq.weightSpace (C := C) (ζ := ζ) (Algebra.lsmul k k (M ⧸ N)) y ≠ ⊥ →
      (∀ z : I → ℤ,
        RestrictedUq.weightSpace (C := C) (ζ := ζ) (Algebra.lsmul k k (M ⧸ N)) z ≠ ⊥ →
        z - y ∈ AddSubmonoid.closure (Set.range C.simpleRoot) → z = y) →
      x - y ∈ AddSubmonoid.closure (Set.range C.simpleRoot) → y = x)
    {S : Type u} [AddCommGroup S] [Module k S]
    [Module (RestrictedUq (RootDatum.rootLattice C) k ζ) S]
    [IsScalarTower k (RestrictedUq (RootDatum.rootLattice C) k ζ) S] [Module.Finite k S]
    (hS : RestrictedUq.IsTypeOne (C := C) (ζ := ζ) (Algebra.lsmul k k S))
    (hwt : ∀ z : I → ℤ,
      RestrictedUq.weightSpace (C := C) (ζ := ζ) (Algebra.lsmul k k S) z ≠ ⊥ →
      x - z ∈ AddSubmonoid.closure (Set.range C.simpleRoot) ∧ z ≠ x) :
    ExtensionsSplit.{u} C ζ M S := by
  induction hn : Module.finrank k S using Nat.strong_induction_on generalizing S with
  | _ n ih =>
  rcases subsingleton_or_nontrivial S with hsub | hnt
  · exact extensionsSplit_of_subsingleton_right
  -- a vector `s₀` of a maximal weight `y` of `S`, and the map of `S` to the costandard module
  obtain ⟨y, hy, hymax⟩ := exists_maximal_weight_of_isFiniteType C ζ hC hS
  obtain ⟨s₀, hs₀, hs₀0⟩ := (Submodule.ne_bot_iff _).1 hy
  have hydom : C.IsDominant y :=
    (exists_linearMap_weylModule_of_maximal_of_isFiniteType C ζ hC hs₀ hymax hs₀0).1
  obtain ⟨y', hy', hfr, hwty, -, huniv⟩ := exists_costandard C ζ hC hydom
  obtain ⟨g, hg, hgs₀⟩ := huniv S (Algebra.lsmul k k S) hS hymax s₀ hs₀ hs₀0
  let g' : S →ₗ[RestrictedUq (RootDatum.rootLattice C) k ζ] DualWeylModule C k ζ y' :=
    { toFun := g
      map_add' := g.map_add
      map_smul' := fun a w => hg.apply a w }
  have hfinW := finite_weylModule C hC ζ hy'
  have hfinD : Module.Finite k (DualWeylModule C k ζ y') := by
    delta DualWeylModule
    infer_instance
  have hD : RestrictedUq.IsTypeOne (C := C) (ζ := ζ)
      (Algebra.lsmul k k (DualWeylModule C k ζ y')) :=
    RestrictedUq.IsTypeOne.dualRep (WeylModule.isTypeOne C k ζ y')
  refine ExtensionsSplit.of_submodule_right (LinearMap.ker g') ?_ ?_
  · -- the kernel has smaller dimension
    have hKfin : Module.Finite k (LinearMap.ker g') := finite_submodule _
    have hKrep : Hopf.IsRepHom (A := RestrictedUq (RootDatum.rootLattice C) k ζ)
        (Algebra.lsmul k k (LinearMap.ker g')) (Algebra.lsmul k k S)
        ((LinearMap.ker g').subtype.restrictScalars k) := fun a => LinearMap.ext fun w => rfl
    have hK : RestrictedUq.IsTypeOne (C := C) (ζ := ζ)
        (Algebra.lsmul k k (LinearMap.ker g')) :=
      RestrictedUq.IsTypeOne.of_injective hKrep (Submodule.injective_subtype _) hS
    have hlt : Module.finrank k (LinearMap.ker g') < n := by
      rw [← hn]
      refine Submodule.finrank_lt (s := (LinearMap.ker g').restrictScalars k)
        fun h0 => hgs₀ ?_
      have h1 : s₀ ∈ (LinearMap.ker g').restrictScalars k := h0 ▸ Submodule.mem_top
      exact LinearMap.mem_ker.1 h1
    exact ih _ hlt hK (fun z hz => hwt z (RestrictedUq.weightSpace_ne_bot_of_injective hKrep
      (Submodule.injective_subtype _) hz)) rfl
  · -- the image is a submodule of the costandard module, to whose cokernel `M` does not map
    refine ExtensionsSplit.of_linearEquiv_right g'.quotKerEquivRange.symm ?_
    refine ExtensionsSplit.submodule_of_forall_eq_zero hD (LinearMap.range g') (h y' hy')
      fun φ => ?_
    exact eq_zero_of_forall_weight_lt hC hM hmin (hwt y hy).1 (fun z hz =>
      sub_mem_closure_and_ne_of_weightSpace_quotient_ne_bot hD hfr hwty (LinearMap.range g')
        (RestrictedUq.map_weightSpace_le hg y ⟨s₀, hs₀, rfl⟩) hgs₀ ⟨s₀, rfl⟩ hz) φ

end Minimal

section Donkin

variable (C) (ζ)
variable [Algebra ℚ k] {M : Type u} [AddCommGroup M] [Module k M]
  [Module (RestrictedUq (RootDatum.rootLattice C) k ζ) M]
  [IsScalarTower k (RestrictedUq (RootDatum.rootLattice C) k ζ) M] [Module.Finite k M]

/-- **Donkin's criterion.**  A finite-dimensional module of type 1 all of whose extensions by
duals of Weyl modules split has a Weyl filtration. -/
theorem hasWeylFiltration_of_forall_extensionsSplit (hC : C.IsFiniteType)
    (hM : RestrictedUq.IsTypeOne (Algebra.lsmul k k M :
      RestrictedUq (RootDatum.rootLattice C) k ζ →ₐ[k] Module.End k M))
    (h : ∀ z : I → ℤ, C.IsDominant z →
      ExtensionsSplit.{u} C ζ M (DualWeylModule C k ζ z)) :
    HasWeylFiltration C k ζ M := by
  induction hn : Module.finrank k M using Nat.strong_induction_on generalizing M with
  | _ n ih =>
  rcases subsingleton_or_nontrivial M with hsub | hnt
  · exact hasFiltration_of_subsingleton _
  -- a minimal weight `x` among the maximal weights of the quotients of `M`
  obtain ⟨x, N, hxN, hmaxN, hmin⟩ := exists_minimal_maximal_weight_quotient hC hM
  have hNfin : Module.Finite k (M ⧸ N) :=
    Module.Finite.of_surjective (N.mkQ.restrictScalars k) (Submodule.mkQ_surjective N)
  have hNrep : Hopf.IsRepHom (A := RestrictedUq (RootDatum.rootLattice C) k ζ)
      (Algebra.lsmul k k M) (Algebra.lsmul k k (M ⧸ N)) (N.mkQ.restrictScalars k) :=
    fun a => LinearMap.ext fun w => rfl
  have hN1 : RestrictedUq.IsTypeOne (C := C) (ζ := ζ) (Algebra.lsmul k k (M ⧸ N)) :=
    RestrictedUq.IsTypeOne.of_surjective hNrep (Submodule.mkQ_surjective N) hM
  obtain ⟨x₀, hx₀, hx₀0⟩ := (Submodule.ne_bot_iff _).1 hxN
  have hxdom : C.IsDominant x :=
    (exists_linearMap_weylModule_of_maximal_of_isFiniteType C ζ hC hx₀ hmaxN hx₀0).1
  -- the costandard module of `x` and the map of `M` to it
  obtain ⟨y, hy, hfr, hwty, -, huniv⟩ := exists_costandard C ζ hC hxdom
  have hfinWy := finite_weylModule C hC ζ hy
  have hfinD : Module.Finite k (DualWeylModule C k ζ y) := by
    delta DualWeylModule
    infer_instance
  have hD : RestrictedUq.IsTypeOne (C := C) (ζ := ζ)
      (Algebra.lsmul k k (DualWeylModule C k ζ y)) :=
    RestrictedUq.IsTypeOne.dualRep (WeylModule.isTypeOne C k ζ y)
  have hfr' : Module.finrank k (RestrictedUq.weightSpace (C := C) (ζ := ζ)
      (Algebra.lsmul k k (DualWeylModule C k ζ y)) x) = 1 := hfr
  have hwty' : ∀ z : I → ℤ, RestrictedUq.weightSpace (C := C) (ζ := ζ)
      (Algebra.lsmul k k (DualWeylModule C k ζ y)) z ≠ ⊥ →
      x - z ∈ AddSubmonoid.closure (Set.range C.simpleRoot) := hwty
  obtain ⟨g, hg, hgx₀⟩ := huniv (M ⧸ N) (Algebra.lsmul k k (M ⧸ N)) hN1 hmaxN x₀ hx₀ hx₀0
  obtain ⟨m₀, hm₀, hm₀x⟩ : ∃ m₀ ∈ RestrictedUq.weightSpace (C := C) (ζ := ζ)
      (Algebra.lsmul k k M) x, N.mkQ m₀ = x₀ := by
    have h1 := hx₀
    rw [← hM.map_weightSpace_eq hNrep (Submodule.mkQ_surjective N) x] at h1
    exact h1
  let g₁ : M ⧸ N →ₗ[RestrictedUq (RootDatum.rootLattice C) k ζ] DualWeylModule C k ζ y :=
    { toFun := g
      map_add' := g.map_add
      map_smul' := fun a w => hg.apply a w }
  have hg₁x₀ : g₁ x₀ ≠ 0 := hgx₀
  have hn₀ : g₁ x₀ ∈ RestrictedUq.weightSpace (C := C) (ζ := ζ)
      (Algebra.lsmul k k (DualWeylModule C k ζ y)) x :=
    RestrictedUq.map_weightSpace_le (f := g₁.restrictScalars k)
      (fun a => LinearMap.ext fun w => g₁.map_smul a w) x ⟨x₀, hx₀, rfl⟩
  have hg₁m₀ : (g₁ ∘ₗ N.mkQ) m₀ = g₁ x₀ := congrArg g₁ hm₀x
  -- the map from the Weyl module of highest weight `x` to the costandard module
  obtain ⟨-, c, hcv⟩ := exists_linearMap_weylModule_of_maximal_of_isFiniteType C ζ hC hn₀
    (fun z hz hzx => hC.eq_of_sub_mem_closure hzx (hwty' z hz)) hg₁x₀
  have hrange : LinearMap.range (g₁ ∘ₗ N.mkQ) ≤ LinearMap.range c := by
    have h0 := eq_zero_of_forall_weight_lt hC hM hmin (y := x)
      (by rw [sub_self]; exact zero_mem _) (fun z hz =>
        sub_mem_closure_and_ne_of_weightSpace_quotient_ne_bot hD hfr' hwty' (LinearMap.range c)
          hn₀ hg₁x₀ ⟨_, hcv⟩ hz)
      ((LinearMap.range c).mkQ ∘ₗ g₁ ∘ₗ N.mkQ)
    rintro _ ⟨m, rfl⟩
    exact (Submodule.Quotient.mk_eq_zero _).1 (LinearMap.congr_fun h0 m)
  -- the extensions of `M` by the kernel of this map split
  have hfinWx := finite_weylModule C hC ζ hxdom
  have hWx : RestrictedUq.IsTypeOne (C := C) (ζ := ζ)
      (Algebra.lsmul k k (WeylModule C k ζ x)) := WeylModule.isTypeOne C k ζ x
  have hspan := WeylModule.weightSpace_self_eq_span C (k := k) ζ hC x
  have hker : ExtensionsSplit.{u} C ζ M (LinearMap.ker c) := by
    have hKfin : Module.Finite k (LinearMap.ker c) := finite_submodule _
    have hK1 : RestrictedUq.IsTypeOne (C := C) (ζ := ζ)
        (Algebra.lsmul k k (LinearMap.ker c)) :=
      RestrictedUq.IsTypeOne.of_injective (f := (LinearMap.ker c).subtype.restrictScalars k)
        (fun a => LinearMap.ext fun w => rfl) (Submodule.injective_subtype _) hWx
    obtain ⟨S, _, _, _, _, _, hS, ⟨e⟩⟩ := exists_linearEquiv_of_isTypeOne hK1
    refine (extensionsSplit_of_forall_weight_lt hC hM h hmin hS
      fun z hz => ?_).of_linearEquiv_right e
    let ι : S →ₗ[RestrictedUq (RootDatum.rootLattice C) k ζ] WeylModule C k ζ x :=
      (LinearMap.ker c).subtype ∘ₗ e.toLinearMap
    have hι : Function.Injective ι := (Submodule.injective_subtype _).comp e.injective
    have hιrep : Hopf.IsRepHom (Algebra.lsmul k k S) (WeylModule.action C k ζ x)
        (ι.restrictScalars k) := fun a => LinearMap.ext fun w => ι.map_smul a w
    refine ⟨WeylModule.sub_mem_closure_of_weightSpace_ne_bot C ζ
      (RestrictedUq.weightSpace_ne_bot_of_injective hιrep hι hz), ?_⟩
    rintro rfl
    obtain ⟨s, hs, hs0⟩ := (Submodule.ne_bot_iff _).1 hz
    have h1 : ι s ∈ Submodule.span k {WeylModule.highestWeightVector C k ζ z} :=
      hspan ▸ RestrictedUq.map_weightSpace_le hιrep z ⟨s, hs, rfl⟩
    obtain ⟨a, ha⟩ := Submodule.mem_span_singleton.1 h1
    have h2 : c (ι s) = 0 := LinearMap.mem_ker.1 (e s).2
    rw [← ha, ← IsScalarTower.algebraMap_smul (RestrictedUq (RootDatum.rootLattice C) k ζ) a,
      map_smul, IsScalarTower.algebraMap_smul, hcv] at h2
    rw [(smul_eq_zero.1 h2).resolve_right hg₁x₀, zero_smul] at ha
    exact hs0 (hι (by rw [← ha, map_zero]))
  -- the lift of the map of `M` to the Weyl module is surjective
  obtain ⟨f, hf⟩ := exists_comp_eq_of_extensionsSplit_ker hM hWx c (g₁ ∘ₗ N.mkQ) hrange hker
  have hfrep : Hopf.IsRepHom (Algebra.lsmul k k M) (WeylModule.action C k ζ x)
      (f.restrictScalars k) := fun a => LinearMap.ext fun w => f.map_smul a w
  have hfm₀ : f m₀ = WeylModule.highestWeightVector C k ζ x := by
    have h1 : f m₀ ∈ Submodule.span k {WeylModule.highestWeightVector C k ζ x} :=
      hspan ▸ RestrictedUq.map_weightSpace_le hfrep x ⟨m₀, hm₀, rfl⟩
    obtain ⟨a, ha⟩ := Submodule.mem_span_singleton.1 h1
    have h2 : c (f m₀) = g₁ x₀ := (LinearMap.congr_fun hf m₀).trans hg₁m₀
    rw [← ha, ← IsScalarTower.algebraMap_smul (RestrictedUq (RootDatum.rootLattice C) k ζ) a,
      map_smul, IsScalarTower.algebraMap_smul, hcv] at h2
    have h3 : a = 1 :=
      smul_left_injective k hg₁x₀ (show a • g₁ x₀ = (1 : k) • g₁ x₀ by rw [h2, one_smul])
    rw [← ha, h3, one_smul]
  have hsurj : Function.Surjective f := by
    rw [← LinearMap.range_eq_top, eq_top_iff, ← WeylModule.span_highestWeightVector C k ζ x]
    exact Submodule.span_le.2 (Set.singleton_subset_iff.2 ⟨m₀, hfm₀⟩)
  -- the kernel of the lift has a Weyl filtration, by induction
  have hKfin : Module.Finite k (LinearMap.ker f) := finite_submodule _
  have hK1 : RestrictedUq.IsTypeOne (C := C) (ζ := ζ) (Algebra.lsmul k k (LinearMap.ker f)) :=
    RestrictedUq.IsTypeOne.of_injective (f := (LinearMap.ker f).subtype.restrictScalars k)
      (fun a => LinearMap.ext fun w => rfl) (Submodule.injective_subtype _) hM
  have hlt : Module.finrank k (LinearMap.ker f) < n := by
    rw [← hn]
    refine Submodule.finrank_lt (s := (LinearMap.ker f).restrictScalars k)
      fun h0 => hg₁x₀ ?_
    have h1 : m₀ ∈ (LinearMap.ker f).restrictScalars k := h0 ▸ Submodule.mem_top
    rw [← hcv, ← hfm₀, LinearMap.mem_ker.1 h1, map_zero]
  have hKfilt : HasWeylFiltration C k ζ (LinearMap.ker f) := ih _ hlt hK1 (fun z hz =>
    ExtensionsSplit.ker_of_surjective_weylModule_of C ζ hC
      (fun a ha => exists_linearEquiv_weylModule_comp_chevalley C ζ hC ha) hxdom hz hM f hsurj
      (h z hz)) rfl
  exact HasFiltration.of_submodule_quotient
    (W := fun x : {x : I → ℤ // C.IsDominant x} => WeylModule C k ζ x.1) (LinearMap.ker f)
    hKfilt (hasFiltration_of_linearEquiv_apply _ (i := ⟨x, hxdom⟩)
      (f.quotKerEquivOfSurjective hsurj))

end Donkin

end Tilting
