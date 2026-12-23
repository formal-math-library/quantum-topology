/-
The universal extension of a module of the restricted quantum group by copies of another.
-/
import Canon.Lemmas.Tilting.General.UniversalExtension
import Canon.Lemmas.Hopf.FDRepSemisimple

/-!
# The step of Ringel's construction

Let `U` be the restricted quantum group of a Cartan datum at a unit `ζ` of a field `k`.
Ringel's construction of tilting modules passes from a finite-dimensional module `M` of type 1
to its universal extension by copies of a module `D`: a module `N` containing `M`, with
`N / M` a finite power of `D`, such that every extension of `D` by `N` splits.  This file
gives the step for a module `D` that is the quotient of a module `P`, projective relative to
the modules with the weights of `M` and `D`, by a submodule with no homomorphism to `D`.

* `Tilting.hasFiltration_pi`: a finite power of a member of a family has a filtration by the
  family.
* `Tilting.weightSpace_ne_bot_of_exact`, `Tilting.weightSpace_ne_bot_of_pi`: the weights of
  the middle term of an exact sequence and of a finite power.
* `Tilting.exists_fdRep_linearEquiv`: a finite-dimensional module is the module of a
  finite-dimensional representation in the universe of the field.
* `Tilting.exists_fdRep_universal_extension`: the step.

Everything here is a helper for proofs; no notion of the library is defined in this file.
-/

namespace Tilting

open QuantumGroup

section Generic

variable {A : Type*} [Ring A] {ι : Type*} {W : ι → Type*} [∀ i, AddCommGroup (W i)]
  [∀ i, Module A (W i)]

/-- A finite power of a member of the family has a filtration with subquotients in the
family. -/
theorem hasFiltration_pi (i : ι) (n : ℕ) : HasFiltration A W (Fin n → W i) := by
  induction n with
  | zero => exact hasFiltration_of_subsingleton W
  | succ n ih =>
    exact ((hasFiltration_apply W i).prod ih).of_linearEquiv
      (Fin.consLinearEquiv A fun _ : Fin (n + 1) => W i)

end Generic

section Weights

variable {I : Type*} {C : CartanDatum I} {k : Type*} [Field k] {ζ : kˣ}
  {X Y Z : Type*} [AddCommGroup X] [Module k X]
  [Module (RestrictedUq (RootDatum.rootLattice C) k ζ) X]
  [IsScalarTower k (RestrictedUq (RootDatum.rootLattice C) k ζ) X]
  [AddCommGroup Y] [Module k Y] [Module (RestrictedUq (RootDatum.rootLattice C) k ζ) Y]
  [IsScalarTower k (RestrictedUq (RootDatum.rootLattice C) k ζ) Y]
  [AddCommGroup Z] [Module k Z] [Module (RestrictedUq (RootDatum.rootLattice C) k ζ) Z]
  [IsScalarTower k (RestrictedUq (RootDatum.rootLattice C) k ζ) Z]

/-- A homomorphism of modules over the restricted quantum group is a homomorphism of the
representations that the modules define. -/
theorem isRepHom_restrictScalars (f : X →ₗ[RestrictedUq (RootDatum.rootLattice C) k ζ] Y) :
    Hopf.IsRepHom (Algebra.lsmul k k X :
        RestrictedUq (RootDatum.rootLattice C) k ζ →ₐ[k] Module.End k X)
      (Algebra.lsmul k k Y) (f.restrictScalars k) :=
  fun a => LinearMap.ext fun x => f.map_smul a x

/-- A weight of the middle term of a sequence of modules, exact in the middle and with
injective first map, is a weight of one of the outer terms. -/
theorem weightSpace_ne_bot_of_exact
    (i : X →ₗ[RestrictedUq (RootDatum.rootLattice C) k ζ] Y)
    (q : Y →ₗ[RestrictedUq (RootDatum.rootLattice C) k ζ] Z) (hi : Function.Injective i)
    (hiq : Function.Exact i q) {w : I → ℤ}
    (hw : RestrictedUq.weightSpace (Algebra.lsmul k k Y :
      RestrictedUq (RootDatum.rootLattice C) k ζ →ₐ[k] Module.End k Y) w ≠ ⊥) :
    RestrictedUq.weightSpace (Algebra.lsmul k k X :
        RestrictedUq (RootDatum.rootLattice C) k ζ →ₐ[k] Module.End k X) w ≠ ⊥ ∨
      RestrictedUq.weightSpace (Algebra.lsmul k k Z :
        RestrictedUq (RootDatum.rootLattice C) k ζ →ₐ[k] Module.End k Z) w ≠ ⊥ := by
  obtain ⟨v, hv, hv0⟩ := (Submodule.ne_bot_iff _).1 hw
  by_cases hq : q v = 0
  · obtain ⟨x, rfl⟩ := (hiq v).1 hq
    refine Or.inl ((Submodule.ne_bot_iff _).2 ⟨x, ?_, fun h => hv0 (by rw [h, map_zero])⟩)
    exact RestrictedUq.mem_weightSpace_of_injective (isRepHom_restrictScalars i) hi hv
  · exact Or.inr ((Submodule.ne_bot_iff _).2 ⟨q v,
      RestrictedUq.map_weightSpace_le (isRepHom_restrictScalars q) w ⟨v, hv, rfl⟩, hq⟩)

/-- A weight of a finite power of a module is a weight of the module. -/
theorem weightSpace_ne_bot_of_pi {n : ℕ} {w : I → ℤ}
    (hw : RestrictedUq.weightSpace (Algebra.lsmul k k (Fin n → X) :
      RestrictedUq (RootDatum.rootLattice C) k ζ →ₐ[k] Module.End k (Fin n → X)) w ≠ ⊥) :
    RestrictedUq.weightSpace (Algebra.lsmul k k X :
      RestrictedUq (RootDatum.rootLattice C) k ζ →ₐ[k] Module.End k X) w ≠ ⊥ := by
  obtain ⟨v, hv, hv0⟩ := (Submodule.ne_bot_iff _).1 hw
  obtain ⟨l, hl⟩ : ∃ l, v l ≠ 0 := by
    by_contra hcon
    exact hv0 (funext fun l => not_not.1 fun h => hcon ⟨l, h⟩)
  exact (Submodule.ne_bot_iff _).2 ⟨v l, RestrictedUq.map_weightSpace_le
    (isRepHom_restrictScalars (LinearMap.proj l :
      (Fin n → X) →ₗ[RestrictedUq (RootDatum.rootLattice C) k ζ] X)) w ⟨v, hv, rfl⟩, hl⟩

/-- The image of a vector of a module of type 1 under a homomorphism of modules is a sum of
weight vectors. -/
theorem mem_iSup_weightSpace_of_isTypeOne
    (f : X →ₗ[RestrictedUq (RootDatum.rootLattice C) k ζ] Y)
    (hX : RestrictedUq.IsTypeOne (Algebra.lsmul k k X :
      RestrictedUq (RootDatum.rootLattice C) k ζ →ₐ[k] Module.End k X)) (x : X) :
    f x ∈ ⨆ w : I → ℤ, RestrictedUq.weightSpace (Algebra.lsmul k k Y :
      RestrictedUq (RootDatum.rootLattice C) k ζ →ₐ[k] Module.End k Y) w := by
  have hx : x ∈ ⨆ w : I → ℤ, RestrictedUq.weightSpace (Algebra.lsmul k k X :
      RestrictedUq (RootDatum.rootLattice C) k ζ →ₐ[k] Module.End k X) w := by
    rw [show (⨆ w : I → ℤ, RestrictedUq.weightSpace (Algebra.lsmul k k X :
      RestrictedUq (RootDatum.rootLattice C) k ζ →ₐ[k] Module.End k X) w) = ⊤ from hX]
    exact Submodule.mem_top
  refine Submodule.iSup_induction _ (motive := fun x => f x ∈ ⨆ w : I → ℤ,
    RestrictedUq.weightSpace (Algebra.lsmul k k Y :
      RestrictedUq (RootDatum.rootLattice C) k ζ →ₐ[k] Module.End k Y) w) hx
    (fun w v hv => ?_) ?_ (fun a b ha hb => ?_)
  · exact Submodule.mem_iSup_of_mem w
      (RestrictedUq.map_weightSpace_le (isRepHom_restrictScalars f) w ⟨v, hv, rfl⟩)
  · rw [map_zero]
    exact Submodule.zero_mem _
  · rw [map_add]
    exact Submodule.add_mem _ ha hb

/-- A module spanned by the images of two modules of type 1 is of type 1. -/
theorem isTypeOne_of_forall_exists_add
    (j : X →ₗ[RestrictedUq (RootDatum.rootLattice C) k ζ] Z)
    (r : Y →ₗ[RestrictedUq (RootDatum.rootLattice C) k ζ] Z)
    (hX : RestrictedUq.IsTypeOne (Algebra.lsmul k k X :
      RestrictedUq (RootDatum.rootLattice C) k ζ →ₐ[k] Module.End k X))
    (hY : RestrictedUq.IsTypeOne (Algebra.lsmul k k Y :
      RestrictedUq (RootDatum.rootLattice C) k ζ →ₐ[k] Module.End k Y))
    (h : ∀ z : Z, ∃ (x : X) (y : Y), z = j x + r y) :
    RestrictedUq.IsTypeOne (Algebra.lsmul k k Z :
      RestrictedUq (RootDatum.rootLattice C) k ζ →ₐ[k] Module.End k Z) := by
  refine eq_top_iff.2 fun z _ => ?_
  obtain ⟨x, y, rfl⟩ := h z
  exact Submodule.add_mem _ (mem_iSup_weightSpace_of_isTypeOne j hX x)
    (mem_iSup_weightSpace_of_isTypeOne r hY y)

/-- A finite power of a module of type 1 is of type 1. -/
theorem isTypeOne_pi (n : ℕ)
    (hX : RestrictedUq.IsTypeOne (Algebra.lsmul k k X :
      RestrictedUq (RootDatum.rootLattice C) k ζ →ₐ[k] Module.End k X)) :
    RestrictedUq.IsTypeOne (Algebra.lsmul k k (Fin n → X) :
      RestrictedUq (RootDatum.rootLattice C) k ζ →ₐ[k] Module.End k (Fin n → X)) := by
  classical
  refine eq_top_iff.2 fun v _ => ?_
  rw [← Finset.univ_sum_single v]
  refine Submodule.sum_mem _ fun l _ => ?_
  exact mem_iSup_weightSpace_of_isTypeOne (LinearMap.single
    (RestrictedUq (RootDatum.rootLattice C) k ζ) (fun _ : Fin n => X) l) hX (v l)

end Weights

section Step

universe u

variable {I : Type*} (C : CartanDatum I) {k : Type u} [Field k] (ζ : kˣ)

/-- A finite-dimensional module over the restricted quantum group is isomorphic to the module
of a finite-dimensional representation on a space in the universe of the field, of type 1 if
the module is. -/
theorem exists_fdRep_linearEquiv (E : Type*) [AddCommGroup E] [Module k E]
    [Module (RestrictedUq (RootDatum.rootLattice C) k ζ) E]
    [IsScalarTower k (RestrictedUq (RootDatum.rootLattice C) k ζ) E]
    (hE : Module.Finite k E) :
    ∃ N : Hopf.FDRep k (RestrictedUq (RootDatum.rootLattice C) k ζ),
      letI : Module (RestrictedUq (RootDatum.rootLattice C) k ζ) N.V :=
        Module.compHom N.V N.ρ.toRingHom
      (RestrictedUq.IsTypeOne (Algebra.lsmul k k E :
          RestrictedUq (RootDatum.rootLattice C) k ζ →ₐ[k] Module.End k E) →
        RestrictedUq.IsTypeOne N.ρ) ∧
      Nonempty (E ≃ₗ[RestrictedUq (RootDatum.rootLattice C) k ζ] N.V) := by
  let σ : RestrictedUq (RootDatum.rootLattice C) k ζ →ₐ[k] Module.End k E :=
    Algebra.lsmul k k E
  refine ⟨Hopf.FDRep.ofRep σ, fun hE => ?_, ⟨?_⟩⟩
  · exact RestrictedUq.IsTypeOne.of_surjective (f := (Hopf.FDRep.ofRepEquiv σ).toLinearMap)
      (fun a => LinearMap.ext fun x => (Hopf.FDRep.ofRep_ρ_apply σ a x).symm)
      (Hopf.FDRep.ofRepEquiv σ).surjective hE
  · letI : Module (RestrictedUq (RootDatum.rootLattice C) k ζ) (Hopf.FDRep.ofRep σ).V :=
      Module.compHom _ (Hopf.FDRep.ofRep σ).ρ.toRingHom
    exact
      { (Hopf.FDRep.ofRepEquiv σ).toAddEquiv with
        map_smul' := fun a x => (Hopf.FDRep.ofRep_ρ_apply σ a x).symm }

/-- **The universal extension as a representation.**  Let `M` be a finite-dimensional module
of type 1 and `p : P → D` a surjection from a finite-dimensional module of type 1 whose kernel
has no nonzero homomorphism to `D`, and which lifts to every finite-dimensional module of type
1 that maps onto `D` and whose weights are weights of `M` or of `D`.  Then `M` embeds in a
finite-dimensional representation `N` of type 1 with quotient a finite power of `D`, such that
every extension of `D` by `N` splits. -/
theorem exists_fdRep_universal_extension {M : Type u} [AddCommGroup M] [Module k M]
    [Module (RestrictedUq (RootDatum.rootLattice C) k ζ) M]
    [IsScalarTower k (RestrictedUq (RootDatum.rootLattice C) k ζ) M] [Module.Finite k M]
    {P D : Type*} [AddCommGroup P] [Module k P]
    [Module (RestrictedUq (RootDatum.rootLattice C) k ζ) P]
    [IsScalarTower k (RestrictedUq (RootDatum.rootLattice C) k ζ) P] [Module.Finite k P]
    [AddCommGroup D] [Module k D] [Module (RestrictedUq (RootDatum.rootLattice C) k ζ) D]
    [IsScalarTower k (RestrictedUq (RootDatum.rootLattice C) k ζ) D]
    (hM : RestrictedUq.IsTypeOne (Algebra.lsmul k k M :
      RestrictedUq (RootDatum.rootLattice C) k ζ →ₐ[k] Module.End k M))
    (hP : RestrictedUq.IsTypeOne (Algebra.lsmul k k P :
      RestrictedUq (RootDatum.rootLattice C) k ζ →ₐ[k] Module.End k P))
    (p : P →ₗ[RestrictedUq (RootDatum.rootLattice C) k ζ] D) (hp : Function.Surjective p)
    (hHom : ∀ h : LinearMap.ker p →ₗ[RestrictedUq (RootDatum.rootLattice C) k ζ] D, h = 0)
    (hlift : ∀ (B : Type u) [AddCommGroup B] [Module k B]
      [Module (RestrictedUq (RootDatum.rootLattice C) k ζ) B]
      [IsScalarTower k (RestrictedUq (RootDatum.rootLattice C) k ζ) B] [Module.Finite k B],
      RestrictedUq.IsTypeOne (Algebra.lsmul k k B :
        RestrictedUq (RootDatum.rootLattice C) k ζ →ₐ[k] Module.End k B) →
      (∀ z : I → ℤ, RestrictedUq.weightSpace (Algebra.lsmul k k B :
          RestrictedUq (RootDatum.rootLattice C) k ζ →ₐ[k] Module.End k B) z ≠ ⊥ →
        RestrictedUq.weightSpace (Algebra.lsmul k k M :
          RestrictedUq (RootDatum.rootLattice C) k ζ →ₐ[k] Module.End k M) z ≠ ⊥ ∨
        RestrictedUq.weightSpace (Algebra.lsmul k k D :
          RestrictedUq (RootDatum.rootLattice C) k ζ →ₐ[k] Module.End k D) z ≠ ⊥) →
      ∀ q : B →ₗ[RestrictedUq (RootDatum.rootLattice C) k ζ] D, Function.Surjective q →
        ∃ g : P →ₗ[RestrictedUq (RootDatum.rootLattice C) k ζ] B, q ∘ₗ g = p) :
    ∃ N : Hopf.FDRep k (RestrictedUq (RootDatum.rootLattice C) k ζ),
      letI : Module (RestrictedUq (RootDatum.rootLattice C) k ζ) N.V :=
        Module.compHom N.V N.ρ.toRingHom
      RestrictedUq.IsTypeOne N.ρ ∧
      ∃ (j : M →ₗ[RestrictedUq (RootDatum.rootLattice C) k ζ] N.V) (n : ℕ)
        (π : N.V →ₗ[RestrictedUq (RootDatum.rootLattice C) k ζ] (Fin n → D)),
        Function.Injective j ∧ Function.Surjective π ∧ Function.Exact j π ∧
        ExtensionsSplit.{u} C ζ D N.V := by
  classical
  -- a finite family spanning the homomorphisms from the kernel of `p` to `M`
  have : Module.Finite k (LinearMap.ker p) :=
    Module.Finite.of_injective ((LinearMap.ker p).subtype.restrictScalars k)
      Subtype.val_injective
  have hfin : Module.Finite k
      (LinearMap.ker p →ₗ[RestrictedUq (RootDatum.rootLattice C) k ζ] M) :=
    Module.Finite.of_injective (LinearMap.restrictScalarsₗ k
      (RestrictedUq (RootDatum.rootLattice C) k ζ) (LinearMap.ker p) M k)
      (LinearMap.restrictScalars_injective k)
  obtain ⟨n, f, hf⟩ := Module.Finite.exists_fin (R := k)
    (M := LinearMap.ker p →ₗ[RestrictedUq (RootDatum.rootLattice C) k ζ] M)
  have hf' : ∀ h : LinearMap.ker p →ₗ[RestrictedUq (RootDatum.rootLattice C) k ζ] M,
      ∃ c : Fin n → k, h = ∑ l, c l • f l := fun h => by
    have hmem : h ∈ Submodule.span k (Set.range f) := hf ▸ Submodule.mem_top
    obtain ⟨c, hc⟩ := (Submodule.mem_span_range_iff_exists_fun k).1 hmem
    exact ⟨c, hc.symm⟩
  -- the universal extension
  have hE1 : RestrictedUq.IsTypeOne (Algebra.lsmul k k
      ((M × (Fin n → P)) ⧸ pushoutRel (p.compLeft (Fin n)) (sumKer C ζ p f)) :
      RestrictedUq (RootDatum.rootLattice C) k ζ →ₐ[k] Module.End k
        ((M × (Fin n → P)) ⧸ pushoutRel (p.compLeft (Fin n)) (sumKer C ζ p f))) := by
    have hsum := exists_eq_pushoutInl_add_pushoutInr (p.compLeft (Fin n)) (sumKer C ζ p f)
    have hPn := isTypeOne_pi (C := C) (ζ := ζ) n hP
    refine isTypeOne_of_forall_exists_add (pushoutInl (p.compLeft (Fin n)) (sumKer C ζ p f))
      (pushoutInr (p.compLeft (Fin n)) (sumKer C ζ p f)) hM hPn fun z => ?_
    obtain ⟨m, x, hz⟩ := hsum z
    exact ⟨m, x, hz⟩
  have hjinj := pushoutInl_injective (p.compLeft (Fin n)) (sumKer C ζ p f)
  have hπsurj : Function.Surjective (pushoutDesc (p.compLeft (Fin n)) (sumKer C ζ p f)) :=
    pushoutDesc_surjective _ _ fun d =>
      ⟨fun l => (hp (d l)).choose, funext fun l => (hp (d l)).choose_spec⟩
  have hex := exact_pushoutInl_pushoutDesc (p.compLeft (Fin n)) (sumKer C ζ p f)
  have hsplit : ExtensionsSplit.{u} C ζ D
      ((M × (Fin n → P)) ⧸ pushoutRel (p.compLeft (Fin n)) (sumKer C ζ p f)) := by
    refine extensionsSplit_pushout C ζ p f hp hHom hf' fun B _ _ _ _ _ hB i q hi hq hiq => ?_
    refine hlift B hB (fun z hz => ?_) q hq
    rcases weightSpace_ne_bot_of_exact i q hi hiq hz with h1 | h1
    · rcases weightSpace_ne_bot_of_exact _ _ hjinj hex h1 with h2 | h2
      · exact Or.inl h2
      · exact Or.inr (weightSpace_ne_bot_of_pi h2)
    · exact Or.inr h1
  -- the universal extension in the universe of the field
  obtain ⟨N, hN, ⟨e⟩⟩ := exists_fdRep_linearEquiv C ζ
    ((M × (Fin n → P)) ⧸ pushoutRel (p.compLeft (Fin n)) (sumKer C ζ p f))
    (Module.Finite.quotient k _)
  let _ : Module (RestrictedUq (RootDatum.rootLattice C) k ζ) N.V :=
    Module.compHom N.V N.ρ.toRingHom
  refine ⟨N, hN hE1, e.toLinearMap ∘ₗ pushoutInl _ _, n,
    pushoutDesc _ _ ∘ₗ e.symm.toLinearMap, e.injective.comp hjinj,
    hπsurj.comp e.symm.surjective, fun y => ?_, hsplit.of_linearEquiv_right e⟩
  constructor
  · intro hy
    obtain ⟨m, hm⟩ := (hex (e.symm y)).1 hy
    exact ⟨m, by
      rw [LinearMap.comp_apply, hm]
      exact e.apply_symm_apply y⟩
  · rintro ⟨m, rfl⟩
    rw [LinearMap.comp_apply, LinearMap.comp_apply, LinearEquiv.coe_coe, LinearEquiv.coe_coe,
      e.symm_apply_apply]
    exact (hex _).2 ⟨m, rfl⟩

end Step

end Tilting
