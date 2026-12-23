import Canon.Lemmas.Subfactor.LabelHom
import Canon.Lemmas.Subfactor.BimoduleTensorPower

/-!
# Exhausting the irreducible sub-bimodules of the tensor powers

Let `N` be a subalgebra of a complex algebra `M` and let `P` be a subalgebra of `M`. The tensor
power `M ⊗_N ⋯ ⊗_N M` with one more factor is the tensor product over `N` of the previous one
with the bimodule `M` over `N`. If the tensor powers are semisimple bimodules over `P` and `N`,
every simple sub-bimodule of a tensor power therefore receives a non-zero map from `T ⊗_N M` for
a simple sub-bimodule `T` of the previous tensor power. So a class of simple sub-bimodules that
contains those of `M` itself and is closed under this relation contains all of them
(`Subfactor.SubBimodule.forall_of_closed`).

## Main statements

* `Subfactor.bimodTensor.exists_isSimpleModule_map_comp_ne_zero`: a non-zero map out of
  `X ⊗_B Y`, for a semisimple bimodule `X`, is non-zero on `S ⊗_B Y` for a simple sub-bimodule
  `S` of `X`.
* `Subfactor.TensorPowerSucc.snocInclusionIso`: the tensor power with one more factor as a tensor
  product of bimodules over `P` and `N`.
* `Subfactor.SubBimodule.forall_of_closed`: the exhaustion principle.
* `Subfactor.SubBimodule.exists_edges_ne_zero`: every simple sub-bimodule over `P` and `M` is
  joined to a simple sub-bimodule over `P` and `N`.
-/

open CategoryTheory TensorProduct MulOpposite ModuleCat.Algebra

universe w u

namespace Subfactor

namespace bimodTensor

variable {k : Type w} [CommRing k] {A B C : Type u} [Ring A] [Ring B] [Ring C] [Algebra k A]
  [Algebra k B] [Algebra k C]

/-- A non-zero map of bimodules out of `X ⊗_B Y`, where `X` is a semisimple bimodule, is
non-zero on `S ⊗_B Y` for some simple sub-bimodule `S` of `X`. -/
theorem exists_isSimpleModule_map_comp_ne_zero {X : ModuleCat.{u} (A ⊗[k] Bᵐᵒᵖ)}
    {Y : ModuleCat.{u} (B ⊗[k] Cᵐᵒᵖ)} {Z : ModuleCat.{u} (A ⊗[k] Cᵐᵒᵖ)}
    [IsSemisimpleModule (A ⊗[k] Bᵐᵒᵖ) X] (π : bimodTensor X Y ⟶ Z) (hπ : π ≠ 0) :
    ∃ S : Submodule (A ⊗[k] Bᵐᵒᵖ) X, IsSimpleModule (A ⊗[k] Bᵐᵒᵖ) S ∧
      map (ModuleCat.ofHom S.subtype) (𝟙 Y) ≫ π ≠ 0 := by
  by_contra hcon
  push Not at hcon
  apply hπ
  -- the elements of `X` whose tensors with `Y` are killed form a sub-bimodule
  let K : Submodule (A ⊗[k] Bᵐᵒᵖ) X :=
    { carrier := {x | ∀ y : Y, π.hom (tmul x y) = 0}
      add_mem' := fun {x x'} hx hx' y => by rw [add_tmul, map_add, hx y, hx' y, add_zero]
      zero_mem' := fun y => by rw [zero_tmul, map_zero]
      smul_mem' := fun c x hx => by
        induction c using TensorProduct.induction_on with
        | zero =>
          intro y
          have h0 : (0 : A ⊗[k] Bᵐᵒᵖ) • x = 0 := zero_smul (A ⊗[k] Bᵐᵒᵖ) x
          rw [h0, zero_tmul, map_zero]
        | tmul a b =>
          intro y
          obtain ⟨b, rfl⟩ := MulOpposite.op_surjective b
          have h1 : (a ⊗ₜ[k] op b : A ⊗[k] Bᵐᵒᵖ) • x =
              (a ⊗ₜ[k] (1 : Bᵐᵒᵖ)) • ((1 : A) ⊗ₜ[k] op b : A ⊗[k] Bᵐᵒᵖ) • x := by
            rw [← mul_smul, Algebra.TensorProduct.tmul_mul_tmul, mul_one, one_mul]
          rw [h1, ← left_smul_tmul, tmul_balanced, map_smul, hx, smul_zero]
        | add c c' hc hc' =>
          intro y
          have h0 : (c + c') • x = c • x + c' • x := add_smul c c' x
          rw [h0, add_tmul, map_add, hc y, hc' y, add_zero] }
  have hK : K = ⊤ := by
    rw [eq_top_iff, ← IsSemisimpleModule.sSup_simples_eq_top (A ⊗[k] Bᵐᵒᵖ) X]
    refine sSup_le fun S hS => ?_
    intro x hx y
    have h := hcon S hS
    have h3 := congrArg (fun f => f.hom (tmul (⟨x, hx⟩ : S) y)) h
    simpa using h3
  refine hom_ext fun x y => ?_
  have hx : x ∈ K := hK ▸ Submodule.mem_top
  rw [hx y]
  rfl

end bimodTensor

variable {M : Type u} [Ring M] [Algebra ℂ M] {N : Subalgebra ℂ M}

open TensorPowerSucc

namespace TensorPowerSucc

variable (N) (P : Subalgebra ℂ M) (k : ℕ)

/-- The tensor product over `N` of the tensor power with `k + 1` factors, as a bimodule over `P`
and `N`, and of the bimodule `M` over `N` is the tensor power with `k + 2` factors as a bimodule
over `P` and `N`: the class of `[y] ⊗ x` goes to the class of `y ⊗ x`. -/
noncomputable def snocInclusionIso :
    bimodTensor (bimod N P N k) (inclusionBimodule N).toModuleCat ≅ bimod N P N (k + 1) :=
  show bimodTensor (bimod N P N k) (algBimod N.val N.val) ≅ bimod N P N (k + 1) from
    bimodTensor.isoOfPure
      ((bimodTensor.powerSuccEquiv N N (bimod.equiv N P N k) (fun _ _ _ => rfl)).toAddEquiv.trans
        (bimod.equiv N P N (k + 1)))
      (fun p q t => by
        obtain ⟨q, rfl⟩ := MulOpposite.op_surjective q
        exact congrArg (bimod.equiv N P N (k + 1))
          (bimodTensor.powerSuccEquiv_smul N N (bimod.equiv N P N k) (fun _ _ _ => rfl) p q t))

end TensorPowerSucc

variable {P : Subalgebra ℂ M}

/-- The exhaustion principle for the sub-bimodules of the tensor power with `n + 1` factors. -/
theorem SubBimodule.forall_of_closed_aux
    (hss : ∀ k : ℕ, IsSemisimpleModule (↥P ⊗[ℂ] (↥N)ᵐᵒᵖ) (TensorPowerSucc N k))
    (p : SubBimodule N P N → Prop)
    (hbase : ∀ T : SubBimodule N P N, T.1 = 1 → IsSimpleModule (↥P ⊗[ℂ] (↥N)ᵐᵒᵖ) T.2 → p T)
    (hstep : ∀ T T' : SubBimodule N P N, IsSimpleModule (↥P ⊗[ℂ] (↥N)ᵐᵒᵖ) T.2 → p T →
      IsSimpleModule (↥P ⊗[ℂ] (↥N)ᵐᵒᵖ) T'.2 →
      (∃ f : bimodTensor T.obj (inclusionBimodule N).toModuleCat ⟶ T'.obj, f ≠ 0) → p T')
    (n : ℕ) (S : Submodule (↥P ⊗[ℂ] (↥N)ᵐᵒᵖ) (TensorPowerSucc N n))
    (hS : IsSimpleModule (↥P ⊗[ℂ] (↥N)ᵐᵒᵖ) S) : p ⟨n.succPNat, S⟩ := by
  induction n with
  | zero => exact hbase _ rfl hS
  | succ n ih =>
    have := hss (n + 1)
    have : IsSemisimpleModule (↥P ⊗[ℂ] (↥N)ᵐᵒᵖ) ↑(bimod N P N n) := hss n
    -- a retraction of the tensor power onto `S`
    obtain ⟨r, hr⟩ := IsSemisimpleModule.extension_property (R := ↥P ⊗[ℂ] (↥N)ᵐᵒᵖ)
      (M := TensorPowerSucc N (n + 1)) (N := ↥S) (P := ↥S) S.subtype S.injective_subtype
      LinearMap.id
    let π : bimod N P N (n + 1) ⟶ ModuleCat.of (↥P ⊗[ℂ] (↥N)ᵐᵒᵖ) ↥S := ModuleCat.ofHom r
    have hπ : (snocInclusionIso N P n).hom ≫ π ≠ 0 := by
      intro h0
      have h1 : π = 0 := by
        rw [← cancel_epi (snocInclusionIso N P n).hom, h0, Limits.comp_zero]
      have := IsSimpleModule.nontrivial (↥P ⊗[ℂ] (↥N)ᵐᵒᵖ) ↥S
      obtain ⟨x, hx⟩ := exists_ne (0 : ↥S)
      apply hx
      have h2 := LinearMap.congr_fun hr x
      have h3 : r (S.subtype x) = 0 := congrArg (fun f => f.hom (S.subtype x)) h1
      rw [LinearMap.comp_apply, h3] at h2
      exact h2.symm
    obtain ⟨S₀, hS₀, hne⟩ := bimodTensor.exists_isSimpleModule_map_comp_ne_zero _ hπ
    exact hstep ⟨n.succPNat, S₀⟩ ⟨(n + 1).succPNat, S⟩ hS₀ (ih S₀ hS₀) hS ⟨_, hne⟩

/-- **Exhaustion of the simple sub-bimodules of the tensor powers.** Let the tensor powers of `M`
over `N` be semisimple bimodules over `P` and `N`. A class of simple sub-bimodules that contains
the simple sub-bimodules of `M` itself and, with `T`, every simple sub-bimodule `T'` that
receives a non-zero map of bimodules from `T ⊗_N M` contains every simple sub-bimodule of every
tensor power. -/
theorem SubBimodule.forall_of_closed
    (hss : ∀ k : ℕ, IsSemisimpleModule (↥P ⊗[ℂ] (↥N)ᵐᵒᵖ) (TensorPowerSucc N k))
    (p : SubBimodule N P N → Prop)
    (hbase : ∀ T : SubBimodule N P N, T.1 = 1 → IsSimpleModule (↥P ⊗[ℂ] (↥N)ᵐᵒᵖ) T.2 → p T)
    (hstep : ∀ T T' : SubBimodule N P N, IsSimpleModule (↥P ⊗[ℂ] (↥N)ᵐᵒᵖ) T.2 → p T →
      IsSimpleModule (↥P ⊗[ℂ] (↥N)ᵐᵒᵖ) T'.2 →
      (∃ f : bimodTensor T.obj (inclusionBimodule N).toModuleCat ⟶ T'.obj, f ≠ 0) → p T')
    (T : SubBimodule N P N) (hT : IsSimpleModule (↥P ⊗[ℂ] (↥N)ᵐᵒᵖ) T.2) : p T := by
  obtain ⟨k, S⟩ := T
  obtain ⟨n, rfl⟩ : ∃ n : ℕ, k = n.succPNat := ⟨k.natPred, (PNat.succPNat_natPred k).symm⟩
  exact SubBimodule.forall_of_closed_aux hss p hbase hstep n S hT

/-- Every simple sub-bimodule over `P` and `M` of a tensor power is joined to a simple
sub-bimodule over `P` and `N`: restricted to `N` on the right it is semisimple and not zero, so
it has a non-zero map of bimodules to one of its simple sub-bimodules. -/
theorem SubBimodule.exists_edges_ne_zero (hPN : IsSchurSemisimple N P N)
    (R : SubBimodule N P ⊤)
    (hR : IsSimpleModule (↥P ⊗[ℂ] (↥(⊤ : Subalgebra ℂ M))ᵐᵒᵖ) R.2) :
    ∃ T : SubBimodule N P N, IsSimpleModule (↥P ⊗[ℂ] (↥N)ᵐᵒᵖ) T.2 ∧
      Label.edges (Sum.inr R) (Sum.inl T) ≠ 0 := by
  have := (hPN R.1.natPred).1
  have := (hPN R.1.natPred).2.1
  obtain ⟨m, S, e, hS⟩ := exists_simple_decomposition_submodule (restrictRight N P R.2)
  have hm : 0 < m := by
    rcases Nat.eq_zero_or_pos m with rfl | h
    · exfalso
      have := IsSimpleModule.nontrivial (↥P ⊗[ℂ] (↥(⊤ : Subalgebra ℂ M))ᵐᵒᵖ) ↥R.2
      obtain ⟨x, hx⟩ := exists_ne (0 : ↥R.2)
      have hsub : Subsingleton (Π₀ i : Fin 0, ↥(S i)) := inferInstance
      have h0 : (⟨x.1, x.2⟩ : ↥(restrictRight N P R.2)) = 0 :=
        e.injective (Subsingleton.elim _ _)
      exact hx (Subtype.ext (congrArg Subtype.val h0))
    · exact h
  refine ⟨⟨R.1, S ⟨0, hm⟩⟩, hS _, ?_⟩
  have := hS ⟨0, hm⟩
  show Module.finrank ℂ (↥(restrictRight N P R.2) →ₗ[↥P ⊗[ℂ] (↥N)ᵐᵒᵖ] ↥(S ⟨0, hm⟩)) ≠ 0
  have hcount := Canon.finrank_linearMap_of_simple_decomposition (K := ℂ)
    (R := ↥P ⊗[ℂ] (↥N)ᵐᵒᵖ) (W := ↥(restrictRight N P R.2)) (S := fun i => ↥(S i))
    (T := ↥(S ⟨0, hm⟩)) e hS ((hPN R.1.natPred).2.2 (S ⟨0, hm⟩) (hS _))
  rw [hcount]
  exact (Nat.card_pos_iff.2 ⟨⟨⟨⟨0, hm⟩, ⟨LinearEquiv.refl _ _⟩⟩⟩, inferInstance⟩).ne'

end Subfactor
