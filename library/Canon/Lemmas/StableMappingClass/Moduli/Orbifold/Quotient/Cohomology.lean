/-
The complex cohomology of the quotient of an orbifold by a finite group.
-/
import Canon.Lemmas.StableMappingClass.Moduli.Orbifold.ComplexDuality
import Canon.Lemmas.StableMappingClass.Moduli.Orbifold.Product.Evaluation
import Canon.Lemmas.StableMappingClass.Moduli.Orbifold.Quotient.Transfer
import Canon.Lemmas.StableMappingClass.Recon.Pushforward.Vanishing

/-!
# The complex cohomology of the quotient by a finite group

Let a finite group act on an orbifold `X` with quotient `q : X → Y`.  The pullback along `q` is an
isomorphism of the cohomology of `Y` with complex coefficients with the invariant part of that of
`X`.

## Main results

* `StableMappingClass.Moduli.injective_pullback_of_charts`: the pullback is injective.
* `StableMappingClass.Moduli.exists_pullback_eq_iff_of_charts`: its image.
-/

open AlgebraicTopology Set

universe u

noncomputable section

namespace StableMappingClass.Moduli

variable {S : Type*} [Group S] [Fintype S] {X Y : Type u} [TopologicalSpace X] [TopologicalSpace Y]
  [MulAction S X] [ContinuousConstSMul S X] {q : C(X, Y)} {n : ℕ}

/-- A cocycle vanishes on boundaries. -/
theorem linearCombination_succBoundary (φ : singularCocyclesB ℂ X ℂ n)
    (r : singularChain X (n + 1)) : Finsupp.linearCombination ℤ φ.1 (succBoundary X n r) = 0 := by
  refine (linearCombination_singularCoboundary_eq (R := ℂ) n φ.1 r).symm.trans ?_
  rw [LinearMap.mem_ker.1 φ.2]
  exact (evalChainCochain r).map_zero

/-- A class that vanishes on the cycles whose images bound is the pullback of a class. -/
theorem exists_map_eq (ψ : singularCocyclesB ℂ X ℂ n)
    (h : ∀ z, singularChainBoundary X n z = 0 → ∀ c, succBoundary Y n c = singularChainPush n q z →
      Finsupp.linearCombination ℤ ψ.1 z = 0) :
    ∃ b, singularCohomologyB.map ℂ ℂ n q b = Submodule.Quotient.mk ψ := by
  let Z := LinearMap.ker (singularChainBoundary X n)
  obtain ⟨l, hl⟩ := exists_linearMap_comp_eq_of_ker_le (Module.Baer.of_divisible ℂ)
    (((singularChainPush n q).comp Z.subtype).coprod (succBoundary Y n))
    (((Finsupp.linearCombination ℤ ψ.1).comp Z.subtype).comp
      (LinearMap.fst ℤ Z (singularChain Y (n + 1)))) fun ⟨z, r⟩ hz => h z.1 z.2 (-r) (by
        rw [map_neg]
        exact (eq_neg_of_add_eq_zero_left hz).symm)
  have hl' (z : Z) (r) : l (singularChainPush n q z + succBoundary Y n r) =
      Finsupp.linearCombination ℤ ψ.1 z := LinearMap.congr_fun hl (z, r)
  refine ⟨Submodule.Quotient.mk ⟨cochainOfLinearMap l, LinearMap.mem_ker.2 (funext fun σ => ?_)⟩,
    ?_⟩
  · have h1 := hl' 0 (Finsupp.single σ 1)
    rw [Submodule.coe_zero, map_zero, map_zero, zero_add] at h1
    exact (singularCoboundary_cochainOfLinearMap_apply l σ).trans h1
  refine (singularCohomologyB.map_mk (R := ℂ) (A := ℂ) n q _).trans (sub_eq_zero.1
    ((Submodule.Quotient.mk_sub _).symm.trans (singularCohomologyB.mk_eq_zero_iff.2
      (mem_singularCoboundariesB_of_forall fun w hw => ?_))))
  change evalChainCochain w (singularCochainMap ℂ ℂ n q (cochainOfLinearMap l) - ψ.1) = 0
  rw [map_sub, sub_eq_zero]
  refine (linearCombination_singularChainPush n q _ w).symm.trans ?_
  rw [linearCombination_cochainOfLinearMap]
  exact (by simp : _ = _).trans (hl' ⟨w, hw⟩ 0)

/-- If cycles lift up to multiples, then the pullback of classes is injective. -/
theorem injective_map_of_isTransferable (h : IsTransferable S q univ) (n : ℕ) :
    Function.Injective (singularCohomologyB.map ℂ ℂ n q) := by
  refine (injective_iff_map_eq_zero _).2 fun a ha => ?_
  obtain ⟨φ, rfl⟩ := singularCohomologyB.exists_mk_eq a
  rw [singularCohomologyB.map_mk, singularCohomologyB.mk_eq_zero_iff, coe_singularCocycleMap] at ha
  refine singularCohomologyB.mk_eq_zero_iff.2 (mem_singularCoboundariesB_of_forall fun z hz => ?_)
  obtain ⟨N, hN, z', -, hz', r, -, hr⟩ := (h n).1 z
    ((mem_singularChainsIn_iff _).2 fun _ _ _ => mem_univ _) hz
  have h0 := linearCombination_eq_zero_of_mem_singularCoboundariesB ha hz'
  have h1 := congrArg (Finsupp.linearCombination ℤ φ.1) hr
  rw [map_zsmul, map_add, linearCombination_succBoundary φ r, add_zero,
    linearCombination_singularChainPush] at h1
  exact (smul_eq_zero.1 (h1.trans h0)).resolve_left hN

/-- If sums of translates detect boundaries, then invariant classes are pullbacks. -/
theorem exists_map_eq_of_isTransferable (h : IsTransferable S q univ)
    {a : singularCohomologyB ℂ X ℂ n}
    (ha : ∀ s : S, singularCohomologyB.map ℂ ℂ n (translateMap S s) a = a) :
    ∃ b, singularCohomologyB.map ℂ ℂ n q b = a := by
  obtain ⟨ψ, rfl⟩ := singularCohomologyB.exists_mk_eq a
  refine exists_map_eq ψ fun z hz c hc => ?_
  have hs (s : S) : Finsupp.linearCombination ℤ ψ.1 (singularChainPush n (translateMap S s) z) =
      Finsupp.linearCombination ℤ ψ.1 z :=
    (linearCombination_singularChainPush n _ ψ.1 z).trans (congrArg (evalClass z hz) (ha s))
  obtain ⟨N, hN, b, -, hb⟩ := (h n).2 z ((mem_singularChainsIn_iff _).2 fun _ _ _ => mem_univ _)
    hz c ((mem_singularChainsIn_iff _).2 fun _ _ _ => mem_univ _) hc
  have h1 := linearCombination_succBoundary ψ b
  rw [hb, map_zsmul, transferSum_apply, map_sum, Finset.sum_congr rfl fun s _ => hs s,
    Finset.sum_const] at h1
  exact (smul_eq_zero.1 ((smul_eq_zero.1 h1).resolve_left hN)).resolve_left Fintype.card_ne_zero

section Charts

variable [T2Space X] (hq : ∀ a b, q a = q b ↔ ∃ s : S, s • a = b) (hq' : Function.Surjective q)
  (h : ∀ x, ∃ (d : ℕ) (c : OrbifoldChart d X) (c' : OrbifoldChart d Y), c.toFun 0 = x ∧
    c'.source = c.source ∧ ∀ v ∈ c.source, c'.toFun v = q (c.toFun v))

include hq hq' h

/-- **Descent of cohomology classes, uniqueness**: let `q : X → Y` be the quotient of an orbifold by
a finite group.  The pullback of classes along `q` is injective. -/
theorem injective_pullback_of_charts : Function.Injective (ComplexCohomology.pullback q) :=
  fun a b hab => DFinsupp.ext fun n => injective_map_of_isTransferable
    (isTransferable_of_charts hq hq' h isOpen_univ) n
    (by rw [← ComplexCohomology.pullback_apply, hab, ComplexCohomology.pullback_apply])

/-- **Descent of cohomology classes, existence**: let `q : X → Y` be the quotient of an orbifold by
a finite group.  A class of `X` is the pullback of a class of `Y` if and only if the group does not
change it. -/
theorem exists_pullback_eq_iff_of_charts (a : ComplexCohomology X) :
    (∃ b, ComplexCohomology.pullback q b = a) ↔
      ∀ s : S, ComplexCohomology.pullback (translateMap S s) a = a := by
  classical
  refine ⟨?_, fun ha => ?_⟩
  · rintro ⟨b, rfl⟩ s
    rw [singularCohomologyRingMap_map]
    congr 2
    exact ContinuousMap.ext fun x => ((hq x _).2 ⟨s, rfl⟩).symm
  · choose b hb using fun n => exists_map_eq_of_isTransferable
      (isTransferable_of_charts hq hq' h isOpen_univ) (a := a n) fun s => by
        rw [← ComplexCohomology.pullback_apply, ha s]
    refine ⟨∑ n ∈ DFinsupp.support a, ComplexCohomology.of n (b n), ?_⟩
    rw [map_sum]
    refine Eq.trans (Finset.sum_congr rfl fun n _ => ?_) (DirectSum.sum_support_of a)
    rw [← hb n]
    exact singularCohomologyRingMap_of ℂ q n (b n)

end Charts

end StableMappingClass.Moduli
