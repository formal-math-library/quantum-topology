/-
Weights of modules over the enveloping algebra of the Lie algebra of a root datum.
-/
import Canon.QuantumGroup.ClassicalRep
import Canon.Lemmas.QuantumGroup.ReductiveLieAlgebra
import Mathlib.LinearAlgebra.Eigenspace.Pi
import Mathlib.LinearAlgebra.FreeModule.Basic

/-!
# Weights of modules over `U(𝔤)`

* `envelopingAlgebra.map_mem_of_generators`: a subspace stable under the `h_μ`, `e_i`, `f_i` is
  stable under `U(𝔤)`.
* `envelopingAlgebra.iSupIndep_weightSpace`: the weight spaces are independent.
* `envelopingAlgebra.ι_e_mem_weightSpace`, `envelopingAlgebra.ι_f_mem_weightSpace`: `e_i` and
  `f_i` shift the weight by `± α_i`.
* `envelopingAlgebra.mem_of_sum_mem`: a subspace stable under the `h_μ` contains the components
  of each of its vectors.
-/

noncomputable section

/-- If the subspaces `A x` are contained in those `B x` of an independent family and span
everything, then they are equal to them. -/
theorem Submodule.le_of_le_of_iSupIndep {R M ι : Type*} [Ring R] [AddCommGroup M] [Module R M]
    {A B : ι → Submodule R M} (hle : ∀ x, A x ≤ B x) (htop : ⨆ x, A x = ⊤) (hB : iSupIndep B)
    (x : ι) : B x ≤ A x := by
  intro v hv
  have h : v ∈ A x ⊔ ⨆ (y) (_ : y ≠ x), A y := by
    rw [← iSup_split_single A x, htop]
    exact Submodule.mem_top
  obtain ⟨a, ha, r, hr, rfl⟩ := Submodule.mem_sup.1 h
  have hr' : r ∈ B x := (Submodule.add_mem_iff_right _ (hle x ha)).1 hv
  rw [Submodule.disjoint_def.1 (hB x) r hr'
    (iSup₂_mono (fun y _ => hle y) hr), add_zero]
  exact ha

namespace QuantumGroup.ReductiveDatum.envelopingAlgebra

variable {I : Type*} [Fintype I] {Λ : Type*} [AddCommGroup Λ] [Module.Free ℤ Λ]
  [Module.Finite ℤ Λ] (G : ReductiveDatum I Λ) (k : Type*) [Field k] [CharZero k]

attribute [local instance 100] LieRing.ofAssociativeRing

/-- The image of a bracket in the enveloping algebra is the commutator. -/
theorem ι_lie (x y : G.lieAlgebra k) :
    ι G k ⁅x, y⁆ = ι G k x * ι G k y - ι G k y * ι G k x :=
  (LieHom.map_lie (UniversalEnvelopingAlgebra.ι k) x y).trans (LieRing.of_associative_ring_bracket _ _)

variable {G k} {V : Type*} [AddCommGroup V] [Module k V]
  (ρ : G.envelopingAlgebra k →ₐ[k] Module.End k V)

/-- A subspace that is stable under all `h_μ`, `e_i` and `f_i` is stable under `U(𝔤)`. -/
theorem map_mem_of_generators (P : Submodule k V)
    (hh : ∀ μ, ∀ w ∈ P, ρ (ι G k (lieAlgebra.h G k μ)) w ∈ P)
    (he : ∀ i, ∀ w ∈ P, ρ (ι G k (lieAlgebra.e G k i)) w ∈ P)
    (hf : ∀ i, ∀ w ∈ P, ρ (ι G k (lieAlgebra.f G k i)) w ∈ P) (a : G.envelopingAlgebra k)
    {w : V} (hw : w ∈ P) : ρ a w ∈ P := by
  let S : Subalgebra k (G.envelopingAlgebra k) :=
    { carrier := {a | ∀ w ∈ P, ρ a w ∈ P}
      mul_mem' := fun {a b} ha hb w hw => by
        rw [map_mul, Module.End.mul_apply]
        exact ha _ (hb w hw)
      one_mem' := fun w hw => by rw [map_one]; exact hw
      add_mem' := fun {a b} ha hb w hw => by
        rw [map_add, LinearMap.add_apply]
        exact P.add_mem (ha w hw) (hb w hw)
      zero_mem' := fun w _ => by rw [map_zero]; exact P.zero_mem
      algebraMap_mem' := fun c w hw => by
        rw [AlgHom.commutes, Module.algebraMap_end_apply]
        exact P.smul_mem c hw }
  let L : LieSubalgebra k (G.lieAlgebra k) :=
    { carrier := {x | ι G k x ∈ S}
      add_mem' := fun {x y} hx hy => by
        change ιLinear G k (x + y) ∈ S
        rw [map_add]
        exact S.add_mem hx hy
      zero_mem' := by
        change ιLinear G k 0 ∈ S
        rw [map_zero]
        exact S.zero_mem
      smul_mem' := fun c x hx => by
        change ιLinear G k (c • x) ∈ S
        rw [map_smul]
        exact S.smul_mem hx c
      lie_mem' := fun {x y} hx hy => by
        change ι G k ⁅x, y⁆ ∈ S
        rw [ι_lie]
        exact S.sub_mem (S.mul_mem hx hy) (S.mul_mem hy hx) }
  have hle : Algebra.adjoin k (LinearMap.range (ιLinear G k) : Set (G.envelopingAlgebra k)) ≤ S :=
    Algebra.adjoin_le (by
      rintro _ ⟨x, rfl⟩
      exact lieAlgebra.mem_of_generators G k L hh he hf x)
  rw [adjoin_range_ιLinear] at hle
  exact hle Algebra.mem_top w hw

/-- `h_μ` and `h_ν` commute in every representation. -/
theorem commute_h (μ ν : Λ →+ ℤ) :
    Commute (ρ (ι G k (lieAlgebra.h G k μ))) (ρ (ι G k (lieAlgebra.h G k ν))) := by
  refine Commute.map ?_ ρ
  have h := ι_lie G k (lieAlgebra.h G k μ) (lieAlgebra.h G k ν)
  rw [lieAlgebra.lie_h_h] at h
  exact sub_eq_zero.1 (h.symm.trans (map_zero (ιLinear G k)))

/-- The weight spaces of a representation of `U(𝔤)` are independent. -/
theorem iSupIndep_weightSpace : iSupIndep (weightSpace G k ρ) := by
  let f : (Λ →+ ℤ) → Module.End k V := fun μ => ρ (ι G k (lieAlgebra.h G k μ))
  have hind := Module.End.independent_iInf_maxGenEigenspace_of_forall_mapsTo f
    (fun μ ν c => Module.End.mapsTo_maxGenEigenspace_of_comm (commute_h ρ ν μ) c)
  have hinj : Function.Injective fun (x : Λ) (μ : Λ →+ ℤ) => (μ x : k) := by
    intro x y hxy
    refine (Module.Free.chooseBasis ℤ Λ).ext_elem fun j => ?_
    exact Int.cast_injective (congrFun hxy ((Module.Free.chooseBasis ℤ Λ).coord j).toAddMonoidHom)
  refine (hind.comp hinj).mono fun x => iInf_mono fun μ => ?_
  exact Module.End.eigenspace_le_maxGenEigenspace

/-- The generator `e_i` raises the weight by `α_i`. -/
theorem ι_e_mem_weightSpace (i : I) {x : Λ} {v : V} (hv : v ∈ weightSpace G k ρ x) :
    ρ (ι G k (lieAlgebra.e G k i)) v ∈ weightSpace G k ρ (x + G.root i) := by
  refine mem_weightSpace.2 fun μ => ?_
  have h := congrArg (fun a => ρ a v) (ι_lie G k (lieAlgebra.h G k μ) (lieAlgebra.e G k i))
  simp only [lieAlgebra.lie_h_e, map_sub, map_mul, LinearMap.sub_apply, Module.End.mul_apply,
    mem_weightSpace.1 hv μ, map_smul] at h
  rw [show ι G k ((μ (G.root i) : k) • lieAlgebra.e G k i) =
    (μ (G.root i) : k) • ι G k (lieAlgebra.e G k i) from map_smul (ιLinear G k) _ _, map_smul,
    LinearMap.smul_apply, eq_sub_iff_add_eq] at h
  rw [← h, ← add_smul, map_add, Int.cast_add, add_comm]

/-- The generator `f_i` lowers the weight by `α_i`. -/
theorem ι_f_mem_weightSpace (i : I) {x : Λ} {v : V} (hv : v ∈ weightSpace G k ρ x) :
    ρ (ι G k (lieAlgebra.f G k i)) v ∈ weightSpace G k ρ (x - G.root i) := by
  refine mem_weightSpace.2 fun μ => ?_
  have h := congrArg (fun a => ρ a v) (ι_lie G k (lieAlgebra.h G k μ) (lieAlgebra.f G k i))
  simp only [lieAlgebra.lie_h_f, map_sub, map_mul, LinearMap.sub_apply, Module.End.mul_apply,
    mem_weightSpace.1 hv μ, map_smul] at h
  rw [show ι G k (-((μ (G.root i) : k) • lieAlgebra.f G k i)) =
    -((μ (G.root i) : k) • ι G k (lieAlgebra.f G k i)) from
      (map_neg (ιLinear G k) _).trans (congrArg Neg.neg (map_smul (ιLinear G k) _ _)), map_neg,
    map_smul, LinearMap.neg_apply, LinearMap.smul_apply, eq_sub_iff_add_eq] at h
  rw [← h, map_sub, Int.cast_sub, sub_smul]
  abel

/-- A subspace stable under all `h_μ` contains the components of each of its vectors. -/
theorem mem_of_sum_mem (P : Submodule k V)
    (hh : ∀ μ, ∀ w ∈ P, ρ (ι G k (lieAlgebra.h G k μ)) w ∈ P) (s : Finset Λ) (v : Λ → V)
    (hv : ∀ x ∈ s, v x ∈ weightSpace G k ρ x) (hsum : ∑ x ∈ s, v x ∈ P) :
    ∀ x ∈ s, v x ∈ P := by
  classical
  induction s using Finset.induction_on generalizing v with
  | empty => simp
  | insert a s ha ih =>
    have hrest : ∀ b ∈ s, v b ∈ P := by
      intro b hb
      have hne : b ≠ a := fun h => ha (h ▸ hb)
      obtain ⟨μ, hμ⟩ : ∃ μ : Λ →+ ℤ, μ b ≠ μ a := by
        by_contra hcon
        simp only [not_exists, not_not] at hcon
        exact hne ((Module.Free.chooseBasis ℤ Λ).ext_elem fun j =>
          hcon ((Module.Free.chooseBasis ℤ Λ).coord j).toAddMonoidHom)
      have hmem : ∑ x ∈ s, ((μ x : k) - μ a) • v x ∈ P := by
        have h := P.sub_mem (hh μ _ hsum) (P.smul_mem (μ a : k) hsum)
        rw [map_sum, Finset.smul_sum, ← Finset.sum_sub_distrib,
          Finset.sum_congr rfl (fun x hx => by
            rw [mem_weightSpace.1 (hv x hx) μ, ← sub_smul]), Finset.sum_insert ha, sub_self,
          zero_smul, zero_add] at h
        exact h
      have hb' := ih (fun x => ((μ x : k) - μ a) • v x)
        (fun x hx => Submodule.smul_mem _ _ (hv x (Finset.mem_insert_of_mem hx))) hmem b hb
      exact (P.smul_mem_iff (sub_ne_zero.2 (Int.cast_injective.ne hμ))).1 hb'
    intro x hx
    rcases Finset.mem_insert.1 hx with rfl | hx
    · rw [Finset.sum_insert ha] at hsum
      exact (P.add_mem_iff_left (P.sum_mem hrest)).1 hsum
    · exact hrest x hx

/-- A subspace stable under all `h_μ` of a module spanned by its weight spaces is spanned by its
weight vectors. -/
theorem le_iSup_inf_weightSpace (htop : ⨆ x, weightSpace G k ρ x = ⊤) (P : Submodule k V)
    (hh : ∀ μ, ∀ w ∈ P, ρ (ι G k (lieAlgebra.h G k μ)) w ∈ P) :
    P ≤ ⨆ x, P ⊓ weightSpace G k ρ x := by
  classical
  intro w hw
  have hw' : w ∈ ⨆ x, weightSpace G k ρ x := htop ▸ Submodule.mem_top
  obtain ⟨f, hf, rfl⟩ := (Submodule.mem_iSup_iff_exists_finsupp _ _).1 hw'
  exact Submodule.sum_mem _ fun x hx => Submodule.mem_iSup_of_mem x
    ⟨mem_of_sum_mem ρ P hh f.support f (fun y _ => hf y) hw x hx, hf x⟩

/-- A linear map that commutes with the `h_μ`, `e_i` and `f_i` commutes with `U(𝔤)`. -/
theorem isRepHom_of_generators {W : Type*} [AddCommGroup W] [Module k W]
    {ρ : G.envelopingAlgebra k →ₐ[k] Module.End k V}
    {σ : G.envelopingAlgebra k →ₐ[k] Module.End k W} (g : V →ₗ[k] W)
    (hh : ∀ μ v, g (ρ (ι G k (lieAlgebra.h G k μ)) v) = σ (ι G k (lieAlgebra.h G k μ)) (g v))
    (he : ∀ i v, g (ρ (ι G k (lieAlgebra.e G k i)) v) = σ (ι G k (lieAlgebra.e G k i)) (g v))
    (hf : ∀ i v, g (ρ (ι G k (lieAlgebra.f G k i)) v) = σ (ι G k (lieAlgebra.f G k i)) (g v)) :
    Hopf.IsRepHom ρ σ g := fun a => LinearMap.ext fun v => by
  have hgraph : ∀ {a}, (∀ v, g (ρ a v) = σ a (g v)) →
      ∀ w ∈ g.graph, Hopf.prodRep ρ σ a w ∈ g.graph := fun {a} h w hw => by
    rw [LinearMap.mem_graph_iff] at hw
    rw [Hopf.prodRep_apply, LinearMap.mem_graph_iff, LinearMap.prodMap_apply, hw, h]
  have h := map_mem_of_generators (Hopf.prodRep ρ σ) g.graph (fun μ => hgraph (hh μ))
    (fun i => hgraph (he i)) (fun i => hgraph (hf i)) a
    (w := (v, g v)) ((LinearMap.mem_graph_iff g (v, g v)).2 rfl)
  rw [Hopf.prodRep_apply, LinearMap.mem_graph_iff, LinearMap.prodMap_apply] at h
  exact h.symm

end QuantumGroup.ReductiveDatum.envelopingAlgebra

end
