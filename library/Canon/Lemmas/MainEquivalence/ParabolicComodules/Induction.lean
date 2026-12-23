import Canon.Lemmas.MainEquivalence.ParabolicComodules.Embedding
import Canon.Lemmas.MainEquivalence.ParabolicComodules.InjectiveReduction
import Canon.Lemmas.MainEquivalence.ParabolicComodules.KernelClassUnion

/-!
# Representations of a parabolic subgroup from twisted restrictions

Let `P` be the attractor of a one-parameter group `l` of a torus in an affine group `G` in
characteristic zero, and let `g` be a character of `P` that extends to a function on `G` which cuts
out the open cell.  A class of representations of `P` that is closed like the kernel of an exact
functor contains every representation of countable dimension with weights at most `w` if it contains
the restrictions of representations of `G`, twisted by powers of `g`, with the same bound.

An injective representation is the union of finite-dimensional ones.  They embed in twisted
restrictions, which map back to the union.

## Main results

* `MainEquivalence.IsKernelClass.prop_of_countable`: comodules of countable dimension from
  finite-dimensional ones.
* `MainEquivalence.IsCellFunction.prop_of_hasWeightsLE`: the theorem.
-/

universe u

open CategoryTheory Limits HopfAlgebra PositiveGradedBialgebra SatakeTheory.Parabolic
open scoped TensorProduct

namespace MainEquivalence

section Comodule

variable {k A : Type u} [Field k] [AddCommMonoid A] [Module k A] [Coalgebra k A]

/-- A map of comodules with values in a subcomodule factors through it. -/
theorem exists_comp_eq_of_range_le {X Y M : Comod.{u, u, u} k A} (q : X ⟶ M) (f : Y ⟶ M) [Mono f]
    (h : LinearMap.range (Comod.Hom.toLinearMap q) ≤ LinearMap.range (Comod.Hom.toLinearMap f)) :
    ∃ r : X ⟶ Y, r ≫ f = q := by
  refine ⟨Abelian.monoLift f q (Comod.hom_ext (LinearMap.ext fun x => ?_)),
    Abelian.monoLift_comp _ _ _⟩
  obtain ⟨y, hy⟩ := h ⟨x, rfl⟩
  exact (congrArg _ hy).symm.trans
    (LinearMap.congr_fun (congrArg Comod.Hom.toLinearMap (cokernel.condition f)) y)

/-- A comodule of countable dimension lies in a kernel class if the inclusions of its
finite-dimensional subcomodules factor through finite-dimensional members. -/
theorem IsKernelClass.prop_of_countable {Z : ObjectProperty (Comod.{u, u, u} k A)}
    (hZ : IsKernelClass Z) (I : Comod.{u, u, u} k A) (hI : Module.rank k I ≤ Cardinal.aleph0)
    (h : ∀ (F : FDComod k A) (f : F.toComod ⟶ I), Function.Injective (Comod.Hom.toLinearMap f) →
      ∃ (X : Comod.{u, u, u} k A) (i : F.toComod ⟶ X) (q : X ⟶ I),
        Module.Finite k X ∧ Z X ∧ i ≫ q = f) :
    Z I := by
  obtain ⟨e, he⟩ : ∃ e : ℕ → I, Submodule.span k (Set.range e) = ⊤ := by
    let b := Module.Basis.ofVectorSpace k I
    have : Countable (Module.Basis.ofVectorSpaceIndex k I) :=
      Cardinal.mk_le_aleph0_iff.1 (b.mk_eq_rank''.trans_le hI)
    obtain ⟨e, he⟩ := ((Set.countable_range b).insert 0).exists_eq_range (Set.insert_nonempty _ _)
    exact ⟨e, by rw [← he, Submodule.span_insert_zero, b.span_eq]⟩
  let S := Σ' F : FDComod k A,
    { f : F.toComod ⟶ I // Function.Injective (Comod.Hom.toLinearMap f) }
  have step : ∀ (n : ℕ) (s : S), ∃ (s' : S) (X : Comod.{u, u, u} k A) (i : s.1.toComod ⟶ X)
      (r : X ⟶ s'.1.toComod), Z X ∧ i ≫ r ≫ s'.2.1 = s.2.1 ∧
        e n ∈ LinearMap.range (Comod.Hom.toLinearMap s'.2.1) := by
    rintro n ⟨F, f, hf⟩
    obtain ⟨X, i, q, _, hX, hq⟩ := h F f hf
    obtain ⟨F', f', hf', hle⟩ := Comod.exists_fdComod_le I
      (F := LinearMap.range (Comod.Hom.toLinearMap q) ⊔ Submodule.span k {e n})
      (Module.Finite.iff_fg.1 inferInstance)
    have := Comod.mono_of_injective' f' hf'
    obtain ⟨r, hr⟩ := exists_comp_eq_of_range_le q f' (le_sup_left.trans hle)
    exact ⟨⟨F', f', hf'⟩, X, i, r, hX, by rw [hr, hq],
      hle (Submodule.mem_sup_right (Submodule.mem_span_singleton_self _))⟩
  choose next X i r hX hir hen using step
  obtain ⟨F₀, f₀, hf₀, -⟩ := Comod.exists_fdComod_le I (F := ⊥) Submodule.fg_bot
  let s : ℕ → S := Nat.rec ⟨F₀, f₀, hf₀⟩ next
  have (n : ℕ) : Mono (s n).2.1 := Comod.mono_of_injective' _ (s n).2.2
  refine hZ.prop_of_union (fun n => (s n).2.1) ?_ (fun n => i n (s n)) (fun n => r n (s n))
    (fun n => hir n (s n)) fun n => hX n (s n)
  set p := Sigma.desc fun n : ULift.{u} ℕ => (s n.down).2.1
  have hp : LinearMap.range (Comod.Hom.toLinearMap p) = ⊤ := by
    rw [eq_top_iff, ← he, Submodule.span_le]
    rintro _ ⟨n, rfl⟩
    obtain ⟨y, hy⟩ := hen n (s n)
    have h := Sigma.ι_desc (fun n : ULift.{u} ℕ => (s n.down).2.1) ⟨n + 1⟩
    exact ⟨_, (LinearMap.congr_fun (congrArg Comod.Hom.toLinearMap h) y).trans hy⟩
  exact (Comod.forget k A).epi_of_epi_map
    ((ModuleCat.epi_iff_surjective _).2 (LinearMap.range_eq_top.1 hp))

end Comodule

variable {k H X : Type u} [Field k] [CharZero k] [CommRing H] [IsDomain H] [HopfAlgebra k H]
  [Algebra.FiniteType k H] [AddCommGroup X] {φ : H →ₐc[k] AddMonoidAlgebra k X} {l : X →+ ℤ} {d : H}
  {g : GroupLike k (ParabolicFunctions φ l)} {m : ℤ}
  (hm : parabolicCocharacter φ l g = AddMonoidAlgebra.single m 1)
  {Z : ObjectProperty (Comod.{u, u, u} k (ParabolicFunctions φ l))} (hZ : IsKernelClass Z)

include hm hZ in
/-- **Representations of an attractor come from twisted restrictions** of representations of the
group with the same upper bound on the weights. -/
theorem IsCellFunction.prop_of_hasWeightsLE (hd : IsCellFunction φ l d g) {w : ℤ}
    (h : ∀ (V : Comod.{u, u, u} k H) (b : ℕ), Module.Finite k V →
      HasWeightsLE ((AddMonoidAlgebra.mapDomainBialgHom k l).comp φ) (w + b * m) V →
        Z (twistedRestriction V (g ^ (-b : ℤ))))
    (N : Comod.{u, u, u} k (ParabolicFunctions φ l)) (hN₀ : Module.rank k N ≤ Cardinal.aleph0)
    (hN : HasWeightsLE (parabolicCocharacter φ l) w N) : Z N := by
  refine hZ.prop_of_forall_injective (fun I _ hI₀ hI => hZ.prop_of_countable I hI₀ fun F f hf => ?_)
    N hN₀ hN
  obtain ⟨V, b, i, hV, _, hVw⟩ := hd.exists_mono hm F.toComod (hI.of_injective hf)
  exact ⟨_, i, Injective.factorThru f i, inferInstanceAs (Module.Finite k (V ⊗[k] k)),
    h V b hV hVw, Injective.comp_factorThru f i⟩

end MainEquivalence
