/-
Retractions of flasque complexes for étale covers by several algebras.
-/
import Canon.Lemmas.StatementNotions.EtaleCohomology.Products
import Mathlib.RingTheory.Etale.Pi
import Mathlib.RingTheory.Flat.FaithfullyFlat.Algebra
import Mathlib.RingTheory.Smooth.Flat
import Mathlib.RingTheory.TensorProduct.Pi

/-!
# Flasque complexes and covers by several étale algebras

Let étale algebras `B i` over `A` cover the spectrum of `A`. The value of a flasque complex at an
`A`-algebra `E` is a direct summand of the product of its values at the algebras `E ⊗[A] B i`,
naturally in `E`.

## Main results

* `EtaleCohomology.FlasqueComplex.subsingleton_obj`: the value at the zero ring.
* `EtaleCohomology.FlasqueComplex.exists_retraction_family`: the natural retraction.
-/

universe u

open TensorProduct Algebra.TensorProduct

namespace StatementNotions.EtaleCohomology.FlasqueComplex

variable {k : Type u} [CommRing k] (J : FlasqueComplex k) (n : ℕ) (A : Type u) [CommRing A]
  [Algebra k A]

/-- The values of a flasque complex at the zero ring are zero. -/
theorem subsingleton_obj [Subsingleton A] : Subsingleton (J.obj n A) := ⟨fun x y ↦ by
  obtain ⟨z, hz⟩ := ((J.isFlasque n).bijective_prod A A).2 (x, y)
  rw [show AlgHom.fst k A A = AlgHom.snd k A A from AlgHom.ext fun a ↦ Subsingleton.elim _ _] at hz
  exact (congrArg Prod.fst hz).symm.trans (congrArg Prod.snd hz)⟩

variable {ι : Type u} [Finite ι] (B : ι → Type u) [∀ i, CommRing (B i)] [∀ i, Algebra A (B i)]
  [∀ i, Algebra.Etale A (B i)]

/-- The natural retraction of a flasque complex for an étale cover by several algebras. -/
theorem exists_retraction_family
    (hB : ∀ P : PrimeSpectrum A, ∃ i, P ∈ Set.range (PrimeSpectrum.comap (algebraMap A (B i)))) :
    ∃ ρ : ∀ (E : Type u) [CommRing E] [Algebra k E] [Algebra A E] [IsScalarTower k A E],
        (∀ i, J.obj n (E ⊗[A] B i)) →+ J.obj n E,
      (∀ (E : Type u) [CommRing E] [Algebra k E] [Algebra A E] [IsScalarTower k A E]
        (x : J.obj n E), ρ E (fun i ↦ J.map n (includeLeft : E →ₐ[k] E ⊗[A] B i) x) = x) ∧
      ∀ (E E' : Type u) [CommRing E] [Algebra k E] [Algebra A E] [IsScalarTower k A E]
        [CommRing E'] [Algebra k E'] [Algebra A E'] [IsScalarTower k A E'] (f : E →ₐ[A] E')
        (x : ∀ i, J.obj n (E ⊗[A] B i)), J.map n (f.restrictScalars k) (ρ E x) =
          ρ E' fun i ↦ J.map n ((Algebra.TensorProduct.map f
            (AlgHom.id A (B i))).restrictScalars k) (x i) := by
  classical
  have := Fintype.ofFinite ι
  have : Module.FaithfullyFlat A (∀ i, B i) := by
    refine Module.FaithfullyFlat.of_comap_surjective fun P ↦ ?_
    obtain ⟨i, q, rfl⟩ := hB P
    exact ⟨PrimeSpectrum.comap (Pi.evalRingHom B i) q, rfl⟩
  obtain ⟨ρ, h₁, h₂⟩ : ∃ ρ : ∀ (E : Type u) [CommRing E] [Algebra k E] [Algebra A E]
      [IsScalarTower k A E], J.obj n (E ⊗[A] (∀ i, B i)) →+ J.obj n E,
    (∀ (E : Type u) [CommRing E] [Algebra k E] [Algebra A E] [IsScalarTower k A E]
      (x : J.obj n E), ρ E (J.map n (includeLeft : E →ₐ[k] E ⊗[A] (∀ i, B i)) x) = x) ∧
    ∀ (E E' : Type u) [CommRing E] [Algebra k E] [Algebra A E] [IsScalarTower k A E]
      [CommRing E'] [Algebra k E'] [Algebra A E'] [IsScalarTower k A E'] (f : E →ₐ[A] E')
      (x : J.obj n (E ⊗[A] (∀ i, B i))), J.map n (f.restrictScalars k) (ρ E x) =
        ρ E' (J.map n ((Algebra.TensorProduct.map f (AlgHom.id A _)).restrictScalars k) x) :=
    (J.isFlasque n).exists_retraction A (∀ i, B i)
  -- the components of the value at the tensor product with the product
  let π (E : Type u) [CommRing E] [Algebra k E] [Algebra A E] [IsScalarTower k A E] (i : ι) :
      E ⊗[A] (∀ i, B i) →ₐ[k] E ⊗[A] B i :=
    (Algebra.TensorProduct.map (AlgHom.id A E) (Pi.evalAlgHom A B i)).restrictScalars k
  let φ (E : Type u) [CommRing E] [Algebra k E] [Algebra A E] [IsScalarTower k A E] :
      J.obj n (E ⊗[A] (∀ i, B i)) →+ ∀ i, J.obj n (E ⊗[A] B i) :=
    AddMonoidHom.mk' (fun x i ↦ J.map n (π E i) x) fun x y ↦ funext fun i ↦ map_add _ x y
  have hφ (E : Type u) [CommRing E] [Algebra k E] [Algebra A E] [IsScalarTower k A E] :
      Function.Bijective (φ E) := by
    let e := (Algebra.TensorProduct.piRight A A E B).restrictScalars k
    refine (congr_arg Function.Bijective (funext fun x ↦ funext fun i ↦ ?_)).mp
      ((J.bijective_pi n fun i ↦ E ⊗[A] B i).comp (J.bijective_map_algEquiv n e))
    refine (J.map_comp n _ _ x).symm.trans (congr_arg (J.map n · x) (AlgHom.ext fun y ↦ ?_))
    induction y with
    | zero => simp
    | add y z hy hz => rw [map_add, hy, hz, map_add]
    | tmul a b => simp [e, π]
  refine ⟨fun E _ _ _ _ ↦ (ρ E).comp (AddEquiv.ofBijective (φ E) (hφ E)).symm.toAddMonoidHom,
    fun E _ _ _ _ x ↦ ?_, fun E E' _ _ _ _ _ _ _ _ f x ↦ ?_⟩
  · refine (congr_arg (ρ E) ?_).trans (h₁ E x)
    refine (AddEquiv.ofBijective (φ E) (hφ E)).symm_apply_eq.2 (funext fun i ↦ ?_)
    refine (congr_arg (J.map n · x) (AlgHom.ext fun y ↦ ?_)).trans (J.map_comp n (π E i) _ x)
    simp [π]
  · obtain ⟨x, rfl⟩ := (hφ E).2 x
    refine (congr_arg _ (congr_arg (ρ E) ((AddEquiv.ofBijective (φ E) (hφ E)).symm_apply_apply
      x))).trans ((h₂ E E' f x).trans (congr_arg (ρ E') ?_))
    refine ((AddEquiv.ofBijective (φ E') (hφ E')).symm_apply_eq.2 (funext fun i ↦ ?_)).symm
    refine (J.map_comp n _ _ x).symm.trans
      ((congr_arg (J.map n · x) (AlgHom.ext fun y ↦ ?_)).trans (J.map_comp n (π E' i) _ x))
    induction y with
    | zero => simp
    | add y z hy hz => rw [map_add, hy, hz, map_add]
    | tmul a b => simp [π]

end StatementNotions.EtaleCohomology.FlasqueComplex
