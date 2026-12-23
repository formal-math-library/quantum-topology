import Canon.Lemmas.MainEquivalence.Doubled.Proofs.ImageSheaves

/-!
# Products of values

Let `σ` be an injective pairing of the values at two sheaves with values in those of a product.  An
injective map `ρ` keeps the pairing injective.

## Main definitions

* `SatakeTheory.MainEquivalence.PairedValues`: products of values of `G` that are values of another
  group.
* `SatakeTheory.MainEquivalence.PairedValues.ofInjective`: the products `σ` after `ρ`.
-/

noncomputable section

universe u

open CategoryTheory AlgebraicGeometry DerivedGeometry.Prestack HopfAlgebra TensorProduct
open InfinityCat (AreNaturallyEquivalentOver)

namespace SatakeTheory.MainEquivalence

section Sum

variable {R ι N : Type*} [Semiring R] [DecidableEq ι] {M : ι → Type*} [∀ i, AddCommMonoid (M i)]
  [∀ i, Module R (M i)] [AddCommMonoid N] [Module R N] {f : ∀ i, M i →ₗ[R] N}
  (h : Function.Injective (DirectSum.toModule R ι N f))

include h

/-- The summands of an injective map on a direct sum are injective. -/
theorem injective_of_toModule (i : ι) : Function.Injective (f i) := fun x y e =>
  DirectSum.of_injective i (h ((DirectSum.toModule_lof R i x).trans
    (e.trans (DirectSum.toModule_lof R i y).symm)))

/-- The summands of an injective map on a direct sum have independent images. -/
theorem eq_zero_of_toModule {i j : ι} (hij : i ≠ j) {x : M i} {y : M j} (e : f i x = f j y) :
    x = 0 := by
  have := h ((DirectSum.toModule_lof R i x).trans (e.trans (DirectSum.toModule_lof R j y).symm))
  have := congrArg (fun z => z i) this
  change DirectSum.of M i x i = DirectSum.of M j y i at this
  rwa [DirectSum.of_eq_same, DirectSum.of_eq_of_ne _ _ _ hij] at this

end Sum

section Pairing

variable {k : Type*} [Field k] {A B C : ℤ → Type*} [∀ i, AddCommGroup (A i)] [∀ i, Module k (A i)]
  [∀ i, AddCommGroup (B i)] [∀ i, Module k (B i)] [∀ i, AddCommGroup (C i)] [∀ i, Module k (C i)]
  {σ : ∀ i j m, i + j = m → A i →ₗ[k] A j →ₗ[k] B m}
  (hσ : ∀ m, Function.Injective (DirectSum.toModule k {p : ℤ × ℤ // p.1 + p.2 = m} (B m)
    fun p => TensorProduct.lift (σ p.1.1 p.1.2 m p.2)))
  {ρ : ∀ m, B m →ₗ[k] C m} (hρ : ∀ m, Function.Injective (ρ m))

include hσ hρ

/-- A pairing stays injective after an injective map. -/
theorem injective_lift_compr₂ :
    Function.Injective (TensorProduct.lift ((σ 0 0 0 (add_zero 0)).compr₂ (ρ 0))) := by
  rw [TensorProduct.lift_compr₂]
  exact (hρ 0).comp (injective_of_toModule (hσ 0) ⟨(0, 0), add_zero 0⟩)

/-- Pairings of different degrees stay independent after injective maps. -/
theorem eq_zero_of_lift_compr₂ {m : ℤ} (hm : m ≠ 0) (s : A m ⊗[k] A 0) (t : A 0 ⊗[k] A m)
    (h : TensorProduct.lift ((σ m 0 m (add_zero m)).compr₂ (ρ m)) s =
      TensorProduct.lift ((σ 0 m m (zero_add m)).compr₂ (ρ m)) t) : s = 0 := by
  rw [TensorProduct.lift_compr₂, TensorProduct.lift_compr₂] at h
  exact eq_zero_of_toModule (hσ m) (i := ⟨(m, 0), add_zero m⟩) (j := ⟨(0, m), zero_add m⟩)
    (fun e => hm congr(($e).1.1)) (hρ m h)

end Pairing

variable {k : Type u} [Field k] [IsAlgClosed k] [CharZero k]
  {X : Over (Spec (CommRingCat.of k))} [IsSmoothProjectiveCurve X.hom]
  {H Λ Hd H₂ Λ₂ Hd₂ H' Λ' Hd' : Type u} [CommRing H] [HopfAlgebra k H] [Algebra.FiniteType k H]
  [AddCommGroup Λ] [Module.Free ℤ Λ] [Module.Finite ℤ Λ] [CommRing Hd] [HopfAlgebra k Hd]
  [CommRing H₂] [HopfAlgebra k H₂] [Algebra.FiniteType k H₂] [AddCommGroup Λ₂] [Module.Free ℤ Λ₂]
  [Module.Finite ℤ Λ₂] [CommRing Hd₂] [HopfAlgebra k Hd₂] [CommRing H'] [HopfAlgebra k H']
  [Algebra.FiniteType k H'] [AddCommGroup Λ'] [Module.Free ℤ Λ'] [Module.Finite ℤ Λ']
  [CommRing Hd'] [HopfAlgebra k Hd'] {P : Pinning k H Λ} {Pd : Pinning k Hd (Module.Dual ℤ Λ)}
  {P₂ : Pinning k H₂ Λ₂} {Pd₂ : Pinning k Hd₂ (Module.Dual ℤ Λ₂)} {P' : Pinning k H' Λ'}
  {Pd' : Pinning k Hd' (Module.Dual ℤ Λ')} {D : LanglandsDatum X P Pd}
  {D₂ : LanglandsDatum X P₂ Pd₂} {D' : LanglandsDatum X P' Pd'}

variable {N : D.Sheaves} (K : ∀ i, Submodule k (D.Value N i)) (W : D'.Sheaves)
  (q₁ q₂ : D'.LS ⟶ D.LS)

/-- **Products of values** at `N` that are values at `W`.  They are independent, and the products
with a section come from `q₁`.  If such a product comes from `q₂`, it is a sum of products whose
first factors lie in `K`. -/
structure PairedValues where
  /-- The products. -/
  mul : ∀ i j m, i + j = m → D.Value N i →ₗ[k] D.Value N j →ₗ[k] D'.Value W m
  injective : Function.Injective (TensorProduct.lift (mul 0 0 0 (add_zero 0)))
  eq_zero : ∀ m ≠ 0, ∀ s t, TensorProduct.lift (mul m 0 m (add_zero m)) s =
    TensorProduct.lift (mul 0 m m (zero_add m)) t → s = 0
  comesFrom : ∀ m a v,
    LanglandsDatum.ComesFrom q₁ (mul m 0 m (add_zero m) a (LanglandsDatum.ofSection v))
  mem_span : ∀ m a v,
    LanglandsDatum.ComesFrom q₂ (mul m 0 m (add_zero m) a (LanglandsDatum.ofSection v)) →
      mul m 0 m (add_zero m) a (LanglandsDatum.ofSection v) ∈
        Submodule.span k {y | ∃ i j h, ∃ a ∈ K i, ∃ b, y = mul i j m h a b}

variable {K W q₁ q₂}

/-- **Products of values stay products** after an injective map that keeps and reflects whether a
value comes from an inverse image. -/
def PairedValues.ofInjective {N₂ : D₂.Sheaves}
    (σ : ∀ i j m, i + j = m → D.Value N i →ₗ[k] D.Value N j →ₗ[k] D₂.Value N₂ m)
    (hσ : ∀ m, Function.Injective (DirectSum.toModule k {p : ℤ × ℤ // p.1 + p.2 = m} (D₂.Value N₂ m)
      fun p => TensorProduct.lift (σ p.1.1 p.1.2 m p.2)))
    (ρ : ∀ m, D₂.Value N₂ m →ₗ[k] D'.Value W m) (hρ : ∀ m, Function.Injective (ρ m))
    {s : D'.LS ⟶ D₂.LS} {p₁ p₂ : D₂.LS ⟶ D.LS}
    (h₁ : AreNaturallyEquivalentOver D.LS.proj (Hom.points (s ≫ p₁)) (Hom.points q₁))
    (h₂ : AreNaturallyEquivalentOver D.LS.proj (Hom.points q₂) (Hom.points (s ≫ p₂)))
    (hσ₁ : ∀ m a v,
      LanglandsDatum.ComesFrom p₁ (σ m 0 m (add_zero m) a (LanglandsDatum.ofSection v)))
    (hσ₂ : ∀ m x, LanglandsDatum.ComesFrom p₂ x →
      x ∈ Submodule.span k {y | ∃ i j h, ∃ a ∈ K i, ∃ b, y = σ i j m h a b})
    (hp : ∀ (p : D₂.LS ⟶ D.LS) m a, LanglandsDatum.ComesFrom p a ↔
      LanglandsDatum.ComesFrom (s ≫ p) (ρ m a)) : PairedValues K W q₁ q₂ where
  mul i j m h := (σ i j m h).compr₂ (ρ m)
  injective := injective_lift_compr₂ hσ hρ
  eq_zero m hm := eq_zero_of_lift_compr₂ hσ hρ hm
  comesFrom m a v := ((hp p₁ m _).1 (hσ₁ m a v)).of_homotopy h₁
  mem_span m a v h := by
    have h := Submodule.mem_map_of_mem (f := ρ m) (hσ₂ m _ ((hp p₂ m _).2 (h.of_homotopy h₂)))
    rw [Submodule.map_span] at h
    refine Submodule.span_mono ?_ h
    rintro _ ⟨_, ⟨i, j, h, a, ha, b, rfl⟩, rfl⟩
    exact ⟨i, j, h, a, ha, b, rfl⟩

end SatakeTheory.MainEquivalence

end
