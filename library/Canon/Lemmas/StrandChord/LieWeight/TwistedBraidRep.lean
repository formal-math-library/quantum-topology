/-
The weight of the braid representation, conjugated by the iterated twist.
-/
import Canon.Lemmas.Lie.AssociatorAxioms
import Canon.Lemmas.StrandChord.LieWeight.Completed
import Canon.Lemmas.StrandChord.LieWeight.TwistPower

/-!
# The twisted braid representation

An invariant family of a Lie algebra turns the braid representation of an associator into a
representation in the invertible series over the tensor powers of `U(g)` with the permutations.
Conjugated by the iterated twist it sends each generator to the flip followed by the twisted
R-matrix on its two factors (`StrandChord.twistedBraidRep_σ`).
-/

open scoped TensorProduct
open SemidirectProduct Braid Braid.BraidGroup UniversalEnvelopingAlgebra

namespace StrandChord

universe u v

variable {k : Type u} [CommRing k] {g : Type v} [LieRing g] [LieAlgebra k g] {d : ℕ}
  {b : Fin d → g} (hx : Raw.IsInvariantFamily k fun a => UniversalEnvelopingAlgebra.ι k (b a))
  {ι κ : Type*} [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]

/-- The weight of an invertible formal sum of chord diagrams. -/
noncomputable def lieWeightU :
    (CompletedChordAlgebra k ι)ˣ →*
      (PowerSeries (⨂[k] (_ : ι), UniversalEnvelopingAlgebra k g))ˣ :=
  Units.map (CompletedChordAlgebra.lieWeightSeries k hx).toMonoidHom

omit [Fintype ι] in
/-- The weight of a unit is the weight of its formal sum. -/
@[simp]
theorem val_lieWeightU (X : (CompletedChordAlgebra k ι)ˣ) :
    (lieWeightU hx X).val = CompletedChordAlgebra.lieWeightSeries k hx X.val := rfl

/-- The weight commutes with cabling. -/
theorem lieWeightU_pullU (f : κ → Option ι) (X : (CompletedChordAlgebra k ι)ˣ) :
    lieWeightU hx (pullU k f X) = seriesPullU k g f (lieWeightU hx X) :=
  Units.ext (CompletedChordAlgebra.lieWeightSeries_pull hx f X.val)

/-- The weight on the units with the permutations of the strands. -/
noncomputable def lieWeightSemidirect (n : ℕ) :
    (CompletedChordAlgebra k (Fin n))ˣ ⋊[permAut k (Fin n)] Equiv.Perm (Fin n) →*
      (PowerSeries (⨂[k] (_ : Fin n), UniversalEnvelopingAlgebra k g))ˣ
        ⋊[seriesPermAut k g (Fin n)] Equiv.Perm (Fin n) :=
  SemidirectProduct.map (lieWeightU hx) (MonoidHom.id _) fun τ => MonoidHom.ext fun X =>
    lieWeightU_pullU hx (fun a => some (τ.symm a)) X

variable [Algebra ℚ k] {Φ : CompletedChordAlgebra k (Fin 3)}

/-- The weight of the braid representation of an associator, conjugated by the iterated twist. -/
noncomputable def twistedBraidRep (h : IsAssociator k Φ)
    (F : (PowerSeries (⨂[k] (_ : Fin 2), UniversalEnvelopingAlgebra k g))ˣ) (n : ℕ) :
    BraidGroup n →* (PowerSeries (⨂[k] (_ : Fin n), UniversalEnvelopingAlgebra k g))ˣ
      ⋊[seriesPermAut k g (Fin n)] Equiv.Perm (Fin n) :=
  ((MulAut.conj (inl (twistPower k g F n n) :
      (PowerSeries (⨂[k] (_ : Fin n), UniversalEnvelopingAlgebra k g))ˣ
        ⋊[seriesPermAut k g (Fin n)] Equiv.Perm (Fin n))).toMonoidHom.comp
    (lieWeightSemidirect hx n)).comp (braidRep h n)

/-- The twisted representation is the conjugate of the weight by the iterated twist. -/
theorem twistedBraidRep_apply (h : IsAssociator k Φ)
    (F : (PowerSeries (⨂[k] (_ : Fin 2), UniversalEnvelopingAlgebra k g))ˣ) (n : ℕ)
    (β : BraidGroup n) :
    twistedBraidRep hx h F n β =
      inl (twistPower k g F n n) *
        (inl (lieWeightU hx (braidRep h n β).left) * inr (toPerm n β)) *
        (inl (twistPower k g F n n))⁻¹ := by
  have hr : (braidRep h n β).right = toPerm n β := right_braidRepOfPair _ n β
  rw [← hr]
  show inl (twistPower k g F n n) * lieWeightSemidirect hx n (braidRep h n β) * _ = _
  congr 2
  refine SemidirectProduct.ext ?_ ?_ <;>
    simp [lieWeightSemidirect, SemidirectProduct.map]

/-- **The twist turns the generators into R-matrices.**  If the twist by `F⁻¹` carries the
weight of the associator to `1` and `R = F₂₁ exp(ℏ t / 2) F⁻¹`, for the invariant tensor `t` of
the family, the generator `σ i` goes to the transposition following `R` on `i` and `i + 1`. -/
theorem twistedBraidRep_σ (h : IsAssociator k Φ)
    {F : (PowerSeries (⨂[k] (_ : Fin 2), UniversalEnvelopingAlgebra k g))ˣ}
    (hΦ : ∀ m, PowerSeries.coeff m (CompletedChordAlgebra.lieWeightSeries k hx Φ) ∈
      invariants k g 3)
    (ht : ∀ z : g, ⁅z, ∑ a, b a ⊗ₜ[k] b a⁆ = 0)
    (hJ : twistedAssociator k g F⁻¹ (CompletedChordAlgebra.lieWeightSeries k hx Φ) = 1)
    (R : (PowerSeries (⨂[k] (_ : Fin 2), UniversalEnvelopingAlgebra k g))ˣ)
    (hR : R.val = PowerSeries.map
        (pull k g (![some 1, some 0] : Fin 2 → Option (Fin 2))).toRingHom F.val *
      expHalf k g (∑ a, b a ⊗ₜ[k] b a) * (F⁻¹).val)
    (n : ℕ) (i : Fin (n - 1)) :
    twistedBraidRep hx h F n (σ i) =
      inr (adjSwap n i) * inl (seriesPullU k g (BraidRep.pair n i.val) R) := by
  have hE : (lieWeightU hx (CompletedChordAlgebra.rMatrix k (0 : Fin 2) 1)).val =
      expHalf k g (∑ a, b a ⊗ₜ[k] b a) := CompletedChordAlgebra.lieWeightSeries_rMatrix hx
  have hR' : R = seriesPullU k g (![some 1, some 0] : Fin 2 → Option (Fin 2)) F *
      lieWeightU hx (CompletedChordAlgebra.rMatrix k (0 : Fin 2) 1) * F⁻¹ := by
    apply Units.ext
    rw [hR, Units.val_mul, Units.val_mul, val_seriesPullU, hE]
  have hgen : lieWeightSemidirect hx n (BraidRep.gen h.unit
      (CompletedChordAlgebra.rMatrix k (0 : Fin 2) 1) n i) =
      (inl (seriesPullU k g (BraidRep.cab n i.val) (lieWeightU hx h.unit)))⁻¹ *
        (inl (seriesPullU k g (BraidRep.pair n i.val)
          (lieWeightU hx (CompletedChordAlgebra.rMatrix k (0 : Fin 2) 1))) *
          inr (adjSwap n i)) *
        inl (seriesPullU k g (BraidRep.cab n i.val) (lieWeightU hx h.unit)) := by
    unfold BraidRep.gen
    rw [map_mul, map_mul, map_inv, map_mul]
    simp only [lieWeightSemidirect, SemidirectProduct.map_inl, SemidirectProduct.map_inr,
      MonoidHom.id_apply]
    rw [lieWeightU_pullU, lieWeightU_pullU]
  show inl (twistPower k g F n n) *
    lieWeightSemidirect hx n (braidRepOfPair h.isBraidingPair n (σ i)) *
    (inl (twistPower k g F n n))⁻¹ = _
  rw [braidRepOfPair_σ, hgen, hR']
  have hv : (lieWeightU hx h.unit).val = CompletedChordAlgebra.lieWeightSeries k hx Φ := by
    rw [val_lieWeightU, IsAssociator.val_unit]
  refine conj_twistPower_gen (Φ := lieWeightU hx h.unit) (by rw [hv]; exact hJ) (fun m => ?_)
    (fun m => ?_) ?_ i ?_
  · rw [invariantsOn_fin, hv]
    exact hΦ m
  · rw [invariantsOn_fin, hE]
    exact coeff_expHalf_mem_invariants k g ht m
  · apply Units.ext
    rw [val_seriesPullU, hE]
    exact map_pull_swap_expHalf k g (by rw [map_sum]; rfl)
  · have := i.isLt
    omega

end StrandChord
