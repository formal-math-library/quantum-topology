/-
Cosets of a subgroup in a torsor.
-/
import Canon.Lemmas.AffineGroup.Torsor.Hom
import Canon.Lemmas.LanglandsSpectral.LS.DerivationFlat

/-!
# Cosets of a subgroup in a torsor

The translates of a point of a torsor by a subgroup form a point with values in the functions on the
subgroup.  The functions on the torsor that vanish on it form an ideal, which the subgroup keeps.
If the coset is the set of zeros of an ideal that is stable under a connection, then the functions
that vanish on it are stable as well.

## Main definitions

* `MainEquivalence.cosetMap`: the coset of a point.

## Main results

* `MainEquivalence.act_apply_eq_zero`: the subgroup keeps the functions that vanish on a coset.
* `MainEquivalence.cosetMap_derivation`: horizontal cosets.
-/

noncomputable section

open HopfAlgebra LanglandsSpectral TensorProduct WithConv

universe u

namespace MainEquivalence

variable {k H : Type u} [Field k] [CommRing H] [HopfAlgebra k H] {S : Type u} [CommRing S]
  [Algebra k S] {T : AffineTorsor k H S} {H' : Type u} [CommRing H'] [HopfAlgebra k H']
  (π : H →ₐc[k] H') {L : Type u} [Field L] [Algebra k L]

section Subgroup

variable {π}

/-- A subgroup keeps the closure of the image of a map when it does so over the source. -/
private theorem act_apply_eq_zero_of_comp_eq {C : Type*} [CommRing C] [Algebra k C]
    {Φ : T.A →ₐ[k] C} {c : C →ₐ[k] C ⊗[k] H'}
    (hc : T.isAlgebraCoaction.act
      ((Algebra.TensorProduct.includeLeft : C →ₐ[k] C ⊗[k] H').comp Φ)
      (toConv ((Algebra.TensorProduct.includeRight : H' →ₐ[k] C ⊗[k] H').comp
        (π : H →ₐ[k] H'))) = c.comp Φ)
    {B : Type*} [CommRing B] [Algebra k B] {X : T.A →ₐ[k] B} (h : ∀ a, Φ a = 0 → X a = 0)
    (v : H' →ₐ[k] B) {a : T.A} (ha : Φ a = 0) :
    T.isAlgebraCoaction.act X (toConv (v.comp (π : H →ₐ[k] H'))) a = 0 := by
  let N := T.A ⧸ RingHom.ker Φ
  let mk : T.A →ₐ[k] N := Ideal.Quotient.mkₐ k (RingHom.ker Φ)
  let φ : N →ₐ[k] C := Ideal.kerLiftAlg Φ
  let Θ : N ⊗[k] H' →ₐ[k] C ⊗[k] H' := Algebra.TensorProduct.map φ (AlgHom.id k H')
  have hΘ : Function.Injective Θ := Module.Flat.rTensor_preserves_injective_linearMap
    φ.toLinearMap (Ideal.kerLiftAlg_injective _)
  let Y := T.isAlgebraCoaction.act
    ((Algebra.TensorProduct.includeLeft : N →ₐ[k] N ⊗[k] H').comp mk)
    (toConv ((Algebra.TensorProduct.includeRight : H' →ₐ[k] N ⊗[k] H').comp (π : H →ₐ[k] H')))
  have hY : Y a = 0 := hΘ (by
    have e : Θ.comp Y = c.comp Φ := by
      rw [← hc, T.isAlgebraCoaction.comp_act]
      congr 1
      exact congrArg toConv (AlgHom.ext fun b => by simp [Θ])
    rw [map_zero]
    refine (DFunLike.congr_fun e a).trans ?_
    rw [AlgHom.comp_apply, ha, map_zero])
  let θ : N ⊗[k] H' →ₐ[k] B := Algebra.TensorProduct.lift
    (Ideal.Quotient.liftₐ (RingHom.ker Φ) X fun a ha => h a ha) v fun _ _ => Commute.all _ _
  have e : θ.comp Y = T.isAlgebraCoaction.act X (toConv (v.comp (π : H →ₐ[k] H'))) := by
    rw [T.isAlgebraCoaction.comp_act]
    congr 1
    · refine AlgHom.ext fun b => ?_
      show θ (mk b ⊗ₜ 1) = X b
      rw [Algebra.TensorProduct.lift_tmul, map_one, mul_one]
      rfl
    · exact congrArg toConv (AlgHom.ext fun b => by simp [θ])
  rw [← e, AlgHom.comp_apply, hY, map_zero]

end Subgroup

variable [Algebra S L] [IsScalarTower k S L] (x : T.A →ₐ[S] L)

/-- The translates of a point of a torsor by a subgroup, as a point with values in the functions on
the subgroup. -/
def cosetMap : T.A →ₐ[S] L ⊗[k] H' :=
  { T.isAlgebraCoaction.act (Algebra.TensorProduct.includeLeft.comp (x.restrictScalars k))
      (toConv (Algebra.TensorProduct.includeRight.comp (π : H →ₐ[k] H'))) with
    commutes' := fun s =>
      (T.isAlgebraCoaction.act_algebraMap T.isTorsor.isInvariantOver _ _ s).trans (by
        simp [Algebra.TensorProduct.algebraMap_apply]) }

/-- The coset is a translate of the point. -/
theorem restrictScalars_cosetMap : (cosetMap π x).restrictScalars k =
    T.isAlgebraCoaction.act (Algebra.TensorProduct.includeLeft.comp (x.restrictScalars k))
      (toConv (Algebra.TensorProduct.includeRight.comp (π : H →ₐ[k] H'))) :=
  rfl

/-- The translate by a point of the subgroup. -/
theorem comp_cosetMap {B : Type*} [CommRing B] [Algebra k B] (f : L ⊗[k] H' →ₐ[k] B) :
    f.comp ((cosetMap π x).restrictScalars k) =
      T.isAlgebraCoaction.act
        ((f.comp Algebra.TensorProduct.includeLeft).comp (x.restrictScalars k))
        (toConv ((f.comp Algebra.TensorProduct.includeRight).comp (π : H →ₐ[k] H'))) :=
  T.isAlgebraCoaction.comp_act f _ _

variable {π x}

/-- **The subgroup keeps the functions that vanish on a coset.** -/
theorem act_apply_eq_zero {B : Type*} [CommRing B] [Algebra k B] {X : T.A →ₐ[k] B}
    (h : ∀ a, cosetMap π x a = 0 → X a = 0) (v : H' →ₐ[k] B) {a : T.A}
    (ha : cosetMap π x a = 0) :
    T.isAlgebraCoaction.act X (toConv (v.comp (π : H →ₐ[k] H'))) a = 0 := by
  let f : L ⊗[k] H' →ₐ[k] (L ⊗[k] H') ⊗[k] H' := Algebra.TensorProduct.includeLeft
  let i : H' →ₐ[k] (L ⊗[k] H') ⊗[k] H' := Algebra.TensorProduct.includeRight
  let g : L ⊗[k] H' →ₐ[k] (L ⊗[k] H') ⊗[k] H' := Algebra.TensorProduct.lift
    (f.comp Algebra.TensorProduct.includeLeft)
    (toConv (f.comp Algebra.TensorProduct.includeRight) * toConv i).ofConv
    fun _ _ => Commute.all _ _
  have hg₁ : g.comp Algebra.TensorProduct.includeLeft =
    f.comp Algebra.TensorProduct.includeLeft := AlgHom.ext fun l => by simp [g]
  have hg₂ : g.comp Algebra.TensorProduct.includeRight =
    (toConv (f.comp Algebra.TensorProduct.includeRight) * toConv i).ofConv :=
    AlgHom.ext fun l => by simp [g]
  refine act_apply_eq_zero_of_comp_eq (Φ := (cosetMap π x).restrictScalars k) (c := g) ?_ h v ha
  refine (congrArg (T.isAlgebraCoaction.act · _) (comp_cosetMap π x f)).trans ?_
  rw [comp_cosetMap, T.isAlgebraCoaction.act_act, hg₁, hg₂]
  exact congrArg _ (WithConv.ofConv_injective
    (AlgHom.convMul_comp_bialgHom_distrib _ (toConv i) π).symm)

/-- **A function vanishes on a coset when it does at its points.** -/
theorem cosetMap_eq_zero_iff [IsAlgClosed L] [Algebra.FiniteType k H'] [IsReduced (L ⊗[k] H')]
    {a : T.A} : cosetMap π x a = 0 ↔ ∀ v : H' →ₐ[k] L,
      T.isAlgebraCoaction.act (x.restrictScalars k) (toConv (v.comp (π : H →ₐ[k] H'))) a = 0 := by
  refine ⟨fun h v => ?_, fun h => ?_⟩
  · let f : L ⊗[k] H' →ₐ[k] L := Algebra.TensorProduct.lift (AlgHom.id k L) v
      fun _ _ => Commute.all _ _
    have e := DFunLike.congr_fun (comp_cosetMap π x f) a
    have e₁ : f.comp Algebra.TensorProduct.includeLeft = AlgHom.id k L :=
      AlgHom.ext fun l => by simp [f]
    have e₂ : f.comp Algebra.TensorProduct.includeRight = v := AlgHom.ext fun l => by simp [f]
    rw [e₁, e₂, AlgHom.id_comp] at e
    rw [← e, AlgHom.comp_apply, AlgHom.restrictScalars_apply, h, map_zero]
  · refine IsNilpotent.eq_zero (isNilpotent_of_forall_algHom (S := L) L Function.injective_id
      fun y => ?_)
    have e := DFunLike.congr_fun (comp_cosetMap π x (y.restrictScalars k)) a
    have e₁ : (y.restrictScalars k).comp Algebra.TensorProduct.includeLeft = AlgHom.id k L :=
      AlgHom.ext fun l => (congrArg y (Algebra.TensorProduct.algebraMap_apply l).symm).trans
        (y.commutes l)
    rw [e₁, AlgHom.id_comp] at e
    exact e.trans (h _)

omit [Algebra k S] [Algebra k L] [IsScalarTower k S L] in
/-- A vector that vanishes over a field containing the base is torsion. -/
theorem exists_smul_eq_zero_of_tmul (hL : Function.Injective (algebraMap S L)) {M : Type*}
    [AddCommGroup M] [Module S M] {m : M} (hm : (1 : L) ⊗ₜ[S] m = 0) :
    ∃ s : S, s ≠ 0 ∧ s • m = 0 := by
  by_contra! h
  have : IsDomain S := hL.isDomain
  have : FaithfulSMul S L := (faithfulSMul_iff_algebraMap_injective S L).2 hL
  let _ : Algebra (FractionRing S) L := FractionRing.liftAlgebra S L
  have : Module.Flat S (FractionRing S) := IsLocalization.flat _ (nonZeroDivisors S)
  have : Module.Flat S L := Module.Flat.trans S (FractionRing S) L
  have hinj : Function.Injective (LinearMap.toSpanSingleton S M m) :=
    (injective_iff_map_eq_zero _).2 fun s hs => by_contra fun h0 => h s h0 hs
  have := Module.Flat.lTensor_preserves_injective_linearMap (M := L) _ hinj
    (a₁ := (1 : L) ⊗ₜ[S] (1 : S)) (a₂ := 0) (by simpa using hm)
  simpa using congrArg (TensorProduct.rid S L) this

variable [IsAlgClosed L] [Algebra.FiniteType k H'] [IsReduced (L ⊗[k] H')]
  [Algebra.FiniteType S T.A] (hL : Function.Injective (algebraMap S L)) {I : Ideal T.A}
  (h : ∀ g : WithConv (H →ₐ[k] L),
    (∀ a ∈ I, T.isAlgebraCoaction.act (x.restrictScalars k) g a = 0) ↔
      ∃ v : H' →ₐ[k] L, g = toConv (v.comp (π : H →ₐ[k] H')))

include hL h in
/-- A function that vanishes on the set of zeros of an ideal has a power in the ideal, up to a
factor of the base. -/
theorem exists_smul_pow_mem {a : T.A} (ha : cosetMap π x a = 0) :
    ∃ (s : S) (n : ℕ), s ≠ 0 ∧ s • a ^ n ∈ I := by
  have hnil : IsNilpotent ((1 : L) ⊗ₜ[S] (Ideal.Quotient.mk I a)) := by
    refine isNilpotent_of_forall_algHom (S := L) L Function.injective_id fun y => ?_
    let z : T.A →ₐ[S] L := ((y.restrictScalars S).comp Algebra.TensorProduct.includeRight).comp
      (Ideal.Quotient.mkₐ S I)
    obtain ⟨g, hg, -⟩ := T.isTorsor.existsUnique_act_eq (x.restrictScalars k) (z.restrictScalars k)
      fun s => (x.commutes s).trans (z.commutes s).symm
    obtain ⟨v, rfl⟩ := (h g).1 fun b hb => by
      rw [hg]
      show y (1 ⊗ₜ Ideal.Quotient.mk I b) = 0
      rw [Ideal.Quotient.eq_zero_iff_mem.2 hb, tmul_zero, map_zero]
    exact (DFunLike.congr_fun hg a).symm.trans (cosetMap_eq_zero_iff.1 ha v)
  obtain ⟨n, hn⟩ := hnil
  rw [Algebra.TensorProduct.tmul_pow, one_pow, ← map_pow] at hn
  obtain ⟨s, hs, hsn⟩ := exists_smul_eq_zero_of_tmul hL hn
  refine ⟨s, n, hs, Ideal.Quotient.eq_zero_iff_mem.1 ?_⟩
  rw [← hsn]
  rfl

variable [CharZero S] {d : Derivation k S S} {δ : Derivation k T.A T.A}
  (hδ : ∀ s, δ (algebraMap S T.A s) = algebraMap S T.A (d s)) (hI : ∀ a ∈ I, δ a ∈ I)

include hL h hδ hI in
/-- **A connection keeps the functions that vanish on a horizontal coset.** -/
theorem cosetMap_derivation {a : T.A} (ha : cosetMap π x a = 0) : cosetMap π x (δ a) = 0 := by
  have : IsDomain S := hL.isDomain
  have hI0 : ∀ b ∈ I, cosetMap π x b = 0 := fun b hb =>
    cosetMap_eq_zero_iff.2 fun v => (h _).2 ⟨v, rfl⟩ b hb
  have key : ∀ (n j : ℕ) (s : S), s ≠ 0 → s • (a ^ n * δ a ^ j) ∈ I →
      cosetMap π x (δ a) = 0 := fun n => by
    induction n with
    | zero =>
      intro j s hs hj
      have h0 := hI0 _ hj
      rw [map_smul, pow_zero, one_mul, map_pow] at h0
      refine IsNilpotent.eq_zero ⟨j, ?_⟩
      have hu : IsUnit (algebraMap S L s) := isUnit_iff_ne_zero.2 fun h =>
        hs (hL (h.trans (map_zero _).symm))
      rw [← algebraMap_smul L] at h0
      exact (hu.smul_eq_zero).1 h0
    | succ n ih =>
      intro j s hs hj
      refine ih (j + 2) (s * s * ((n + 1 : ℕ) : S)) (mul_ne_zero (mul_ne_zero hs hs)
        (Nat.cast_ne_zero.2 n.succ_ne_zero)) ?_
      have h1 := Ideal.mul_mem_left I (algebraMap S T.A s * δ a) (hI _ hj)
      have h2 := Ideal.mul_mem_left I (algebraMap S T.A (d s) * δ a) hj
      have h3 := Ideal.mul_mem_left I (algebraMap S T.A s * ((j : T.A) * δ (δ a))) hj
      rw [Algebra.smul_def] at h1 h2 h3 ⊢
      have hpow : δ (δ a ^ j) * δ a = (j : T.A) * δ a ^ j * δ (δ a) := by
        rcases j with - | j
        · simp
        · rw [δ.leibniz_pow, Nat.add_sub_cancel, smul_eq_mul, nsmul_eq_mul]
          ring
      have e : algebraMap S T.A (s * s * ((n + 1 : ℕ) : S)) * (a ^ n * δ a ^ (j + 2)) =
          algebraMap S T.A s * δ a * δ (algebraMap S T.A s * (a ^ (n + 1) * δ a ^ j)) -
          algebraMap S T.A (d s) * δ a * (algebraMap S T.A s * (a ^ (n + 1) * δ a ^ j)) -
          algebraMap S T.A s * ((j : T.A) * δ (δ a)) *
            (algebraMap S T.A s * (a ^ (n + 1) * δ a ^ j)) := by
        have hpow' : δ (a ^ (n + 1)) = ((n + 1 : ℕ) : T.A) * a ^ n * δ a := by
          rw [δ.leibniz_pow, Nat.add_sub_cancel, smul_eq_mul, nsmul_eq_mul, mul_assoc]
        rw [δ.leibniz, hδ, δ.leibniz, hpow', map_mul, map_mul, map_natCast]
        simp only [smul_eq_mul]
        linear_combination (-(algebraMap S T.A s) ^ 2 * a ^ (n + 1)) * hpow
      rw [e]
      exact I.sub_mem (I.sub_mem h1 h2) h3
  obtain ⟨s, n, hs, hn⟩ := exists_smul_pow_mem hL h ha
  exact key n 0 s hs (by rwa [pow_zero, mul_one])

end MainEquivalence
