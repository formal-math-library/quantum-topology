import Mathlib.FieldTheory.IsAlgClosed.Basic
import Mathlib.RingTheory.Flat.Basic
import Mathlib.RingTheory.Ideal.GoingUp
import Mathlib.RingTheory.Support

/-!
# Eigenvalues of commuting operators

Let commuting operators on a finite module over a ring `S` generate an algebra that contains the
elements of `S`.  At a rational point of the support the operators have eigenvalues, whose products
with matrices are nilpotent if those of the operators are.

## Main results

* `SatakeTheory.MainEquivalence.exists_character_of_mem_support`: characters of commuting
  endomorphisms.
* `SatakeTheory.MainEquivalence.exists_functional_of_mem_support`: the eigenvalues.
-/

open TensorProduct

namespace SatakeTheory.MainEquivalence

/-- Over an algebraically closed field a rational point lifts along integral extensions. -/
theorem exists_ringHom_of_isIntegral {k S B : Type*} [Field k] [IsAlgClosed k] [CommRing S]
    [CommRing B] [Algebra k S] [Algebra S B] [Algebra.IsIntegral S B] {P : Ideal S} [P.IsPrime]
    (hP : RingHom.ker (algebraMap S B) ≤ P) (hk : Function.Surjective (algebraMap k (S ⧸ P))) :
    ∃ χ : B →+* k, ∀ s, algebraMap k (S ⧸ P) (χ (algebraMap S B s)) = Ideal.Quotient.mk P s := by
  obtain ⟨Q, -, hQ, rfl⟩ := Ideal.exists_ideal_over_prime_of_isIntegral P (⊥ : Ideal B) hP
  have hg : ((Ideal.quotientMap Q (algebraMap S B) le_rfl).comp
      (algebraMap k (S ⧸ Q.comap (algebraMap S B)))).IsIntegral :=
    (RingHom.isIntegral_of_surjective _ hk).trans _ _
      ((algebraMap_isIntegral_iff.2 ‹_›).quotient _)
  let e := RingEquiv.ofBijective _ (IsAlgClosed.ringHom_bijective_of_isIntegral _ hg)
  refine ⟨e.symm.toRingHom.comp (Ideal.Quotient.mk Q), fun s => ?_⟩
  obtain ⟨a, ha⟩ := hk (Ideal.Quotient.mk _ s)
  rw [← ha]
  congr 1
  refine e.symm_apply_eq.2 (Eq.symm ?_)
  exact (congrArg (Ideal.quotientMap Q (algebraMap S B) le_rfl) ha).trans (Ideal.quotientMap_mk ..)

/-- **Characters of commuting endomorphisms.** A rational point of the support of a finite module
lifts to a character of each commutative algebra of endomorphisms. -/
theorem exists_character_of_mem_support {k S E : Type*} [Field k] [IsAlgClosed k] [CommRing S]
    [Algebra k S] [AddCommGroup E] [Module S E] [Module.Finite S E]
    (B : Subalgebra S (Module.End S E)) (hB : ∀ a ∈ B, ∀ b ∈ B, Commute a b)
    {P : PrimeSpectrum S} (hP : P ∈ Module.support S E)
    (hk : Function.Surjective (algebraMap k (S ⧸ P.asIdeal))) :
    ∃ χ : B →+* k, ∀ s, algebraMap k (S ⧸ P.asIdeal) (χ (algebraMap S B s)) =
      Ideal.Quotient.mk P.asIdeal s := by
  let : CommRing B := { (inferInstance : Ring B) with
    mul_comm := fun a b => Subtype.ext (hB a a.2 b b.2) }
  have : Algebra.IsIntegral S B := ⟨fun b => by
    obtain ⟨p, hp, h⟩ := LinearMap.exists_monic_and_aeval_eq_zero S (b : Module.End S E)
    exact ⟨p, hp, Subtype.ext ((Polynomial.aeval_algHom_apply B.val b p).symm.trans h)⟩⟩
  exact exists_ringHom_of_isIntegral (fun s hs => Module.mem_support_iff_of_finite.1 hP
    (Module.mem_annihilator.2 fun x =>
      LinearMap.congr_fun (congrArg Subtype.val (show algebraMap S B s = 0 from hs)) x)) hk

/-- Tensor products of endomorphisms act faithfully if one of the modules is finite and free. -/
theorem injective_homTensorHomMap (k V T : Type*) [CommRing k] [AddCommGroup V] [Module k V]
    [Module.Free k V] [Module.Finite k V] [AddCommGroup T] [Module k T] :
    Function.Injective (TensorProduct.homTensorHomMap (.id k) V T V T) := by
  let b := Module.Free.chooseBasis k V
  have key (z : Module.End k V ⊗[k] Module.End k T) (i j) (t : T) :
      TensorProduct.equivFinsuppOfBasisLeft b.end z (i, j) t =
        TensorProduct.lid k T ((b.coord i).rTensor T
          (TensorProduct.homTensorHomMap (.id k) V T V T z (b j ⊗ₜ t))) := by
    induction z with
    | zero => simp
    | add x y hx hy => simp [hx, hy]
    | tmul f g => simp [Matrix.stdBasis, Pi.basis_repr, LinearMap.toMatrix_apply]
  refine (injective_iff_map_eq_zero _).2 fun z hz => ?_
  refine (TensorProduct.equivFinsuppOfBasisLeft b.end).injective (Finsupp.ext fun ij => ?_)
  refine LinearMap.ext fun t => (key z ij.1 ij.2 t).trans ?_
  simp [hz]

/-- **Eigenvalues of commuting operators.** At a rational point of the support commuting operators
that generate the functions have eigenvalues, and products with matrices that are nilpotent stay so
for the eigenvalues. -/
theorem exists_functional_of_mem_support {k S T E : Type*} [Field k] [IsAlgClosed k] [CommRing S]
    [Algebra k S] [AddCommGroup T] [Module k T] [Module S T] [IsScalarTower k S T]
    [Module.Finite S T] [AddCommGroup E] [Module k E] (K : E →ₗ[k] Module.End k T)
    (hK : ∀ a b, Commute (K a) (K b))
    (hS : ∀ s : S, Algebra.lsmul k k T s ∈ Algebra.adjoin k (Set.range K))
    {P : PrimeSpectrum S} (hP : P ∈ Module.support S T)
    (hk : Function.Surjective (algebraMap k (S ⧸ P.asIdeal))) :
    ∃ A : Module.Dual k E,
      (∀ (s : S) (κ : E), (∀ x : T, s • x = K κ x) →
        algebraMap k (S ⧸ P.asIdeal) (A κ) = Ideal.Quotient.mk P.asIdeal s) ∧
      ∀ {V : Type*} [AddCommGroup V] [Module k V] [Module.Finite k V] (y : Module.End k V ⊗[k] E),
        IsNilpotent (TensorProduct.homTensorHomMap (.id k) V T V T (K.lTensor _ y)) →
          IsNilpotent (TensorProduct.rid k (Module.End k V) (A.lTensor _ y)) := by
  -- the operators are linear over `S`
  have hc (a : E) (s : S) : Commute (K a) (Algebra.lsmul k k T s) :=
    Algebra.commute_of_mem_adjoin_of_forall_mem_commute (hS s) (by rintro _ ⟨b, rfl⟩; exact hK a b)
  let K' : E →ₗ[k] Module.End S T :=
    { toFun := fun a => { K a with map_smul' := fun s x => LinearMap.congr_fun (hc a s) x }
      map_add' := fun a b => LinearMap.ext fun x => LinearMap.congr_fun (K.map_add a b) x
      map_smul' := fun c a => LinearMap.ext fun x => LinearMap.congr_fun (K.map_smul c a) x }
  have hK' (a b : E) : Commute (K' a) (K' b) :=
    LinearMap.ext fun x => LinearMap.congr_fun (hK a b) x
  let B := Algebra.adjoin S (Set.range K')
  have hB : ∀ a ∈ B, ∀ b ∈ B, Commute a b := fun a ha b hb =>
    Algebra.commute_of_mem_adjoin_of_forall_mem_commute hb fun c hc =>
      (Algebra.commute_of_mem_adjoin_of_forall_mem_commute ha fun d hd => by
        obtain ⟨c, rfl⟩ := hc
        obtain ⟨d, rfl⟩ := hd
        exact hK' c d).symm
  obtain ⟨χ, hχ⟩ := exists_character_of_mem_support B hB hP hk
  let χ' : B →ₐ[k] k := { χ with
    commutes' := fun c => FaithfulSMul.algebraMap_injective k (S ⧸ P.asIdeal)
      ((congrArg (fun b => algebraMap k _ (χ b)) (IsScalarTower.algebraMap_apply k S B c)).trans
        (hχ _)) }
  let L : E →ₗ[k] B :=
    { toFun := fun a => ⟨K' a, Algebra.subset_adjoin ⟨a, rfl⟩⟩
      map_add' := fun a b => Subtype.ext (K'.map_add a b)
      map_smul' := fun c a => Subtype.ext (K'.map_smul c a) }
  let θ : B →ₐ[k] Module.End k T :=
    { toFun := fun b => (b : Module.End S T).restrictScalars k
      map_one' := rfl
      map_mul' := fun _ _ => rfl
      map_zero' := rfl
      map_add' := fun _ _ => rfl
      commutes' := fun _ => rfl }
  have hθ : Function.Injective θ := fun a b h =>
    Subtype.ext (LinearMap.ext fun x => LinearMap.congr_fun h x)
  refine ⟨χ'.toLinearMap ∘ₗ L, fun s κ h => ?_, fun {V} _ _ _ y hy => ?_⟩
  · have h' : L κ = algebraMap S B s := Subtype.ext (LinearMap.ext fun x => (h x).symm)
    exact (congrArg (fun b => algebraMap k _ (χ b)) h').trans (hχ s)
  · let Φ := (Module.endTensorEndAlgHom (R := k) (S := k) (A := k) (M := V) (N := T)).comp
      (Algebra.TensorProduct.map (AlgHom.id k (Module.End k V)) θ)
    have hΦ (z : Module.End k V ⊗[k] B) :
        Φ z = TensorProduct.homTensorHomMap (.id k) V T V T (θ.toLinearMap.lTensor _ z) := by
      induction z with
      | zero => simp
      | add x y hx hy => rw [map_add, hx, hy, map_add, map_add]
      | tmul f g => rfl
    have hinj : Function.Injective Φ := fun a b h =>
      Module.Flat.lTensor_preserves_injective_linearMap θ.toLinearMap hθ
        (injective_homTensorHomMap k V T ((hΦ a).symm.trans (h.trans (hΦ b))))
    have hy' : IsNilpotent (L.lTensor (Module.End k V) y) := by
      refine (IsNilpotent.map_iff (f := Φ) hinj).1 ?_
      rw [hΦ, ← LinearMap.lTensor_comp_apply]
      exact hy
    rw [LinearMap.lTensor_comp_apply]
    exact hy'.map ((Algebra.TensorProduct.rid k k (Module.End k V)).toAlgHom.comp
      (Algebra.TensorProduct.map (AlgHom.id k (Module.End k V)) χ'))

end SatakeTheory.MainEquivalence
