/-
The classical shadow theorem for twisted characters, from a spin structure and its Barrett
isomorphism.
-/
import Canon.Skein.ClassicalShadow
import Canon.Skein.TwistedCharacter
import Canon.Lemmas.Manifold.PuncturedTangentConnected
import Canon.Lemmas.Skein.Chebyshev
import Canon.Lemmas.Skein.ChebyshevFrobenius.PunctureCharacter
import Canon.Lemmas.Skein.FiniteGeneration.ModelTransfer
import Canon.Lemmas.Surface.SpinTorsorGeneral
import Canon.Lemmas.Surface.TypeCompact
import Mathlib.RepresentationTheory.Irreducible

/-!
# Twisted classical shadows from a Barrett isomorphism

Let `A ^ 2` be a primitive `N`-th root of unity with `N` odd and `A ^ N = 1`, so that
`(-A) ^ N = -1`.  Let `ξ` be a spin structure of the surface `S` and `β` a surjective homomorphism
of algebras from the skein algebra at `-A` to the skein algebra at `A` which sends the class of
every simple closed curve `γ` to `-ξ(γ)` times its class.  A representation `ρ` of the skein
algebra at `A` gives the representation `ρ ∘ β` of the skein algebra at `-A`, irreducible if `ρ`
is; the polynomial `T_N` is odd, so a character `χ` is a classical shadow of `ρ ∘ β` exactly when
the twisted character of `(χ, ξ)` is a classical shadow of `ρ`.  Every twisted character is
represented with the spin structure `ξ`, so the classical shadow theorem at `-A` gives the one
for twisted characters at `A`.

## Main results

* `Representation.IsIrreducible.comp_of_surjective`: irreducibility passes to the composition
  with a surjective homomorphism.
* `Polynomial.Chebyshev.aeval_C_units_smul`: `T_n (± x) = ± T_n (x)` for odd `n`.
* `Skein.TwistedCharacter.isClassicalShadow_mk_iff`: the shadows of `ρ` with spin structure `ξ`
  are the shadows of `ρ ∘ β`.
* `Skein.existsUnique_twistedCharacter_isClassicalShadow_of_barrett`: the classical shadow
  theorem for twisted characters, given `ξ` and `β`.
-/

open scoped Manifold ContDiff

namespace Representation

variable {k G G' V : Type*} [Field k] [Monoid G] [Monoid G'] [AddCommGroup V] [Module k V]

/-- A representation composed with a surjective homomorphism of monoids has the same invariant
subspaces, so it is irreducible if the representation is. -/
theorem IsIrreducible.comp_of_surjective {ρ : Representation k G V} (h : ρ.IsIrreducible)
    {f : G' →* G} (hf : Function.Surjective f) :
    IsIrreducible (MonoidHom.comp ρ f : Representation k G' V) := by
  let e : Subrepresentation (MonoidHom.comp ρ f : Representation k G' V) ≃o
      Subrepresentation ρ :=
    { toFun := fun W => ⟨W.toSubmodule, fun g v hv => by
        obtain ⟨g', rfl⟩ := hf g
        exact W.apply_mem_toSubmodule g' hv⟩
      invFun := fun W => ⟨W.toSubmodule, fun g' v hv => W.apply_mem_toSubmodule (f g') hv⟩
      left_inv := fun W => rfl
      right_inv := fun W => rfl
      map_rel_iff' := Iff.rfl }
  exact (OrderIso.isSimpleOrder_iff e).2 h

end Representation

namespace Polynomial.Chebyshev

/-- The Chebyshev polynomial `T_n` of odd degree is an odd polynomial: in any algebra, commutative
or not, `T_n (c x) = c T_n (x)` for a sign `c = ± 1`. -/
theorem aeval_C_units_smul {R B : Type*} [CommRing R] [Ring B] [Algebra R B] {n : ℕ}
    (hn : Odd n) (c : ℤˣ) (x : B) :
    aeval ((((c : ℤˣ) : ℤ) : R) • x) (C R n) = (((c : ℤˣ) : ℤ) : R) • aeval x (C R n) := by
  rcases Int.units_eq_one_or c with rfl | rfl
  · simp
  · have h := congrArg (aeval x) (C_comp_neg_X R n)
    rw [aeval_comp, map_neg, aeval_X, hn.neg_one_pow, neg_one_mul, map_neg] at h
    simpa using h

end Polynomial.Chebyshev

namespace Skein

open Manifold Manifold.PuncturedTangentBundle Polynomial

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [Fact (Module.finrank ℝ E = 2)] {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {S : Type*} [TopologicalSpace S] [ChartedSpace H S] [IsManifold I ∞ S] [T2Space S]
  [ConnectedSpace S] {o : Manifold.Orientation I S} {v₀ : PuncturedTangentBundle I S}
  {V : Type*} [AddCommGroup V] [Module ℂ V]

/-- **Twisted shadows through a Barrett homomorphism.**  Let `N`, the order of `A ^ 2`, be odd,
`ξ` a spin structure of the surface `S` whose bundle of nonzero tangent vectors is path
connected, and `β` a homomorphism of algebras from the skein algebra at `-A` to the skein algebra
at `A` sending the class of every simple closed curve `γ` to `-ξ(γ)` times its class.  Then for
every representation `ρ` of the skein algebra at `A` and every character `χ`, the twisted
character of `(χ, ξ)` is a classical shadow of `ρ` if and only if `χ` is a classical shadow of
`ρ ∘ β`. -/
theorem TwistedCharacter.isClassicalShadow_mk_iff
    [PathConnectedSpace (PuncturedTangentBundle I S)] {A : ℂˣ}
    (hN : Odd (orderOf ((A : ℂ) ^ 2))) (ξ : Surface.SpinStructureB I S v₀)
    (β : SkeinModule (thickenedOrientation o) ℂ (-A) →ₐ[ℂ]
      SkeinModule (thickenedOrientation o) ℂ A)
    (hβ : ∀ γ : C(Circle, S), Function.Injective γ →
      ∀ (hγ : ContMDiff 𝓘(ℝ, ℝ) I ∞ (fun t : ℝ => γ (Circle.exp t)))
        (hreg : ∀ t : ℝ, mfderiv 𝓘(ℝ, ℝ) I (fun t : ℝ => γ (Circle.exp t)) t ≠ 0),
        (∀ z, I.IsInteriorPoint (γ z)) →
        ∀ h : FundamentalGroup (PuncturedTangentBundle I S) v₀,
          FundamentalGroup.RepresentsLoop h (tangentLift γ hγ hreg) →
            β (curveClass o ℂ (-A) (Set.range γ)) =
              -(((ξ.toMonoidHom h : ℤˣ) : ℤ) : ℂ) • curveClass o ℂ A (Set.range γ))
    (ρ : SkeinModule (thickenedOrientation o) ℂ A →ₐ[ℂ] Module.End ℂ V)
    (χ : CharacterVariety.characterSet (FundamentalGroup S (proj v₀))) :
    (TwistedCharacter.mk χ ξ).IsClassicalShadow o A ρ ↔
      Skein.IsClassicalShadow o (-A) (ρ.comp β) χ := by
  have hord : orderOf (((-A : ℂˣ) : ℂ) ^ 2) = orderOf ((A : ℂ) ^ 2) := by
    rw [Units.val_neg, neg_sq]
  -- the relation of `ρ ∘ β` on a curve, in terms of `ρ`
  have key : ∀ γ : C(Circle, S), Function.Injective γ →
      ∀ (hγ : ContMDiff 𝓘(ℝ, ℝ) I ∞ (fun t : ℝ => γ (Circle.exp t)))
        (hreg : ∀ t : ℝ, mfderiv 𝓘(ℝ, ℝ) I (fun t : ℝ => γ (Circle.exp t)) t ≠ 0),
        (∀ z, I.IsInteriorPoint (γ z)) →
        ∀ h : FundamentalGroup (PuncturedTangentBundle I S) v₀,
          FundamentalGroup.RepresentsLoop h (tangentLift γ hγ hreg) →
            aeval ((ρ.comp β) (curveClass o ℂ (-A) (Set.range γ)))
                (Chebyshev.C ℂ (orderOf (((-A : ℂˣ) : ℂ) ^ 2))) =
              -((((ξ.toMonoidHom h : ℤˣ) : ℤ) : ℂ) •
                aeval (ρ (curveClass o ℂ A (Set.range γ)))
                  (Chebyshev.C ℂ (orderOf ((A : ℂ) ^ 2)))) := by
    intro γ hinj hγ hreg hint h hh
    have h1 : (ρ.comp β) (curveClass o ℂ (-A) (Set.range γ)) =
        (((-ξ.toMonoidHom h : ℤˣ) : ℤ) : ℂ) • ρ (curveClass o ℂ A (Set.range γ)) := by
      rw [AlgHom.comp_apply, hβ γ hinj hγ hreg hint h hh, map_smul]
      simp
    rw [h1, hord, Chebyshev.aeval_C_units_smul hN]
    simp
  have hsq : ∀ h : FundamentalGroup (PuncturedTangentBundle I S) v₀,
      (((ξ.toMonoidHom h : ℤˣ) : ℤ) : ℂ) * (((ξ.toMonoidHom h : ℤˣ) : ℤ) : ℂ) = 1 := by
    intro h
    rw [← Int.cast_mul, ← Units.val_mul, Int.units_mul_self]
    simp
  have htr : ∀ h : FundamentalGroup (PuncturedTangentBundle I S) v₀,
      (TwistedCharacter.mk χ ξ).trace h =
        -((((ξ.toMonoidHom h : ℤˣ) : ℤ) : ℂ) * χ.1 (FundamentalGroup.map proj v₀ h)) :=
    fun h => rfl
  constructor
  · intro hr
    have : Nontrivial E :=
      Module.nontrivial_of_finrank_eq_succ (R := ℝ) (n := 1) Fact.out
    have hproj : Function.Surjective (proj (I := I) (M := S)) := fun x =>
      ⟨⟨⟨x, (exists_ne (0 : E)).choose⟩, (exists_ne (0 : E)).choose_spec⟩, rfl⟩
    have : PathConnectedSpace S := hproj.pathConnectedSpace (map_continuous _)
    refine ⟨Fact.out, inferInstance, fun γ hinj hγ hreg hint g hg => ?_⟩
    obtain ⟨h, hh⟩ := FundamentalGroup.exists_representsLoop v₀ (tangentLift γ hγ hreg)
    have hconj : χ.1 (FundamentalGroup.map proj v₀ h) = χ.1 g :=
      KCF.character_eq_of_isConj_or_isConj_inv χ.2 (Or.inl ((hh.map proj).isConj hg))
    rw [key γ hinj hγ hreg hint h hh, hr γ hinj hγ hreg hint h hh, htr, neg_neg, smul_smul,
      ← mul_assoc, hsq, one_mul, hconj, neg_smul]
  · intro hχ γ hinj hγ hreg hint h hh
    have h1 := hχ.2.2 γ hinj hγ hreg hint (FundamentalGroup.map proj v₀ h) (hh.map proj)
    rw [key γ hinj hγ hreg hint h hh, neg_smul, neg_inj] at h1
    rw [htr, neg_neg, mul_smul, ← h1, smul_smul, hsq, one_smul]

/-- **The classical shadow theorem for twisted characters, from a Barrett isomorphism.**  Let
`S` be an oriented surface of finite type, `N` odd, `A ^ 2` a primitive `N`-th root of unity and
`A ^ N = 1`.  Let `ξ` be a spin structure of `S` and `β` a surjective homomorphism of algebras
from the skein algebra at `-A` to the skein algebra at `A` which sends the class of every simple
closed curve `γ` to `-ξ(γ)` times its class.  Let `ρ` be an irreducible representation of the
skein algebra at `A`, and suppose that the irreducible representation `ρ ∘ β` of the skein
algebra at `-A`, where `(-A) ^ N = -1`, has exactly one classical shadow among the characters of
the fundamental group.  Then `ρ` has exactly one classical shadow among the twisted characters of
`S`. -/
theorem existsUnique_twistedCharacter_isClassicalShadow_of_barrett
    (o : Manifold.Orientation I S) {g p : ℕ} (hS : Surface.IsOfType S g 0 p)
    {v₀ : PuncturedTangentBundle I S} (ξ : Surface.SpinStructureB I S v₀)
    (A : ℂˣ) {N : ℕ} (hN : Odd N) (hA : IsPrimitiveRoot ((A : ℂ) ^ 2) N)
    (hAN : (A : ℂ) ^ N = 1)
    (β : SkeinModule (thickenedOrientation o) ℂ (-A) →ₐ[ℂ]
      SkeinModule (thickenedOrientation o) ℂ A)
    (hβs : Function.Surjective β)
    (hβ : ∀ γ : C(Circle, S), Function.Injective γ →
      ∀ (hγ : ContMDiff 𝓘(ℝ, ℝ) I ∞ (fun t : ℝ => γ (Circle.exp t)))
        (hreg : ∀ t : ℝ, mfderiv 𝓘(ℝ, ℝ) I (fun t : ℝ => γ (Circle.exp t)) t ≠ 0),
        (∀ z, I.IsInteriorPoint (γ z)) →
        ∀ h : FundamentalGroup (PuncturedTangentBundle I S) v₀,
          FundamentalGroup.RepresentsLoop h (tangentLift γ hγ hreg) →
            β (curveClass o ℂ (-A) (Set.range γ)) =
              -(((ξ.toMonoidHom h : ℤˣ) : ℤ) : ℂ) • curveClass o ℂ A (Set.range γ))
    {V : Type*} [AddCommGroup V] [Module ℂ V]
    (ρ : SkeinModule (thickenedOrientation o) ℂ A →ₐ[ℂ] Module.End ℂ V)
    (hρ : Representation.IsIrreducible
      (ρ : SkeinModule (thickenedOrientation o) ℂ A →* Module.End ℂ V))
    (hshadow : IsPrimitiveRoot (((-A : ℂˣ) : ℂ) ^ 2) N → ((-A : ℂˣ) : ℂ) ^ N = -1 →
      Representation.IsIrreducible
        ((ρ.comp β : SkeinModule (thickenedOrientation o) ℂ (-A) →ₐ[ℂ] Module.End ℂ V) :
          SkeinModule (thickenedOrientation o) ℂ (-A) →* Module.End ℂ V) →
      ∃! χ : CharacterVariety.characterSet (FundamentalGroup S (proj v₀)),
        IsClassicalShadow o (-A) (ρ.comp β) χ) :
    ∃! r : TwistedCharacter I S v₀, TwistedCharacter.IsClassicalShadow o A ρ r := by
  have := hS.connectedSpace
  have := hS.boundarylessManifold I
  have hE : Module.finrank ℝ E = 2 := Fact.out
  have : PathConnectedSpace (PuncturedTangentBundle I S) :=
    pathConnectedSpace_of_one_lt_finrank (by rw [hE]; norm_num)
  have hNord : Odd (orderOf ((A : ℂ) ^ 2)) := by
    rw [← hA.eq_orderOf]
    exact hN
  -- the representation at `-A`
  have hA' : IsPrimitiveRoot (((-A : ℂˣ) : ℂ) ^ 2) N := by
    rw [Units.val_neg, neg_sq]
    exact hA
  have hAN' : ((-A : ℂˣ) : ℂ) ^ N = -1 := by
    rw [Units.val_neg, hN.neg_pow, hAN]
  have hρ' : Representation.IsIrreducible
      ((ρ.comp β : SkeinModule (thickenedOrientation o) ℂ (-A) →ₐ[ℂ] Module.End ℂ V) :
        SkeinModule (thickenedOrientation o) ℂ (-A) →* Module.End ℂ V) :=
    hρ.comp_of_surjective (f := (β : SkeinModule (thickenedOrientation o) ℂ (-A) →*
      SkeinModule (thickenedOrientation o) ℂ A)) hβs
  obtain ⟨χ, hχ, huniq⟩ := hshadow hA' hAN' hρ'
  refine ⟨TwistedCharacter.mk χ ξ,
    (TwistedCharacter.isClassicalShadow_mk_iff hNord ξ β hβ ρ χ).2 hχ, fun r hr => ?_⟩
  obtain ⟨χ', rfl⟩ := TwistedCharacter.exists_eq_mk ξ r
  rw [huniq χ' ((TwistedCharacter.isClassicalShadow_mk_iff hNord ξ β hβ ρ χ').1 hr)]

end Skein
