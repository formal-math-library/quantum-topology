/-
Representations of smallest dimension near a regular point of the torus.
-/
import Canon.Lemmas.QuantumGroup.DCK.ExtendScalars
import Canon.Lemmas.StatementNotions.GenusOne.AbsolutelySimple

/-!
# The generic fibre near a regular point of the torus

Lemmas only: at a regular point of the torus no module of the specialised De Concini–Kac form is
smaller than `l ^ N`, where `N` is the number of positive roots. So modules of this dimension near
such a point are absolutely simple.

## Main results

* `StatementNotions.GenusOne.span_range_eq_top_of_regular`
* `StatementNotions.GenusOne.pow_length_le_finrank_of_regular`
-/

open Module Finsupp QuantumGroup QuantumGroup.Uq

universe u

namespace StatementNotions.GenusOne

variable {I : Type*} [Fintype I] [DecidableEq I] {k : Type*} [Field k] {C : CartanDatum I}
  {ζ : kˣ} {l : ℕ} {w : List I}

/-- The modules at a regular point of the torus. -/
private theorem pow_length_le_finrank_of_ker (hC : C.IsFiniteType) (hl : 1 < l) (hodd : Odd l)
    (hd : ∀ i, l.Coprime (C.d i)) (hζ : IsPrimitiveRoot (ζ : k) l) (hw : C.IsLongestWord w)
    {R F E M : Type u} [CommRing R] [Algebra k R] [Ring F] [Algebra R F] [Algebra k F]
    [IsScalarTower k R F] (u : deConciniKacSpecialization k C ζ →ₐ[k] F) {ξ : Ideal R}
    (hE : ∀ r, ∃ a ∈ ξ, algebraMap R F a =
      u (deConciniKacSpecialization.posRootVector k C ζ w r ^ l))
    (hF : ∀ r, ∃ a ∈ ξ, algebraMap R F a =
      u (deConciniKacSpecialization.negRootVector k C ζ w r ^ l))
    {z : (I →₀ ℤ) → R}
    (hz : ∀ μ, algebraMap R F (z μ) = u (deConciniKacSpecialization.K k C ζ μ ^ l))
    (hzξ : ∀ r, z (C.wordRoot w r) ^ 2 - 1 ∉ ξ) [Field E] [IsAlgClosed E] [Algebra R E]
    (hker : RingHom.ker (algebraMap R E) = ξ) [AddCommGroup M] [Module E M] [FiniteDimensional E M]
    [Nontrivial M] {σ : F →+* Module.End E M}
    (hσ : ∀ r, σ (algebraMap R F r) = algebraMap R E r • 1) : l ^ w.length ≤ finrank E M := by
  let _ : Algebra k E := ((algebraMap R E).comp (algebraMap k R)).toAlgebra
  let _ : Module k M := Module.compHom M (algebraMap k E)
  have : IsScalarTower k E M := .of_algebraMap_smul fun a m ↦ rfl
  let σ' : F →ₐ[k] Module.End E M := { σ with
    commutes' := fun a ↦ by
      refine (congrArg σ (IsScalarTower.algebraMap_apply k R F a)).trans ((hσ _).trans ?_)
      rfl }
  have h0 {a : R} (ha : a ∈ ξ) : algebraMap R E a = 0 := by
    rwa [← hker, RingHom.mem_ker] at ha
  refine pow_length_le_finrank_extendScalars hC hl hodd hd hζ hw (σ'.comp u) (fun r ↦ ?_)
    (fun r ↦ ?_) (fun μ ↦ algebraMap R E (z μ)) (fun μ ↦ ?_) fun r h ↦ hzξ r ?_
  · obtain ⟨a, ha, h⟩ := hE r
    refine (congrArg σ h.symm).trans ((hσ a).trans ?_)
    rw [h0 ha, zero_smul]
  · obtain ⟨a, ha, h⟩ := hF r
    refine (congrArg σ h.symm).trans ((hσ a).trans ?_)
    rw [h0 ha, zero_smul]
  · exact (congrArg σ (hz μ).symm).trans
      ((hσ _).trans (Algebra.algebraMap_eq_smul_one _).symm)
  · rw [← hker, RingHom.mem_ker, map_sub, map_pow, h, map_one, sub_self]

/-- **Spaces of the smallest dimension.** The algebra `F` over `R` contains an image of `U_ζ`, and
the `l`-th powers of the root vectors and of the torus elements come from `R`. If they are those of
a regular point of the torus at one prime ideal `ξ` of `R`, then `F` spans the endomorphisms of each
vector space of dimension at most `l ^ N` over an extension of `R`. -/
theorem span_range_eq_top_of_regular (hC : C.IsFiniteType) (hl : 1 < l) (hodd : Odd l)
    (hd : ∀ i, l.Coprime (C.d i)) (hζ : IsPrimitiveRoot (ζ : k) l) (hw : C.IsLongestWord w)
    {R L F V : Type u} [CommRing R] [Algebra k R] [Field L] [Algebra R L] [FaithfulSMul R L]
    [Ring F] [Algebra R F] [Module.Finite R F] [Algebra k F] [IsScalarTower k R F]
    [AddCommGroup V] [Module L V] [FiniteDimensional L V] (hV : finrank L V ≤ l ^ w.length)
    (ρ : F →+* Module.End L V) (hR : ∀ r, ρ (algebraMap R F r) = algebraMap R L r • 1)
    (u : deConciniKacSpecialization k C ζ →ₐ[k] F) (ξ : Ideal R) [ξ.IsPrime]
    (hE : ∀ r, ∃ a ∈ ξ, algebraMap R F a =
      u (deConciniKacSpecialization.posRootVector k C ζ w r ^ l))
    (hF : ∀ r, ∃ a ∈ ξ, algebraMap R F a =
      u (deConciniKacSpecialization.negRootVector k C ζ w r ^ l))
    {z : (I →₀ ℤ) → R}
    (hz : ∀ μ, algebraMap R F (z μ) = u (deConciniKacSpecialization.K k C ζ μ ^ l))
    (hzξ : ∀ r, z (C.wordRoot w r) ^ 2 - 1 ∉ ξ) : Submodule.span L (Set.range ρ) = ⊤ :=
  span_range_eq_top_of_finrank_le ρ hR ξ fun _ _ _ _ hker _ _ _ _ _ _ hσ ↦ hV.trans
    (pow_length_le_finrank_of_ker hC hl hodd hd hζ hw u hE hF hz hzξ hker hσ)

/-- **No smaller spaces.** With the data of `span_range_eq_top_of_regular`, each vector space over
an extension of `R` on which `F` acts is `0` or has dimension at least `l ^ N`. -/
theorem pow_length_le_finrank_of_regular (hC : C.IsFiniteType) (hl : 1 < l) (hodd : Odd l)
    (hd : ∀ i, l.Coprime (C.d i)) (hζ : IsPrimitiveRoot (ζ : k) l) (hw : C.IsLongestWord w)
    {R L F V : Type u} [CommRing R] [Algebra k R] [Field L] [Algebra R L] [FaithfulSMul R L]
    [Ring F] [Algebra R F] [Module.Finite R F] [Algebra k F] [IsScalarTower k R F]
    [AddCommGroup V] [Module L V] [FiniteDimensional L V] [Nontrivial V]
    (ρ : F →+* Module.End L V) (hR : ∀ r, ρ (algebraMap R F r) = algebraMap R L r • 1)
    (u : deConciniKacSpecialization k C ζ →ₐ[k] F) (ξ : Ideal R) [ξ.IsPrime]
    (hE : ∀ r, ∃ a ∈ ξ, algebraMap R F a =
      u (deConciniKacSpecialization.posRootVector k C ζ w r ^ l))
    (hF : ∀ r, ∃ a ∈ ξ, algebraMap R F a =
      u (deConciniKacSpecialization.negRootVector k C ζ w r ^ l))
    {z : (I →₀ ℤ) → R}
    (hz : ∀ μ, algebraMap R F (z μ) = u (deConciniKacSpecialization.K k C ζ μ ^ l))
    (hzξ : ∀ r, z (C.wordRoot w r) ^ 2 - 1 ∉ ξ) : l ^ w.length ≤ finrank L V :=
  le_finrank_of_forall_le ρ hR ξ fun _ _ _ _ hker _ _ _ _ _ _ hσ ↦
    pow_length_le_finrank_of_ker hC hl hodd hd hζ hw u hE hF hz hzξ hker hσ

end StatementNotions.GenusOne
