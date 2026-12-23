/-
The codimension of commuting pairs in a flat extension of the functions on pairs.
-/
import Canon.Lemmas.StatementNotions.GenusOne.CommutingHeight
import Canon.Lemmas.StatementNotions.GenusOne.Discriminant
import Canon.Lemmas.StatementNotions.GenusOne.FixedRank
import Canon.Lemmas.StatementNotions.GenusOne.FlatHeight
import Canon.Lemmas.StatementNotions.SurfaceRelations.ReductiveGroup

/-!
# The codimension of commuting pairs in a flat extension

Let `S` be a flat extension of the functions on pairs of points of a reductive group `G`. Suppose
that `v` fixes the eigenvalues of the first members of the commuting pairs over `S`, up to the Weyl
group of the centraliser of a point of the torus. Let `r` be the rank of the weights fixed by `v`,
which is the largest one in the coset. Then the codimension of the commuting pairs in `S` is at
least `dim G - r`. It is larger where the first member is not regular: a root `β` has the value one
there, so if `w` fixes the eigenvalues, then so does `w s_β`, and one of the two fixes fewer
weights.

## Main results

* `StatementNotions.GenusOne.exists_apply_single_eq_one`: where a function on a torus vanishes, some
  character of a family has value one if this is so at the complex points.
* `StatementNotions.GenusOne.le_height_of_relationIdeal_le`: the codimension.
-/

open AffineGroup ChainFactorization ChainFactorization.ClassicalCharacterVariety Module QuantumGroup
open FurtherNotions.QuantumGroup.ReductiveDatum SatakeCategory StatementNotions.CommutingPairs
open HopfAlgebra hiding Points

namespace StatementNotions.GenusOne

section Torus

variable {Λ : Type} [AddCommGroup Λ] {E : Type*} [Field E] [Algebra ℂ E]
  {t : AddMonoidAlgebra ℂ Λ →ₐ[ℂ] E}

/-- A point of a torus with values in a field where a function vanishes: some character of a family
has value one there if this is so for all complex points. -/
theorem exists_apply_single_eq_one [Module.Finite ℤ Λ] {ι : Type*} [Finite ι] {r : ι → Λ}
    {d : AddMonoidAlgebra ℂ Λ}
    (hd : ∀ τ : AddMonoidAlgebra ℂ Λ →ₐ[ℂ] ℂ, τ d = 0 → ∃ i, τ (.single (r i) 1) = 1)
    (h : t d = 0) : ∃ i, t (.single (r i) 1) = 1 := by
  have := Fintype.ofFinite ι
  have : AddMonoid.FG Λ := AddGroup.fg_iff_addMonoid_fg.1 (Module.Finite.iff_addGroup_fg.1 ‹_›)
  have : IsJacobsonRing (AddMonoidAlgebra ℂ Λ) := isJacobsonRing_of_finiteType (A := ℂ)
  have h1 : ∏ i, (1 - .single (r i) 1) ∈ (Ideal.span {d}).radical := by
    rw [Ideal.radical_eq_jacobson]
    refine Submodule.mem_sInf.2 fun m hm => ?_
    have := hm.2
    obtain ⟨τ, rfl⟩ := Unicity.exists_algHom_ker_eq (k := ℂ) m
    obtain ⟨i, hi⟩ := hd τ (hm.1 (Ideal.mem_span_singleton_self d))
    rw [RingHom.mem_ker, map_prod]
    exact Finset.prod_eq_zero (Finset.mem_univ i) (by rw [map_sub, map_one, hi, sub_self])
  obtain ⟨n, hn⟩ := h1
  obtain ⟨c, hc⟩ := Ideal.mem_span_singleton.1 hn
  have h2 := congrArg t hc
  rw [map_mul, h, zero_mul, map_pow, map_prod] at h2
  obtain ⟨i, -, hi⟩ := Finset.prod_eq_zero_iff.1 (eq_zero_of_pow_eq_zero h2)
  rw [map_sub, map_one, sub_eq_zero] at hi
  exact ⟨i, hi.symm⟩

/-- A reflection fixes a point of a torus at which the character of its root is one. -/
theorem apply_single_sub_smul {β : Λ} (hβ : t (.single β 1) = 1) (γ : Λ) (c : ℤ) :
    t (.single (γ - c • β) 1) = t (.single γ 1) := by
  let χ : Multiplicative Λ →* Eˣ :=
    ((t : AddMonoidAlgebra ℂ Λ →* E).comp (AddMonoidAlgebra.of ℂ Λ)).toHomUnits
  have h1 : χ (.ofAdd β) = 1 := Units.ext hβ
  have h2 : χ (.ofAdd (γ - c • β)) = χ (.ofAdd γ) := by
    rw [ofAdd_sub, ofAdd_zsmul, map_div, map_zpow, h1, one_zpow, div_one]
  exact congrArg Units.val h2

end Torus

variable {I : Type} [Fintype I] [DecidableEq I] {Λ : Type} [AddCommGroup Λ] [Module.Free ℤ Λ]
  [Module.Finite ℤ Λ] {G : ReductiveDatum I Λ} {s : Multiplicative Λ →* ℂˣ}
  {v : Λ ≃ₗ[ℤ] Λ}

/-- **The codimension of the commuting pairs** in a flat extension of the functions on pairs, where
the eigenvalues of the first member are fixed by `v` up to the Weyl group of a centraliser. It is
larger at the zeros of a function that vanishes on no component with regular first members. -/
theorem le_height_of_relationIdeal_le
    {φ₀ : ClassicalFunctions G →ₐc[ℂ] AddMonoidAlgebra ℂ Λ} (hφ₀ : Function.Surjective φ₀)
    {d : ClassicalFunctions G} (hd : d ∈ classFunctions ℂ (ClassicalFunctions G))
    (hd' : ∀ τ, (torusPoints φ₀ τ).hom d = 0 →
      ∃ β, characterValue ((rootDatum G).root β) τ = 1)
    (hv : FixesRegular G s v) {S : Type} [CommRing S] [Algebra ℂ S]
    [Algebra (FramedRing (ClassicalFunctions G) 1) S]
    [IsScalarTower ℂ (FramedRing (ClassicalFunctions G) 1) S]
    [Module.Flat (FramedRing (ClassicalFunctions G) 1) S]
    (ht : ∀ (E : Type) [Field E] [IsAlgClosed E] [Algebra ℂ E] (j : S →ₐ[ℂ] E),
      (∀ a ∈ relationIdeal (ClassicalFunctions G) 1, j (algebraMap _ S a) = 0) →
      ∃ (t : AddMonoidAlgebra ℂ Λ →ₐ[ℂ] E), ∃ u ∈ pointWeylGroup G s,
        (∀ c ∈ classFunctions ℂ (ClassicalFunctions G), t (φ₀ c) =
          j (algebraMap _ S ((universalPoint (ClassicalFunctions G) 1 (.inl 0)).hom c))) ∧
        (∀ γ, t (.single (u (v γ)) 1) = t (.single γ 1)) ∧
        ∀ β, t (.single ((rootDatum G).root β) 1) = 1 → s (.ofAdd ((rootDatum G).root β)) = 1)
    {n : ℕ} (hn : n + finrank ℤ (LinearMap.ker ((v : Λ →ₗ[ℤ] Λ) - .id)) ≤
      finrank ℂ (lieAlgebra ℂ (ClassicalFunctions G)))
    {f : FramedRing (ClassicalFunctions G) 1}
    (hf : ∀ p ∈ (relationIdeal (ClassicalFunctions G) 1).minimalPrimes,
      (universalPoint (ClassicalFunctions G) 1 (.inl 0)).hom d ∉ p → f ∉ p) {Q : Ideal S}
    [Q.IsPrime] (hQ : relationIdeal (ClassicalFunctions G) 1 ≤ Q.comap (algebraMap _ S)) :
    n ≤ Q.height ∧ (algebraMap _ S f ∈ Q → (n + 1 : ℕ) ≤ Q.height) := by
  have := ShortProofs.GoodLocus.finiteType_classicalFunctions G
  have := ShortProofs.GoodLocus.isDomain_classicalFunctions G
  have : Finite G.cartan.roots := G.isFiniteType.finite_roots
  have hH : IsReductive ℂ (ClassicalFunctions G) := isReductive_of_isActSemisimple
    (SurfaceRelations.isActSemisimple_of_hasStableComplements
      (ShortProofs.GoodLocus.hasStableComplements_classicalFunctions G))
  have key (P : Ideal S) [P.IsPrime]
      (hP : relationIdeal (ClassicalFunctions G) 1 ≤ P.comap (algebraMap _ S)) :
      n ≤ (P.comap (algebraMap (FramedRing (ClassicalFunctions G) 1) S)).height ∧
        ((universalPoint (ClassicalFunctions G) 1 (.inl 0)).hom d ∈ P.comap (algebraMap _ S) →
          (n + 1 : ℕ) ≤ (P.comap (algebraMap (FramedRing (ClassicalFunctions G) 1) S)).height) := by
    let j : S →ₐ[ℂ] AlgebraicClosure (FractionRing (S ⧸ P)) :=
      (IsScalarTower.toAlgHom ℂ (S ⧸ P) _).comp (Ideal.Quotient.mkₐ ℂ P)
    have : FaithfulSMul (S ⧸ P) (AlgebraicClosure (FractionRing (S ⧸ P))) :=
      .trans _ (FractionRing (S ⧸ P)) _
    have hj (a : S) : j a = 0 ↔ a ∈ P :=
      (FaithfulSMul.algebraMap_eq_zero_iff (S ⧸ P) _).trans Ideal.Quotient.eq_zero_iff_mem
    obtain ⟨t, u, hu, h1, h2, h3⟩ := ht _ j fun a ha => (hj _).2 (hP ha)
    have h4 {w : Λ ≃ₗ[ℤ] Λ} (hw : ∀ γ, t (.single (w γ) 1) = t (.single γ 1)) :=
      finrank_lieAlgebra_le_height_add hH hφ₀ (q := P.comap (algebraMap _ S)) hP
        (j := j.comp (IsScalarTower.toAlgHom ℂ (FramedRing (ClassicalFunctions G) 1) S))
        (Ideal.ext fun a => hj _) (t := t) h1 hw
    have h5 {w : Λ ≃ₗ[ℤ] Λ} (hw : ∀ γ, t (.single (w γ) 1) = t (.single γ 1)) {m : ℕ}
        (hm : m + finrank ℤ (LinearMap.ker ((w : Λ →ₗ[ℤ] Λ) - .id)) ≤
          finrank ℂ (lieAlgebra ℂ (ClassicalFunctions G))) :
        m ≤ (P.comap (algebraMap (FramedRing (ClassicalFunctions G) 1) S)).height := by
      have h := (Nat.cast_le (α := ℕ∞).2 hm).trans (h4 hw)
      rw [Nat.cast_add] at h
      exact (ENat.add_le_add_iff_right (ENat.natCast_ne_top _)).1 h
    refine ⟨h5 (w := u * v) h2 ?_, fun hdP => ?_⟩
    · have := hv.finrank_ker_sub_le hu
      omega
    · have h6 : t (φ₀ d) = 0 := (h1 d hd).trans ((hj _).2 hdP)
      obtain ⟨β, hβ⟩ := exists_apply_single_eq_one (r := (rootDatum G).root)
        (fun τ hτ => hd' (.of τ) hτ) h6
      obtain h | h := hv.finrank_ker_sub_lt_or hu (h3 β hβ)
      · exact h5 (w := u * v) h2 (by omega)
      · refine h5 (w := u * v * (rootDatum G).reflection β) (fun γ => (h2 _).trans ?_) (by omega)
        exact (congrArg (fun x => t (.single x 1)) ((rootDatum G).reflection_apply β γ)).trans
          (apply_single_sub_smul hβ γ _)
  refine ⟨(le_height_of_flat (fun P _ hP => (key P hP).1) hQ (f := 1) fun p hp h =>
    hp.isPrime.ne_top (p.eq_top_iff_one.2 h)).1, fun hfQ => ?_⟩
  obtain ⟨p, hp, hpQ⟩ := Ideal.exists_minimalPrimes_le hQ
  have := hp.isPrime
  have hpp : p.minimalPrimes = {p} := Ideal.minimalPrimes_eq_subsingleton_self
  by_cases hdp : (universalPoint (ClassicalFunctions G) 1 (.inl 0)).hom d ∈ p
  · exact (le_height_of_flat (fun P _ hP => (key P (hp.le.trans hP)).2 (hP hdp)) hpQ (f := 1)
      fun p' hp' h => hp'.isPrime.ne_top (p'.eq_top_iff_one.2 h)).1
  · refine (le_height_of_flat (fun P _ hP => (key P (hp.le.trans hP)).1) hpQ fun p' hp' => ?_).2 hfQ
    rw [hpp, Set.mem_singleton_iff] at hp'
    exact hp' ▸ hf p hp hdp

end StatementNotions.GenusOne
