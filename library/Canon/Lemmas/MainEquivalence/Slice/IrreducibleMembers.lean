import Canon.Lemmas.MainEquivalence.Connected.OpenIrreducible
import Canon.Lemmas.MainEquivalence.Slice.InducedAction
import Canon.Lemmas.MainEquivalence.Slice.IrreducibleMember
import Canon.Lemmas.MainEquivalence.Slice.MemberMoves
import Canon.Lemmas.MainEquivalence.Slice.UniversalMember
import Canon.MainEquivalence.BundleClass

/-!
# The irreducible members of a slice

The members of a slice with `a b = t` are irreducible for all but finitely many `t ≠ 0`, so that the
member `a = b = 0` has an irreducible local system in its class.

## Main results

* `MainEquivalence.SliceBundle.exists_isIrreducible`
* `MainEquivalence.SliceBundle.exists_isIrreducible_sameClass`
-/

noncomputable section

open CategoryTheory AlgebraicGeometry ClassicalLanglands HopfAlgebra LanglandsSpectral
  TensorProduct
open ClassicalLanglands.Picard (TwoChartCurve TwoChartCover)
open Multiplicative (ofAdd)

universe u

namespace MainEquivalence.SliceBundle

variable {k : Type u} [Field k] [IsAlgClosed k] [CharZero k] {H : Type u} [CommRing H]
  [HopfAlgebra k H] [Algebra.FinitePresentation k H] [ConnectedSpace (PrimeSpectrum H)]
  {Λ : Type u} [AddCommGroup Λ] [Module.Free ℤ Λ] [Module.Finite ℤ Λ]
  {P : HopfAlgebra.BorelTorus k H Λ} {n : ℕ} {F : Type u} [Field F] [Algebra k F]
  {D : Derivation k F F} {V : WeightRep P.torus n} {l : Λ →+ ℤ}
  {X : Over (Spec (CommRingCat.of k))} [IsSmoothProjectiveCurve X.hom]
  {C : TwoChartCover X.hom} {E : C.toTwoChartCurve.CoordinateFields}
  {ψ : k ⊗[k] C.toTwoChartCurve.A →ₐ[k] F} (S : SliceBundle E ψ D V l) (hH : IsReductive k H)
  (hP : ∀ α ∈ P.simpleRoots, ∃ l, P.IsFundamental α l) {α : Λ} (hl : P.IsFundamental α l)
  (hE : E.IsDual) (hψ : TwoChartCurve.IsFunctionField ψ)
  (hD : ∀ a, D (ψ (1 ⊗ₜ a)) = ψ (1 ⊗ₜ E.D a))
  (hV : Algebra.adjoin k (Set.range fun p : Fin n × Fin n => V.c p.1 p.2) = ⊤)

include hH hP hl hE hψ hD hV

/-- **The members with `a b ≠ 0` are irreducible**, but for finitely many values of `a b`. -/
theorem exists_isIrreducible : ∃ f : Polynomial k, f.eval 0 ≠ 0 ∧
    ∀ {ρ : LocalSystemPoint X ((Spec (.of H)).asOver (Spec (.of k)))} (x : S.Member ρ),
      Function.Bijective (algebraMap k ρ.toBunPoint.algebra) → ∀ t : k, t ≠ 0 → f.eval t ≠ 0 →
        x.pos * x.neg = algebraMap k _ t → ρ.IsIrreducible := by
  obtain ⟨B, e, u, hu₁, hu₂⟩ := S.exists_member hE (1 : Polynomial k) Polynomial.X
  have : Algebra.FiniteType k B.toBunPoint.algebra := .equiv inferInstance e.symm
  obtain ⟨U, hU⟩ := B.exists_opens_isIrreducible hH
  -- the general member
  let i := algebraMap (Polynomial k) (FractionRing (Polynomial k))
  obtain ⟨η, e', v, hv₁, hv₂⟩ := S.exists_member hE 1 (i Polynomial.X)
  have hη : IsField η.toBunPoint.algebra :=
    e'.toRingEquiv.toMulEquiv.isField (Field.toIsField (FractionRing (Polynomial k)))
  obtain ⟨n, -⟩ := u.existsUnique_hom hE v (f := e'.symm.toAlgHom.comp
    ((Algebra.algHom k (Polynomial k) (FractionRing (Polynomial k))).comp e.toAlgHom))
    (e'.symm_apply_eq.2 ((congrArg i hu₁).trans ((map_one i).trans hv₁.symm)))
    (e'.symm_apply_eq.2 ((congrArg i hu₂).trans hv₂.symm))
  have hirr := v.isIrreducible_of_transcendental hH hP hl hψ hD hV hη
    (e'.injective (hv₁.trans (map_one e').symm)) (by
      rw [Transcendental, ← isAlgebraic_algHom_iff e'.toAlgHom e'.injective]
      change Transcendental k (e' _)
      rw [hv₂]
      exact (transcendental_algebraMap_iff (IsFractionRing.injective (Polynomial k) _)).2
        (Polynomial.transcendental_X k))
  have : Nontrivial η.toBunPoint.algebra := hη.nontrivial
  obtain ⟨x₀⟩ : Nonempty (PrimeSpectrum η.toBunPoint.algebra) := inferInstance
  obtain ⟨_, ⟨h, rfl⟩, hx₀, hhU⟩ :=
    PrimeSpectrum.isTopologicalBasis_basic_opens.exists_subset_of_mem_open
      ((hU η n).2 hη hirr x₀) U.isOpen
  have hh : e h ≠ 0 := fun h' => hx₀ (by
    rw [(map_eq_zero_iff e e.injective).1 h']
    exact zero_mem _)
  obtain ⟨f, hf, hf'⟩ := Polynomial.exists_eq_pow_rootMultiplicity_mul_and_not_dvd (e h) hh 0
  refine ⟨f, fun h' => hf' (Polynomial.dvd_iff_isRoot.2 h'), fun {ρ} x hρ t ht hft hx => ?_⟩
  -- a member with `a = 1`
  obtain ⟨W, hW⟩ := exists_actsThrough hH S.reduction
  let w : ρ.toBunPoint.algebraˣ := ⟨x.pos, x.neg * algebraMap k _ t⁻¹, by
    rw [← mul_assoc, hx, ← map_mul, mul_inv_cancel₀ ht, map_one], by
    rw [mul_right_comm, mul_comm x.neg, hx, ← map_mul, mul_inv_cancel₀ ht, map_one]⟩
  obtain ⟨s, hs⟩ := exists_monoidHom_eq_zpow w⁻¹
  obtain ⟨y, -, hy₁, hy₂⟩ := x.exists_move hψ.injective hD hV hW s
  replace hy₁ : y.pos = 1 := by
    rw [hy₁, hs, zpow_one]
    exact w.inv_mul
  replace hy₂ : y.neg = algebraMap k _ t := by
    rw [hy₂, hs, zpow_neg_one, inv_inv]
    exact hx
  let q := Polynomial.aeval (R := k) (algebraMap k ρ.toBunPoint.algebra t)
  obtain ⟨χ, ⟨hχ, -⟩, -⟩ := u.existsUnique_hom hE y (f := q.comp e.toAlgHom)
    ((congrArg q hu₁).trans ((map_one q).trans hy₁.symm))
    ((congrArg q hu₂).trans ((Polynomial.aeval_X _).trans hy₂.symm))
  refine (hU ρ χ).1 fun q => hhU fun hq => q.2.ne_top (Ideal.eq_top_of_isUnit_mem _ hq ?_)
  change IsUnit (χ.toBunHom.map.hom h)
  rw [hχ]
  change IsUnit (Polynomial.aeval (algebraMap k ρ.toBunPoint.algebra t) (e h))
  rw [Polynomial.aeval_algebraMap_apply, Polynomial.coe_aeval_eq_eval]
  refine .map _ (isUnit_iff_ne_zero.2 ?_)
  rw [hf]
  simp [ht, hft]

/-- **There is an irreducible member in the class of the member `a = b = 0`.** -/
theorem exists_isIrreducible_sameClass :
    ∃ A ρ : LocalSystemPoint X ((Spec (.of H)).asOver (Spec (.of k))),
      Function.Bijective (algebraMap k A.toBunPoint.algebra) ∧ A.IsIrreducible ∧
        Function.Bijective (algebraMap k ρ.toBunPoint.algebra) ∧
          A.toBunPoint.SameClass ρ.toBunPoint ∧ ∃ x : S.Member ρ, x.pos = 0 ∧ x.neg = 0 := by
  obtain ⟨f, hf, hfS⟩ := S.exists_isIrreducible hH hP hl hE hψ hD hV
  obtain ⟨t, ht⟩ : ∃ t, (Polynomial.X * f).eval t ≠ 0 := by
    by_contra! h
    have h' : Polynomial.X * f = 0 :=
      Polynomial.funext fun t => (h t).trans (Polynomial.eval_zero).symm
    rcases mul_eq_zero.1 h' with h' | rfl
    · exact Polynomial.X_ne_zero h'
    · exact hf Polynomial.eval_zero
  rw [Polynomial.eval_mul, Polynomial.eval_X, mul_ne_zero_iff] at ht
  -- the members `(s, t s)`
  obtain ⟨σ, e, u, hu₁, hu₂⟩ :=
    S.exists_member hE (Polynomial.X : Polynomial k) (Polynomial.X * Polynomial.C t)
  have hσ (s : k) : ∃ (ρ : LocalSystemPoint X ((Spec (.of H)).asOver (Spec (.of k))))
      (x : S.Member ρ), Function.Bijective (algebraMap k ρ.toBunPoint.algebra) ∧
        x.pos = algebraMap k _ s ∧ x.neg = algebraMap k _ (t * s) ∧ Nonempty (σ ⟶ ρ) := by
    obtain ⟨ρ, e', x, hx₁, hx₂⟩ := S.exists_member hE s (t * s)
    obtain ⟨m, -⟩ := u.existsUnique_hom hE x
      (f := e'.symm.toAlgHom.comp ((Polynomial.aeval s).comp e.toAlgHom))
      (e'.symm_apply_eq.2 ((congrArg (Polynomial.aeval s) hu₁).trans (by simpa using hx₁.symm)))
      (e'.symm_apply_eq.2 ((congrArg (Polynomial.aeval s) hu₂).trans (by simpa using hx₂.symm)))
    exact ⟨ρ, x, funext e'.symm.commutes ▸ e'.symm.bijective,
      e'.injective (hx₁.trans (e'.commutes s).symm), e'.injective (hx₂.trans (e'.commutes _).symm),
      ⟨m⟩⟩
  obtain ⟨A, x, hA, hx₁, hx₂, ⟨m⟩⟩ := hσ 1
  obtain ⟨ρ, x', hρ, hx₁', hx₂', ⟨m'⟩⟩ := hσ 0
  exact ⟨A, ρ, hA, hfS x hA t ht.1 ht.2 (by rw [hx₁, hx₂, map_one, one_mul, mul_one]), hρ,
    BunPoint.Joined.sameClass ⟨hA, hρ, σ.toBunPoint, e.toMulEquiv.isDomain _,
      .equiv inferInstance e.symm, ⟨m.toBunHom⟩, ⟨m'.toBunHom⟩⟩, x', by rw [hx₁', map_zero],
      by rw [hx₂', mul_zero, map_zero]⟩

end MainEquivalence.SliceBundle
