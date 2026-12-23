import Canon.Lemmas.ClassicalLanglands.Schubert.Bridge.Radical
import Canon.Lemmas.MainEquivalence.CurveClasses.InducedDegrees
import Canon.Lemmas.MainEquivalence.Regular.BorelAttractor
import Canon.Lemmas.SatakeTheory.Parabolic.LeviPinning

/-!
# Degrees along homomorphisms

Let a homomorphism of split reductive groups map a maximal torus to a maximal torus, and let the
positive roots of the second group restrict to positive roots of the first one. Then it maps
positive unipotent elements to such elements, and the degrees of a bundle to those of the induced
bundle.

## Main results

* `HopfAlgebra.CellDatum.comap_mem_rootSubgroup`: the images of positive unipotent elements.
* `SatakeTheory.MainEquivalence.IsDegree.of_mapOver`: isomorphic bundles have equal degrees.
* `SatakeTheory.MainEquivalence.IsDegree.along`: **the degrees of an induced bundle.**
-/

noncomputable section

universe u

open CategoryTheory MonoidalCategory AlgebraicGeometry HopfAlgebra ClassicalLanglands
  LanglandsSpectral Opposite PositiveGradedBialgebra SatakeTheory.Parabolic
open LanglandsStatement (hopfGroup)

namespace HopfAlgebra.CellDatum

variable {k H H' R : Type u} [Field k] [CommRing H] [HopfAlgebra k H] [CommRing H']
  [HopfAlgebra k H'] [CommRing R] [Algebra k R] {φ : H →ₐc[k] H'}

section Torus

variable {ι ι' Λ Λ' Y Y' : Type*} [AddCommGroup Λ] [AddCommGroup Λ'] [AddCommGroup Y]
  [AddCommGroup Y'] {D : CellDatum k H ι Λ Y} {D' : CellDatum k H' ι' Λ' Y'} {f : Λ →+ Λ'}

/-- The images of the points of a torus that is mapped to a torus. -/
theorem comap_tor (hf : ∀ a, D'.torus (φ a) = AddMonoidAlgebra.mapDomainBialgHom k f (D.torus a))
    (c : Multiplicative Λ' →* R) :
    Points.comap φ (D'.tor c) = D.tor (c.comp (AddMonoidHom.toMultiplicative f)) := by
  refine Points.toAlgHom_injective (AlgHom.ext fun a => ?_)
  have h : (AddMonoidAlgebra.lift k R Λ' c).comp (AddMonoidAlgebra.mapDomainBialgHom k f :
      AddMonoidAlgebra k Λ →ₐ[k] AddMonoidAlgebra k Λ') =
        AddMonoidAlgebra.lift k R Λ (c.comp (AddMonoidHom.toMultiplicative f)) :=
    algHom_ext_single fun χ => by simp
  have h₁ := DFunLike.congr_fun (Points.toAlgHom_ofAlgHom
    ((AddMonoidAlgebra.lift k R Λ' c).comp (D'.torus : H' →ₐ[k] AddMonoidAlgebra k Λ'))) (φ a)
  have h₂ := DFunLike.congr_fun (Points.toAlgHom_ofAlgHom
    ((AddMonoidAlgebra.lift k R Λ (c.comp (AddMonoidHom.toMultiplicative f))).comp
      (D.torus : H →ₐ[k] AddMonoidAlgebra k Λ))) a
  exact h₁.trans ((congrArg (AddMonoidAlgebra.lift k R Λ' c) (hf a)).trans
    ((DFunLike.congr_fun h (D.torus a)).trans h₂.symm))

end Torus

variable [CharZero k] [IsAlgClosed k] [Algebra.FiniteType k H] {ι : Type*} {Λ Y : Type u} [Finite ι]
  [AddCommGroup Λ] [Module.Free ℤ Λ] [AddCommGroup Y] {ι' Λ' Y' : Type*} [Finite ι']
  [AddCommGroup Λ'] [AddCommGroup Y'] {D : CellDatum k H ι Λ Y} {D' : CellDatum k H' ι' Λ' Y'}
  {f : Λ →+ Λ'} {b : D.P.Base} {b' : D'.P.Base}

/-- **The images of positive unipotent elements** under a homomorphism that maps a torus to a torus,
if positive roots restrict to positive roots. -/
theorem comap_mem_rootSubgroup (F : RootDecomposition D.torus D.P)
    (hb : ∀ i, i ∈ D.lpos ↔ b.IsPos i)
    (hf : ∀ a, D'.torus (φ a) = AddMonoidAlgebra.mapDomainBialgHom k f (D.torus a))
    (hr : ∀ i, b.IsPos i → ∃ j, b'.IsPos j ∧ D'.P.root j = f (D.P.root i)) {u : Points k H' R}
    (hu : u ∈ D'.rootSubgroup {i | b'.IsPos i}) :
    Points.comap φ u ∈ D.rootSubgroup {i | b.IsPos i} := by
  have := Fintype.ofFinite ι'
  let l := D'.level b'
  have hl' {i : ι'} (hi : b'.IsPos i) : 0 < l (D'.P.root i) := by
    rw [D'.level_root]
    exact mul_pos two_pos hi
  have hl (i : ι) : b.IsPos i ↔ 0 < (l.comp f) (D.P.root i) := by
    refine ⟨fun hi => ?_, fun hi => by_contra fun h => ?_⟩
    · obtain ⟨j, hj, h⟩ := hr i hi
      exact (hl' hj).trans_eq (congrArg l h)
    · obtain ⟨j, hj, h⟩ := hr _ ((RootPairing.Base.IsPos.or_neg b i).resolve_left h)
      have h0 := (hl' hj).trans_eq (congrArg l h)
      rw [RootPairing.indexNeg_neg, RootPairing.root_reflectionPerm,
        RootPairing.reflection_apply_self, map_neg, map_neg] at h0
      exact lt_asymm hi (neg_pos.1 h0)
  suffices D'.rootSubgroup {i | b'.IsPos i} ≤
    (D.rootSubgroup {i | b.IsPos i}).comap (Points.comap φ) from this hu
  refine (Subgroup.closure_le _).2 ?_
  rintro _ ⟨i, hi, r, rfl⟩
  let p : Points k H' (Polynomial R) :=
    D'.x i (Polynomial.X ^ (l (D'.P.root i)).toNat * Polynomial.C r)
  have hp : pointsMap k H ((Polynomial.toLaurentAlg (R := R)).restrictScalars k)
      (Points.comap φ p) = orbit (innerAction D.torus) (l.comp f) (Points.comap φ (D'.x i r)) := by
    have h : pointsMap k H' ((Polynomial.toLaurentAlg (R := R)).restrictScalars k) p =
        D'.tor (SatakeTheory.Parabolic.cocharacterPoint l R) * pointsMap k H'
          (IsScalarTower.toAlgHom k R (LaurentPolynomial R)) (D'.x i r) *
            (D'.tor (SatakeTheory.Parabolic.cocharacterPoint l R))⁻¹ := by
      rw [D'.map_x, D'.map_x, D'.tor_x]
      refine congrArg (D'.x i) ?_
      change Polynomial.toLaurent _ = LaurentPolynomial.T (l (D'.P.root i)) * LaurentPolynomial.C r
      rw [map_mul, Polynomial.toLaurent_X_pow, Polynomial.toLaurent_C,
        Int.toNat_of_nonneg (hl' hi).le]
    refine (congrArg (Points.comap φ) h).trans ?_
    rw [map_mul, map_mul, map_inv, comap_tor hf]
    rfl
  obtain ⟨m, hm, hm'⟩ := exists_subgroupPoints_eq_of_orbit (innerAction D.torus) (l.comp f) hp
  have h1 : contract (innerAction D.torus) (l.comp f) 0 m = 1 := by
    refine subgroupPoints_injective _ (hm'.trans ?_)
    have h : pointsMap k H' ((Polynomial.aeval (0 : R)).restrictScalars k) p = 1 := by
      rw [D'.map_x, ← D'.x_zero (R := R) i]
      have := hl' hi
      simp [zero_pow (M₀ := R) (n := (l (D'.P.root i)).toNat) (by omega)]
    refine (congrArg (Points.comap φ) h).trans ?_
    rw [map_one, map_one]
  obtain ⟨a, ha⟩ := D.exists_pos_eq F rfl b hb (g := Points.comap φ (D'.x i r)) fun a ha =>
    hm ▸ (forall_unipotentIdeal_iff _ _ m).2 h1 a (unipotentIdeal_eq_radicalIdeal F hl ▸ ha)
  change Points.comap φ (D'.x i r) ∈ D.rootSubgroup _
  rw [ha]
  refine Subgroup.list_prod_mem _ fun g hg => ?_
  obtain ⟨j, hj, rfl⟩ := List.mem_map.1 hg
  exact D.x_mem_rootSubgroup ((hb j).1 hj) _

end HopfAlgebra.CellDatum

namespace SatakeTheory.MainEquivalence

variable {k : Type u} [Field k] [IsAlgClosed k] {X : Over (Spec (CommRingCat.of k))}
  [IsSmoothProjectiveCurve X.hom] {H : Type u} [CommRing H] [HopfAlgebra k H]

/-- **Isomorphic bundles** have equal degrees. -/
theorem IsDegree.of_mapOver
    {T T' : SchemeTorsor (hopfGroup k H) (X ⊗ (algSpec (.of k)).obj (op (.of k k)))}
    {ι Λ Y : Type*} [AddCommGroup Λ] [AddCommGroup Y] {D : CellDatum k H ι Λ Y} {b : D.P.Base}
    {d : Λ →+ ℤ} (h : IsDegree b T' d) (m : SchemeTorsor.MapOver (𝟙 _) T' T) : IsDegree b T d := by
  let w : TorsorMapAlong (.id k H) T' T :=
    { hom := m.hom
      hom_proj := m.isPullback.w.trans (Category.comp_id _)
      act_hom := by
        have h : algHomEquivSpec ((BialgHom.id k H : H →ₐc[k] H) : H →ₐ[k] H) = 𝟙 _ :=
          algHomEquivSpec_id
        rw [h, Category.comp_id]
        exact m.act_hom }
  obtain ⟨s, β, hβ, h⟩ := h
  refine ⟨s.along w, β, hβ, fun ht => ?_⟩
  obtain ⟨r, hr⟩ := h ht
  exact ⟨r.along w, hr.along w⟩

variable [CharZero k] [Algebra.FiniteType k H] {H' : Type u} [CommRing H'] [HopfAlgebra k H']
  {φ : H →ₐc[k] H'}
  {T : SchemeTorsor (hopfGroup k H) (X ⊗ (algSpec (.of k)).obj (op (.of k k)))}
  {T' : SchemeTorsor (hopfGroup k H') (X ⊗ (algSpec (.of k)).obj (op (.of k k)))}
  {ι : Type*} {Λ Y : Type u} [Finite ι] [AddCommGroup Λ] [Module.Free ℤ Λ] [AddCommGroup Y]
  {ι' Λ' Y' : Type*} [Finite ι'] [AddCommGroup Λ'] [AddCommGroup Y'] {D : CellDatum k H ι Λ Y}
  {D' : CellDatum k H' ι' Λ' Y'} {f : Λ →+ Λ'} {b : D.P.Base} {b' : D'.P.Base} {d : Λ' →+ ℤ}

/-- **The degrees of an induced bundle**, if a torus is mapped to a torus and positive roots
restrict to positive roots. -/
theorem IsDegree.along (F : RootDecomposition D.torus D.P) (hb : ∀ i, i ∈ D.lpos ↔ b.IsPos i)
    (hf : ∀ a, D'.torus (φ a) = AddMonoidAlgebra.mapDomainBialgHom k f (D.torus a))
    (hr : ∀ i, b.IsPos i → ∃ j, b'.IsPos j ∧ D'.P.root j = f (D.P.root i)) (h : IsDegree b' T' d)
    (w : TorsorMapAlong φ T' T) : IsDegree b T (d.comp f) := by
  obtain ⟨s, β, rfl, h⟩ := h
  let β' : D.BorelForm (FunctionField X) b :=
    { unipotent x := Points.comap φ (β.unipotent x)
      torus x := (β.torus x).comp (AddMonoidHom.toMultiplicative f)
      unipotent_mem x := CellDatum.comap_mem_rootSubgroup F hb hf hr (β.unipotent_mem x)
      finite_unipotent := β.finite_unipotent.subset fun x hx h => hx (by simp [h])
      finite_torus := β.finite_torus.subset fun x hx h => hx (by simp [h]) }
  refine ⟨s.along w, β', rfl, fun {x t} ht => ?_⟩
  obtain ⟨r, hr⟩ := h ht
  have hβ : β'.point (FunctionField.place x) =
      Points.comap φ (β.point (FunctionField.place x)) := by
    rw [CellDatum.BorelForm.point, CellDatum.BorelForm.point, map_mul, CellDatum.comap_tor hf]
  refine ⟨r.along w, ?_⟩
  rw [hβ]
  have := hr.along w
  rwa [map_inv] at this

end SatakeTheory.MainEquivalence

end
