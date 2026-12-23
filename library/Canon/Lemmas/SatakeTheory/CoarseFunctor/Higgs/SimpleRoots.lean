import Canon.LanglandsStatement.LocalSystem.NilpotentSupport
import Canon.Lemmas.ClassicalLanglands.ReductiveGroup.Borel.Normalizer
import Canon.Lemmas.RingTheory.LaurentSubspace
import Canon.Lemmas.SatakeTheory.CoarseFunctor.Higgs.LimitSubspace
import Canon.Lemmas.SatakeTheory.PrincipalCentralizer.Isotropic
import Canon.Lemmas.StatementNotions.HopfHomomorphism
import Canon.RepresentationTheory.GeometricLanglands.AffineFlag

/-!
# Forms on a loop algebra that vanish on a large parabolic subgroup

A linear form on the loops of a reductive Lie algebra that vanishes on the Iwahori subalgebra, and
on a translate of the loops of a parabolic subalgebra which is not a Borel subalgebra, vanishes on
the root vectors of the negative of some simple root.  If not, the constant terms of the translate
would form an isotropic subspace, for the form on the brackets, that is larger than a Borel
subalgebra.

## Main results

* `HopfAlgebra.RootDecomposition.isSolvable_points_of_finrank_le`: the parabolic subgroups with the
  dimension of a Borel subgroup.
* `SatakeTheory.CoarseFunctor.exists_simpleRoot_forall_eq_zero`: the vanishing on a simple root.
-/

noncomputable section

universe u v

open CurveTorsor HopfAlgebra Module
open scoped PowerSeries LaurentSeries

attribute [local instance 100] LieRing.ofAssociativeRing

variable {k : Type u} [Field k] [IsAlgClosed k] [CharZero k] {H : Type u} [CommRing H]
  [HopfAlgebra k H] [Algebra.FiniteType k H] [ConnectedSpace (PrimeSpectrum H)] {X : Type u}
  [AddCommGroup X] [Module.Free ℤ X] [Module.Finite ℤ X] {H' : Type u} [CommRing H']
  [HopfAlgebra k H'] {π : H →ₐc[k] H'}

/-- A parabolic subgroup with the dimension of a Borel subgroup has solvable points. -/
theorem HopfAlgebra.RootDecomposition.isSolvable_points_of_finrank_le
    {φ : H →ₐc[k] AddMonoidAlgebra k X} {ι : Type v} [Finite ι] {Y : Type u} [AddCommGroup Y]
    {R : RootDatum ι X Y} [R.IsReduced] (F : RootDecomposition φ R) (b : R.Base)
    (hπ : IsParabolic π)
    (h : ∀ s : Submodule k (PointDerivation k H),
      (∀ ξ ∈ s, ∀ a, π a = 0 → PointDerivation.toForm k H ξ a = 0) →
        finrank k s ≤ finrank k (F.borelSubalgebra b).toSubmodule) :
    Group.IsSolvable (Points k H' k) := by
  obtain ⟨hsurj, J, hJ, hle⟩ := hπ
  have := hJ.prop.1.1
  obtain ⟨g, b', hb'⟩ := F.exists_idealLie_eq hJ
  let F' := F.comp (pointConjugationEquiv g)
  have hmem (x : Points k H' k) : Points.comap k π k x ∈ pointsOn k (F'.borelIdeal b') := by
    refine F'.mem_pointsOn_borelIdeal b' fun ξ hξ ↦ ?_
    have hker : ∀ ζ ∈ F'.borelSubalgebra b', ∀ a, π a = 0 → PointDerivation.toForm k H ζ a = 0 := by
      rw [← hb']
      exact fun ζ hζ a ha ↦ hζ a (hle (RingHom.mem_ker.2 ha))
    have h0 := h ((F'.borelSubalgebra b').toSubmodule ⊔
      Submodule.span k {PointDerivation.adjoint (Points.comap k π k x).val.ofConv ξ}) (by
        intro ζ hζ a ha
        obtain ⟨y, hy, z, hz, rfl⟩ := Submodule.mem_sup.1 hζ
        obtain ⟨c, rfl⟩ := Submodule.mem_span_singleton.1 hz
        have h1 := hker ξ hξ _ ((StatementNotions.apply_pointConjugation π x.val.ofConv a).trans
          (by rw [ha, map_zero]))
        rw [map_add, map_smul, LinearMap.add_apply, LinearMap.smul_apply, hker y hy a ha,
          PointDerivation.adjoint_apply]
        exact (congrArg (0 + c • ·) h1).trans (by rw [smul_zero, add_zero]))
    have h1 := F.two_mul_finrank_borelSubalgebra b
    have h2 := F'.two_mul_finrank_borelSubalgebra b'
    exact (Submodule.eq_of_le_of_finrank_le le_sup_left (by omega)).ge
      (Submodule.mem_sup_right (Submodule.mem_span_singleton_self _))
  have := F'.isSolvable_pointsOn_borelIdeal b'
  refine Group.isSolvable_of_isSolvable_injective
    (f := (Points.comap k π k).codRestrict _ hmem) fun x y h ↦
      Units.ext (WithConv.ext (AlgHom.ext fun a ↦ ?_))
  obtain ⟨a, rfl⟩ := hsurj a
  exact congrArg (fun z : Points k H k ↦ z.val.ofConv a) (congrArg Subtype.val h)

namespace SatakeTheory.CoarseFunctor

variable (P : BorelTorus k H X) (hH : IsReductive k H) (hπ : IsParabolic π)
  (hπ' : ¬ Group.IsSolvable (Points k H' k)) {F : Type u} [Field F] [Algebra k F] [IsAlgClosed F]

include hH hπ hπ'

/-- The vanishing on a simple root, for a ring `A` of loops with constant terms in place of the
power series. -/
theorem exists_simpleRoot_apply_extend_eq_zero {A : Type u} [CommRing A] [Algebra k A] {K : Type u}
    [Field K] [Algebra k K] {α : F →ₐ[k] A} {β : A →ₐ[k] K} {ε : A →+* F}
    (hε : ∀ c, ε (α c) = c)
    (hlim : ∀ {n : ℕ} (V : Submodule K (Fin n → K)), ∃ L : Submodule F (Fin n → F),
      finrank K V ≤ finrank F L ∧
        ∀ c ∈ L, ∃ v : Fin n → A, (fun i ↦ β (v i)) ∈ V ∧ ∀ i, ε (v i) = c i)
    {R : tangentSpace k H K →+ F} (hR : ∀ (c : F) v, R (β (α c) • v) = c * R v)
    (hI : ∀ v : tangentSpace k H A, (∀ a ∈ P.borel, ε (v.1 a) = 0) →
      R (tangentBaseChange β v) = 0) (g : Points k H K)
    (hg : ∀ (w : tangentSpace k H K) (v : tangentSpace k H' K), (∀ a, w.1 a = v.1 (π a)) →
      R (tangentAdjoint g w) = 0) :
    ∃ χ ∈ P.simpleRoots, ∀ e ∈ P.weightSpace (-χ),
      R (extensionTangent k H K (extend K e)) = 0 := by
  obtain ⟨ι, _, D, -, _, ⟨E⟩⟩ := hH.exists_rootDecomposition P.torus_surjective
    fun ξ hξ ↦ hH.mem_range_torusLieHom_of_forall_lie_eq_zero P.torus_surjective
      P.isMaximalTorus hξ
  obtain ⟨b, hb⟩ := E.exists_base_borel_eq
  by_contra! hsimple
  rw [E.simpleRoots_eq hb] at hsimple
  have := charZero_of_injective_algebraMap (algebraMap k F).injective
  have := connectedSpace_tensorProduct k H F
  have hborel : ∀ ξ ∈ E.borelSubalgebra b, constantForm hR (extend F ξ) = 0 := fun ξ hξ ↦
    hI _ fun a ha ↦ by
      refine (congrArg (fun c ↦ ε (α c)) (toForm_extend F ξ a)).trans ?_
      rw [(E.mem_borelSubalgebra_iff_forall_borelIdeal b).1 hξ a (hb ▸ ha), map_zero, map_zero,
        map_zero]
  have h₀ : ∀ x ∈ (E.extension F).borelSubalgebra b, constantForm hR x = 0 := by
    refine (sup_le ?_ (Submodule.span_le.2 ?_) :
      LinearMap.range (torusLieHom (extensionTorus F P.torus)) ⊔
        (E.extension F).rootSpan {i | b.IsPos i} ≤ LinearMap.ker (constantForm hR))
    · rintro _ ⟨l, rfl⟩
      refine (Submodule.span_le.2 ?_ : _ ≤ (LinearMap.ker (constantForm hR)).comap
        (torusLieHom (extensionTorus F P.torus))) (mem_span_range_comp (k := k) F l)
      rintro _ ⟨m, rfl⟩
      refine (congrArg (constantForm hR) (torusLie_extensionTorus F P.torus m)).trans ?_
      exact hborel _ (E.torusLie_mem_borelSubalgebra b m)
    · rintro _ ⟨i, hi, rfl⟩
      exact hborel _ ((E.rootVec_mem_borelSubalgebra_iff b).2 hi)
  have h₁ (i : ι) (hi : i ∈ b.support) :
      constantForm hR ((E.extension F).rootVec (D.reflectionPerm i i)) ≠ 0 := fun h0 ↦ by
    obtain ⟨e, he, hRe⟩ := hsimple (D.root i) ⟨i, hi, rfl⟩
    refine hRe ((constantForm_extend hR e).symm.trans ?_)
    obtain ⟨c, rfl⟩ := Submodule.mem_span_singleton.1 (E.mem_span_rootVec
      (i := D.reflectionPerm i i) fun l ↦ by
        rw [P.mem_weightSpace_iff_forall_lie.1 he l, D.root_reflectionPerm,
          D.reflection_apply_self])
    rw [extend_smul, map_smul]
    exact (congrArg (algebraMap k F c • ·) h0).trans (smul_zero _)
  obtain ⟨L, hL, hL'⟩ := exists_submodule_constantForm_lie hR hε
    (fun v hv ↦ hI v fun a _ ↦ hv a) hlim (V := translatedLie π g) (by
      rintro x ⟨w, v, h, h'⟩
      rw [h']
      exact hg w v h)
  have h1 := finrank_le_of_forall_lie_eq_zero (E.extension F) h₀ h₁ hL'
  have h2 := (E.extension F).two_mul_finrank_borelSubalgebra b
  have h3 := E.two_mul_finrank_borelSubalgebra b
  refine hπ' (E.isSolvable_points_of_finrank_le b hπ fun s hs ↦ ?_)
  have h4 := finrank_le_finrank_translatedLie hπ.1 g hs
  omega

/-- **Forms on a loop algebra that vanish on a large parabolic subgroup**: a form that vanishes on
the Iwahori subalgebra, and on a translate of the loops of a parabolic subgroup which is not a Borel
subgroup, vanishes on the root vectors of the negative of some simple root. -/
theorem exists_simpleRoot_forall_eq_zero {R : tangentSpace k H F⸨X⸩ →+ F}
    (hR : ∀ (c : F) v, R (algebraMap F F⸨X⸩ c • v) = c * R v)
    (hI : ∀ v : tangentSpace k H F⟦X⟧, (∀ a ∈ P.borel, PowerSeries.constantCoeff (v.1 a) = 0) →
      R (tangentBaseChange (LaurentSeries.ofPowerSeriesAlgHom k F) v) = 0)
    (g : Points k H F⸨X⸩)
    (hg : ∀ (w : tangentSpace k H F⸨X⸩) (v : tangentSpace k H' F⸨X⸩), (∀ a, w.1 a = v.1 (π a)) →
      R (tangentAdjoint g w) = 0) :
    ∃ α ∈ P.simpleRoots, ∀ v : tangentSpace k H F⸨X⸩, ∀ e ∈ P.weightSpace (-α),
      (∀ a, v.1 a = algebraMap k F⸨X⸩ (PointDerivation.toForm k H e a)) → R v = 0 := by
  obtain ⟨α, hα, h⟩ := exists_simpleRoot_apply_extend_eq_zero P hH hπ hπ'
    (α := Algebra.algHom k F F⟦X⟧) (β := LaurentSeries.ofPowerSeriesAlgHom k F)
    (ε := PowerSeries.constantCoeff) (fun c ↦ PowerSeries.constantCoeff_C c)
    LaurentSeries.exists_submodule_constantCoeff hR hI g hg
  refine ⟨α, hα, fun v e he hv ↦ (congrArg R (Subtype.ext (DFunLike.ext _ _ fun a ↦ ?_))).trans
    (h e he)⟩
  exact (hv a).trans (toForm_extend F⸨X⸩ e a).symm

end SatakeTheory.CoarseFunctor
