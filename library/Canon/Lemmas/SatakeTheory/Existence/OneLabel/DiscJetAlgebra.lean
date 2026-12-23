import Canon.Lemmas.LanglandsStatement.Satake.AmbientProjection
import Canon.Lemmas.SatakeTheory.DerivedFoundations.AffineGroups
import Canon.Lemmas.SatakeTheory.Existence.OneLabel.DiscJet
import Mathlib.Algebra.Polynomial.Laurent

/-!
# The coordinate algebra of the jets of changes of coordinate and arcs

The jets of changes of coordinate and arcs of an affine group `Spec H` are the jets of the scheme
`Spec H[T;T⁻¹]`: there is a universal one over the coordinate algebra of these.

## Main definitions

* `SatakeTheory.OneLabel.DiscJet.universal k H m`: the universal jet.

## Main results

* `SatakeTheory.OneLabel.DiscJet.map_universal_bijective`: every jet comes from the universal one by
  one map.
-/

noncomputable section

universe u

namespace SatakeTheory.OneLabel

open AlgebraicGeometry CategoryTheory HopfAlgebra
open scoped LaurentPolynomial

section Truncated

variable (k B : Type u) [CommRing k] [CommRing B] [Algebra k B] (m : ℕ)

/-- The universal point of an affine scheme in truncated polynomials. -/
def universalJet : B →ₐ[k] TruncatedDisc (JetAlgebra k B m) m :=
  AlgHom.ofLinearMap
    { toFun b := TruncatedDisc.ofSeries (PowerSeries.mk (JetAlgebra.coordinate b))
      map_add' a b := TruncatedDisc.ext_coeff fun n hn => by
        simp [TruncatedDisc.coeff_ofSeries hn, JetAlgebra.coordinate_add]
      map_smul' c a := TruncatedDisc.ext_coeff fun n hn => by
        rw [RingHom.id_apply, LinearMap.map_smul_of_tower, TruncatedDisc.coeff_ofSeries hn,
          TruncatedDisc.coeff_ofSeries hn, PowerSeries.coeff_mk, PowerSeries.coeff_mk,
          JetAlgebra.coordinate_smul] }
    (TruncatedDisc.ext_coeff fun n hn => by
      rw [← map_one TruncatedDisc.ofSeries, TruncatedDisc.coeff_ofSeries hn, PowerSeries.coeff_one]
      exact (TruncatedDisc.coeff_ofSeries hn _).trans
        ((PowerSeries.coeff_mk _ _).trans (JetAlgebra.coordinate_one hn)))
    (fun a b => TruncatedDisc.ext_coeff fun n hn => by
      refine ((TruncatedDisc.coeff_ofSeries hn _).trans ?_).trans
        (congrArg (TruncatedDisc.coeff n) (map_mul TruncatedDisc.ofSeries
          (PowerSeries.mk (JetAlgebra.coordinate a)) (PowerSeries.mk (JetAlgebra.coordinate b))))
      rw [TruncatedDisc.coeff_ofSeries hn, PowerSeries.coeff_mk, PowerSeries.coeff_mul,
        JetAlgebra.coordinate_mul a b hn]
      simp only [PowerSeries.coeff_mk])

variable {k B m} {R : Type u} [CommRing R] [Algebra k R]

theorem coeff_universalJet {n : ℕ} (hn : n < m) (b : B) :
    TruncatedDisc.coeff n (universalJet k B m b) = JetAlgebra.coordinate b n :=
  (TruncatedDisc.coeff_ofSeries hn _).trans (PowerSeries.coeff_mk _ _)

/-- Every point in truncated polynomials comes from the universal one by one map. -/
theorem existsUnique_map_comp_universalJet (ψ : B →ₐ[k] TruncatedDisc R m) :
    ∃! φ : JetAlgebra k B m →ₐ[k] R, (TruncatedDisc.map φ).comp (universalJet k B m) = ψ := by
  choose Ψ hΨ using fun b => TruncatedDisc.ofSeries_surjective (ψ b)
  have key : ∀ {n}, n < m → ∀ (f : PowerSeries R) (a : TruncatedDisc R m),
      TruncatedDisc.ofSeries f = a → PowerSeries.coeff n f = TruncatedDisc.coeff n a :=
    fun hn f a h => (TruncatedDisc.coeff_ofSeries hn f).symm.trans (congrArg _ h)
  obtain ⟨φ, hφ⟩ := JetAlgebra.exists_of_truncated (k := k) (m := m) Ψ
    (fun a b n hn => by rw [key hn _ _ (hΨ _), key hn _ _ (hΨ _), key hn _ _ (hΨ _), map_add,
      map_add])
    (fun c a n hn => by rw [key hn _ _ (hΨ _), key hn _ _ (hΨ _), map_smul,
      LinearMap.map_smul_of_tower])
    (fun n hn => by rw [key hn _ _ (hΨ _), key hn _ _ (map_one _), map_one])
    (fun a b n hn => by
      rw [key hn _ _ (hΨ _), key hn _ _ (map_mul _ _ _), hΨ, hΨ, map_mul])
  refine ⟨φ, AlgHom.ext fun b => TruncatedDisc.ext_coeff fun n hn => ?_, fun φ' hφ' =>
    JetAlgebra.algHom_ext fun b n hn => ?_⟩
  · rw [AlgHom.comp_apply, TruncatedDisc.coeff_map _ hn, coeff_universalJet hn, hφ b n hn,
      key hn _ _ (hΨ b)]
  · rw [hφ b n hn, key hn _ _ (hΨ b), ← hφ', AlgHom.comp_apply, TruncatedDisc.coeff_map _ hn,
      coeff_universalJet hn]

end Truncated

namespace DiscJet

variable (k H : Type u) [CommRing k] [CommRing H] [HopfAlgebra k H] (m : ℕ)

/-- The coordinate algebra of the jets. -/
abbrev CoordRing : Type u :=
  JetAlgebra k H[T;T⁻¹] m

/-- The jet of a point of `H[T;T⁻¹]` in truncated polynomials. -/
def ofAlgHom {R : Type u} [CommRing R] [Algebra k R] (ψ : H[T;T⁻¹] →ₐ[k] TruncatedDisc R m) :
    DiscJet k H R m where
  factor := Units.map (ψ : H[T;T⁻¹] →* TruncatedDisc R m) (unitOfInvertible (LaurentPolynomial.T 1))
  arc := Points.ofAlgHom k H (ψ.comp (IsScalarTower.toAlgHom k H _))

theorem ofAlgHom_bijective {R : Type u} [CommRing R] [Algebra k R] :
    Function.Bijective (ofAlgHom k H m (R := R)) := by
  refine ⟨fun ψ ψ' h => AlgHom.coe_ringHom_injective ?_, fun g => ?_⟩
  · refine AddMonoidAlgebra.ringHom_ext' (RingHom.ext fun a => ?_) (MonoidHom.ext_mint ?_)
    · exact congr(($h).arc.val.ofConv a)
    · exact congr(($h).factor.val)
  · let f : H[T;T⁻¹] →+* TruncatedDisc R m :=
      LaurentPolynomial.eval₂ (g.arc.val.ofConv : H →+* TruncatedDisc R m) g.factor
    have hC (a : H) : f (LaurentPolynomial.C a) = g.arc.val.ofConv a :=
      LaurentPolynomial.eval₂_C _ _ a
    refine ⟨{ f with commutes' r := ?_ }, DiscJet.ext (Units.ext ?_)
      (Units.ext (WithConv.ofConv_injective (AlgHom.ext hC)))⟩
    · exact (congrArg f (LaurentPolynomial.algebraMap_apply r)).trans
        ((hC _).trans (g.arc.val.ofConv.commutes r))
    · exact (LaurentPolynomial.eval₂_T _ _ 1).trans (congrArg Units.val (zpow_one g.factor))

variable {k H m} in
theorem map_ofAlgHom {R S : Type u} [CommRing R] [Algebra k R] [CommRing S] [Algebra k S]
    (φ : R →ₐ[k] S) (ψ : H[T;T⁻¹] →ₐ[k] TruncatedDisc R m) :
    map φ (ofAlgHom k H m ψ) = ofAlgHom k H m ((TruncatedDisc.map φ).comp ψ) :=
  rfl

/-- The universal jet. -/
def universal : DiscJet k H (CoordRing k H m) m :=
  ofAlgHom k H m (universalJet k _ m)

/-- **Every jet comes from the universal one by one map.** -/
theorem map_universal_bijective {R : Type u} [CommRing R] [Algebra k R] :
    Function.Bijective fun φ : CoordRing k H m →ₐ[k] R => map φ (universal k H m) :=
  (ofAlgHom_bijective k H m).comp
    (Function.bijective_iff_existsUnique _ |>.2 existsUnique_map_comp_universalJet)

/-- The groups of jets, as a functor. -/
def functor : CommAlgCat.{u} k ⥤ GrpCat.{u} where
  obj R := GrpCat.of (DiscJet k H R m)
  map f := GrpCat.ofHom (map f.hom)
  map_id _ := GrpCat.hom_ext (MonoidHom.ext map_id)
  map_comp f g := GrpCat.hom_ext (MonoidHom.ext (map_comp f.hom g.hom))

/-- The functor of jets is corepresented by the coordinate algebra. -/
def corepresentableBy :
    (functor k H m ⋙ forget GrpCat).CorepresentableBy (CommAlgCat.of k (CoordRing k H m)) where
  homEquiv := ConcreteCategory.homEquiv.trans
    (Equiv.ofBijective _ (map_universal_bijective k H m))
  homEquiv_comp g f := map_comp f.hom g.hom _

end DiscJet

section Smooth

variable (k H : Type u) [Field k] [CommRing H] [HopfAlgebra k H] [Algebra.Smooth k H] (m : ℕ)

theorem smooth_laurentPolynomial : Algebra.Smooth k H[T;T⁻¹] := by
  have : Algebra.Smooth H (Polynomial H) := ⟨inferInstance, inferInstance⟩
  have : Algebra.Smooth k (Polynomial H) := .comp k H _
  have : Algebra.Smooth (Polynomial H) H[T;T⁻¹] :=
    .of_isLocalization_Away (Polynomial.X : Polynomial H)
  have : IsScalarTower k (Polynomial H) H[T;T⁻¹] := .of_algebraMap_eq fun r => by
    rw [LaurentPolynomial.algebraMap_apply, LaurentPolynomial.algebraMap_eq_toLaurent,
      Polynomial.algebraMap_apply, Polynomial.toLaurent_C]
  exact .comp k (Polynomial H) _

theorem DiscJet.smooth_coordRing : Algebra.Smooth k (DiscJet.CoordRing k H m) :=
  have := smooth_laurentPolynomial k H
  JetAlgebra.smooth k _ m

theorem DiscJet.isDomain_coordRing [IsAlgClosed k] [IsDomain H] :
    IsDomain (DiscJet.CoordRing k H m) :=
  have := smooth_laurentPolynomial k H
  JetAlgebra.isDomain_of_smooth k _ m

end Smooth

end SatakeTheory.OneLabel
