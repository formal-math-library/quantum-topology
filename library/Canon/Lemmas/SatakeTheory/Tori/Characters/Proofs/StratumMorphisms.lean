import Canon.Lemmas.FurtherTheory.InfinityCat.StableReflection
import Canon.Lemmas.SatakeTheory.Tori.Characters.Proofs.Generation

/-!
# Morphisms to sheaves on one stratum

Let a sheaf on the spread prestack `B_{X^J}` be zero on all diagonals smaller than that of an
equivalence relation `r`.  Morphisms to it from sheaves supported on the diagonal of `r` are
morphisms over the tuples of distinct points indexed by the classes of `r`.

## Main results

* `SatakeTheory.Tori.bijective_map_stratum`: the morphisms;
* `SatakeTheory.Tori.isSplitMono_of_stratum`: split monomorphisms.
-/

universe u

open CategoryTheory CategoryTheory.Limits Simplicial Opposite SSet AlgebraicGeometry DerivedGeometry
  InfinityCat LanglandsStatement

noncomputable section

namespace SatakeTheory.Tori

open DerivedGeometry.Prestack DerivedGeometry.ClassicalPrestack LanglandsTheory.Kashiwara

variable {k : Type u} [Field k] [CharZero k] {X : Over (Spec (CommRingCat.of k))} [IsProper X.hom]
  {B : Prestack k} {J : Type u} [Fintype J] {r : Setoid J}
  {V : qcohHo.obj (op (spreadPrestack X B J))}
  (hV : ∀ s : Setoid J, r < s →
    IsZero ((restrictTo (spreadProj X B J ≫ tuplesToPower X J) (cutOut_constantOn s)).obj V))

include hV

/-- A sheaf that is zero on the smaller diagonals restricts to such a sheaf. -/
theorem isZero_restrictTo_spreadDiagonal (s : Setoid (Quotient r)) (hs : ⊥ < s) :
    IsZero ((restrictTo (spreadProj X B (Quotient r) ≫ tuplesToPower X (Quotient r))
      (cutOut_constantOn s)).obj
        ((sheafPullback (spreadDiagonal X B (Quotient.mk r : J → Quotient r))).obj V)) := by
  let c := s.comap (Quotient.mk r : J → Quotient r)
  have hc : r < c := by
    refine lt_of_le_not_ge (fun i j hij => ?_) fun h => hs.not_ge fun a b => ?_
    · rw [Setoid.comap_rel, show Quotient.mk r i = Quotient.mk r j from Quotient.sound hij]
    · exact Quotient.inductionOn₂ a b fun i j hij => Quotient.sound (h hij)
  refine (isZero_sheafPullback_subprestackMap_iff _ _).2 fun y hy n => ?_
  refine (homologyVanishes_sheafPullback_iff _ V y n).2
    ((isZero_sheafPullback_subprestackMap_iff _ V).1 (hV c hc) _ ?_ n)
  obtain ⟨w, hw⟩ := (range_spreadDiagonal B s).symm.subset hy
  let φ : Quotient c → Quotient s := Quotient.lift (Quotient.mk s ∘ Quotient.mk r)
    fun _ _ h => Quotient.sound h
  refine (range_spreadDiagonal B c).subset ⟨(Hom.points (spreadDiagonal X B φ)).app _ w, ?_⟩
  have e : spreadDiagonal X B φ ≫ spreadDiagonal X B (Quotient.mk c) =
      spreadDiagonal X B (Quotient.mk s) ≫ spreadDiagonal X B (Quotient.mk r) :=
    (spreadDiagonal_comp X B (Quotient.mk c) φ).symm.trans
      (spreadDiagonal_comp X B (Quotient.mk r) (Quotient.mk s))
  exact (ConcreteCategory.congr_hom (NatTrans.congr_app (congrArg Hom.points e) (op ⦋0⦌)) w).trans
    ((congrArg ((Hom.points (spreadDiagonal X B (Quotient.mk r))).app (op ⦋0⦌)) hw).trans
      (ConcreteCategory.congr_hom (NatTrans.congr_app (isPullback_dgPointsMap
        (spreadDiagonal X B (Quotient.mk r))).w (op ⦋0⦌)) y))

variable [SmoothOfRelativeDimension 1 X.hom] {A : qcohHo.obj (op (spreadPrestack X B J))}
  (hA : AcyclicOver (spreadProj X B J ≫ tuplesToPower X J) (avoidingOn X J r) A)

include hA

/-- **Morphisms to a sheaf on one stratum** are those over the tuples of distinct points indexed by
the classes. -/
theorem bijective_map_stratum : Function.Bijective fun f : A ⟶ V =>
    (sheafPullback (distinctSpreadInclusion X B (Quotient r) ≫
      spreadDiagonal X B (Quotient.mk r : J → Quotient r))).map f := by
  have := Fintype.ofFinite (Quotient r)
  obtain ⟨_, _, _, _, _, _, -, _, -, -, hψ⟩ := exists_triangulated_qcohHo (k := k)
  obtain ⟨R, -, adj, hR, hR'⟩ := exists_pushforward_distinct_preimage
    (spreadProj X B (Quotient r))
  let Z := (sheafPullback (spreadDiagonal X B (Quotient.mk r : J → Quotient r))).obj V
  have := @isIso_unit_of_eq_zero _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ adj hR hR' _ _ Z
    fun K f hK => eq_zero_of_isZero_distinct X hψ (isZero_restrictTo_spreadDiagonal hV) hK f
  obtain ⟨E, hE, e⟩ := exists_sheafPullback_spreadDiagonal_eq (X := X) B r
  rw [sheafPullback_comp]
  refine (FurtherTheory.bijective_map_of_isIso_unit adj _ _).comp ?_
  rw [e]
  exact (Functor.FullyFaithful.ofFullyFaithful E).homEquiv.bijective.comp
    (hA.bijective_map (cutOut_constantOn r) V)

/-- **A morphism between sheaves supported on a diagonal splits** as soon as it does over the tuples
of distinct points, if its source is zero on the smaller diagonals. -/
theorem isSplitMono_of_stratum
    (hV' : AcyclicOver (spreadProj X B J ≫ tuplesToPower X J) (avoidingOn X J r) V) (f : V ⟶ A)
    [IsSplitMono ((sheafPullback (distinctSpreadInclusion X B (Quotient r) ≫
      spreadDiagonal X B (Quotient.mk r : J → Quotient r))).map f)] : IsSplitMono f := by
  obtain ⟨g, hg⟩ := (bijective_map_stratum hV hA).2 (retraction ((sheafPullback
    (distinctSpreadInclusion X B (Quotient r) ≫ spreadDiagonal X B (Quotient.mk r))).map f))
  refine ⟨⟨g, (bijective_map_stratum hV hV').1 ?_⟩⟩
  simp only [Functor.map_comp]
  exact (congrArg _ hg).trans (IsSplitMono.id _)

end SatakeTheory.Tori

end
