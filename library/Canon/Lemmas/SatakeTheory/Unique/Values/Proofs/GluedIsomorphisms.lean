import Canon.Lemmas.SatakeTheory.Unique.Values.GluedObjects
import Canon.Lemmas.SatakeTheory.Unique.Values.Proofs.GluedClasses
import Canon.Lemmas.SatakeTheory.Unique.Values.Proofs.UnitFactors

/-!
# Gluing isomorphisms of crystals over two affine opens of the curve

Let two affine opens cover the curve.  Crystals on the chains of one step that are isomorphic over
both are isomorphic, if the two isomorphisms agree over the intersection after composition with maps
to crystals that are there the second one.

## Main results

* `SatakeTheory.LocalHecke.nonempty_iso_of_chainsIn`: gluing.
-/

universe u

open CategoryTheory AlgebraicGeometry Limits DerivedGeometry InfinityCat LanglandsStatement SSet
  LanglandsSpectral LanglandsTheory
open DerivedGeometry.Prestack hiding deRhamMap
open DerivedGeometry.ClassicalPrestack (deRhamMap restrictPointsLift)
open LanglandsTheory.CrystalPoint (openDeRham)
open LanglandsStatement.FactorisationOperation (identity)

noncomputable section

namespace SatakeTheory.LocalHecke

variable {k H : Type u} [Field k] [CharZero k] [CommRing H] [HopfAlgebra k H]
  [Algebra.FiniteType k H] {X : Over (Spec (CommRingCat.of k))} [IsSmoothProjectiveCurve X.hom]
  (hL : leftFibrations (nerveMap (RootedChainPoint.toBase k H X))) {V V' V₁ V₂ : X.left.Opens}

/-- Classes that are trivial over an open are trivial over a smaller one. -/
theorem pullbackClass_chainsInι_eq_one (h : V' ≤ V)
    {c : SheafClasses (localFibre hL (identity (heckeColour.{u} 0))).deRham}
    (hc : pullbackClass (deRhamMap (chainsInι hL V)) c = 1) :
    pullbackClass (deRhamMap (chainsInι hL V')) c = 1 := by
  let t : (chainsIn hL V').toBasedCategory ⥤ᵇ (chainsIn hL V).toBasedCategory :=
    restrictPointsLift (chainsInι hL V') fun a i => (a.property i).trans fun _ hx => h hx
  have e := pullbackClass_pullbackClass (deRhamMap t) (deRhamMap (chainsInι hL V)) c
  rw [hc, map_one] at e
  exact e.symm

/-- **Gluing isomorphisms over two affine opens of the curve.** -/
theorem nonempty_iso_of_chainsIn (hV : V₁ ⊔ V₂ = ⊤) (h₁ : IsAffineOpen V₁) (h₂ : IsAffineOpen V₂)
    {M N : HoCrystals (localFibre hL (identity (heckeColour.{u} 0)))}
    (i₁ : (hoPullback (chainsInι hL V₁)).obj M ≅ (hoPullback (chainsInι hL V₁)).obj N)
    (i₂ : (hoPullback (chainsInι hL V₂)).obj M ≅ (hoPullback (chainsInι hL V₂)).obj N)
    (h : ∀ L, Nonempty ((hoPullback (chainsInι hL (V₁ ⊓ V₂))).obj L ≅
      (hoPullback (chainsInι hL (V₁ ⊓ V₂))).obj N) → ∀ (f g : M ⟶ L) (b : N ⟶ L),
        (hoPullback (chainsInι hL V₁)).map f = i₁.hom ≫ (hoPullback (chainsInι hL V₁)).map b →
        (hoPullback (chainsInι hL V₂)).map g = i₂.hom ≫ (hoPullback (chainsInι hL V₂)).map b →
          (hoPullback (chainsInι hL (V₁ ⊓ V₂))).map f =
            (hoPullback (chainsInι hL (V₁ ⊓ V₂))).map g) : Nonempty (M ≅ N) := by
  have : IsSeparated (terminal.from X.left) := by
    rw [← terminal.comp_from X.hom]
    infer_instance
  have hpart {V : X.left.Opens} (h : IsAffineOpen V) :=
    exists_isOpenPart (openDeRham V) (isAffineMorphism_openDeRham h).1
      (isAffineMorphism_openDeRham h).2.1 (isAffineMorphism_openDeRham h).2.2
  obtain ⟨q₁, hq₁, hb₁⟩ := hpart h₁
  obtain ⟨q₂, hq₂, hb₂⟩ := hpart h₂
  obtain ⟨q, hq, hb⟩ := hpart (h₁.inf h₂)
  let p := deRhamMap (stepPoint hL)
  have hj₁ := hb₁ p (curveIn_comp hL V₁) (isPullback_curveIn hL V₁)
  have hj₂ := hb₂ p (curveIn_comp hL V₂) (isPullback_curveIn hL V₂)
  have hj := hb p (curveIn_comp hL (V₁ ⊓ V₂)) (isPullback_curveIn hL (V₁ ⊓ V₂))
  have e₁ := pullbackClass_chainsInι_eq_one hL inf_le_left hj₁.pullbackClass_eq_one (V' := V₁ ⊓ V₂)
  have e₂ := pullbackClass_chainsInι_eq_one hL inf_le_right hj₂.pullbackClass_eq_one (V' := V₁ ⊓ V₂)
  have e : q * (q₁ * q₂) = q₁ * q₂ := by
    have := mul_mul_eq_of_inf hb₁ hq₂ (m := q) (m' := 1)
      (hq.pullbackClass_eq_one.trans (map_one _).symm)
    rwa [mul_one, mul_comm] at this
  obtain ⟨R₁, adj₁, _, _, hR₁⟩ := hj₁
  obtain ⟨R₂, adj₂, _, _, hR₂⟩ := hj₂
  obtain ⟨_, _, _, _, _, _, -, _, -⟩ := exists_triangulated_qcohHo (k := k)
  refine nonempty_iso_of_locally adj₁ adj₂ (fun K => isZero_of_chainsIn hL hV h₁ h₂)
    (fun K hK => ?_) i₁ i₂ fun f g b hf hg => ?_
  · refine isZero_of_sheafClass_eq_mul (e := pullbackClass (deRhamMap (chainsInι hL V₂))
      (pullbackClass p q₁)) (N := ((hoPullback (chainsInι hL V₂)).obj K).as.as) ?_ hK
    refine (pullbackClass_sheafClass _ _).symm.trans ((congrArg _ (hR₁ K)).trans ?_)
    exact (map_mul _ _ _).trans (congrArg _ (pullbackClass_sheafClass _ _))
  · let L := R₁.obj ((sheafPullback (deRhamMap (chainsInι hL V₁))).obj
      (R₂.obj ((sheafPullback (deRhamMap (chainsInι hL V₂))).obj N)))
    have hL' : sheafClass L.as.as =
        pullbackClass p q₁ * (pullbackClass p q₂ * sheafClass N.as.as) :=
      (hR₁ _).trans (congrArg _ (hR₂ N))
    refine (hj.bijective_map M (m := sheafClass L.as.as) ?_).1 (h L ?_ f g b hf hg)
    · rw [hL', ← mul_assoc (pullbackClass p q₁), ← map_mul, ← mul_assoc, ← map_mul, e]
    · refine sheafClass_eq_iff.1 ((pullbackClass_sheafClass _ _).symm.trans
        ((congrArg _ hL').trans (Eq.trans ?_ (pullbackClass_sheafClass _ _))))
      rw [map_mul, map_mul, e₁, e₂, one_mul, one_mul]

end SatakeTheory.LocalHecke
