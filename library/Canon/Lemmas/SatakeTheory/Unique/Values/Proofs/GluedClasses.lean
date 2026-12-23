import Canon.Lemmas.SatakeTheory.Unique.Values.Proofs.OpenParts
import Canon.Lemmas.SatakeTheory.Unique.Values.Proofs.TwoCharts

/-!
# Gluing a class over two affine opens of the curve

Let two affine opens cover the curve.  A crystal on the chains of one step that is over both the
product of a given crystal with the pullback of a class of the open is such a product with a class
of the curve, if the two classes agree over the intersection and the automorphisms of the crystal
there extend to all chains.

## Main results

* `SatakeTheory.mul_mul_eq_of_inf`: products with the classes of two affine opens.
* `SatakeTheory.LocalHecke.isZero_of_chainsIn`: crystals are zero when they are over both opens.
* `SatakeTheory.LocalHecke.exists_gluedClass`: gluing.
-/

universe u

open CategoryTheory AlgebraicGeometry Limits Opposite DerivedGeometry DerivedGeometry.Prestack
  InfinityCat LanglandsStatement SSet LanglandsSpectral LanglandsTheory
open DerivedGeometry.ClassicalPrestack (restrictPoints restrictPointsι restrictPointsLift)
open LanglandsTheory.CrystalPoint (openDeRham schemePrestack)
open LanglandsStatement.FactorisationOperation (identity)

noncomputable section

namespace SatakeTheory

variable {k : Type u} [Field k] [CharZero k]

/-- Crystals that restrict to zero on a locus are acyclic over it. -/
theorem acyclicOver_of_isZero_restrictPoints {W : ClassicalPrestack k} {S : Set W.obj}
    (hP : ∀ {a b : W.obj}, (a ⟶ b) → a ∈ S → b ∈ S)
    (hS : ∀ a b, SSet.Edge a b → a ∈ Kashiwara.deRhamSet W S → b ∈ Kashiwara.deRhamSet W S)
    {N : qcohHo.obj (op W.deRham)} (hN : IsZero ((sheafPullback
      (ClassicalPrestack.deRhamMap (restrictPointsι W (· ∈ S) hP))).obj N)) :
    Tori.AcyclicOver (𝟙 W.deRham) S N := by
  obtain ⟨e, he⟩ := exists_iso_deRham_restrictPoints hP hS
  refine (Tori.isZero_sheafPullback_subprestackMap_iff hS N).1 ?_
  rw [(Iso.eq_inv_comp e).2 he, sheafPullback_comp]
  exact Tori.isZero_sheafPullback e.inv hN

section Curve

variable {X : Over (Spec (CommRingCat.of k))} {V₁ V₂ : X.left.Opens}

/-- Products with the classes of two affine opens of a curve depend only on the restriction to their
intersection. -/
theorem mul_mul_eq_of_inf {q₁ q₂ : SheafClasses (schemePrestack X).deRham}
    (h₁ : ∀ {Y Z : Prestack k} (f : Z ⟶ (schemePrestack X).deRham)
      {a : Y ⟶ (schemePrestack (openOver V₁)).deRham} {j : Y ⟶ Z}, a ≫ openDeRham V₁ = j ≫ f →
        IsPullback (Hom.points a) (Hom.points j) (Hom.points (openDeRham V₁)) (Hom.points f) →
          IsOpenPart j (pullbackClass f q₁)) (h₂ : IsOpenPart (openDeRham V₂) q₂)
    {m m' : SheafClasses (schemePrestack X).deRham}
    (e : pullbackClass (openDeRham (V₁ ⊓ V₂)) m = pullbackClass (openDeRham (V₁ ⊓ V₂)) m') :
    q₁ * q₂ * m = q₁ * q₂ * m' := by
  let f : (schemePrestack (openOver V₂)).toBasedCategory ⥤ᵇ (schemePrestack X).toBasedCategory :=
    ClassicalPrestack.ofFunctorMap ((Scheme.schemePoints (CommRingCat.of k)).map (openι V₂))
  let L : ObjectProperty (schemePrestack (openOver V₂)).obj := fun a =>
    (f.obj a).2 ∈ (Scheme.pointsIn X V₁).obj _
  have hL : ∀ {a b : (schemePrestack (openOver V₂)).obj}, (a ⟶ b) → L a → L b := fun φ h =>
    Eq.subst (motive := (· ∈ (Scheme.pointsIn X V₁).obj _)) (f.map φ).2
      ((Scheme.pointsIn X V₁).map (f.map φ).1 h)
  obtain ⟨g₁, w₁, sq₁⟩ := exists_isPullback_restrictPoints V₁ f L hL fun a => Iff.rfl
  obtain ⟨g, w, -⟩ := exists_isPullback_restrictPoints (V₁ ⊓ V₂) f L hL fun a =>
    ⟨fun h => Set.subset_inter h ((CrystalPoint.mem_pointsIn_iff_exists V₂ _).2 ⟨a.2, rfl⟩),
      fun h => h.trans Set.inter_subset_left⟩
  refine h₂.mul_mul_eq (h₁ _ w₁ sq₁) ?_
  have h (c : SheafClasses (schemePrestack X).deRham) : pullbackClass
      (ClassicalPrestack.deRhamMap (restrictPointsι _ L hL) ≫ openDeRham V₂) c =
        pullbackClass g (pullbackClass (openDeRham (V₁ ⊓ V₂)) c) :=
    (congrArg (pullbackClass · c) w.symm).trans (pullbackClass_pullbackClass _ _ _).symm
  rw [h, h, e]

end Curve

namespace LocalHecke

variable {H : Type u} [CommRing H] [HopfAlgebra k H] [Algebra.FiniteType k H]
  {X : Over (Spec (CommRingCat.of k))} [IsSmoothProjectiveCurve X.hom]
  (hL : leftFibrations (nerveMap (RootedChainPoint.toBase k H X))) {V₁ V₂ : X.left.Opens}

/-- Crystals on chains that vanish over two affine opens that cover the curve are zero. -/
theorem isZero_of_chainsIn (hV : V₁ ⊔ V₂ = ⊤) (h₁ : IsAffineOpen V₁) (h₂ : IsAffineOpen V₂)
    {K : HoCrystals (localFibre hL (identity (heckeColour.{u} 0)))}
    (hK₁ : IsZero ((hoPullback (chainsInι hL V₁)).obj K))
    (hK₂ : IsZero ((hoPullback (chainsInι hL V₂)).obj K)) : IsZero K := by
  obtain ⟨hc₁, -⟩ := exists_cutOut_liesIn hL h₁
  obtain ⟨hc₂, -⟩ := exists_cutOut_liesIn hL h₂
  have hK : Tori.AcyclicOver (𝟙 _) {a | liesIn hL V₁ a} K :=
    acyclicOver_of_isZero_restrictPoints (liesIn_of_hom hL V₁) hc₁.deRhamSet_open_closed hK₁
  exact isZero_of_acyclicOver hc₂ (fun y hy => hK y (liesIn_of_mem_closedLocus hL hV hy))
    (acyclicOver_of_isZero_restrictPoints (liesIn_of_hom hL V₂) hc₂.deRhamSet_open_closed hK₂)

/-- **Gluing a class over two affine opens of the curve.** -/
theorem exists_gluedClass (hV : V₁ ⊔ V₂ = ⊤) (h₁ : IsAffineOpen V₁) (h₂ : IsAffineOpen V₂)
    {M N : HoCrystals (localFibre hL (identity (heckeColour.{u} 0)))}
    {c₁ : SheafClasses (CrystalPoint.schemePrestack (openOver V₁)).deRham}
    {c₂ : SheafClasses (CrystalPoint.schemePrestack (openOver V₂)).deRham}
    (hc₁ : sheafClass ((hoPullback (chainsInι hL V₁)).obj M).as.as =
      pullbackClass (curveIn hL V₁) c₁ * sheafClass ((hoPullback (chainsInι hL V₁)).obj N).as.as)
    (hc₂ : sheafClass ((hoPullback (chainsInι hL V₂)).obj M).as.as =
      pullbackClass (curveIn hL V₂) c₂ * sheafClass ((hoPullback (chainsInι hL V₂)).obj N).as.as)
    (hc : ∃ c, pullbackClass (openDeRham V₁) c = c₁ ∧ ∃ c', pullbackClass (openDeRham V₂) c' = c₂ ∧
      pullbackClass (openDeRham (V₁ ⊓ V₂)) c = pullbackClass (openDeRham (V₁ ⊓ V₂)) c')
    (haut : ∀ a : (hoPullback (chainsInι hL (V₁ ⊓ V₂))).obj M ≅
      (hoPullback (chainsInι hL (V₁ ⊓ V₂))).obj M,
        ∃ b : M ≅ M, (hoPullback (chainsInι hL (V₁ ⊓ V₂))).mapIso b = a) :
    ∃ c, pullbackClass (openDeRham V₁) c = c₁ ∧ pullbackClass (openDeRham V₂) c = c₂ ∧
      sheafClass M.as.as = pullbackClass (ClassicalPrestack.deRhamMap (stepPoint hL)) c *
        sheafClass N.as.as := by
  have : IsSeparated (terminal.from X.left) := by
    rw [← terminal.comp_from X.hom]
    infer_instance
  have hpart {V : X.left.Opens} (h : IsAffineOpen V) :=
    exists_isOpenPart (openDeRham V) (isAffineMorphism_openDeRham h).1
      (isAffineMorphism_openDeRham h).2.1 (isAffineMorphism_openDeRham h).2.2
  obtain ⟨q₁, hq₁, hb₁⟩ := hpart h₁
  obtain ⟨q₂, hq₂, hb₂⟩ := hpart h₂
  obtain ⟨q, hq, hb⟩ := hpart (h₁.inf h₂)
  obtain ⟨c, rfl, c', rfl, e⟩ := hc
  let f := ClassicalPrestack.deRhamMap (stepPoint hL)
  have key (V : X.left.Opens) (c : SheafClasses (schemePrestack X).deRham) (N : HoCrystals _) :
      pullbackClass (ClassicalPrestack.deRhamMap (chainsInι hL V))
        (pullbackClass f c * sheafClass N.as.as) = pullbackClass (curveIn hL V)
          (pullbackClass (openDeRham V) c) *
            sheafClass ((hoPullback (chainsInι hL V)).obj N).as.as := by
    rw [map_mul, pullbackClass_pullbackClass, pullbackClass_pullbackClass, curveIn_comp]
    exact congrArg _ (pullbackClass_sheafClass _ _)
  refine exists_gluedClass_of_parts hq₁ hq₂ f (curveIn_comp hL V₁).symm (curveIn_comp hL V₂).symm
    (hb₁ f (curveIn_comp hL V₁) (isPullback_curveIn hL V₁))
    (hb₂ f (curveIn_comp hL V₂) (isPullback_curveIn hL V₂))
    (hb f (curveIn_comp hL _) (isPullback_curveIn hL (V₁ ⊓ V₂))) ?_
    (t₁ := ClassicalPrestack.deRhamMap (restrictPointsLift (chainsInι hL (V₁ ⊓ V₂)) fun a i => ?_))
    (t₂ := ClassicalPrestack.deRhamMap (restrictPointsLift (chainsInι hL (V₁ ⊓ V₂)) fun a i => ?_))
    rfl rfl (fun K => isZero_of_chainsIn hL hV h₁ h₂)
    ((pullbackClass_sheafClass _ _).trans (hc₁.trans (key V₁ c N).symm))
    ((pullbackClass_sheafClass _ _).trans (hc₂.trans (key V₂ c' N).symm))
    (mul_mul_eq_of_inf hb₁ hq₂ e) haut
  · have := mul_mul_eq_of_inf hb₁ hq₂ (m := q) (m' := 1)
      (hq.pullbackClass_eq_one.trans (map_one _).symm)
    rwa [mul_one, mul_comm] at this
  · exact (a.property i).trans fun _ h => h.1
  · exact (a.property i).trans fun _ h => h.2

end LocalHecke

end SatakeTheory
