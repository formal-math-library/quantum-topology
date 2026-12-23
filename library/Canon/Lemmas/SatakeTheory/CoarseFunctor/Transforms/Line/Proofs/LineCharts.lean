import Canon.Lemmas.SatakeTheory.CoarseFunctor.Transforms.Line.Charts
import Canon.Lemmas.SatakeTheory.CoarseFunctor.Transforms.Line.Proofs.AffineImages
import Canon.Lemmas.SatakeTheory.CoarseFunctor.Transforms.Line.Proofs.OpenParts

/-!
# Charts of products with the projective line

Let a crystal on a product with the projective line vanish at a rational point of the line.  Over a
smooth point of the other factor it vanishes at infinity, in terms of two charts.

## Main definitions and results

* `SatakeTheory.Transforms.VanishesAt`: crystals that vanish at a rational point.
* `SatakeTheory.Transforms.IsLineChart`: products of points with affine lines.
* `SatakeTheory.Transforms.isProduct_polynomial`: products of affine schemes with the affine line.
* `SatakeTheory.Transforms.VanishesAt.exists_vanishesAtInfinity`: the charts.
-/

noncomputable section

universe u

open CategoryTheory Limits Opposite DerivedGeometry DerivedGeometry.ClassicalPrestack
open AlgebraicGeometry (Spec projectiveLine IsOpenImmersion IsClosedImmersion IsAffineHom algSpec)

namespace SatakeTheory.Transforms

variable {k : Type u} [Field k] {E X : ClassicalPrestack k}

/-- The product of a point with an affine line in the projective line. -/
structure IsLineChart (s : E.toBasedCategory ⥤ᵇ X.toBasedCategory)
    (t : E.toBasedCategory ⥤ᵇ (schemePoints (projectiveLine k)).toBasedCategory) (w : X.obj)
    (j : affineLine k ⟶ projectiveLine k)
    (F : (affinePoints (.of k (Polynomial (X.p.obj w)))).toBasedCategory ⥤ᵇ E.toBasedCategory) :
    Prop where
  comp_fst : F.comp s = (affineMap (CommAlgCat.ofHom (IsScalarTower.toAlgHom k (X.p.obj w)
    (Polynomial (X.p.obj w))))).comp (pointPrestack w)
  comp_snd : F.comp t = schemeMap (lineValue (B := .of k (Polynomial (X.p.obj w))) .X ≫ j)

/-- The product of an affine scheme with the affine line. -/
theorem isProduct_polynomial (R : CommAlgCat.{u} k) :
    IsProduct (affineMap (CommAlgCat.ofHom (IsScalarTower.toAlgHom k R (Polynomial R))))
      (schemeMap (lineValue (B := .of k (Polynomial R)) .X)) := by
  refine isProduct_schemeMap ?_
  let e : Polynomial R ≃+* MvPolynomial (Fin 1) R :=
    (MvPolynomial.uniqueAlgEquiv R (Fin 1)).symm.toRingEquiv
  refine (isPullback_affineLine k R).flip.of_iso
    (AlgebraicGeometry.Scheme.Spec.mapIso e.toCommRingCatIso.op) (Iso.refl _) (Iso.refl _)
      (Iso.refl _) ?_ ?_ (Category.comp_id _) ?_
  · refine (Category.comp_id _).trans (Eq.trans (congrArg Spec.map ?_) (Spec.map_comp
      (CommRingCat.ofHom (algebraMap R (Polynomial R))) (CommRingCat.ofHom e.toRingHom)))
    refine CommRingCat.hom_ext (RingHom.ext fun r => ?_)
    simp [e]
  · refine (Category.comp_id _).trans (Eq.trans (congrArg Spec.map ?_) (Spec.map_comp
      (CommRingCat.ofHom (MvPolynomial.aeval (R := k) fun _ : Fin 1 =>
        (Polynomial.X : Polynomial R)).toRingHom) (CommRingCat.ofHom e.toRingHom)))
    refine CommRingCat.hom_ext (MvPolynomial.ringHom_ext (fun r => ?_) fun i => ?_)
    · simp [e]
    · simp [e, Subsingleton.elim i 0]
  · exact (Category.comp_id _).trans (Category.id_comp _).symm

/-- Each affine scheme is its product with the point. -/
theorem isProduct_id (R : CommAlgCat.{u} k) :
    IsProduct (BasedFunctor.id (affinePoints R).toBasedCategory)
      (schemeMap (Over.mkIdTerminal.from ((algSpec (.of k)).obj (op R)))) := by
  refine isProduct_schemeMap (p := 𝟙 _) ?_
  have h : (Over.mkIdTerminal.from ((algSpec (.of k)).obj (op R))).left =
      ((algSpec (.of k)).obj (op R)).hom :=
    (Category.comp_id _).symm.trans (Over.w (Over.mkIdTerminal.from _))
  rw [h]
  exact IsPullback.of_id_fst

/-- Maps of affine schemes to the projective line with values in an affine line. -/
theorem affineMap_comp_schemeMap {A B : CommAlgCat.{u} k} (φ : A ⟶ B) (t : A)
    (j : affineLine k ⟶ projectiveLine k) :
    (affineMap φ).comp (schemeMap (lineValue t ≫ j)) = schemeMap (lineValue (φ t) ≫ j) := by
  refine (schemeMap_comp _ _).trans (congrArg schemeMap ((Category.assoc _ _ _).symm.trans
    (congrArg (· ≫ j) (((algSpec (.of k)).map_comp _ _).symm.trans (congrArg _ ?_)))))
  refine Quiver.Hom.unop_inj (CommAlgCat.hom_ext (MvPolynomial.algHom_ext fun i => ?_))
  simp

variable [CharZero k]

/-- A crystal on a product with a scheme vanishes at a rational point of the scheme. -/
def VanishesAt {Q : Over (Spec (.of k))}
    (t : E.toBasedCategory ⥤ᵇ (schemePoints Q).toBasedCategory)
    (b : Over.mk (𝟙 (Spec (.of k))) ⟶ Q) (G : Crystals E) : Prop :=
  ∀ ⦃W : ClassicalPrestack k⦄ (v : W.toBasedCategory ⥤ᵇ E.toBasedCategory)
    (c : W.toBasedCategory ⥤ᵇ (schemePoints (Over.mk (𝟙 (Spec (.of k))))).toBasedCategory),
      v.comp t = c.comp (schemeMap b) → IsZero ((Crystals.pull v).obj G)

/-- **Charts of products with the projective line** for a crystal that vanishes at a rational
point. -/
theorem VanishesAt.exists_vanishesAtInfinity {s : E.toBasedCategory ⥤ᵇ X.toBasedCategory}
    {t : E.toBasedCategory ⥤ᵇ (schemePoints (projectiveLine k)).toBasedCategory}
    (hE : IsProduct s t) {b : Over.mk (𝟙 (Spec (.of k))) ⟶ projectiveLine k} {G : Crystals E}
    (hG : VanishesAt t b G) (w : X.obj) [Algebra.Smooth k (X.p.obj w)] :
    ∃ (j j' : affineLine k ⟶ projectiveLine k) (E' : ClassicalPrestack k)
      (s' : E'.toBasedCategory ⥤ᵇ (affinePoints (X.p.obj w)).toBasedCategory)
      (t' : E'.toBasedCategory ⥤ᵇ (schemePoints (projectiveLine k)).toBasedCategory)
      (a : E'.toBasedCategory ⥤ᵇ E.toBasedCategory)
      (F F' : (affinePoints (.of k (Polynomial (X.p.obj w)))).toBasedCategory ⥤ᵇ
        E'.toBasedCategory), IsOpenImmersion j.left ∧ IsOpenImmersion j'.left ∧
      Set.range j.left ∪ Set.range j'.left = Set.univ ∧ IsProduct s' t' ∧
      IsCartesian a s' s (pointPrestack w) ∧ IsLineChart s t w j (F.comp a) ∧
      IsLineChart s t w j' (F'.comp a) ∧
      VanishesAtInfinity s' F F' ((Crystals.pull a).obj G) := by
  obtain ⟨j, j', hj, hj', hr, h0, h1⟩ := exists_charts_projectiveLine b
  let R := X.p.obj w
  let s' := fiberProductFst (affinePoints R).toFinal (schemePoints (projectiveLine k)).toFinal
  let t' := fiberProductSnd (affinePoints R).toFinal (schemePoints (projectiveLine k)).toFinal
  have hE' : IsProduct s' t' := isProduct_prod _ _
  obtain ⟨a, ha, ha'⟩ := hE.exists_lift (s'.comp (pointPrestack w)) t'
  obtain ⟨F, hF, hF'⟩ := hE'.exists_lift
    (affineMap (CommAlgCat.ofHom (IsScalarTower.toAlgHom k R (Polynomial R))))
    (schemeMap (lineValue (B := .of k (Polynomial R)) .X ≫ j))
  obtain ⟨F', hD, hD'⟩ := hE'.exists_lift
    (affineMap (CommAlgCat.ofHom (IsScalarTower.toAlgHom k R (Polynomial R))))
    (schemeMap (lineValue (B := .of k (Polynomial R)) .X ≫ j'))
  have hs (x : Spec (.of k)) : b.left x ∈ Set.range j'.left := by
    have h2 := congrArg CommaMorphism.left (h0 (.of k k))
    have h3 (y) : b.left ((Over.mkIdTerminal.from ((algSpec (.of k)).obj (op (.of k k)))).left y) =
        j'.left ((lineValue (B := .of k k) 0).left y) :=
      (congrArg (fun f : Spec (.of k) ⟶ (projectiveLine k).left => f y) h2).symm
    exact ⟨_, ((congrArg b.left (Subsingleton.elim _ _)).trans
      (h3 (default : Spec (.of k)))).symm⟩
  have hC : IsCartesian a s' s (pointPrestack w) := IsProduct.isCartesian (IsPullback.flip hE)
    (IsPullback.flip hE') ha' ha
  have hz (W : ClassicalPrestack k) (v : W.toBasedCategory ⥤ᵇ _)
      (c : W.toBasedCategory ⥤ᵇ (schemePoints (Over.mk (𝟙 (Spec (.of k))))).toBasedCategory)
      (h : v.comp t' = c.comp (schemeMap b)) :
      IsZero ((Crystals.pull v).obj ((Crystals.pull a).obj G)) := by
    have h2 := hG (v.comp a) c ((congrArg v.comp ha').trans h)
    rwa [Crystals.pull_comp] at h2
  refine ⟨j, j', _, s', t', a, F, F', hj, hj', ?_, hE', hC, ⟨?_, ?_⟩, ⟨?_, ?_⟩, ⟨hF, ?_, ?_, ?_⟩⟩
  · rw [hr, Set.eq_univ_iff_forall]
    intro x
    by_cases hx : x ∈ Set.range b.left
    · obtain ⟨y, rfl⟩ := hx
      exact .inr (hs y)
    · exact .inl hx
  · exact (congrArg F.comp ha).trans (congrArg (·.comp (pointPrestack w)) hF)
  · exact (congrArg F.comp ha').trans hF'
  · exact (congrArg F'.comp ha).trans (congrArg (·.comp (pointPrestack w)) hD)
  · exact (congrArg F'.comp ha').trans hD'
  · refine hE'.hom_ext ?_ ?_
    · refine (congrArg (affineMap _).comp hF).trans (Eq.trans ?_
        (congrArg (affineMap _).comp hD).symm)
      refine (schemeMap_comp _ _).trans (Eq.trans (congrArg schemeMap ?_) (schemeMap_comp _ _).symm)
      refine ((algSpec (.of k)).map_comp _ _).symm.trans (Eq.trans (congrArg _ ?_)
        ((algSpec (.of k)).map_comp _ _))
      refine Quiver.Hom.unop_inj (CommAlgCat.hom_ext (AlgHom.ext fun r => ?_))
      simp
    · refine (congrArg (affineMap _).comp hF').trans (Eq.trans ?_
        (congrArg (affineMap _).comp hD').symm)
      rw [affineMap_comp_schemeMap, affineMap_comp_schemeMap]
      refine congrArg schemeMap (h1 _ _ _ ?_)
      refine (congrArg₂ (· * ·) (overlapMap_X k R) (overlapInverse_X k R)).trans ?_
      exact (LaurentPolynomial.T_add 1 (-1)).symm
  · refine hz _ _ (schemeMap (Over.mkIdTerminal.from _)) ?_
    refine (congrArg (affineMap _).comp hD').trans ?_
    rw [affineMap_comp_schemeMap, schemeMap_comp, ← h0]
    exact congrArg (fun r => schemeMap (lineValue (B := R) r ≫ j')) (Polynomial.aeval_X (0 : R))
  · intro M
    obtain ⟨σ, hσ, hσ'⟩ := hE'.exists_lift (BasedFunctor.id _)
      (schemeMap (Over.mkIdTerminal.from ((algSpec (.of k)).obj (op R)) ≫ b))
    have h2 : IsClosedImmersion (b.left ≫ (projectiveLine k).hom) :=
      (Over.w b) ▸ inferInstanceAs (IsClosedImmersion (𝟙 _))
    have h2 : IsClosedImmersion b.left := .of_comp b.left (projectiveLine k).hom
    have h3 : IsAffineHom (j.left ≫ (projectiveLine k).hom) :=
      (Over.w j) ▸ inferInstanceAs (IsAffineHom (Spec.map _))
    have h3 : IsAffineHom j.left := .of_comp j.left (projectiveLine k).hom
    exact Crystals.bijective_map_pull_of_isZero j b (by rw [hr, compl_compl])
      (hE'.isCartesian (isProduct_polynomial R) hF (hF'.trans (schemeMap_comp _ _).symm))
      (hE'.isCartesian (isProduct_id R) hσ (hσ'.trans (schemeMap_comp _ _).symm))
      (hz _ σ _ (hσ'.trans (schemeMap_comp _ _).symm)) M

end SatakeTheory.Transforms

end
