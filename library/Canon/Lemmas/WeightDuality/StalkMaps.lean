import Canon.Lemmas.StatementNotions.WebsterWilliamson.Dual.LargeDual
import Canon.Lemmas.WeightDuality.Levels

/-!
# The stalks of the sheaves of maps

If the maps from the restrictions of a complex to the étale neighbourhoods of a point to the
constant sheaf vanish locally, then the dual of the complex has no stalks at this point.

## Main results

* `WeightDuality.isZero_dualStalk_of_locallyOrthogonal`
-/

open CategoryTheory DerivedCategory Limits Opposite WebsterWilliamson QuotientStack LisseEtale Weil
  StatementNotions.WebsterWilliamson

noncomputable section

namespace WeightDuality

variable {k : Type} [Field k] [Fintype k] {S : QuotientStack k} {F : Type} [Field F] [Algebra k F]
  [IsAlgClosure k F] {P : GeometricPoint S F}

/-- If the maps from a complex to another one vanish near a point, then the sheaf of these maps has
no stalk at this point. -/
theorem isZero_sheafFiber_sheafMaps {R : Type} [CommRing R] {N M : Plus (Charts.WeilSheaf S F R)}
    {m : ℕ} (h : VanishLocally
      (levelRestriction m R (Over.forget P ⋙ GeometricPoint.forget)) N M) :
    IsZero (P.toPoint.sheafFiber.obj
      (levelSheaf (((sheafMaps (etaleTopology S F) R).obj M).obj (op N)) m)) := by
  have : IsAlgClosed F := IsAlgClosure.isAlgClosed k
  let G := derivedRestriction (etaleTopology S F) R
  let K := ((mapsSheaf (etaleTopology S F) R G).obj M).obj (op N)
  have h₀ (x : ToType (P.toPoint.sheafFiber.obj (levelSheaf K m))) : x = 0 := by
    obtain ⟨Q, f, s, rfl⟩ := exists_germ_eq x
    let X := (charts S F m).obj Q.scheme
    let T : Sieve X := Presheaf.imageSieve (toSheafify (etaleTopology S F)
      (((mapsPresheaf R G).obj M).obj (op N))) s
    have hT : T ∈ etaleTopology S F X := Presheaf.imageSieve_mem _ _ _
    obtain ⟨Y, g, ⟨t, ht⟩, V, q, a, e⟩ := P.exists_mem_sieve _
      ((charts S F m).cover_lift (lisseEtaleTopology S F) (etaleTopology S F) hT)
      (W := Over.mk f) (𝟙 _)
    obtain ⟨t, rfl⟩ := (mapsToEquiv R).surjective t
    obtain ⟨V', b, hb⟩ := h (Q := V) ((G.map ((charts S F m).map a)).app N ≫ t)
    have e' : b.left.1 ≫ q.left.1 = (b.left.1 ≫ a) ≫ g := by
      rw [Category.assoc, e, Category.comp_id]
    have h₁ : K.obj.map ((charts S F m).map (b.left.1 ≫ q.left.1)).op s = 0 := by
      rw [e', Functor.map_comp, Functor.map_comp, op_comp, op_comp, K.obj.map_comp, K.obj.map_comp]
      refine (congrArg (fun u ↦ K.obj.map ((charts S F m).map b.left.1).op
        (K.obj.map ((charts S F m).map a).op u)) ht.symm).trans ?_
      refine (congrArg _ (map_mapsSection R (etaleTopology S F) G _ t)).trans ?_
      refine (map_mapsSection R (etaleTopology S F) G _ _).trans ?_
      refine (congrArg (mapsSection R (etaleTopology S F) G) hb).trans ?_
      let τ := toSheafify (etaleTopology S F) (((mapsPresheaf R G).obj M).obj (op N))
      exact (congrArg (τ.app _) (map_zero (mapsToEquiv R))).trans (map_zero _)
    exact ((germ_map (levelSheaf K m) (b.left ≫ q.left) f s).symm.trans
      (congrArg (germ (levelSheaf K m) _) h₁)).trans (map_zero _)
  exact @ModuleCat.isZero_of_subsingleton _ _ _ ⟨fun x y ↦ (h₀ x).trans (h₀ y).symm⟩

variable {ℓ : ℕ} [Fact ℓ.Prime] {E : IntermediateField ℚ_[ℓ] (AlgebraicClosure ℚ_[ℓ])}

/-- If the maps from a complex to the constant sheaf vanish near a point on the charts of all
levels, then the dual of the complex has no stalks at this point. -/
theorem isZero_dualStalk_of_locallyOrthogonal {N : Plus (Charts.WeilSheaf S F (IntegerRing E))}
    (h : ∀ m, locallyOrthogonal (levelRestriction m _ (Over.forget P ⋙ GeometricPoint.forget))
      ((Plus.singleFunctor _ 0).obj (locallyConstantSheaf F (adicQuotients ℓ (IntegerRing E)) 1 ∅))
        N) {s : ℕ} (φ : frobeniusPoint^[s] P.toPoint ≅ P.toPoint) (n : ℤ) :
    IsZero ((dualStalk φ n).obj (op ((toSystem S F (IntegerRing E)).mapDerivedPlus.obj N))) := by
  obtain ⟨e⟩ := nonempty_toSystem_dualHomology_iso (S := S) (F := F) (R := IntegerRing E) (ℓ := ℓ)
    (j := n)
  let K := ((sheafMaps (etaleTopology S F) (IntegerRing E)).obj (((Plus.singleFunctor _ 0).obj
    (locallyConstantSheaf F (adicQuotients ℓ (IntegerRing E)) 1 ∅))⟦n⟧)).obj (op N)
  have h₁ : IsZero ((systemStalk φ ⋙ productRep _).obj ((toSystem S F (IntegerRing E)).obj K)) := by
    refine (IsZero.iff_id_eq_zero _).2 (Rep.hom_ext (Representation.IntertwiningMap.ext
      (LinearMap.ext fun v ↦ funext fun m ↦ ?_)))
    exact @Subsingleton.elim _ (ModuleCat.subsingleton_of_isZero
      (isZero_sheafFiber_sheafMaps (h m.down n))) _ _
  exact ((extendRep _ _ _).map_isZero h₁).of_iso
    (((systemStalk φ ⋙ productRep _) ⋙ extendRep _ _ _).mapIso (e.app (op N)))

end WeightDuality
