import Canon.Lemmas.DerivedGeometry.Postnikov.DiscreteClasses
import Canon.Lemmas.InfinityCat.ElementsSymmetry
import Canon.Lemmas.MainEquivalence.EtaleSections.Proofs.EtaleTransport
import Canon.Lemmas.MainEquivalence.EtaleSections.TransportOfValues
import Canon.RingTheory.ReducedQuotient

/-!
# Common quotients of nil-thickenings

A nil-thickening of animated algebras and a map out of its source have a common quotient: the
reduced quotient of the target of the map.  The same holds for points of a left fibration.

## Main results

* `MainEquivalence.hasCommonEnds_of_isNilThickening`
-/

universe u

open CategoryTheory Simplicial Opposite SSet DerivedGeometry InfinityCat

noncomputable section

namespace MainEquivalence

open animatedAlgebras

variable {k : Type u} [CommRing k]

/-- The map to the reduced quotient is a nil-thickening. -/
theorem isNilThickening_toReduction (R : CommAlgCat.{u} k) :
    IsNilThickening ((CommAlgCat.toReduction k).app R).hom.toRingHom :=
  ⟨Ideal.Quotient.mk_surjective, fun _ hx => Ideal.Quotient.eq_zero_iff_mem.1 hx⟩

/-- Maps to reduced quotients factor through nil-thickenings. -/
theorem exists_factor_nilThickening {R S T : CommAlgCat.{u} k} {e : R ⟶ S}
    (he : IsNilThickening e.hom.toRingHom) (h : R ⟶ T) :
    ∃ m, e ≫ m = h ≫ (CommAlgCat.toReduction k).app T := by
  have hk : ∀ x : R, e.hom x = 0 → (h ≫ (CommAlgCat.toReduction k).app T).hom x = 0 := fun x hx =>
    Ideal.Quotient.eq_zero_iff_mem.2 (mem_nilradical.2 ((he.2 x hx).map h.hom))
  exact ⟨CommAlgCat.ofHom (AlgHom.liftOfSurjective e.hom he.1 _ hk), CommAlgCat.hom_ext
    (AlgHom.ext fun x => AlgHom.liftOfSurjective_apply e.hom he.1 _ hk x)⟩

/-- A map is a nil-thickening when its composite with an isomorphism is one. -/
theorem isNilThickening_of_comp_iso {R S T : CommAlgCat.{u} k} {f : R ⟶ S} (i : S ≅ T)
    (h : IsNilThickening (f ≫ i.hom).hom.toRingHom) : IsNilThickening f.hom.toRingHom := by
  have hi : Function.Injective i.hom.hom := (CommAlgCat.algEquivOfIso i).injective
  refine ⟨fun y => ?_, fun x hx => h.2 x ((congrArg i.hom.hom hx).trans (map_zero _))⟩
  obtain ⟨x, hx⟩ := h.1 (i.hom.hom y)
  exact ⟨x, hi hx⟩

/-- The reduced quotient of an algebra is reached by a nil-thickening. -/
theorem exists_nilThickening_reduction (B : (animatedAlgebras k) _⦋0⦌) :
    ∃ v : Edge B (discreteVertex ((CommAlgCat.nilradicalReduction k).obj
      (pointRing (piZero k) (𝟙 _) B))),
      edgeMap (piZero k) v ≫ (discreteRingIso _).hom = (CommAlgCat.toReduction k).app _ ∧
        IsNilThickening (piZeroMap v.edge) := by
  obtain ⟨v, hv⟩ := exists_edge_discreteVertex B
    ((CommAlgCat.toReduction k).app (pointRing (piZero k) (𝟙 _) B))
  exact ⟨v, hv, (homEquiv_map_piZero_iff respectsIso_isNilThickening v).1
    (isNilThickening_of_comp_iso (f := edgeMap (piZero k) v) (discreteRingIso _)
      (hv ▸ isNilThickening_toReduction _))⟩

/-- **Nil-thickenings have common quotients with all maps out of their source.** -/
theorem exists_nilThickening_square {A A' B : (animatedAlgebras k) _⦋0⦌} {e : Edge A A'}
    (he : IsNilThickening (piZeroMap e.edge)) (h : Edge A B) :
    ∃ (R : (animatedAlgebras k) _⦋0⦌) (v : Edge B R) (u : Edge A' R) (w : Edge A R),
      IsNilThickening (piZeroMap v.edge) ∧ Nonempty (Edge.CompStruct e u w) ∧
        Nonempty (Edge.CompStruct h v w) := by
  have := animatedAlgebras.quasicategory k
  obtain ⟨m, hm⟩ := exists_factor_nilThickening (e := edgeMap (piZero k) e)
    ((homEquiv_map_piZero_iff respectsIso_isNilThickening e).2 he) (edgeMap (piZero k) h)
  obtain ⟨v, hv, hvn⟩ := exists_nilThickening_reduction B
  obtain ⟨u, hu⟩ := exists_edge_discreteVertex A' m
  obtain ⟨w, hw⟩ := TwoCells.exists_homMk_eq (edgeClass h ≫ edgeClass v)
  obtain ⟨w', hw'⟩ := TwoCells.exists_homMk_eq (edgeClass e ≫ edgeClass u)
  obtain ⟨s⟩ := (TwoCells.nonempty_compStruct_iff _ _ _).2 hw.symm
  obtain ⟨s'⟩ := (TwoCells.nonempty_compStruct_iff _ _ _).2 hw'.symm
  have hww : edgeClass w = edgeClass w' := by
    refine edgeClass_eq_of_edgeMap_piZero_eq w w' ?_
    refine (cancel_mono (discreteRingIso _).hom).1 ?_
    refine (congrArg (· ≫ _) (edgeMap_comp _ s).symm).trans ((Category.assoc _ _ _).trans
      ((congrArg (_ ≫ ·) hv).trans (hm.symm.trans ((congrArg (_ ≫ ·) hu.symm).trans
        ((Category.assoc _ _ _).symm.trans (congrArg (· ≫ _) (edgeMap_comp _ s')))))))
  exact ⟨_, v, u, w, hvn, (TwoCells.nonempty_compStruct_iff _ _ _).2 (hw'.symm.trans hww.symm), ⟨s⟩⟩

/-- Nil-thickenings of points have common quotients with all edges out of their source. -/
theorem hasCommonEnds_of_isNilThickening {K : SSet.{u + 1}} {q : K ⟶ animatedAlgebras k}
    (hq : leftFibrations q) {e : K _⦋1⦌} (he : IsNilThickening (piZeroMap (q.app _ e))) :
    HasCommonEnds e {a | IsNilThickening (piZeroMap (q.app _ a))} := by
  intro b h
  obtain ⟨R, v, u, w, hv, ⟨s'⟩, ⟨s⟩⟩ := exists_nilThickening_square
    (e := (Edge.mk e rfl rfl : Edge (K.δ 1 e) _).map q) he (h.map q)
  obtain ⟨b', v', -, hv'⟩ := hq.exists_edge_lift b v
  obtain ⟨σ, hσ₂, hσ₀, hσ⟩ := exists_two_simplex_of_innerFibration hq.innerFibration h.edge v'.edge
    (h.tgt_eq.trans v'.src_eq.symm) s.simplex s.d₂ (s.d₀.trans hv'.symm)
  obtain ⟨σ', hσ'₂, hσ'₁, -⟩ := hq.exists_triangle e (K.δ 1 σ) s'.simplex (by
      refine h.src_eq.symm.trans ((congrArg (K.δ 1) hσ₂).symm.trans ?_)
      exact δ_comp_δ_apply (i := (1 : Fin 2)) (j := 1) le_rfl σ) s'.d₂
    (s'.d₁.trans (s.d₁.symm.trans ((congrArg _ hσ).symm.trans (δ_naturality_apply q 1 σ).symm)))
  refine ⟨σ, σ', hσ₂, hσ'₂, hσ'₁, ?_⟩
  rwa [Set.mem_ofPred_eq, hσ₀, hv']

end MainEquivalence
