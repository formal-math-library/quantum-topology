import Canon.Lemmas.MainEquivalence.Contraction.GeneratedRoots
import Canon.Lemmas.MainEquivalence.Covectors.Proofs.Characters

/-!
# Square roots over algebraically closed fields

Maps of points lift to square roots of a line over algebraically closed fields.  So the covectors of
a half-twisted crystal belong to it at every square root.

## Main results

* `SatakeTheory.MainEquivalence.exists_root_hom`: maps of square roots.
* `SatakeTheory.MainEquivalence.IsCovectorFor.isCharacteristic`: covectors at a square root.
-/

noncomputable section

universe u

open CategoryTheory DerivedGeometry DerivedGeometry.ClassicalPrestack LanglandsStatement
  LanglandsSpectral ClassicalLanglands SatakeTheory.CoarseFunctor SatakeTheory.CoarseFunctor.Joint
  SatakeTheory.CoarseFunctor.Presentation AlgebraicGeometry Opposite

namespace SatakeTheory.MainEquivalence

section

variable {k : Type u} [Field k] {X : ClassicalPrestack k} {L : StackLine X}

/-- **Maps of points lift to square roots** over algebraically closed fields. -/
theorem exists_root_hom {P Q : SquareRootPoint L} {K : Type u} [Field K] [IsAlgClosed K]
    (e : X.p.obj Q.point ≃+* K) (u : P.point ⟶ Q.point) : ∃ m : P ⟶ Q, m.point = u := by
  obtain ⟨N, hN, sq, hs, m, rfl⟩ := exists_squareRootPoint_push P u
  have := e.toEquiv.nontrivial
  have : IsLocalRing (X.p.obj Q.point) := .of_surjective' e.symm.toRingHom e.symm.surjective
  let P' : SquareRootPoint L := ⟨Q.point, N, hN, sq, hs⟩
  have : IsLocalRing (X.p.obj P'.point) := this
  obtain ⟨δ', hδ'⟩ := P'.exists_span_root_eq_top
  obtain ⟨δ, hδ⟩ := Q.exists_span_root_eq_top
  obtain ⟨c, hc⟩ := exists_units_smul_eq (span_square_self Q hδ) (span_square_self P' hδ')
  obtain ⟨b, hb⟩ := IsAlgClosed.exists_pow_nat_eq (e c) two_pos
  let f := LinearEquiv.ofBijective _ (Module.Invertible.bijective_of_surjective
    (f := LinearMap.toSpanSingleton (X.p.obj Q.point) P'.root δ') fun y =>
      Submodule.mem_span_singleton.1 (hδ' ▸ Submodule.mem_top (x := y)))
  let g := LinearMap.toSpanSingleton (X.p.obj Q.point) Q.root (e.symm b • δ) ∘ₗ f.symm.toLinearMap
  have hf (r : X.p.obj Q.point) : g (r • δ') = r • e.symm b • δ :=
    congrArg (fun r => r • e.symm b • δ) (f.symm_apply_apply r)
  have hb' : e.symm b * e.symm b = c := by
    rw [← map_mul, ← pow_two, hb, e.symm_apply_apply]
  obtain ⟨n, hn, -⟩ := exists_squareRootPoint_hom (P := P') (Q := Q) (𝟙 _) g.toAddMonoidHom
    (fun r x => by rw [X.p.map_id]; exact g.map_smul r x) fun x y => by
      obtain ⟨r, rfl⟩ := Submodule.mem_span_singleton.1 (hδ' ▸ Submodule.mem_top (x := x))
      obtain ⟨t, rfl⟩ := Submodule.mem_span_singleton.1 (hδ' ▸ Submodule.mem_top (x := y))
      refine (L.map_id _ _).trans ?_
      rw [LinearMap.map_smul₂, map_smul, ← hc]
      refine Eq.trans ?_ (congrArg₂ (fun x y => Q.square x y) (hf r) (hf t)).symm
      simp only [map_smul, smul_smul, ← hb']
      exact ((smul_smul (t * e.symm b) (r * e.symm b) _).trans (congrArg (· • _) (by ring))).symm
  exact ⟨m ≫ n, (congrArg (m.point ≫ ·) hn).trans (Category.comp_id _)⟩

end

variable {k : Type u} [Field k] [CharZero k] [IsAlgClosed k]
  [∀ (R : Type u) [CommRing R] [Algebra k R],
    HasDerivedCategory.{u} (ModuleCat.{u} (differentialOperators k R))]
  {H : Type u} [CommRing H] [HopfAlgebra k H] [Algebra.FiniteType k H]
  [ConnectedSpace (PrimeSpectrum H)] (hG : HopfAlgebra.IsReductive k H)
  {X : Over (Spec (CommRingCat.of k))} [IsSmoothProjectiveCurve X.hom]
  {L : StackLine (bunStack X (hopfGroup k H))} {A : Type u} [CommRing A]
  [Algebra k A] [IsNoetherianRing A] {F : StableHomotopy (isStableCategory_halfTwisted L)}
  {α : A →ₐ[k] End ((ofHalfTwisted L).obj F)}

include hG in
/-- **Covectors of a half-twisted crystal** belong to it at every square root. -/
theorem IsCovectorFor.isCharacteristic {Q : SquareRootPoint L}
    [IsDomain ((squareRootGerbe L).p.obj Q)] (hQ : IsField Q.point.algebra)
    {χ : A →ₐ[k] Q.point.algebra} {ξ : Covector (X := bunStack X (hopfGroup k H)) Q.point}
    (h : IsCovectorFor (x := Q.point) α χ ξ) :
    Joint.IsCharacteristic (X := squareRootGerbe L) (x := Q) α χ (rootCovector ξ) := by
  obtain ⟨P, u, ξ', _, hP, hu, h⟩ := h
  obtain ⟨K, _, _, _, j, -⟩ := exists_algHom_isAlgClosed (E := P.point.algebra) hP
  obtain ⟨P', m, e, -⟩ := P.exists_lift_iso (CommAlgCat.ofHom j)
  let e' := (CommAlgCat.algEquivOfIso e).toRingEquiv
  have hP' : IsField P'.point.algebra := e'.symm.toMulEquiv.isField (Field.toIsField K)
  have : IsDomain ((squareRootGerbe L).p.obj P') := hP'.isDomain
  have : IsLocalRing ((bunStack X (hopfGroup k H)).p.obj P.point) :=
    let := hP.toField
    inferInstanceAs (IsLocalRing ((bunStack X (hopfGroup k H)).p.obj P.point))
  have hl : IsLocalRing ((bunStack X (hopfGroup k H)).p.obj Q.point) :=
    let := hQ.toField
    inferInstanceAs (IsLocalRing Q.point.algebra)
  have : IsLocalRing ((squareRootGerbe L).p.obj Q) := hl
  obtain ⟨ξ₁, h₁⟩ := exists_isMap_of_isField L hG hP hP' m.point ξ'
  obtain ⟨n, hn⟩ := exists_root_hom (P := Q) (Q := P') e'.symm (u ≫ m.point)
  obtain ⟨w, d, c, g, hw, _⟩ := exists_chart hG Q
  refine IsCharacteristic.of_map α χ (fun _ _ _ _ ha hb => haveSmoothCoproduct L ha hb) hw c g
    (y := P') hP' (j := n) ?_ (isMap_rootCovector_iff.2 (hn ▸ hu.comp h₁)) ?_
  · let := hQ.toField
    have := hP'.nontrivial
    exact (n.point.map.hom.toRingHom : Q.point.algebra →+* P'.point.algebra).injective
  · have h₂ := h.map (y := P') (isMap_rootCovector_iff.2 h₁)
    have e₂ : ((squareRootGerbe L).p.map n).hom.comp χ = ((squareRootGerbe L).p.map m).hom.comp
        (((bunStack X (hopfGroup k H)).p.map u).hom.comp χ) :=
      AlgHom.ext fun a => congrArg (fun f => f.map.hom (χ a)) hn
    exact e₂ ▸ h₂

end SatakeTheory.MainEquivalence

end
