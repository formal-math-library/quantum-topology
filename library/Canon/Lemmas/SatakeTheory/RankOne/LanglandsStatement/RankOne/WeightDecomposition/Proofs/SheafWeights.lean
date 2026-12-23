import Canon.Lemmas.SatakeTheory.RankOne.LanglandsStatement.RankOne.WeightDecomposition.Proofs.WeightOrthogonal

/-!
# Sheaves pulled back from the point have weight zero

Under an equivalence of sheaves on a classifying stack of a diagonalisable group with complexes
of representations that is linear over the point, a sheaf pulled back from the point is presented
by a complex of trivial representations.  So it has no non-zero map to a sheaf presented by a
non-trivial weight line: the sections of such a line bundle vanish.

## Main results

* `DerivedGeometry.subsingleton_hom_pullback_toPoint`.
-/

universe u

open CategoryTheory Limits Simplicial Opposite SSet InfinityCat
open scoped TensorProduct

noncomputable section

namespace SatakeTheory.RankOne.DerivedGeometry

open SatakeTheory.RankOne _root_.DerivedGeometry
open _root_.DerivedGeometry.ComoduleTuple Koszul

variable {k : Type u} [Field k] {X : Type} [AddCommMonoid X]

/-- A comodule over the ground field has the trivial coaction. -/
theorem coact_eq_tmul_one (M : Comod.{u, u, u} k k) (v : M) : M.coact v = v ⊗ₜ[k] (1 : k) := by
  have h : (Coalgebra.counit (R := k) (A := k)) = LinearMap.id := by ext; simp
  have h₁ := M.counit_apply v
  rw [h, LinearMap.lTensor_id] at h₁
  exact h₁

/-- A complex of trivial representations has weight zero alone. -/
theorem weightPart_piece_restrict_eq_bot (M : ComoduleComplex k k) {χ : X} (hχ : χ ≠ 0) (n : ℤ) :
    Comod.weightPart
      ((M.restrict (Bialgebra.unitBialgHom k (AddMonoidAlgebra k X))).piece n) χ = ⊥ := by
  refine (Submodule.eq_bot_iff _).2 fun v hv => ?_
  let N := M.restrict (Bialgebra.unitBialgHom k (AddMonoidAlgebra k X))
  have h₁ : N.toComod.coact v.1 = v.1 ⊗ₜ[k] AddMonoidAlgebra.single χ (1 : k) := by
    refine (N.rTensor_subtype_piece_coact n v).symm.trans ?_
    rw [(Comod.mem_weightPart _).1 hv, LinearMap.rTensor_tmul]
    rfl
  have h₂ : N.toComod.coact v.1 = v.1 ⊗ₜ[k] AddMonoidAlgebra.single (0 : X) (1 : k) := by
    refine (congrArg (_ : M.toComod.carrier ⊗[k] k →ₗ[k] _) (coact_eq_tmul_one M.toComod v.1)).trans
      ((LinearMap.lTensor_tmul _ _ _ _).trans ?_)
    exact congrArg (v.1 ⊗ₜ[k] ·) (map_one (Bialgebra.unitBialgHom k (AddMonoidAlgebra k X)))
  refine Subtype.ext ?_
  have h₃ := congrArg (fun t => Comod.coeffAt (k := k) N.toComod.carrier χ t) (h₁.symm.trans h₂)
  simpa [Comod.coeffAt_tmul, Finsupp.single_eq_of_ne hχ] using h₃

/-- A weight line has one weight. -/
theorem weightPart_piece_eq_top {N : ComoduleComplex k (AddMonoidAlgebra k X)} {χ : X}
    (hN : N.IsWeightLine χ) (n : ℤ) : Comod.weightPart (N.piece n) χ = ⊤ := by
  refine eq_top_iff.2 fun v _ => ?_
  obtain ⟨-, w, -, -, hs, hw⟩ := id hN
  obtain ⟨r, hr⟩ := Submodule.mem_span_singleton.1 (hs.ge (Submodule.mem_top (x := v.1)))
  refine (Comod.mem_weightPart _).2 (N.injective_rTensor_subtype n ?_)
  rw [LinearMap.rTensor_tmul]
  refine (N.rTensor_subtype_piece_coact n v).trans ?_
  change N.toComod.coact v.1 = v.1 ⊗ₜ[k] AddMonoidAlgebra.single χ (1 : k)
  rw [← hr, map_smul, hw, TensorProduct.smul_tmul']

variable [CharZero k] {Z : Prestack k}
  {L : SSet.{u + 1}} {p : L ⟶ NFin.{u + 1}}
  {l : nerve (ComoduleTuple k (AddMonoidAlgebra k X)) ⟶ L}
  {L₀ : SSet.{u + 1}} {p₀ : L₀ ⟶ NFin.{u + 1}} {l₀ : nerve (ComoduleTuple k k) ⟶ L₀}

/-- **Sheaves pulled back from the point have no maps to a non-trivial weight.** -/
theorem subsingleton_hom_pullback_toPoint
    (h : IsDerivedRepresentationCategory k (AddMonoidAlgebra k X) p l)
    {T : L₀ ⟶ L} (hT : T ≫ p = p₀)
    (hlT : AreNaturallyEquivalentOver p (l₀ ≫ T)
      (nerveMap (ComoduleTuple.restrict (Bialgebra.unitBialgHom k (AddMonoidAlgebra k X))) ≫ l))
    {J : (Vect k : SSet.{u + 1}) ⟶ L₀} (hJ : J ≫ p₀ = vectProj k)
    (hlJ : AreNaturallyEquivalentOver p₀ (constantForms (groundSemifree k) ≫ J)
      (nerveMap (SemifreeOperators.toComoduleTuple k) ≫ l₀))
    {F : (Prestack.QCohTensor Z : SSet.{u + 1}) ⟶ L}
    (hF : AreNaturallyEquivalentOver p (Prestack.pullback (Prestack.toPoint Z) ≫ F)
      (Prestack.evaluation (Prestack.point k) (Prestack.groundPoint k) ≫ J ≫ T))
    {F₁ : (Prestack.QCoh Z : SSet.{u + 1}) ⟶ (underlying p : SSet.{u + 1})}
    (hF₁ : F₁ ≫ (underlying p).ι = (Prestack.QCoh Z).ι ≫ F)
    (hF₁e : InfinityCat.IsEquivalence F₁)
    {x : (Prestack.QCoh Z : SSet.{u + 1}) _⦋0⦌}
    {N : ComoduleComplex k (AddMonoidAlgebra k X)} {χ : X} (hχ : χ ≠ 0) (hN : N.IsWeightLine χ)
    (hx : IsPresentedBy p l (F₁.app (op ⦋0⦌) x) N)
    (s : (Prestack.QCoh (Prestack.point k) : SSet.{u + 1}) _⦋0⦌) :
    Subsingleton (hoObj ((Prestack.underlyingPullback (Prestack.toPoint Z)).app (op ⦋0⦌) s) ⟶
      hoObj x) := by
  let y := (Prestack.underlyingPullback (Prestack.toPoint Z)).app (op ⦋0⦌) s
  obtain ⟨Q, hQ⟩ := exists_eq_moduleObject (R := groundSemifree k)
    ((Prestack.underlyingEvaluation (Prestack.point k) (Prestack.groundPoint k)).app _ s)
  let O : SemifreeOperators (groundAlgebra k) := ⟨FinPtd.of 1, fun _ => Q⟩
  have hO : (moduleObject (groundSemifree k) Q).1 =
      (constantForms (groundSemifree k)).app (op ⦋0⦌) (ComposableArrows.mk₀ O) :=
    Subtype.ext (congrArg ((CoherentNerve.ofNerve (moduleTuples k).Obj).app _)
      (ComposableArrows.ext₀ rfl))
  have hy : (F₁.app (op ⦋0⦌) y).1 =
      (Prestack.pullback (Prestack.toPoint Z) ≫ F).app (op ⦋0⦌) s.1 :=
    congrArg (fun φ : (Prestack.QCoh Z : SSet.{u + 1}) ⟶ L => φ.app (op ⦋0⦌) y) hF₁
  obtain ⟨v, hv, ⟨b⟩⟩ := hF.exists_iso_hoObj s.1 (F₁.app (op ⦋0⦌) y) hy
  obtain ⟨w₀, hw₀, ⟨c₀⟩⟩ := hlJ.exists_iso_hoObj (ComposableArrows.mk₀ O)
    ((InfinityCat.underlyingMap J hJ).app (op ⦋0⦌) (moduleObject (groundSemifree k) Q))
    (congrArg (J.app (op ⦋0⦌)) hO)
  let M₀ := ComoduleComplex.ofDGModule Q.toDGModule
  have hw₀' : w₀.1 = l₀.app (op ⦋0⦌) (ComoduleTuple.objectVertex M₀).1 :=
    hw₀.trans (congrArg (l₀.app (op ⦋0⦌)) (ComposableArrows.ext₀ rfl))
  obtain ⟨w, hw, ⟨c⟩⟩ := hlT.exists_iso_hoObj (ComoduleTuple.objectVertex M₀).1
    ((InfinityCat.underlyingMap T hT).app (op ⦋0⦌) w₀) (congrArg (T.app (op ⦋0⦌)) hw₀')
  let M := M₀.restrict (Bialgebra.unitBialgHom k (AddMonoidAlgebra k X))
  have hw' : w.1 = l.app (op ⦋0⦌) (ComoduleTuple.objectVertex M).1 :=
    hw.trans (congrArg (l.app (op ⦋0⦌)) (ComposableArrows.ext₀ rfl))
  have hv' : v = (InfinityCat.underlyingMap T hT).app (op ⦋0⦌)
      ((InfinityCat.underlyingMap J hJ).app (op ⦋0⦌) (moduleObject (groundSemifree k) Q)) :=
    Subtype.ext (hv.trans (congrArg ((J ≫ T).app (op ⦋0⦌)) (congrArg Subtype.val hQ)))
  obtain ⟨-, z, hz, ⟨a⟩⟩ := hx
  have hN₁ : ∀ n, Comod.weightPart (N.piece n) χ = ⊤ := fun n => weightPart_piece_eq_top hN n
  have := h.subsingleton_hom_of_weight χ (weightPart_piece_restrict_eq_bot M₀ hχ) hN₁ hw' hz
  have := isEquivalence_hoFunctor_map hF₁e
  let G := (hoFunctor.map F₁).toFunctor
  let e : G.obj (hoObj y) ≅ hoObj w := b ≪≫ eqToIso (congrArg hoObj hv') ≪≫
    (hoFunctor.map (InfinityCat.underlyingMap T hT)).toFunctor.mapIso c₀ ≪≫ c
  exact ⟨fun f g => G.map_injective ((e.homCongr a).injective (Subsingleton.elim _ _))⟩

end SatakeTheory.RankOne.DerivedGeometry

end
