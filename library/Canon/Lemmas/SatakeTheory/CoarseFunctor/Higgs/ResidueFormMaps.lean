import Canon.Lemmas.SatakeTheory.CoarseFunctor.Higgs.ResidueForm

/-!
# Rules for residue forms

The residue form of a covector of the stack of bundles vanishes on the functions on the disc, it is
conjugate in another frame, and it is compatible with maps of the parameters.

## Main results

* `SatakeTheory.CoarseFunctor.DiscCover.residueForm_disc`
* `SatakeTheory.CoarseFunctor.DiscCover.residueForm_translate`
* `SatakeTheory.CoarseFunctor.DiscCover.residueForm_map`
-/

noncomputable section

universe u

open CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory AlgebraicGeometry
open AlgebraicGeometry.SchemeTorsor HopfAlgebra ClassicalLanglands LanglandsStatement
open DerivedGeometry DerivedGeometry.ClassicalPrestack
open scoped MonObj

namespace SatakeTheory.CoarseFunctor.DiscCover

variable {k : Type u} [Field k] {H : Type u} [CommRing H] [HopfAlgebra k H]
  {X : Over (Spec (CommRingCat.of k))} {R : CommAlgCat.{u} k}

section Disc

variable {C : DiscCover (X ⊗ testScheme R)} {Q Q₀ : CommAlgCat.{u} k} (r : R ⟶ Q)
  (u : C.punctured ⟶ testScheme Q) (hu : u ≫ testHom r = C.puncι ≫ snd X (testScheme R))
  (r₀ : R ⟶ Q₀) {u₀ : C.disc ⟶ testScheme Q₀}
  (hu₀ : u₀ ≫ testHom r₀ = C.discι ≫ snd X (testScheme R)) (q : Q₀ ⟶ Q) (hr : r₀ ≫ q = r)
  (hq : u ≫ testHom q = C.toDisc ≫ u₀)

include hr in
/-- The loop `1 + ε v` of functions on a scheme under the punctured disc comes from this scheme. -/
theorem loop_baseChange {T : Over (Spec (CommRingCat.of k))} (t : C.thick.punctured ⟶ T)
    {w : T ⟶ testScheme Q₀} {e : T ⟶ testScheme (dual R)}
    (h : w ≫ testHom r₀ = e ≫ testHom (dualι R))
    (hw : C.thickFst.punctured ≫ u ≫ testHom q = t ≫ w)
    (he : t ≫ e = C.thick.puncι ≫ snd X (testScheme (dual R))) (v : tangentSpace k H Q₀) :
    loop r u hu (tangentBaseChange q.hom v) = t ≫ tangentLoop r₀ w e h v := by
  rw [comp_tangentLoop r₀ _ _ h t v rfl he]
  refine tangentLoop_baseChange r₀ _ _ _ (𝟙 R) q r (by rw [hr, Category.id_comp]) _ _ _
    ((Category.assoc _ _ _).trans hw) ?_ v
  have h2 : dualMap (𝟙 R) = 𝟙 (dual R) := by
    rw [dualMap, Category.id_comp, dualLift_dualι_eps]
  simp [h2, testHom]

variable [Algebra.FinitePresentation k H] [QuasiCompact X.hom]
  {P : SchemeTorsor ((Spec (.of H)).asOver (Spec (.of k))) C.off} {τ : C.punctured ⟶ P.tot}
  (T₀ : C.Glued P τ) (hτ : τ ≫ P.proj = C.toOff)
  (ξ : Covector (X := bunStack X ((Spec (.of H)).asOver (Spec (.of k)))) (bunPoint R T₀.torsor))

include hu₀ hr hq in
/-- The residue form vanishes on tangent vectors over the functions on the disc. -/
theorem residueForm_disc (v : tangentSpace k H Q₀) :
    residueForm r u hu T₀ hτ ξ (tangentBaseChange q.hom v) = 0 := by
  have h : (C.thickFst.disc ≫ u₀) ≫ testHom r₀ =
      (C.thick.discι ≫ snd X (testScheme (dual R))) ≫ testHom (dualι R) := by
    rw [Category.assoc, hu₀, ← Category.assoc, Hom.disc_comp, Category.assoc, whiskerLeft_snd,
      Category.assoc]
  refine loopValue_eq_zero T₀ hτ ξ (closed_loop r u hu _) (MapOver.ofPullback P C.thickFst.off)
    constantMap_fst (tangentLoop r₀ _ _ h v) (congrArg (· ≫ P.act) (congrArg₂ lift
      (constantFrame_fst hτ) (loop_baseChange r u hu r₀ q hr C.thick.toDisc h ?_ ?_ v)))
  · rw [hq, ← Category.assoc, C.thickFst.punctured_comp_toDisc, Category.assoc]
  · rw [← Category.assoc, ← C.thick.isPullback.w]
    rfl

include hq in
/-- In another frame the residue form is conjugate. -/
theorem residueForm_translate (c : Points k H Q₀) (v : tangentSpace k H Q) :
    residueForm r u hu (T₀.translate (u₀ ≫ groupPoint c)) (by rw [act_lift_proj, hτ]) ξ v =
      residueForm r u hu T₀ hτ ξ (tangentAdjoint (pointsMap k H q.hom c) v) := by
  refine loopValue_translate T₀ hτ ξ (closed_loop r u hu v) (closed_loop r u hu _) _ ?_
  have h1 : C.thickFst.punctured ≫ C.toDisc ≫ u₀ ≫ groupPoint c =
      (C.thickFst.punctured ≫ u) ≫ groupPoint (pointsMap k H q.hom c) := by
    rw [← testHom_groupPoint, ← Category.assoc C.toDisc, ← hq]
    simp only [Category.assoc]
  rw [h1, loop, loop, tangentLoop_tangentAdjoint, inv_mul_cancel_right]

end Disc

section Maps

variable {R' : CommAlgCat.{u} k} {φ : R ⟶ R'} {C : DiscCover (X ⊗ testScheme R)}
  {C' : DiscCover (X ⊗ testScheme R')} (f : Hom (X ◁ testHom φ) C' C)

/-- A map of covers over the dual numbers. -/
def Hom.thick : Hom (X ◁ testHom (dualMap φ)) C'.thick C.thick :=
  (C'.thickFst.comp f rfl).lift (X ◁ testHom (dualMap φ))
    (by rw [whiskerLeft_testHom_comp, whiskerLeft_testHom_comp, dualι_dualMap])

theorem Hom.thick_fst : f.thick.off ≫ C.thickFst.off = C'.thickFst.off ≫ f.off ∧
    f.thick.punctured ≫ C.thickFst.punctured = C'.thickFst.punctured ≫ f.punctured :=
  ⟨Hom.lift_off_fst _ _ _, Hom.lift_punctured_fst _ _ _⟩

theorem Hom.closed_thick : C'.closed.off ≫ f.thick.off = f.off ≫ C.closed.off ∧
    C'.closed.punctured ≫ f.thick.punctured = f.punctured ≫ C.closed.punctured := by
  refine ⟨off_hom_ext ?_ ?_, punctured_hom_ext ?_ ?_⟩
  · rw [Category.assoc, f.thick_fst.1, Category.assoc, closed_comp_thickFst.1, ← Category.assoc,
      closed_comp_thickFst.1, Category.id_comp, Category.comp_id]
  · rw [Category.assoc, Hom.off_comp, ← Category.assoc, Hom.off_comp, Category.assoc,
      Category.assoc, Hom.off_comp, ← Category.assoc f.off, f.off_comp, Category.assoc,
      whiskerLeft_testHom_comp, whiskerLeft_testHom_comp, dualMap_dualπ]
  · rw [Category.assoc, f.thick_fst.2, Category.assoc, closed_comp_thickFst.2, ← Category.assoc,
      closed_comp_thickFst.2, Category.id_comp, Category.comp_id]
  · rw [Category.assoc, Hom.punctured_comp_puncι, Hom.punctured_comp_puncι_assoc, Category.assoc,
      Hom.punctured_comp_puncι, Hom.punctured_comp_puncι_assoc, whiskerLeft_testHom_comp,
      whiskerLeft_testHom_comp, dualMap_dualπ]

variable [Algebra.FinitePresentation k H] [QuasiCompact X.hom]
  {P : SchemeTorsor ((Spec (.of H)).asOver (Spec (.of k))) C.off} {τ : C.punctured ⟶ P.tot}
  (T₀ : C.Glued P τ) (hτ : τ ≫ P.proj = C.toOff)
  {P' : SchemeTorsor ((Spec (.of H)).asOver (Spec (.of k))) C'.off} {τ' : C'.punctured ⟶ P'.tot}
  (T₀' : C'.Glued P' τ') (hτ' : τ' ≫ P'.proj = C'.toOff)
  {ξ : Covector (X := bunStack X ((Spec (.of H)).asOver (Spec (.of k)))) (bunPoint R T₀.torsor)}
  {ξ' : Covector (X := bunStack X ((Spec (.of H)).asOver (Spec (.of k)))) (bunPoint R' T₀'.torsor)}
  (e : MapOver (X ◁ testHom φ) T₀'.torsor T₀.torsor)
  (he : T₀'.frame ≫ e.hom = f.disc ≫ T₀.frame)
  {γ : C.thick.punctured ⟶ (Spec (.of H)).asOver (Spec (.of k))}
  {γ' : C'.thick.punctured ⟶ (Spec (.of H)).asOver (Spec (.of k))}

include he in
/-- The value of a covector on a loop is one on **the constant deformation over other parameters**,
reglued by the loop. -/
theorem loopValue_eq_familyValue_comp (hγ' : C'.closed.punctured ≫ γ' = 1)
    (h : f.thick.punctured ≫ γ = γ') {T : C.thick.Glued (P.pullback C.thickFst.off)
      (lift (constantFrame hτ) γ ≫ (P.pullback C.thickFst.off).act)}
    {n : MapOver (X ◁ testHom (dualπ R)) T₀.torsor T.torsor}
    (hn : T₀.off.hom ≫ n.hom = (constantMap P).hom ≫ T.off.hom) : loopValue T₀' hτ' ξ' hγ' =
      familyValue ξ' (e.compOver n (whiskerLeft_testHom_comp (dualπ R) φ))
        (dualTangent (dualMap φ) (dualMap_dualπ φ)) := by
  let e₀ : MapOver f.off P' P := T₀.off.lift (T₀'.off.comp e) f.off f.off_comp
  have he₀ : e₀.hom ≫ T₀.off.hom = T₀'.off.hom ≫ e.hom := MapOver.lift_hom_fst _ _ _ _
  have heτ : τ' ≫ e₀.hom = f.punctured ≫ τ := by
    refine T₀.off.isPullback.hom_ext ?_ ?_
    · rw [Category.assoc, he₀, ← Category.assoc, T₀'.comp_off, Category.assoc, he, Category.assoc,
        T₀.comp_off, ← Category.assoc, ← f.punctured_comp_toDisc, Category.assoc]
    · rw [Category.assoc, e₀.isPullback.w, ← Category.assoc, hτ', Category.assoc, hτ,
        f.punctured_comp_toOff]
  let m : MapOver f.thick.off (P'.pullback C'.thickFst.off) (P.pullback C.thickFst.off) :=
    e₀.restrict f.thick.off f.thick_fst.1
  have hmτ : constantFrame hτ' ≫ m.hom = f.thick.punctured ≫ constantFrame hτ := by
    refine (P.isPullback_pullbackFst C.thickFst.off).hom_ext ?_ ?_
    · rw [Category.assoc, MapOver.restrict_hom_fst, ← Category.assoc, constantFrame_fst,
        Category.assoc, heτ, Category.assoc, constantFrame_fst, ← Category.assoc, ← f.thick_fst.2,
        Category.assoc]
    · rw [Category.assoc, m.isPullback.w, ← Category.assoc, constantFrame_proj, Category.assoc,
        constantFrame_proj, f.thick.punctured_comp_toOff]
  have hm₀ : (constantMap P').hom ≫ m.hom = e₀.hom ≫ (constantMap P).hom := by
    refine (P.isPullback_pullbackFst C.thickFst.off).hom_ext ?_ ?_
    · rw [Category.assoc, MapOver.restrict_hom_fst, ← Category.assoc, constantMap_fst,
        Category.id_comp, Category.assoc, constantMap_fst, Category.comp_id]
    · rw [Category.assoc, m.isPullback.w, ← Category.assoc, (constantMap P').isPullback.w,
        Category.assoc, Category.assoc, (constantMap P).isPullback.w, ← Category.assoc e₀.hom,
        e₀.isPullback.w, Category.assoc, f.closed_thick.1]
  refine loopValue_eq_familyValue T₀' hτ' ξ' hγ' (T' := T) (dualMap φ) (dualMap_dualπ φ) f.thick m 1
    ?_ ?_
  · rw [MonObj.comp_one, (P.pullback C.thickFst.off).action.act_one_point, comp_lift_assoc, hmτ, h]
  · refine (Category.assoc _ _ _).symm.trans ((congrArg (· ≫ _) he₀.symm).trans ?_)
    rw [Category.assoc, hn, ← Category.assoc, ← hm₀, Category.assoc]

variable (hξ : ∀ ⦃N : SchemeTorsor ((Spec (.of H)).asOver (Spec (.of k))) (X ⊗ testScheme (dual R))⦄
  (n : MapOver (X ◁ testHom (dualπ R)) T₀.torsor N) (δ : tangentVectors (dualπ R).hom)
  (δ' : tangentVectors ((bunStack X ((Spec (.of H)).asOver (Spec (.of k)))).p.map
    (bunHom (dualπ R) n ≫ bunHom φ e)).hom), (∀ a, δ'.1 a = φ.hom (δ.1 a)) →
    ξ'.toFun (bunHom (dualπ R) n ≫ bunHom φ e) δ' = φ.hom (ξ.toFun (bunHom (dualπ R) n) δ))

include he hξ in
/-- **The values of covectors on loops are compatible with maps of the parameters.** -/
theorem loopValue_map (hγ : C.closed.punctured ≫ γ = 1) (hγ' : C'.closed.punctured ≫ γ' = 1)
    (h : f.thick.punctured ≫ γ = γ') :
    loopValue T₀' hτ' ξ' hγ' = φ.hom (loopValue T₀ hτ ξ hγ) :=
  (loopValue_eq_familyValue_comp f T₀ hτ T₀' hτ' e he hγ' h
    (exists_reglued_constant T₀ hτ hγ).choose_spec.choose_spec).trans
      (hξ _ (dualTangent (𝟙 _) (Category.id_comp _)) (dualTangent (dualMap φ) (dualMap_dualπ φ))
        fun a ↦ (congrArg TrivSqZeroExt.snd (dualMap_apply φ a)).trans (zero_add _))

variable {Q Q' : CommAlgCat.{u} k} {r : R ⟶ Q} {u : C.punctured ⟶ testScheme Q}
  (hu : u ≫ testHom r = C.puncι ≫ snd X (testScheme R)) {r' : R' ⟶ Q'}
  {u' : C'.punctured ⟶ testScheme Q'}
  (hu' : u' ≫ testHom r' = C'.puncι ≫ snd X (testScheme R')) (ψ : Q ⟶ Q') (hψ : r ≫ ψ = φ ≫ r')
  (hψ' : u' ≫ testHom ψ = f.punctured ≫ u)

include hψ hψ' in
omit [Algebra.FinitePresentation k H] [QuasiCompact X.hom] in
/-- The loops `1 + ε v` along maps of the parameters. -/
theorem thick_comp_loop (v : tangentSpace k H Q) :
    f.thick.punctured ≫ loop r u hu v = loop r' u' hu' (tangentBaseChange ψ.hom v) := by
  refine (comp_tangentLoop r _ _ _ _ v rfl rfl).trans
    (tangentLoop_baseChange r _ _ _ φ ψ r' hψ _ _ _ ?_ ?_ v).symm
  · rw [Category.assoc, hψ', ← Category.assoc, ← f.thick_fst.2, Category.assoc]
  · rw [Hom.punctured_comp_puncι_assoc, whiskerLeft_snd, Category.assoc]

include he hξ hψ hψ' in
/-- **Residue forms are compatible with maps of the parameters.** -/
theorem residueForm_map (v : tangentSpace k H Q) :
    residueForm r' u' hu' T₀' hτ' ξ' (tangentBaseChange ψ.hom v) =
      φ.hom (residueForm r u hu T₀ hτ ξ v) :=
  loopValue_map f T₀ hτ T₀' hτ' e he hξ (closed_loop r u hu v) (closed_loop r' u' hu' _)
    (thick_comp_loop f hu hu' ψ hψ hψ' v)

end Maps

end SatakeTheory.CoarseFunctor.DiscCover

end
