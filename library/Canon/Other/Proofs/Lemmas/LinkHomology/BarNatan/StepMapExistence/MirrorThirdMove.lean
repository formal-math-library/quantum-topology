import Canon.Other.Proofs.Lemmas.LinkHomology.BarNatan.StepMapExistence.MirrorLeftColumns
import Canon.Other.Proofs.Lemmas.LinkHomology.BarNatan.StepMapExistence.MirrorRightColumns
import Canon.Other.Proofs.Lemmas.LinkHomology.BarNatan.StepMapExistence.StepUniqueness

/-!
# The formal maps of a third move in the second configuration exist

The brackets of the two sides retract onto one cone, and the columns of the two projections are
the links of the mirror images turned upside down, with their signs. These columns span both
projections. So projecting from the one side and including into the other gives a map that is
carried back by the projections, and its inverse.

## Main results

* `Canon.LinkHomology.ReidemeisterThreeData.exists_mirror_retraction_pair`;
* `Canon.LinkHomology.ReidemeisterThreeData.exists_isFormalMoveMap_mirror`;
* `Canon.LinkHomology.ReidemeisterMove.IsFormalMoveMap.homotopic_mirrorThree`.
-/

noncomputable section

namespace Canon.LinkHomology

open BarNatan UnorientedVirtualTangleDiagram VirtualTangleDiagram CategoryTheory Sum

/-- Coefficients along a list of states, on the right, gathered into one for each state. -/
theorem exists_sum_comp_eq {C : Type*} [Category C] [Preadditive C] {ι T : Type*} [Fintype ι]
    [DecidableEq ι] [Fintype T] {X : ι → C} {Y : C} (P : ι → Prop) [DecidablePred P] (s : T → ι)
    (hs : ∀ t, P (s t)) (a : ∀ t, X (s t) ⟶ Y) :
    ∃ c : ∀ j, X j ⟶ Y, ∀ {W : C} (L : ∀ j, W ⟶ X j),
      ∑ j with P j, L j ≫ c j = ∑ t, L (s t) ≫ a t := by
  obtain ⟨c, hc⟩ := exists_sum_eq (X := fun j => Opposite.op (X j)) P s hs fun t => (a t).op
  refine ⟨fun j => (c j).unop, fun {W} L => ?_⟩
  have h := congrArg Quiver.Hom.unop (hc fun j => (L j).op)
  simpa [unop_sum] using h

/-- A column of the one projection, carried degree by degree along a map of degree zero that
carries the projections back, is the column of the other. -/
theorem sum_layer_comp_column_of {k : Type*} [CommRing k] {D D' : LinkDiagram}
    {hD : (ofLinkDiagram D).IsPlanar} {hD' : (ofLinkDiagram D').IsPlanar}
    {Z : Mat_ (UndottedCob k 0)} {F : allStates k hD ⟶ allStates k hD'}
    {f : allStates k hD ⟶ Z} {f' : allStates k hD' ⟶ Z}
    (hF : IsDegreeZero k hD hD' F) (hf : F ≫ f' = f) {V : UndottedCob k 0}
    (u : ∀ z, Z.X z ⟶ V) {r : ℤ} (B : (ofLinkDiagram D).Layer r) :
    ∑ A : (ofLinkDiagram D').Layer r,
        (F (layerState B) (layerState A) :
          StateHom k hD hD' (layerState B) (layerState A)) ≫ ∑ z, f' (layerState A) z ≫ u z =
      ∑ z, f (layerState B) z ≫ u z := by
  classical
  refine ((Finset.sum_subtype (Finset.univ.filter fun A =>
      (ofLinkDiagram D').stateDegree A = r) (fun _ => Finset.mem_filter_univ _) fun A =>
        (F (layerState B) A : StateHom k hD hD' (layerState B) A) ≫
          ∑ z, f' A z ≫ u z).symm.trans
    (Finset.sum_subset (Finset.subset_univ _) fun A _ hA => ?_)).trans
      ((Finset.sum_congr rfl fun A _ => Preadditive.comp_sum _ _ _).trans
        (Finset.sum_comm.trans (Finset.sum_congr rfl fun z _ => ?_)))
  · rw [hF (layerState B) A fun e => hA (Finset.mem_filter.2 ⟨Finset.mem_univ _,
      e.trans ((add_zero _).trans B.2)⟩)]
    exact Limits.zero_comp
  · refine (Finset.sum_congr rfl fun A _ => (Category.assoc _ _ _).symm).trans
      ((Preadditive.sum_comp _ _ _).symm.trans (congrArg (· ≫ u z) ?_))
    exact (Mat_.comp_apply F f' (layerState B) z).symm.trans
      (congrFun (congrFun hf (layerState B)) z)

/-- A column of the one projection, carried along a composite through the common retract degree
by degree, is the column of the other. -/
theorem sum_layer_comp_column {k : Type*} [CommRing k] {D D' : LinkDiagram}
    {hD : (ofLinkDiagram D).IsPlanar} {hD' : (ofLinkDiagram D').IsPlanar}
    {Z : Mat_ (UndottedCob k 0)} {dZ : Z ⟶ Z}
    (R : DeformationRetraction (edgeMatrix k hD) dZ)
    (R' : DeformationRetraction (edgeMatrix k hD') dZ)
    (hF : IsDegreeZero k hD hD' (R.f ≫ R'.g)) {V : UndottedCob k 0} (u : ∀ z, Z.X z ⟶ V)
    {r : ℤ} (B : (ofLinkDiagram D).Layer r) :
    ∑ A : (ofLinkDiagram D').Layer r,
        ((R.f ≫ R'.g) (layerState B) (layerState A) :
          StateHom k hD hD' (layerState B) (layerState A)) ≫ ∑ z, R'.f (layerState A) z ≫ u z =
      ∑ z, R.f (layerState B) z ≫ u z :=
  sum_layer_comp_column_of hF (by rw [Category.assoc, R'.g_f, Category.comp_id]) u B

namespace ReidemeisterThreeData

variable (k : Type*) [CommRing k] {D D' : LinkDiagram}
  (M : ReidemeisterThreeData D.mirror D'.mirror)
  (hD : (ofLinkDiagram D).IsPlanar) (hD' : (ofLinkDiagram D').IsPlanar)

/-- The columns at the kept layer and at the middle state of maps that restrict there to the two
projections onto the common retract are the links of the mirror images turned upside down. -/
theorem mirrorEntry_columns {Z : Mat_ (UndottedCob k 0)}
    {X : Z ⟶ (layerStates M.mirrorOuterEmb k hD
      (triangleState M.mirrorCornerEmb M.mirrorBase true)).pt}
    {Y : Z ⟶ blockStates M.mirrorOuterEmb k hD
      (triangleState M.mirrorCornerEmb M.mirrorBase false (true, false))}
    {f : allStates k hD ⟶ Z} {f' : allStates k hD' ⟶ Z}
    (hX : f ≫ X = (layeredSplitting
      (L := fun j => triangleState M.mirrorCornerEmb M.mirrorBase (Equiv.swap false true j)) k hD
      (M.isTriangleMove_mirror.bijective_triangleState (Equiv.swap false true))).π false)
    (hX' : f' ≫ X = (layeredSplitting
      (L := fun j => triangleState M.mirrorSlidCornerEmb M.mirrorSlidBase (Equiv.swap false true j))
      k hD' (M.isTriangleMove_mirror.symm.bijective_triangleState (Equiv.swap false true))).π false
        ≫ (M.isTriangleMove_mirror.layersIso hD hD' k).inv)
    (hY : f ≫ Y = (layeredSplitting
      (L := fun j => triangleState M.mirrorCornerEmb M.mirrorBase (Equiv.swap false true j)) k hD
      (M.isTriangleMove_mirror.bijective_triangleState (Equiv.swap false true))).π true ≫
        M.isTriangleMove_mirror.squareProjection hD k)
    (hY' : f' ≫ Y = (layeredSplitting
      (L := fun j => triangleState M.mirrorSlidCornerEmb M.mirrorSlidBase (Equiv.swap false true j))
      k hD' (M.isTriangleMove_mirror.symm.bijective_triangleState (Equiv.swap false true))).π true ≫
        M.isTriangleMove_mirror.symm.squareProjection hD' k ≫
          (M.isTriangleMove_mirror.middleIso hD hD' k).inv) :
    let Λ := layerStates M.mirrorOuterEmb k hD (triangleState M.mirrorCornerEmb M.mirrorBase true)
    (∀ q B, (∀ A, (f ≫ X ≫ Λ.π q) A B =
        mirrorEntry k hD hD A (M.mirrorBlock true q B)
          (M.leftLink ((M.mirrorBlock true q B)ᶜ : Finset (Fin D.numCrossings))
            (Aᶜ : Finset (Fin D.numCrossings)))) ∧
      ∀ A, (f' ≫ X ≫ Λ.π q) A B = mirrorEntry k hD' hD A (M.mirrorBlock true q B)
        (M.rightLink ((M.mirrorBlock true q B)ᶜ : Finset (Fin D.numCrossings))
          (Aᶜ : Finset (Fin D'.numCrossings)))) ∧
    ∀ B, (∀ A, (f ≫ Y) A B =
        mirrorEntry k hD hD A (M.mirrorBlock false (true, false) B)
          (M.leftLink ((M.mirrorBlock false (true, false) B)ᶜ : Finset (Fin D.numCrossings))
            (Aᶜ : Finset (Fin D.numCrossings)))) ∧
      ∀ A, (f' ≫ Y) A B = mirrorEntry k hD' hD A (M.mirrorBlock false (true, false) B)
        (M.rightLink ((M.mirrorBlock false (true, false) B)ᶜ : Finset (Fin D.numCrossings))
          (Aᶜ : Finset (Fin D'.numCrossings))) := by
  have hm := M.isTriangleMove_mirror
  intro Λ
  refine ⟨fun q B => ?_, fun B => ?_⟩
  · refine ⟨fun A => ?_, fun A => ?_⟩
    · exact (congrFun (congrFun ((Category.assoc _ _ _).symm.trans
        (congrArg (· ≫ Λ.π q) hX)) A) B).trans (M.mirrorEntry_left_layer k hD q B A).symm
    · refine (congrFun (congrFun ((Category.assoc _ _ _).symm.trans
        ((congrArg (· ≫ Λ.π q) hX').trans ?_)) A) B).trans
          (M.mirrorEntry_right_layer k hD hD' q B A).symm
      refine (Category.assoc _ _ _).trans (congrArg (_ ≫ ·) ((Iso.inv_comp_eq _).2 ?_))
      refine Eq.trans ?_ (Category.assoc _ _ _)
      refine Eq.trans ?_ (congrArg (fun G => G ≫ (hm.layerIso hD hD' k q).inv)
        (Limits.Bicone.isoOfEquiv_hom_comp_π _ _ _ _ q)).symm
      exact ((Category.assoc _ _ _).trans ((congrArg (_ ≫ ·)
        (hm.layerIso hD hD' k q).hom_inv_id).trans (Category.comp_id _))).symm
  · refine ⟨fun A => ?_, fun A => ?_⟩
    · rw [hY]
      exact (M.mirrorEntry_left_middle k hD B A).symm
    · rw [hY']
      exact (M.mirrorEntry_right_middle k hD hD' B A).symm

/-- At a state of the retract the columns of the two projections are taken by one family. -/
theorem exists_mirrorEntry_column {Z : Mat_ (UndottedCob k 0)}
    {X : Z ⟶ (layerStates M.mirrorOuterEmb k hD
      (triangleState M.mirrorCornerEmb M.mirrorBase true)).pt}
    {Y : Z ⟶ blockStates M.mirrorOuterEmb k hD
      (triangleState M.mirrorCornerEmb M.mirrorBase false (true, false))}
    {f : allStates k hD ⟶ Z} {f' : allStates k hD' ⟶ Z}
    (hX : f ≫ X = (layeredSplitting
      (L := fun j => triangleState M.mirrorCornerEmb M.mirrorBase (Equiv.swap false true j)) k hD
      (M.isTriangleMove_mirror.bijective_triangleState (Equiv.swap false true))).π false)
    (hX' : f' ≫ X = (layeredSplitting
      (L := fun j => triangleState M.mirrorSlidCornerEmb M.mirrorSlidBase (Equiv.swap false true j))
      k hD' (M.isTriangleMove_mirror.symm.bijective_triangleState (Equiv.swap false true))).π false
        ≫ (M.isTriangleMove_mirror.layersIso hD hD' k).inv)
    (hY : f ≫ Y = (layeredSplitting
      (L := fun j => triangleState M.mirrorCornerEmb M.mirrorBase (Equiv.swap false true j)) k hD
      (M.isTriangleMove_mirror.bijective_triangleState (Equiv.swap false true))).π true ≫
        M.isTriangleMove_mirror.squareProjection hD k)
    (hY' : f' ≫ Y = (layeredSplitting
      (L := fun j => triangleState M.mirrorSlidCornerEmb M.mirrorSlidBase (Equiv.swap false true j))
      k hD' (M.isTriangleMove_mirror.symm.bijective_triangleState (Equiv.swap false true))).π true ≫
        M.isTriangleMove_mirror.symm.squareProjection hD' k ≫
          (M.isTriangleMove_mirror.middleIso hD hD' k).inv) :
    ∀ J, M.InSummand Jᶜ → ∃ u : ∀ z, Z.X z ⟶ (⟨stateSmoothing hD J⟩ : UndottedCob k 0),
      (∀ A, mirrorEntry k hD hD A J (M.leftLink Jᶜ Aᶜ) = ∑ z, f A z ≫ u z) ∧
        ∀ A, mirrorEntry k hD' hD A J (M.rightLink Jᶜ Aᶜ) = ∑ z, f' A z ≫ u z := by
  intro J hJ
  obtain ⟨layer, middle⟩ := M.mirrorEntry_columns k hD hD' hX hX' hY hY'
  obtain ⟨i, q, B, hi | ⟨hi, hq⟩, rfl⟩ := M.exists_mirrorBlock_eq hJ
  · subst hi
    let Λ := layerStates M.mirrorOuterEmb k hD
      (triangleState M.mirrorCornerEmb M.mirrorBase true)
    exact ⟨fun z => (X ≫ Λ.π q) z B,
      fun A => ((layer q B).1 A).symm.trans (Mat_.comp_apply f (X ≫ Λ.π q) A B),
      fun A => ((layer q B).2 A).symm.trans (Mat_.comp_apply f' (X ≫ Λ.π q) A B)⟩
  · subst hi hq
    exact ⟨fun z => Y z B, fun A => ((middle B).1 A).symm.trans (Mat_.comp_apply _ _ _ _),
      fun A => ((middle B).2 A).symm.trans (Mat_.comp_apply _ _ _ _)⟩

open Classical in
/-- Both codes retract onto one matrix, with maps of degree zero between them, such that the
columns of the two projections at the states of the retract are the upside-down links of the
mirror images and span both projections. -/
theorem exists_mirror_retraction_pair :
    ∃ (Z : Mat_ (UndottedCob k 0)) (dZ : Z ⟶ Z)
      (R : DeformationRetraction (edgeMatrix k hD) dZ)
      (R' : DeformationRetraction (edgeMatrix k hD') dZ),
      (IsDegreeZero k hD hD' (R.f ≫ R'.g) ∧ IsHomogeneousMatrix 0 (R.f ≫ R'.g)) ∧
      (IsDegreeZero k hD' hD (R'.f ≫ R.g) ∧ IsHomogeneousMatrix 0 (R'.f ≫ R.g)) ∧
      (∀ J, M.InSummand Jᶜ → ∃ u : ∀ z, Z.X z ⟶ (⟨stateSmoothing hD J⟩ : UndottedCob k 0),
        (∀ A, mirrorEntry k hD hD A J (M.leftLink Jᶜ Aᶜ) = ∑ z, R.f A z ≫ u z) ∧
        ∀ A, mirrorEntry k hD' hD A J (M.rightLink Jᶜ Aᶜ) = ∑ z, R'.f A z ≫ u z) ∧
      ∀ z, ∃ c : ∀ J, (⟨stateSmoothing hD J⟩ : UndottedCob k 0) ⟶ Z.X z,
        (∀ A, R.f A z = ∑ J with M.InSummand Jᶜ,
          mirrorEntry k hD hD A J (M.leftLink Jᶜ Aᶜ) ≫ c J) ∧
        ∀ A, R'.f A z = ∑ J with M.InSummand Jᶜ,
          mirrorEntry k hD' hD A J (M.rightLink Jᶜ Aᶜ) ≫ c J := by
  classical
  have hm := M.isTriangleMove_mirror
  obtain ⟨Z, dZ, deg, R, R', ⟨hR, hR'⟩, ⟨⟨hf, hg⟩, hf', hg'⟩, X, Y, ⟨hX, hX'⟩, ⟨hY, hY'⟩,
      P, Q, hPQ⟩ :=
    exists_common_retraction_odd (k := k) hm hD hD' M.numNegative_eq_mirror M.mirrorBase_two
  let Λ := layerStates M.mirrorOuterEmb k hD (triangleState M.mirrorCornerEmb M.mirrorBase true)
  obtain ⟨layer, middle⟩ := M.mirrorEntry_columns k hD hD' hX hX' hY hY'
  refine ⟨Z, dZ, R, R', ⟨hR.1.comp hR'.2 (add_zero 0), hf.comp_eq hg'⟩,
    ⟨hR'.1.comp hR.2 (add_zero 0), hf'.comp_eq hg⟩,
    M.exists_mirrorEntry_column k hD hD' hX hX' hY hY', fun z => ?_⟩
  let s : (Bool × Bool) × Finset M.Outer ⊕ Finset M.Outer → Finset (Fin D.numCrossings) :=
    Sum.elim (fun x => M.mirrorBlock true x.1 x.2) (M.mirrorBlock false (true, false))
  have hs : ∀ t, M.InSummand ((s t)ᶜ : Finset (Fin D.numCrossings)) := by
    rintro (x | B)
    · exact M.inSummand_compl_mirrorBlock.2 (.inl rfl)
    · exact M.inSummand_compl_mirrorBlock.2 (.inr rfl)
  let a : ∀ t, (⟨stateSmoothing hD (s t)⟩ : UndottedCob k 0) ⟶ Z.X z := fun t => match t with
    | inl x => (Λ.ι x.1 ≫ P) x.2 z
    | inr B => Q B z
  obtain ⟨c, hc⟩ := exists_sum_comp_eq
    (X := fun J => (⟨stateSmoothing hD J⟩ : UndottedCob k 0))
    (fun J => M.InSummand Jᶜ) s hs a
  have span : ∀ {W : Mat_ (UndottedCob k 0)} (G : W ⟶ Z) (A : W.ι),
      G A z = ∑ x : (Bool × Bool) × Finset M.Outer,
          (G ≫ X ≫ Λ.π x.1) A x.2 ≫ (Λ.ι x.1 ≫ P) x.2 z +
        ∑ B, (G ≫ Y) A B ≫ Q B z := by
    intro W G A
    have gen : ∀ {U V L Z' : Mat_ (UndottedCob k 0)} {T : Bool × Bool → Mat_ (UndottedCob k 0)}
        (π : ∀ q, L ⟶ T q) (ι : ∀ q, T q ⟶ L) (g : U ⟶ V) (x : V ⟶ L) (p : L ⟶ Z'),
        ∑ q, π q ≫ ι q = 𝟙 L → g ≫ x ≫ p = ∑ q, (g ≫ x ≫ π q) ≫ (ι q ≫ p) := by
      intro U V L Z' T π ι g x p hone
      conv_lhs => rw [← Category.id_comp p, ← hone]
      simp only [Preadditive.comp_sum, Preadditive.sum_comp, Category.assoc]
    have h : G = ∑ q, (G ≫ X ≫ Λ.π q) ≫ (Λ.ι q ≫ P) + (G ≫ Y) ≫ Q := by
      refine ((Category.comp_id G).symm.trans (congrArg (G ≫ ·) hPQ.symm)).trans
        ((Preadditive.comp_add _ _ _ _ _ _).trans
          (congrArg₂ (fun a b => a + b)
            (gen Λ.π Λ.ι G X P (Mat_.sigmaBicone_total _)) (Category.assoc _ _ _).symm))
    refine (congrFun (congrFun h A) z).trans ((Mat_.add_apply _ _ _ _).trans
      (congrArg₂ (· + ·) ?_ (Mat_.comp_apply _ _ _ _)))
    exact ((Mat_.sum_apply (M := W) (N := Z) _ _ A z).trans (Finset.sum_congr rfl fun q _ =>
      Mat_.comp_apply _ _ A z)).trans
      (Fintype.sum_prod_type fun x : (Bool × Bool) × Finset M.Outer =>
        (G ≫ X ≫ Λ.π x.1) A x.2 ≫ (Λ.ι x.1 ≫ P) x.2 z).symm
  refine ⟨c, fun A => ?_, fun A => ?_⟩
  · refine ((span R.f A).trans ?_).trans
      (hc fun J => mirrorEntry k hD hD A J (M.leftLink Jᶜ Aᶜ)).symm
    rw [Fintype.sum_sum_type]
    exact congrArg₂ (· + ·)
      (Finset.sum_congr rfl fun x _ => congrArg (· ≫ _) ((layer x.1 x.2).1 A))
      (Finset.sum_congr rfl fun B _ => congrArg (· ≫ _) ((middle B).1 A))
  · refine ((span R'.f A).trans ?_).trans
      (hc fun J => mirrorEntry k hD' hD A J (M.rightLink Jᶜ Aᶜ)).symm
    rw [Fintype.sum_sum_type]
    exact congrArg₂ (· + ·)
      (Finset.sum_congr rfl fun x _ => congrArg (· ≫ _) ((layer x.1 x.2).2 A))
      (Finset.sum_congr rfl fun B _ => congrArg (· ≫ _) ((middle B).2 A))

/-- A chain map of degree zero that is carried back by the two projections, and one the other
way. -/
theorem exists_isFormalMoveMap_mirror :
    (∃ φ, (ReidemeisterMove.mirrorThree M).IsFormalMoveMap k hD hD' φ ∧ IsHomogeneousMap 0 φ) ∧
      ∃ φ, (ReidemeisterMove.mirrorThree M).IsFormalInverseMoveMap k hD hD' φ ∧
        IsHomogeneousMap 0 φ := by
  classical
  obtain ⟨Z, dZ, R, R', ⟨hF, hFh⟩, ⟨hG, hGh⟩, col, -⟩ :=
    M.exists_mirror_retraction_pair k hD hD'
  obtain ⟨φ, hφ⟩ := exists_hom_of_matrix hF
    (by rw [← Category.assoc, R.comm_f, Category.assoc, R'.comm_g, Category.assoc])
  obtain ⟨ψ, hψ⟩ := exists_hom_of_matrix hG
    (by rw [← Category.assoc, R'.comm_f, Category.assoc, R.comm_g, Category.assoc])
  refine ⟨⟨φ, fun r B J hJ => ?_, fun r S S' => ?_⟩, ψ, fun r B J hJ => ?_, fun r S S' => ?_⟩
  · simp only [hφ]
    obtain ⟨u, hl, hr⟩ := col _ hJ
    exact ((Finset.sum_congr rfl fun A' _ => congrArg (_ ≫ ·) (hr (layerState A'))).trans
      (sum_layer_comp_column R R' hF u B)).trans (hl (layerState B)).symm
  · exact (congrArg (· ∈ UndottedCob.homDegree k 0 _ _) (hφ r S S')).mpr (hFh _ _)
  · simp only [hψ]
    obtain ⟨u, hl, hr⟩ := col _ hJ
    exact ((Finset.sum_congr rfl fun A' _ => congrArg (_ ≫ ·) (hl (layerState A'))).trans
      (sum_layer_comp_column R' R hG u B)).trans (hr (layerState B)).symm
  · exact (congrArg (· ∈ UndottedCob.homDegree k 0 _ _) (hψ r S S')).mpr (hGh _ _)

end ReidemeisterThreeData

namespace ReidemeisterMove

variable {k : Type*} [CommRing k] {D D' : LinkDiagram}
  {hD : (ofLinkDiagram D).IsPlanar} {hD' : (ofLinkDiagram D').IsPlanar}
  {M : ReidemeisterThreeData D.mirror D'.mirror}

/-- Any two formal maps of a third move in the second configuration are homotopic. -/
theorem IsFormalMoveMap.homotopic_mirrorThree
    {φ ψ : (ofLinkDiagram D).bracket k hD ⟶ (ofLinkDiagram D').bracket k hD'}
    (hφ : (mirrorThree M).IsFormalMoveMap k hD hD' φ)
    (hψ : (mirrorThree M).IsFormalMoveMap k hD hD' ψ) : Nonempty (Homotopy φ ψ) := by
  classical
  obtain ⟨Z, dZ, R, R', -, -, -, hZ⟩ := M.exists_mirror_retraction_pair k hD hD'
  exact hφ.nonempty_homotopy_mirrorThree R' (fun z => (hZ z).imp fun _ h => h.2) hψ

/-- Any two formal inverses of a third move in the second configuration are homotopic. -/
theorem IsFormalInverseMoveMap.homotopic_mirrorThree
    {φ ψ : (ofLinkDiagram D').bracket k hD' ⟶ (ofLinkDiagram D).bracket k hD}
    (hφ : (mirrorThree M).IsFormalInverseMoveMap k hD hD' φ)
    (hψ : (mirrorThree M).IsFormalInverseMoveMap k hD hD' ψ) : Nonempty (Homotopy φ ψ) := by
  classical
  obtain ⟨Z, dZ, R, R', -, -, -, hZ⟩ := M.exists_mirror_retraction_pair k hD hD'
  exact hφ.nonempty_homotopy_mirrorThree R (fun z => (hZ z).imp fun _ h => h.1) hψ

end ReidemeisterMove

end Canon.LinkHomology

end
