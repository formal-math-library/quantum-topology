import Canon.Other.Proofs.Lemmas.LinkHomology.ClarkMorrisonWalker.DottedDescent
import Canon.Other.Proofs.Lemmas.LinkHomology.ClarkMorrisonWalker.Comparison.PlainCobordism

/-!
# Dotted cobordisms among disoriented ones

Between markless diagrams, combinations of dotted cobordisms modulo Bar-Natan's relations map to
combinations of disoriented surfaces modulo the dotted disoriented relations, linearly and
compatibly with products and stacking.

## Main definitions

* `ClarkMorrisonWalker.plainHom`.

## Main results

* `ClarkMorrisonWalker.plainHom_localComp`.
-/

noncomputable section

namespace Canon.ClarkMorrisonWalker

open CategoryTheory BarNatan ComponentData LinkHomology Sum DisorientedSurface LocalPictures

variable {R : Type} [CommRing R] {ω : Rˣ} {rels : Set (DisorientedPicture R)}
  {S T U M : DisorientedSmoothing}

/-- The category of disoriented surfaces modulo the dotted relations. -/
abbrev DottedSurfaceCob (R : Type) [CommRing R] (ω : Rˣ) : Type 1 :=
  DisorientedLocalCob (dottedDisorientedRelations R ω)

/-- A relation glued beside a diagram is zero. -/
theorem ofCombination_glueRelation {r : DisorientedPicture R}
    (hr : r ∈ rels) (T : DisorientedSmoothing) :
    (DisorientedLocalCob.ofCombination (glueRelation T r) :
      (DisorientedLocalCob.of _ : DisorientedLocalCob rels) ⟶ DisorientedLocalCob.of T) = 0 :=
  (CategoryTheory.Quotient.functor_map_eq_iff _ (glueRelation T r)
    (0 : Free.of R (DisorientedSmoothing.disjointUnion T r.1) ⟶ Free.of R T)).2 (by
    simpa [relationHom] using DottedDescent.glueRelation_mem hr T)

/-- The class of a multiple of a glued picture. -/
theorem ofCombination_glueRelation_single (T : DisorientedSmoothing)
    (Q : DisorientedSurface M DisorientedSmoothing.empty) (c : R) :
    (DisorientedLocalCob.ofCombination (glueRelation T ⟨M, Finsupp.single Q c⟩) :
      (DisorientedLocalCob.of _ : DisorientedLocalCob rels) ⟶ DisorientedLocalCob.of T) =
      c • DisorientedLocalCob.ofSurface (insertPicture T Q) := by
  rw [DottedDescent.glueRelation_single]
  rfl

/-- Classes of combinations respect differences. -/
theorem ofCombination_sub
    (a b : DottedDisorientedCobordism S T →₀ R) : (DisorientedLocalCob.ofCombination (a - b) :
      (DisorientedLocalCob.of S : DisorientedLocalCob rels) ⟶ DisorientedLocalCob.of T) =
      DisorientedLocalCob.ofCombination a - DisorientedLocalCob.ofCombination b := by
  let : Preadditive (CategoryTheory.Quotient (relationHom rels)) :=
    CategoryTheory.Quotient.preadditive _ (DisorientedLocalCob.relationHom_add rels)
  have := CategoryTheory.Quotient.functor_additive _ (DisorientedLocalCob.relationHom_add rels)
  exact Functor.map_sub (CategoryTheory.Quotient.functor (relationHom rels))
    (X := Free.of R S) (Y := Free.of R T)

/-- Classes of combinations respect sums. -/
theorem ofCombination_add (a b : DottedDisorientedCobordism S T →₀ R) :
    (DisorientedLocalCob.ofCombination (a + b) :
      (DisorientedLocalCob.of S : DisorientedLocalCob rels) ⟶ DisorientedLocalCob.of T) =
      DisorientedLocalCob.ofCombination a + DisorientedLocalCob.ofCombination b := by
  rw [← sub_neg_eq_add a b, ofCombination_sub, ← zero_sub, ofCombination_sub]
  exact (congrArg _ (zero_sub _)).trans (sub_neg_eq_add _ _)

/-- The class of a difference of combinations glued beside a diagram. -/
theorem ofCombination_glueRelation_sub (T : DisorientedSmoothing)
    (r s : DisorientedSurface M DisorientedSmoothing.empty →₀ R) :
    (DisorientedLocalCob.ofCombination (glueRelation T ⟨M, r - s⟩) :
      (DisorientedLocalCob.of _ : DisorientedLocalCob rels) ⟶ DisorientedLocalCob.of T) =
      DisorientedLocalCob.ofCombination (glueRelation T ⟨M, r⟩) -
        DisorientedLocalCob.ofCombination (glueRelation T ⟨M, s⟩) :=
  (congrArg _ (DottedDescent.glueRelation_sub T r s)).trans (ofCombination_sub _ _)

/-- A glued picture of a relation with one picture vanishes. -/
theorem ofSurface_insertPicture_eq_zero (T : DisorientedSmoothing)
    {Q : DisorientedSurface M DisorientedSmoothing.empty}
    (hr : (⟨M, Finsupp.single Q 1⟩ : DisorientedPicture R) ∈ rels) :
    (DisorientedLocalCob.ofSurface (insertPicture T Q) :
      (DisorientedLocalCob.of _ : DisorientedLocalCob rels) ⟶ DisorientedLocalCob.of T) = 0 :=
  (one_smul R _).symm.trans
    ((ofCombination_glueRelation_single T Q 1).symm.trans (ofCombination_glueRelation hr T))

/-- The glued pictures of a relation with two pictures have one class. -/
theorem ofSurface_insertPicture_sub_eq_zero (T : DisorientedSmoothing)
    {Q Q' : DisorientedSurface M DisorientedSmoothing.empty}
    (hr : (⟨M, Finsupp.single Q 1 - Finsupp.single Q' 1⟩ : DisorientedPicture R) ∈
      rels) :
    (DisorientedLocalCob.ofSurface (insertPicture T Q) :
      (DisorientedLocalCob.of _ : DisorientedLocalCob rels) ⟶ DisorientedLocalCob.of T) -
      DisorientedLocalCob.ofSurface (insertPicture T Q') = 0 := by
  have hq (P : DisorientedSurface M DisorientedSmoothing.empty) :
      (DisorientedLocalCob.ofSurface (insertPicture T P) :
        (DisorientedLocalCob.of _ : DisorientedLocalCob rels) ⟶ DisorientedLocalCob.of T) =
        DisorientedLocalCob.ofCombination (glueRelation T ⟨M, Finsupp.single P 1⟩) :=
    ((ofCombination_glueRelation_single T P (1 : R)).trans (one_smul R _)).symm
  exact (congrArg₂ (· - ·) (hq Q) (hq Q')).trans
    ((ofCombination_glueRelation_sub T _ _).symm.trans (ofCombination_glueRelation hr T))

/-- The glued pictures of a relation with three pictures add up. -/
theorem ofSurface_insertPicture_sub_sub_eq_zero (T : DisorientedSmoothing)
    {Q Q' Q'' : DisorientedSurface M DisorientedSmoothing.empty}
    (hr : (⟨M, Finsupp.single Q 1 - Finsupp.single Q' 1 - Finsupp.single Q'' 1⟩ :
      DisorientedPicture R) ∈ rels) :
    (DisorientedLocalCob.ofSurface (insertPicture T Q) :
      (DisorientedLocalCob.of _ : DisorientedLocalCob rels) ⟶ DisorientedLocalCob.of T) -
      DisorientedLocalCob.ofSurface (insertPicture T Q') -
      DisorientedLocalCob.ofSurface (insertPicture T Q'') = 0 := by
  have hq (P : DisorientedSurface M DisorientedSmoothing.empty) :
      (DisorientedLocalCob.ofSurface (insertPicture T P) :
        (DisorientedLocalCob.of _ : DisorientedLocalCob rels) ⟶ DisorientedLocalCob.of T) =
        DisorientedLocalCob.ofCombination (glueRelation T ⟨M, Finsupp.single P 1⟩) :=
    ((ofCombination_glueRelation_single T P (1 : R)).trans (one_smul R _)).symm
  rw [hq Q, hq Q', hq Q'']
  exact ((congrArg (fun z => z - DisorientedLocalCob.ofCombination
      (glueRelation T ⟨M, Finsupp.single Q'' 1⟩)) (ofCombination_glueRelation_sub T _ _).symm).trans
    (ofCombination_glueRelation_sub T _ _).symm).trans (ofCombination_glueRelation hr T)

/-- Homeomorphic surfaces have one class. -/
theorem ofSurface_congr {f g : DisorientedSurface S T}
    (h : f.IsHomeomorphic g) : (DisorientedLocalCob.ofSurface f :
      (DisorientedLocalCob.of S : DisorientedLocalCob rels) ⟶ DisorientedLocalCob.of T) =
      DisorientedLocalCob.ofSurface g :=
  congrArg (fun c => DisorientedLocalCob.ofCombination (Finsupp.single c 1))
    (DottedDisorientedCobordism.mk_eq_mk_iff.2 h)

variable [IsEmpty S.Mark] [IsEmpty T.Mark] [IsEmpty U.Mark]

variable (rels) in
/-- A combination of cobordisms as a combination of surfaces without seams. -/
def plainLinear : (Cobordism (Smoothing.ofCircles S.Circle) (Smoothing.ofCircles T.Circle) →₀ R)
    →ₗ[R] ((DisorientedLocalCob.of S : DisorientedLocalCob rels) ⟶ DisorientedLocalCob.of T) :=
  Finsupp.linearCombination R fun f => DisorientedLocalCob.ofSurface (plainSurface f)

/-- A cobordism glued to a picture on renamed circles is stacked on the glued picture. -/
theorem ofSurface_plainSurface_glue [IsEmpty M.Mark] {m : ℕ}
    (X : Cobordism (Smoothing.ofCircles S.Circle)
      ((Smoothing.ofCircles T.Circle).addCircles (Fin m)))
    (e : Fin m ≃ M.Circle) (P : Cobordism (Smoothing.ofCircles (Fin m)) Smoothing.empty)
    {P' : Cobordism (Smoothing.ofCircles M.Circle) Smoothing.empty}
    (hP : P'.components = P.components.map (ComponentData.map
      (atomMap (S := Smoothing.ofCircles M.Circle) (T := Smoothing.empty) e id id)))
    {Q : DisorientedSurface M DisorientedSmoothing.empty}
    (hQ : Q.IsHomeomorphic (plainSurface P')) :
    (DisorientedLocalCob.ofSurface (plainSurface
      (X.comp (Cobordism.sideBySide (Cobordism.id (Smoothing.ofCircles T.Circle)) P))) :
        (DisorientedLocalCob.of S : DisorientedLocalCob rels) ⟶ DisorientedLocalCob.of T) =
      DisorientedLocalCob.ofSurface (T := DisorientedSmoothing.disjointUnion T M)
        (plainSurface (T := DisorientedSmoothing.disjointUnion T M)
          (X.comp (Cobordism.relabel (S := (Smoothing.ofCircles T.Circle).addCircles (Fin m))
            (T := Smoothing.ofCircles (T.Circle ⊕ M.Circle))
            ((Equiv.refl T.Circle).sumCongr e) rfl))) ≫
        DisorientedLocalCob.ofSurface (insertPicture T Q) := by
  rw [DisorientedLocalCob.ofSurface_comp]
  refine ofSurface_congr (IsHomeomorphic.symm
    ((IsHomeomorphic.stack (isHomeomorphic_refl _) (isHomeomorphic_insertPicture hQ)).trans ?_))
  refine (isHomeomorphic_plainSurface_comp _ _).trans ?_
  rw [Cobordism.assoc, Cobordism.relabel_comp_eq (ε' := Equiv.refl T.Circle) (hm' := rfl)
    (f := Cobordism.sideBySide (Cobordism.id (Smoothing.ofCircles T.Circle)) P)]
  · rw [show Cobordism.relabel (S := Smoothing.ofCircles T.Circle)
        (T := Smoothing.ofCircles T.Circle) (Equiv.refl T.Circle) rfl = Cobordism.id _ from
      Cobordism.ext (by
        rw [Cobordism.relabel_components, Cobordism.id_components]
        conv_rhs => rw [← Multiset.map_id' (Cobordism.idComponents _)]
        exact Multiset.map_congr rfl fun p _ => ComponentData.ext (by simp [atomMap]) rfl rfl),
      Cobordism.comp_id]
    exact isHomeomorphic_refl _
  · simp only [Cobordism.sideBySide, hP, Multiset.map_add, Multiset.map_map]
    congr 1 <;> refine Multiset.map_congr rfl fun q _ => ?_ <;>
    · simp only [Function.comp_apply, ComponentData.map_map]
      congr 1
      funext a
      rcases a with a | a | a <;> first | exact a.elim0 | rfl

/-- Components can be compared by their three data. -/
local instance {A : Type} [DecidableEq A] : DecidableEq (ComponentData A) := fun p q =>
  decidable_of_iff (p.boundary = q.boundary ∧ p.degree = q.degree ∧ p.dots = q.dots)
    ComponentData.ext_iff.symm

/-- The pictures of the dotted relations are the surfaces of those of Bar-Natan. -/
theorem relationPictures_plainSurface :
    (closedRegion 0).IsHomeomorphic (plainSurface (Cobordism.closedSurface 0 0)) ∧
    (withDots (closedRegion 0) fun _ => 1).IsHomeomorphic
      (plainSurface (Cobordism.closedSurface 0 1)) ∧
    (withDots disc fun _ => 2).IsHomeomorphic (plainSurface (Cobordism.caps fun _ => 2)) ∧
    (twoCircles true).IsHomeomorphic (plainSurface (Cobordism.tube false true Bool.false_ne_true)) ∧
    ∀ b, (withDots (twoCircles false) fun s => if inl b ∈ s then 1 else 0).IsHomeomorphic
      (plainSurface (Cobordism.caps fun c => if c = b then 1 else 0)) := by
  refine ⟨isHomeomorphic_of_flat rfl, isHomeomorphic_of_flat rfl, ?_, ?_, fun b => ?_⟩
  · have : IsEmpty (withDots disc fun _ => 2).Seam := inferInstanceAs (IsEmpty Empty)
    refine isHomeomorphic_of_flat ?_
    have : IsEmpty disc.Seam := inferInstanceAs (IsEmpty Empty)
    have h : disc.flat = {⟨{inl ()}, 4, 0⟩} :=
      (flat_ofPieces (S := DisorientedSmoothing.ofCircles Unit) (T := DisorientedSmoothing.empty)
        (Z := Empty) _ _ _ (fun _ => ()) _ (fun _ => ()) fun _ => rfl).trans (by decide)
    have hd : (withDots disc fun _ => 2).flat =
        disc.flat.map fun p => ⟨p.boundary, p.degree, 2⟩ :=
      by simp only [flat, withDots, Multiset.map_map]; rfl
    rw [hd, h,
      flat_plainSurface (S := DisorientedSmoothing.ofCircles Unit)
        (T := DisorientedSmoothing.empty)]
    decide +kernel
  · refine isHomeomorphic_of_flat ?_
    rw [DottedDescent.flat_twoCircles,
      flat_plainSurface (S := DisorientedSmoothing.ofCircles Bool)
        (T := DisorientedSmoothing.empty)]
    decide +kernel
  · refine isHomeomorphic_of_flat ?_
    rw [DottedDescent.flat_withDots (M := DisorientedSmoothing.ofCircles Bool),
      DottedDescent.flat_twoCircles,
      flat_plainSurface (S := DisorientedSmoothing.ofCircles Bool)
        (T := DisorientedSmoothing.empty)]
    revert b
    decide +kernel

/-- The cobordisms of Bar-Natan's relations on renamed circles. -/
theorem relationPictures_components :
    ((Cobordism.caps fun _ : Unit => 2).components =
      (Cobordism.caps fun _ : Fin 1 => 2).components.map
        (ComponentData.map (atomMap (T := Smoothing.empty) (Equiv.ofUnique (Fin 1) Unit) id id))) ∧
    ((Cobordism.tube false true Bool.false_ne_true).components =
      (Cobordism.tube (0 : Fin 2) 1 Fin.zero_ne_one).components.map
        (ComponentData.map (atomMap (T := Smoothing.empty) finTwoEquiv id id))) ∧
    ((Cobordism.caps fun c : Bool => if c = false then 1 else 0).components =
      (Cobordism.caps (![1, 0] : Fin 2 → ℕ)).components.map
        (ComponentData.map (atomMap (T := Smoothing.empty) finTwoEquiv id id))) ∧
    (Cobordism.caps fun c : Bool => if c = true then 1 else 0).components =
      (Cobordism.caps (![0, 1] : Fin 2 → ℕ)).components.map
        (ComponentData.map (atomMap (T := Smoothing.empty) finTwoEquiv id id)) := by
  decide +kernel

/-- The combinations that Bar-Natan's dotted relations kill go to zero. -/
theorem plainLinear_eq_zero
    {z : Cobordism (Smoothing.ofCircles S.Circle) (Smoothing.ofCircles T.Circle) →₀ R}
    (hz : z ∈ localSubmodule (dottedRelations R) _ _) :
    plainLinear (dottedDisorientedRelations R ω) z = 0 := by
  classical
  induction hz using Submodule.span_induction with
  | zero => exact map_zero _
  | add _ _ _ _ ha hb => rw [_root_.map_add, ha, hb, add_zero]
  | smul c _ _ ha => rw [map_smul, ha, smul_zero]
  | mem z hz =>
    obtain ⟨r, hr, X, rfl⟩ := hz
    obtain ⟨hs, hs₁, hd, ht, hp⟩ := relationPictures_plainSurface
    obtain ⟨ed, et, ep, ep'⟩ := relationPictures_components
    have hmap : ∀ (P : Cobordism (Smoothing.ofCircles (Fin r.1)) Smoothing.empty) (c : R),
        plainLinear (dottedDisorientedRelations R ω) (glueLocal X (Finsupp.single P c)) =
          c • DisorientedLocalCob.ofSurface (plainSurface (X.comp
            (Cobordism.sideBySide (Cobordism.id (Smoothing.ofCircles T.Circle)) P))) :=
      fun P c => by simp [plainLinear, glueLocal, Finsupp.mapDomain_single]
    have hsub : ∀ a b, plainLinear (dottedDisorientedRelations R ω) (glueLocal X (a - b)) =
        plainLinear (dottedDisorientedRelations R ω) (glueLocal X a) -
          plainLinear (dottedDisorientedRelations R ω) (glueLocal X b) := fun a b => by
      rw [glueLocal, Finsupp.mapDomain_sub, map_sub]; rfl
    simp only [dottedRelations, Set.mem_insert_iff, Set.mem_singleton_iff] at hr
    rcases hr with rfl | rfl | rfl | rfl
    · rw [hmap, one_smul, ofSurface_plainSurface_glue (M := DisorientedSmoothing.empty) X
        (Equiv.refl _) _ (P' := Cobordism.closedSurface 0 0) rfl hs,
        ofSurface_insertPicture_eq_zero T (by simp [dottedDisorientedRelations,
          dottedNeckRelations]),
        Limits.comp_zero]
    · rw [hsub, hmap, hmap, one_smul, one_smul,
        ofSurface_plainSurface_glue (M := DisorientedSmoothing.empty) X (Equiv.refl _) _
          (P' := Cobordism.closedSurface 0 1) rfl hs₁,
        ofSurface_plainSurface_glue (M := DisorientedSmoothing.empty) X (Equiv.refl _) _
          (P' := Cobordism.id Smoothing.empty) rfl
          (isHomeomorphic_plainSurface_id DisorientedSmoothing.empty).symm,
        ← Preadditive.comp_sub,
        ofSurface_insertPicture_sub_eq_zero T (by simp [dottedDisorientedRelations,
          dottedNeckRelations]),
        Limits.comp_zero]
    · rw [hmap, one_smul, ofSurface_plainSurface_glue (M := DisorientedSmoothing.ofCircles Unit) X
        (Equiv.ofUnique _ _) _ (P' := Cobordism.caps fun _ => 2) ed hd,
        ofSurface_insertPicture_eq_zero T (by simp [dottedDisorientedRelations,
          dottedNeckRelations]),
        Limits.comp_zero]
    · rw [hsub, hsub, hmap, hmap, hmap, one_smul, one_smul, one_smul,
        ofSurface_plainSurface_glue (M := DisorientedSmoothing.ofCircles Bool) X finTwoEquiv _
          (P' := Cobordism.tube false true Bool.false_ne_true) et ht,
        ofSurface_plainSurface_glue (M := DisorientedSmoothing.ofCircles Bool) X finTwoEquiv _
          (P' := Cobordism.caps fun c => if c = false then 1 else 0) ep (hp false),
        ofSurface_plainSurface_glue (M := DisorientedSmoothing.ofCircles Bool) X finTwoEquiv _
          (P' := Cobordism.caps fun c => if c = true then 1 else 0) ep' (hp true),
        sub_right_comm, ← Preadditive.comp_sub, ← Preadditive.comp_sub,
        ofSurface_insertPicture_sub_sub_eq_zero T (by simp [dottedDisorientedRelations,
          dottedNeckRelations]),
        Limits.comp_zero]

variable (R ω) in
/-- Dotted cobordisms modulo Bar-Natan's relations as surfaces modulo the dotted relations. -/
def plainHom : LocalHom (dottedRelations R) (Smoothing.ofCircles S.Circle)
      (Smoothing.ofCircles T.Circle) →ₗ[R]
    ((DisorientedLocalCob.of S : DottedSurfaceCob R ω) ⟶ DisorientedLocalCob.of T) :=
  Submodule.liftQ _ (plainLinear (dottedDisorientedRelations R ω)) fun _ hz =>
    plainLinear_eq_zero hz

/-- A cobordism goes to its surface. -/
theorem plainHom_localClass
    (f : Cobordism (Smoothing.ofCircles S.Circle) (Smoothing.ofCircles T.Circle)) :
    plainHom R ω (localClass (dottedRelations R) f) =
      DisorientedLocalCob.ofSurface (plainSurface f) := by
  refine (Submodule.liftQ_apply _ _ _).trans ?_
  simp [plainLinear]

/-- Composites go to composites. -/
theorem plainHom_localComp
    (x : LocalHom (dottedRelations R) (Smoothing.ofCircles S.Circle) (Smoothing.ofCircles T.Circle))
    (y : LocalHom (dottedRelations R) (Smoothing.ofCircles T.Circle)
      (Smoothing.ofCircles U.Circle)) :
    plainHom R ω (localComp x y) = plainHom R ω x ≫ plainHom R ω y := by
  have h : (localComp (k := R) (R := dottedRelations R)).compr₂ (plainHom (S := S) (T := U) R ω) =
      (Linear.comp (DisorientedLocalCob.of S : DottedSurfaceCob R ω) (DisorientedLocalCob.of T)
        (DisorientedLocalCob.of U)).compl₁₂ (plainHom R ω) (plainHom R ω) := by
    refine localHom_ext fun f => localHom_ext fun g => ?_
    simp only [LinearMap.compr₂_apply, LinearMap.compl₁₂_apply, localComp_localClass,
      plainHom_localClass]
    exact (ofSurface_congr (R := R) (isHomeomorphic_plainSurface_comp f g).symm).trans
      (DisorientedLocalCob.ofSurface_comp _ _).symm
  exact LinearMap.congr_fun₂ h x y

end Canon.ClarkMorrisonWalker

end
