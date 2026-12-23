import Canon.Lemmas.SatakeTheory.Existence.OneLabel.Arrows.MappedTuples
import Canon.Lemmas.SatakeTheory.Existence.OneLabel.Arrows.OutputValues
import Canon.Lemmas.SatakeTheory.Existence.OneLabel.Arrows.PartPaths
import Canon.Lemmas.SatakeTheory.Existence.OneLabel.Arrows.SectionValues

/-!
# Values of arrows over operators with one output

An arrow over an operator all of whose inputs go to its only output is a section followed by an
arrow between sections along the space of the output.  Its value at placed points is the value of
the section, followed by the value of the arrow.

## Main definitions and results

* `SatakeTheory.PlacedPoints.Evaluation.exists_map_comp_projOf`: the value of a section.
* `SatakeTheory.outputObjects`: the objects of sections along the space of an output.
* `SatakeTheory.exists_outputIsos`: values of arrows that factor through a section.
-/

noncomputable section

universe w u v

open CategoryTheory Limits Simplicial Opposite MonoidalCategory CartesianMonoidalCategory SSet
  InfinityCat InfinityCat.Operators LanglandsSpectral LanglandsTheory LanglandsTheory.Sections
open SSet.Truncated (HomotopyCategory mapHomotopyCategory)

namespace SatakeTheory

namespace PartValues

variable {J : Type w} [Category.{0} J] {π : J ⥤ FinPtd.{w}} {n : ℕ} {σ : ComposableArrows J n}
  {E : Type u} [Category.{v} E] {P : E ⥤ FinPtd.{w}} (hP : IsOperatorCategory P)
  {A : PartValues π P σ}

include hP in
/-- The tuple of a level is the value at all positions, if all go to one of a later level. -/
theorem IsLevelTuple.isIso_input {l l' : Fin (n + 1)} {h : l ≤ l'} {b : Fin (π.obj (σ.obj l')).card}
    (hb : ∀ a, positionMap π (σ.map (homOfLE h)) a = some b) {T : E}
    {p : ∀ b : Fin (π.obj (σ.obj l)).card, T ⟶ A.functor.obj (position l b)}
    (hp : A.IsLevelTuple l p) {q : T ⟶ A.functor.obj (inputs h b)}
    (hq : ∀ a hab, q ≫ A.functor.map (toPosition h hab) = p a) : IsIso q := by
  let L := (inputs (π := π) (σ := σ) h b).leaves
  obtain ⟨g, ⟨-, hg⟩, -⟩ := existsUnique_of_components hP hp.obj_eq hp.isOperatorTuple
    (A.obj_eq (inputs h b)) (fun i => some (inputAt h b i))
    (fun a => A.functor.map (toPosition h (hb a))) fun a =>
      isHomLift_of_eq_none_iff (A.isHomLift (toPosition h (hb a))) (card_leaves_position _ _)
        fun (j : Fin L.card) => by
          refine (leavesMap_eq_none_iff (toPosition h (hb a)) j).trans ?_
          refine Iff.trans ?_ (comp_rho_eq_none_iff _ a j).symm
          simpa [positionMap_id] using not_congr (mem_leaves_position (π := π) (σ := σ))
  refine ⟨g, hp.isOperatorTuple.hom_ext hP hp.obj_eq fun a => ?_, hom_ext_inputs hP fun a hab => ?_⟩
  · rw [Category.assoc, hg, hq, Category.id_comp]
  · rw [Category.assoc, hq, hg, Category.id_comp]

end PartValues

variable {J O : Type w} [Category.{0} J] [Category.{0} O] {D : J ⥤ O} {π : O ⥤ FinPtd.{w}}
  {B E W K : SSet.{w}} {ω : W ⟶ nerve (Operation π)} {β : W ⟶ B} {p : E ⟶ B ⊗ NFin.{w}}
  {a : K ⟶ B} [Quasicategory B]

namespace PlacedPoints.Evaluation

variable {H : PlacedPoints D ω β a} {hq : IsCoCartesianFamily p} (V : H.Evaluation hq)

/-- **The value of an edge over an operator all of whose inputs go to one output**. -/
theorem exists_map_comp_projOf {σ : ComposableArrows J 1} {σ₀ σ₁ : ComposableArrows J 0}
    (h₀ : σ.whiskerLeft (edgeFace 1).monotone.functor = σ₀)
    (h₁ : σ.whiskerLeft (edgeFace 0).monotone.functor = σ₁)
    {z₀ z₁ : (correspondenceFamily ω β p) _⦋0⦌} (e : Edge z₀ z₁) (h : e.edge.1 = σ ⋙ D)
    (hz₀ : z₀.1 = σ₀ ⋙ D) (hz₁ : z₁.1 = σ₁ ⋙ D) {φ : ofVertex z₀ hz₀ ⟶ ofVertex z₁ hz₁}
    (hφ : φ.place ≍ σ.map (homOfLE (Fin.zero_le 1)))
    (hφ' : φ.hom = HomotopyCategory.homMk e.toTruncated)
    {r₁ : Fin ((D ⋙ π).obj (σ₁.obj 0)).card} {r : Fin ((D ⋙ π).obj (σ.obj 1)).card} (hr : r₁ ≍ r)
    (hall : ∀ b, positionMap (D ⋙ π) (σ.map (homOfLE (Fin.zero_le 1))) b = some r) :
    ∃ (i : V.functor.obj (ofVertex z₀ hz₀) ≅ (H.simplexValues hq e.edge h).functor.obj
        (PartValues.inputs (Fin.zero_le 1) r)) (e₁ : _ = _),
      V.functor.map φ ≫ V.projOf z₁ hz₁ r₁ ≫ eqToHom e₁ = i.hom ≫
        (H.simplexValues hq e.edge h).functor.map (PartValues.toOutput (Fin.zero_le 1) r) := by
  subst h₀ h₁
  obtain ⟨⟨_, s⟩, rfl, rfl⟩ := e
  cases h
  obtain rfl := eq_of_heq hr
  obtain rfl : φ = ofEdge σ s.2 := Placed.Hom.ext (eq_of_heq hφ) hφ'
  obtain ⟨i, hi, e⟩ := (V.isLevelMap s.2).exists_input r₁
  have hp := (V.isLevelTuple (σ := σ.whiskerLeft (edgeFace 1).monotone.functor)
    (s.2.restrict _ _ _ (edgeFace 1))).comp_eqToHom (H.values_restrict hq s.2 (edgeFace 1))
  have : IsIso i := PartValues.IsLevelTuple.isIso_input (isOperatorCategory_sectionsIndex hq a) hall
    ⟨hp.obj_eq, hp.isOperatorTuple⟩ hi
  exact ⟨@asIso _ _ _ _ i this, _, e⟩

end PlacedPoints.Evaluation

section Abstract

variable {C S Y : Type*} [Category* C] [Category* S] [Category* Y] {U : Y ⥤ S} {Q : Y ⥤ C}
  {R₀ R₁ R₀' : S ⥤ C}

/-- Projections onto the values of equal functors. -/
theorem exists_app_eq_comp_eqToHom {F G G' : Y ⥤ C} (κ : F ≅ G) (h : G = G') (y : Y) {z : C}
    {q : F.obj y ⟶ z} {e : z = G.obj y} (hq : κ.hom.app y = q ≫ eqToHom e) :
    ∃ e', (κ ≪≫ eqToIso h).hom.app y = q ≫ eqToHom e' := by
  subst h
  exact ⟨e, by simpa using hq⟩

/-- Projections onto equal values. -/
theorem exists_comp_eqToHom_eq {x y z w w' : C} {ε : x ⟶ y} {q : y ⟶ z} {e : z = w} {m : x ⟶ w}
    (h : ε ≫ q ≫ eqToHom e = m) {q' : y ⟶ w'} (hq : ∃ e', q' = q ≫ eqToHom e') :
    ∃ e₁, ε ≫ q' ≫ eqToHom e₁ = m := by
  obtain ⟨e', rfl⟩ := hq
  subst e'
  exact ⟨e, by simpa using h⟩

/-- An arrow with a value, followed by arrows with values. -/
theorem exists_isos_of_values (κ : Q ≅ U ⋙ R₁) (θ : R₀ ≅ R₁) (hR : R₀' = R₀) {v : Y}
    {x w w' w'' x₁ : C} (ε : x ⟶ Q.obj v) (i : x ≅ w) {m : w ⟶ x₁}
    (hε : ∃ e₁, ε ≫ κ.hom.app v ≫ eqToHom e₁ = i.hom ≫ m) (hw : w = w') {m' : w' ⟶ R₁.obj (U.obj v)}
    (hm : m ≍ m') {t : w' ⟶ R₀.obj (U.obj v)} (ht : t ≫ θ.hom.app (U.obj v) = m') (hw' : w'' = w')
    {t' : w'' ⟶ R₀'.obj (U.obj v)} (ht' : t ≍ t') :
    ∃ (α : x ≅ w'') (γ : Q ≅ U ⋙ R₀'), ∀ {y : Y} (ψ : v ⟶ y),
      ε ≫ Q.map ψ ≫ γ.hom.app y = α.hom ≫ t' ≫ R₀'.map (U.map ψ) := by
  obtain ⟨e₁, hε⟩ := hε
  subst hR hw hw'
  subst e₁
  obtain rfl := eq_of_heq hm
  obtain rfl := eq_of_heq ht'
  subst ht
  refine ⟨i, κ ≪≫ Functor.isoWhiskerLeft U θ.symm, fun {y} ψ => ?_⟩
  simp only [eqToHom_refl, Category.comp_id] at hε
  simp only [Iso.trans_hom, NatTrans.comp_app, Functor.isoWhiskerLeft_hom, Functor.whiskerLeft_app,
    Iso.symm_hom]
  rw [κ.hom.naturality_assoc, reassoc_of% hε, Functor.comp_map]
  simp

end Abstract

section Output

variable {H : PlacedPoints D ω β a} {hq : IsCoCartesianFamily p} (V : H.Evaluation hq)
  {c₀ c₁ : J} {u : c₀ ⟶ c₁} {τ : ComposableArrows O 1} {s : partPoints ω τ ⟶ E}
  (hs : IsCorrespondenceSection ω β p τ s) {r : Fin (π.obj (τ.obj 1)).card} (hr : ∀ i, i = r)

variable (ω β p) in
/-- The objects of sections along the space of an output, up to homotopy. -/
abbrev outputObjects : ((truncation 2).obj (outputSections ω β p r)).HomotopyCategory ⥤
    PlacedPoints.FamilyHo ω β p :=
  mapHomotopyCategory ((truncation 2).map (ofOutputSections ω β p hr))

omit [Quasicategory B] in
/-- Arrows between objects of sections lie over the identity. -/
theorem isHomLift_outputObjects_map
    {x y : ((truncation 2).obj (outputSections ω β p r)).HomotopyCategory} (f : x ⟶ y) :
    (indexFunctor (correspondenceFamily.proj ω β p)).IsHomLift (𝟙 (τ.obj 1))
      ((outputObjects ω β p hr).map f) := by
  let X : (nerve O) _⦋0⦌ := nerveEquiv.symm (τ.obj 1)
  let G := mapHomotopyCategory ((truncation 2).map (correspondenceFamily.sectionsToFibre hr ω β p _
    (toOutputSpace (σ := τ) ω r) (toOutputSpace_base ω β r))) ⋙
      fibreToFiber (correspondenceFamily.proj ω β p) X
  have key : ∀ {F : ((truncation 2).obj (outputSections ω β p r)).HomotopyCategory ⥤
      PlacedPoints.FamilyHo ω β p}, G ⋙ Functor.Fiber.fiberInclusion = F →
        (indexFunctor (correspondenceFamily.proj ω β p)).IsHomLift (𝟙 (τ.obj 1)) (F.map f) := by
    rintro _ rfl
    exact (G.map f).2
  exact key (congrArg Cat.Hom.toFunctor (SSet.hoFunctor.map_comp _ (fibre _ X).ι)).symm

omit [Quasicategory B] in
/-- Objects of sections lie over the target. -/
theorem index_obj_outputObjects
    (x : ((truncation 2).obj (outputSections ω β p r)).HomotopyCategory) :
    (indexFunctor (correspondenceFamily.proj ω β p)).obj ((outputObjects ω β p hr).obj x) =
      τ.obj 1 := by
  have := isHomLift_outputObjects_map hr (𝟙 x)
  exact IsHomLift.domain_eq _ (𝟙 (τ.obj 1)) ((outputObjects ω β p hr).map (𝟙 x))

omit [Quasicategory B] in
/-- The points over one part of a chain. -/
theorem lift_const_comp_path {n : ℕ} {σ : ComposableArrows J n} (x : SubOperation (D ⋙ π) σ)
    {o : Operation (D ⋙ π)} (h : (SubOperation.toOperation σ).obj x = o) :
    lift (𝟙 K) (SSet.const (nerveEquiv.symm o)) ≫ H.points =
      lift (𝟙 K) (SSet.const (nerveEquiv.symm x)) ≫ H.path σ := by
  subst h
  rw [PlacedPoints.path, ← Category.assoc, lift_whiskerLeft, const_comp_nerveMap]

/-- **Values of arrows that factor through a section** over an operator with one output. -/
theorem exists_outputIsos [Quasicategory (outputSections ω β p r)]
    (hW : leftFibrations (lift ω β)) (hτ : τ = ComposableArrows.mk₁ u ⋙ D)
    (hall : ∀ i, positionMap π (τ.map (homOfLE (Fin.zero_le 1))) i = some r)
    (T : PartTransport ω β (pushHom (π := π) r)) {d : K ⟶ partSpace ω (startPart (π := π) r)}
    (hd : d ≫ partSpace.base ω β _ = a) {r' : Fin ((D ⋙ π).obj c₁).card}
    (hd' : d ≫ pullback.snd _ _ = lift (𝟙 K) (SSet.const (nerveEquiv.symm
      (⟨c₀, c₁, u, r'⟩ : Operation (D ⋙ π)))) ≫ H.points)
    (h₁ : ∀ y, (indexFunctor (correspondenceFamily.proj ω β p)).obj
      ((outputObjects ω β p hr).obj y) = D.obj c₁)
    (h₂ : ∀ {y y'} (f : y ⟶ y'), (indexFunctor (correspondenceFamily.proj ω β p)).IsHomLift
      (𝟙 (D.obj c₁)) ((outputObjects ω β p hr).map f))
    {z : (correspondenceFamily ω β p) _⦋0⦌}
    (e : Edge z ((ofOutputSections ω β p hr).app _ (outputValue r hs))) (he : e.edge = ⟨τ, s, hs⟩)
    (hz : (indexFunctor (correspondenceFamily.proj ω β p)).obj (HomotopyCategory.mk z) = D.obj c₀)
    (ε : (⟨c₀, HomotopyCategory.mk z, hz⟩ : PlacedPoints.PlacedSections D ω β p) ⟶
      (Placed.atPlace c₁ (outputObjects ω β p hr) h₁ h₂).obj
        (HomotopyCategory.mk (outputValue r hs)))
    (hε : ε.place = u) (hε' : ε.hom = HomotopyCategory.homMk e.toTruncated) :
    ∃ (α : V.functor.obj ⟨c₀, HomotopyCategory.mk z, hz⟩ ≅
        (sectionsFunctor p d hd).obj (valueObj hs (startPart (π := π) r)))
      (γ : Placed.atPlace c₁ (outputObjects ω β p hr) h₁ h₂ ⋙ V.functor ≅
        outputFunctor ω β p r ⋙ sectionsFunctor p T.target T.target_base ⋙ sectionsFunctor p d hd),
      ∀ {y} (ψ : HomotopyCategory.mk (outputValue r hs) ⟶ y),
        V.functor.map ε ≫ V.functor.map ((Placed.atPlace c₁ (outputObjects ω β p hr) h₁ h₂).map ψ) ≫
          γ.hom.app y = α.hom ≫ (sectionsFunctor p d hd).map (T.valueHom hs) ≫
            (sectionsFunctor p T.target T.target_base ⋙ sectionsFunctor p d hd).map
              ((outputFunctor ω β p r).map ψ) := by
  subst hτ
  obtain rfl : r = r' := (hr r').symm
  let σ : ComposableArrows J 1 := ComposableArrows.mk₁ u
  let j := toOutputSpace ω r
  have hj := toOutputSpace_base ω β r
  have hω := H.path_toOperation (ComposableArrows.mk₁ u)
  have hβ := H.path_base (ComposableArrows.mk₁ u)
  let f := PartValues.toOutput (π := D ⋙ π) (σ := ComposableArrows.mk₁ u) (Fin.zero_le 1) r
  have hd₁ : lift (𝟙 K) (SSet.const (nerveEquiv.symm
      (⟨c₀, c₁, u, r⟩ : Operation (D ⋙ π)))) ≫ H.points = _ :=
    lift_const_comp_path (PartValues.inputs (π := D ⋙ π) (σ := ComposableArrows.mk₁ u)
      (Fin.zero_le 1) r) rfl
  have hd₂ : d = pointsAt hω (PartValues.inputs (Fin.zero_le 1) r) :=
    pullback.hom_ext (stdSimplex.isTerminalObj₀.hom_ext _ _) (hd'.trans (hd₁.trans
      (pointsAt_snd hω (PartValues.inputs (Fin.zero_le 1) r)).symm))
  subst hd₂
  have hd₃ : lift (𝟙 K) (SSet.const (nerveEquiv.symm
      (Operation.identity (π := D ⋙ π) c₁ r))) ≫ H.points = _ :=
    lift_const_comp_path (PartValues.position (π := D ⋙ π) (σ := ComposableArrows.mk₁ u) 1 r) rfl
  have hj' : j ≫ pullback.snd _ _ = pullback.snd _ _ := pullback.lift_snd _ _ _
  have h₀ : H.identityPoints r ≫ j = pointsAt hω (PartValues.position 1 r) :=
    pullback.hom_ext (stdSimplex.isTerminalObj₀.hom_ext _ _) ((Category.assoc _ _ _).trans
      ((congrArg (H.identityPoints r ≫ ·) hj').trans (H.identityPoints_snd.trans (hd₃.trans
        (pointsAt_snd hω (PartValues.position 1 r)).symm))))
  let P₀ : PartPath β a (pushHom (π := π) r) (pointsAt hω (PartValues.inputs (Fin.zero_le 1) r)) :=
    PartPath.ofTransport _ T hd
  let P₁ : PartPath β a (pushHom (π := π) r) (pointsAt hω (PartValues.inputs (Fin.zero_le 1) r)) :=
    PartPath.ofDiagram hω hβ f
  have := quasicategory_tensor_NFin B
  obtain ⟨θ, -, hθ⟩ := P₀.exists_targetIso hq.1 hW P₁
  have hR : mapHomotopyCategory ((truncation 2).map (H.pulledSections p j hj)) =
      outputFunctor ω β p r ⋙ sectionsFunctor p P₁.target P₁.target_base := by
    have key : ∀ {g : K ⟶ _} (hg : H.identityPoints r ≫ j = g) (hg' : g ≫ _ = a),
        mapHomotopyCategory ((truncation 2).map (H.pulledSections p j hj)) =
          outputFunctor ω β p r ⋙ sectionsFunctor p g hg' := by
      rintro _ rfl _
      exact congrArg Cat.Hom.toFunctor (hoFunctor.map_comp _ _)
    exact key h₀ _
  let κ : Placed.atPlace c₁ (outputObjects ω β p hr) h₁ h₂ ⋙ V.functor ≅
      mapHomotopyCategory ((truncation 2).map (H.pulledSections p j hj)) :=
    NatIso.ofComponents (fun y => @asIso _ _ _ _ _ (V.isIso_sectionsProj j hj hr y))
      fun ψ => V.map_comp_sectionsProj j hj hr ψ rfl rfl
  obtain ⟨i, e₁, hi⟩ := V.exists_map_comp_projOf (σ := ComposableArrows.mk₁ u) rfl
    (σ₁ := constChain c₁ 0) (ComposableArrows.ext₀ rfl) e (congrArg Sigma.fst he)
    (ComposableArrows.ext₀ hz) (PlacedPoints.Evaluation.ofSections_chain j hj hr _) (φ := ε)
    (heq_of_eq hε) hε' (r₁ := r) (r := r) HEq.rfl hall
  have hv : (H.simplexValues hq e.edge (congrArg Sigma.fst he)).functor =
      (H.values hq hs).functor := by
    have key : ∀ (z : CorrespondenceSimplex ω β p (op ⦋1⦌)) (h : z.1 = ComposableArrows.mk₁ u ⋙ D),
        z = ⟨ComposableArrows.mk₁ u ⋙ D, s, hs⟩ → H.simplexValues (d := op ⦋1⦌) hq z h =
          H.values hq hs := by
      rintro _ _ rfl
      rfl
    exact congrArg PartValues.functor (key _ _ he)
  have hF : ∀ {F : SubOperation (D ⋙ π) (ComposableArrows.mk₁ u) ⥤ SectionsHo p a},
      F = (H.values hq hs).functor → F.obj (PartValues.inputs (Fin.zero_le 1) r) =
          (sectionsFunctor p _ hd).obj (valueObj hs (startPart (π := π) r)) ∧
        F.map f ≍ P₁.valueHom hs := by
    rintro _ rfl
    exact ⟨obj_valuesAlong hω hβ hs _ hd, map_valuesAlong hω hβ hs f⟩
  obtain ⟨hF₁, hF₂⟩ := hF hv
  have hR₀ : sectionsFunctor p T.target T.target_base ⋙ sectionsFunctor p _ hd =
      sectionsFunctor p P₀.target P₀.target_base :=
    sectionsFunctor_comp p T.target T.target_base _ hd
  have ht : P₀.valueHom hs ≍ (sectionsFunctor p _ hd).map (T.valueHom hs) :=
    PartPath.valueHom_ofTransport hs T hd
  have hκ : ∃ e', (κ ≪≫ eqToIso hR).hom.app (HomotopyCategory.mk (outputValue r hs)) =
      V.projOf _ (PlacedPoints.Evaluation.ofSections_chain j hj hr (outputValue r hs)) r ≫
        eqToHom e' := by
    exact exists_app_eq_comp_eqToHom κ hR _ rfl
  exact exists_isos_of_values (κ ≪≫ eqToIso hR) θ hR₀ (V.functor.map ε) i
    (exists_comp_eqToHom_eq hi hκ) hF₁ hF₂ (hθ hs) rfl ht

end Output

end SatakeTheory

end
