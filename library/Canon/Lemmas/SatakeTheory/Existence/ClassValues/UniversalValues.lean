import Canon.Lemmas.LanglandsTheory.UnitAssociative.SectionValues
import Canon.Lemmas.SatakeTheory.Existence.ClassValues.ObjectClasses

/-!
# Values at outputs with one input

At an output of an arrow with one input the value of an edge of sheaves moves classes from the
input to the output.  If the sheaf moves them by quasi-isomorphisms, this is a bijection of classes.

## Main definitions and results

* `SatakeTheory.MovesQuasiIso`: moving the level is a quasi-isomorphism.
* `SatakeTheory.exists_arrowValue_of_movesQuasiIso`: all classes are values.
* `SatakeTheory.ArrowValue.eq_of_movesQuasiIso`: values are injective.
-/

noncomputable section

universe u

open CategoryTheory Limits Simplicial Opposite InfinityCat DerivedGeometry DerivedGeometry.Koszul
  LanglandsTheory LanglandsSpectral
open SSet (Quasicategory)
open SSet.Truncated (HomotopyCategory)

namespace SatakeTheory

/-- Where an edge is a quasi-isomorphism at single positions all classes come from one class. -/
theorem existsUnique_takes_of_isQuasiIsoAt {k : Type u} [CommRing k] {a b : (moduleFamily k) _⦋0⦌}
    {f : SSet.Edge a b} (h₁ : ∀ j, ∃ i, fibre (levelEdgeMap f).indexHom j = {i})
    (h₂ : ∀ i, ∃ j, (levelEdgeMap f).indexHom i = some j)
    (hf : ∀ {i j}, fibre (levelEdgeMap f).indexHom j = {i} →
      ((levelEdgeMap f).maps j).IsQuasiIsoAt i)
    {η : ClassTuple k} (hη : η.vertex = b) : ∃! ξ, Takes f ξ η := by
  obtain ⟨_, y⟩ := η
  subst hη
  have hfib {p q} (h : (levelEdgeMap f).indexHom p = some q) :
      fibre (levelEdgeMap f).indexHom q = {p} := by
    obtain ⟨p', hp'⟩ := h₁ q
    have hm := mem_fibre.2 h
    rw [hp'] at hm ⊢
    exact congrArg _ (Finset.mem_singleton.1 hm).symm
  have hbij {p q} (h : (levelEdgeMap f).indexHom p = some q) :=
    bijective_degreeClass _ (hfib h) (hf (hfib h))
  choose q hq using h₂
  choose x hx using fun p => (hbij (hq p)).2 (y (q p))
  refine ⟨⟨_, x⟩, ⟨x, rfl, congrArg (ClassTuple.mk _) (funext fun j => ?_)⟩, ?_⟩
  · obtain ⟨p, hp'⟩ := h₁ j
    obtain rfl : q p = j := Option.some_injective _ ((hq p).symm.trans
      (mem_fibre.1 (hp' ▸ Finset.mem_singleton_self p)))
    exact (hx p).symm.trans (degreeValue_of_fibre_eq _ _ hp' x).symm
  · rintro _ ⟨x', rfl, h⟩
    refine congrArg (ClassTuple.mk _) (funext fun p => (hbij (hq p)).1 ?_)
    exact (degreeValue_of_fibre_eq _ _ (hfib (hq p)) x').symm.trans
      ((congrFun (eq_of_heq (ClassTuple.mk.inj h).2) (q p)).symm.trans (hx p).symm)

section Move

variable {O : Type (u + 1)} [Category.{0} O] {π : O ⥤ FinPtd.{u + 1}} {k : Type u} [CommRing k]
  {T : Type (u + 1)} [Category.{u} T] {o : T ⥤ Operation π} {W : SSet.{u + 1}}
  {ω : W ⟶ nerve (Operation π)} {G : nerve (OperationTest o) ⟶ W}
  (hG : G ≫ ω = smallNerveMap (Comma.snd _ _)) {σ : ComposableArrows O 1}
  {b : Fin (π.obj (σ.obj 1)).card}
  {z : T} (g : o.obj z ⟶ (SubOperation.toOperation σ).obj (intervalPart σ (Fin.zero_le 1) b))

/-- Moving the level at a test point. -/
@[reducible]
def levelMove : (⟨z, partAtLevel π σ (le_refl 0) (Fin.zero_le 1) b, g⟩ : PartTest o σ) ⟶
    ⟨z, partAtLevel π σ (Fin.zero_le 1) (le_refl 1) b, g⟩ :=
  shrink (moveHom σ (le_refl 0) (Fin.zero_le 1) (le_refl 1) b)
    ((congrArg (g ≫ ·) (toOperation_moveHom ..)).trans (Category.comp_id g))

/-- It is a move of the level at the point. -/
theorem exists_moveEdge_eq : ∃ x hx, (testPath hG (levelMove g)).edge =
    (moveEdge (W := W) (ω := ω) (le_refl 0) (Fin.zero_le 1) (le_refl 1) b x hx).edge := by
  let c : PartTest o σ := ⟨z, partAtLevel π σ (le_refl 0) (Fin.zero_le 1) b, g⟩
  refine ⟨(testPart hG c).val, (testPart hG c).ω_val, app_ext_of_isPullback
    (IsPullback.of_hasPullback _ _) ((fst_testPath hG _).trans (fst_moveEdge ..).symm)
    (Eq.trans ?_ (snd_moveEdge ..).symm)⟩
  let c' := (PartTest.toOperationTest o σ).obj c
  have h₀ : (testPart hG c).val = G.app (op ⦋0⦌) (nerveEquiv.symm c') :=
    (ConcreteCategory.congr_hom (NatTrans.congr_app (testPoints_snd hG σ) (op ⦋0⦌))
      (nerveEquiv.symm c)).trans (congrArg (G.app (op ⦋0⦌)) (ComposableArrows.ext₀ rfl :
        (nerveMap (PartTest.toOperationTest o σ)).app (op ⦋0⦌) (ComposableArrows.mk₀ c) =
          ComposableArrows.mk₀ c'))
  refine Eq.trans ?_ ((SSet.σ_naturality_apply G 0 _).trans (congrArg (W.σ 0) h₀.symm))
  refine (ConcreteCategory.congr_hom (NatTrans.congr_app (testPoints_snd hG σ) (op ⦋1⦌))
    (ComposableArrows.mk₁ (levelMove g))).trans (congrArg (G.app (op ⦋1⦌)) ?_)
  have h : (PartTest.toOperationTest o σ).map (levelMove g) = 𝟙 c' :=
    CommaMorphism.ext rfl (toOperation_moveHom σ (le_refl 0) (Fin.zero_le 1) (le_refl 1) b)
  have h₁ : (nerveMap (PartTest.toOperationTest o σ)).app (op ⦋1⦌)
      (ComposableArrows.mk₁ (levelMove g)) = ComposableArrows.mk₁ (𝟙 c') :=
    ComposableArrows.ext₁ rfl rfl (h.trans ((Category.id_comp _).trans (Category.comp_id _)).symm)
  exact h₁.trans (nerve.σ₀_mk₀_eq c').symm

variable {s : partPoints ω σ ⟶ moduleFamily k}

variable (b s) in
/-- Moving the level to the end is a quasi-isomorphism at single positions. -/
def MovesQuasiIso : Prop :=
  ∀ (x : W _⦋0⦌) (hx : ω.app _ x = ComposableArrows.mk₀ ((SubOperation.toOperation σ).obj
    (partAtLevel π σ (le_refl 0) (Fin.zero_le 1) b))) {p j}, fibre (levelEdgeMap ((moveEdge
      (le_refl 0) (Fin.zero_le 1) (le_refl 1) b x hx).map s)).indexHom j = {p} →
        ((levelEdgeMap ((moveEdge (le_refl 0) (Fin.zero_le 1) (le_refl 1) b x hx).map
          s)).maps j).IsQuasiIsoAt p

variable {β : W ⟶ DGAlgebra k}
  (hs : IsCorrespondenceSection ω β (moduleFamilyProj k) σ s) {R : nerve T ⟶ DGAlgebra k}
  (hR : G ≫ β = nerveMap (Comma.fst o (𝟭 _)) ≫ R) (hmove : MovesQuasiIso b s)
  {a : Fin (π.obj (σ.obj 0)).card}
  (hone : ∀ p, positionMap π (σ.map (homOfLE (Fin.zero_le 1))) p = some b ↔ p = a)

include hs hmove hone in
/-- **All classes at an output with one input come from one class** at the whole. -/
theorem existsUnique_takes_levelMove {η : ClassTuple k} (hη : η.vertex = s.app _
      (testPart hG ⟨z, partAtLevel π σ (Fin.zero_le 1) (le_refl 1) b, g⟩).point) :
    ∃! ζ, Takes (testEdge hG s (levelMove g)) ζ η := by
  have hidx (p q) : (levelEdgeMap (testEdge hG s (levelMove g))).indexHom p = some q ↔
      valuePosition hG hs _ p = a := by
    have hq : valuePosition hG hs ⟨z, partAtLevel π σ (Fin.zero_le 1) (le_refl 1) b, g⟩ q = b :=
      Option.some_injective _ ((positionMap_le_refl _).symm.trans
        (SubOperation.mem_leaves.1 (valuePosition_mem hG hs _ q)))
    rw [indexHom_testEdge_eq_some_iff hG hs, hq]
    exact hone _
  have hp (p) : valuePosition hG hs ⟨z, partAtLevel π σ (le_refl 0) (Fin.zero_le 1) b, g⟩ p = a :=
    (hone _).1 (SubOperation.mem_leaves.1 (valuePosition_mem hG hs _ p))
  refine existsUnique_takes_of_isQuasiIsoAt (fun q => ?_) (fun p => ?_) (fun {p j} h => ?_) hη
  · have ha : a ∈ (partAtLevel π σ (le_refl 0) (Fin.zero_le 1) b).leaves :=
      SubOperation.mem_leaves.2 ((hone a).2 rfl)
    rw [← map_valuePosition hG hs ⟨z, partAtLevel π σ (le_refl 0) (Fin.zero_le 1) b, g⟩,
      Finset.mem_map] at ha
    obtain ⟨p, -, hpa⟩ := ha
    exact ⟨p, Finset.eq_singleton_iff_unique_mem.2 ⟨mem_fibre.2 ((hidx p q).2 hpa), fun p' _ =>
      (valuePosition hG hs _).injective ((hp p').trans hpa.symm)⟩⟩
  · exact exists_indexHom_testEdge_eq hG hs (SubOperation.mem_leaves.2 (positionMap_le_refl _))
      ((hone _).2 (hp p))
  · obtain ⟨x, hx, e⟩ := exists_moveEdge_eq hG g
    have key : ∀ {c d c' d' : (moduleFamily k) _⦋0⦌} (f : SSet.Edge c d) (f' : SSet.Edge c' d'),
        f.edge = f'.edge → (∀ {p j}, fibre (levelEdgeMap f').indexHom j = {p} →
          ((levelEdgeMap f').maps j).IsQuasiIsoAt p) → ∀ {p j},
            fibre (levelEdgeMap f).indexHom j = {p} → ((levelEdgeMap f).maps j).IsQuasiIsoAt p := by
      intro c d c' d' f f' e h p j
      obtain rfl : c = c' := f.src_eq.symm.trans ((congrArg _ e).trans f'.src_eq)
      obtain rfl : d = d' := f.tgt_eq.symm.trans ((congrArg _ e).trans f'.tgt_eq)
      obtain rfl : f = f' := SSet.Edge.ext e
      exact h
    exact key (testEdge hG s (levelMove g)) ((moveEdge _ _ _ b x hx).map s)
      (congrArg (s.app _) e) (hmove x hx) h

variable [Algebra ℚ k]

include hs hR hmove hone in
/-- **All classes at an output with one input come from one class** at the operation. -/
theorem existsUnique_takes_atOutput {η : ClassTuple k} (hη : η.vertex = s.app _
      (testPart hG ⟨z, levelPart σ 1 b,
        g ≫ (SubOperation.toOperation σ).map (atOutput (Fin.zero_le 1) b)⟩).point) :
    ∃! ζ, Takes (testEdge hG s (shrink (g := g) (atOutput (Fin.zero_le 1) b) rfl)) ζ η := by
  let n : partAtLevel π σ (Fin.zero_le 1) (le_refl 1) b ⟶ levelPart σ 1 b :=
    ⟨Fin.zero_le 1, le_rfl, le_rfl, positionMap_le_refl b⟩
  let g₁ : o.obj z ⟶ (SubOperation.toOperation σ).obj
    (partAtLevel π σ (Fin.zero_le 1) (le_refl 1) b) := g
  have w : g₁ ≫ (SubOperation.toOperation σ).map n =
    g ≫ (SubOperation.toOperation σ).map (atOutput (Fin.zero_le 1) b) := rfl
  obtain ⟨ζ₁, h₁, u₁⟩ := existsUnique_takes hG hs hR (f := shrink (g := g₁) n w) rfl
    (keepsAlgebra_id R z) (fun p => exists_indexHom_testEdge_eq hG hs
      (SubOperation.mem_leaves.2 (positionMap_le_refl b))
        (SubOperation.mem_leaves.1 (valuePosition_mem hG hs
          ⟨z, partAtLevel π σ (Fin.zero_le 1) (le_refl 1) b, g⟩ p))) hη
  obtain ⟨ζ, h, u⟩ := existsUnique_takes_levelMove hG g hs hmove hone h₁.source
  have hcomp {ξ ξ₁ θ : ClassTuple k} (e : Takes (testEdge hG s (levelMove g)) ξ ξ₁)
      (e' : Takes (testEdge hG s (shrink (g := g₁) n w)) ξ₁ θ) :
      Takes (testEdge hG s (shrink (g := g) (atOutput (Fin.zero_le 1) b) rfl)) ξ θ :=
    takes_shrink_comp hG hs _ w rfl (Or.inr rfl) e e'
  refine ⟨ζ, hcomp h h₁, fun ζ' h' => ?_⟩
  obtain ⟨ζ₁', e₁⟩ := exists_takes (testEdge hG s (levelMove g)) h'.source
  obtain ⟨η', e₂⟩ := exists_takes (testEdge hG s (shrink (g := g₁) n w)) e₁.target
  obtain rfl := (hcomp e₁ e₂).unique h'
  obtain rfl := u₁ _ e₂
  exact u _ e₁

end Move

section Arrows

variable {O : Type (u + 1)} [Category.{0} O] {π : O ⥤ FinPtd.{u + 1}} {R S : O}
  {k : Type u} [CommRing k] {T : Type (u + 1)} [Category.{u} T] {o : T ⥤ Operation π}
  {W : SSet.{u + 1}} {ω : W ⟶ nerve (Operation π)} {β : W ⟶ DGAlgebra k}
  {G : nerve (OperationTest o) ⟶ W} {hG : G ≫ ω = smallNerveMap (Comma.snd _ _)}
  {A B : SheafHo ω β} [Algebra ℚ k]
  [Quasicategory (correspondenceFamily ω β (moduleFamilyProj k))] {α : nerve T ⟶ DGAlgebra k}
  (hα : G ≫ β = nerveMap (Comma.fst o (𝟭 _)) ≫ α) {f : R ⟶ S} {φ : A ⟶ B}
  {a : Fin (π.obj R).card} {b : Fin (π.obj S).card} {z : T} {g : o.obj z ⟶ operationAt f b}
  {ξ ξ' : Fin (π.obj R).card → ClassTuple k} {η : ClassTuple k}
  {s : partPoints ω (ComposableArrows.mk₁ f) ⟶ moduleFamily k}
  {hs : IsCorrespondenceSection ω β (moduleFamilyProj k) (ComposableArrows.mk₁ f) s}
  (hφ : IsRepresentedBy φ ⟨ComposableArrows.mk₁ f, s, hs⟩)

include hα hφ

/-- All edges that represent an arrow have its values. -/
theorem ArrowValue.isValue (h : ArrowValue hG f φ b g ξ η) :
    IsValue hG s (i := 0) (j := 1) (Fin.zero_le 1) b g ξ η := by
  obtain ⟨η', h', -⟩ := existsUnique_isValue hG hs hα (i := 0) (j := 1) (Fin.zero_le 1) (b := b)
    (g := g) (ξ := ξ) fun a ha => ((movesTo_source_iff hG hφ (𝟙 z) (o.map_id_comp _)).1
      ((h.isClassAt_input ha).movesTo_id (o.map_id_comp _))).source
  exact (ArrowValue.unique hG hα ⟨s, hs, hφ, h'⟩ h) ▸ h'

variable (hmove : MovesQuasiIso (σ := ComposableArrows.mk₁ f) b s)
  (hone : ∀ p, positionMap π f p = some b ↔ p = a)

include hmove hone

omit [Quasicategory (correspondenceFamily ω β (moduleFamilyProj k))] in
/-- **At an output with one input all classes are values**, where moving the level is a
quasi-isomorphism. -/
theorem exists_arrowValue_of_movesQuasiIso (hη : IsClassAt hG B (g ≫ toOutput f b) η) :
    ∃ ξ, ArrowValue hG f φ b g ξ η := by
  classical
  have hη' := ((movesTo_target_iff hG hφ (𝟙 z) (o.map_id_comp _)).1
    (hη.movesTo_id (o.map_id_comp _))).source
  obtain ⟨ζ, hζ, -⟩ := existsUnique_takes_atOutput (σ := ComposableArrows.mk₁ f) hG g hs hα hmove
    hone hη'
  choose ξ hξ using fun p (hp : positionMap π f p = some b) => exists_takes (testEdge hG s
    (shrink (g := g) (atInput (σ := ComposableArrows.mk₁ f) (i := 0) (j := 1) (Fin.zero_le 1) hp)
      rfl)) hζ.source
  obtain ⟨ξ', hξ'⟩ : ∃ ξ' : Fin (π.obj R).card → ClassTuple k, ∀ p hp, ξ' p = ξ p hp :=
    ⟨fun p => if hp : positionMap π f p = some b then ξ p hp else η, fun p hp => dif_pos hp⟩
  exact ⟨ξ', s, hs, hφ, ζ, fun p hp => (congrArg (Takes _ ζ) (hξ' p hp)).mpr (hξ p hp), hζ⟩

/-- There the values are injective. -/
theorem ArrowValue.eq_of_movesQuasiIso (h : ArrowValue hG f φ b g ξ η)
    (h' : ArrowValue hG f φ b g ξ' η) : ξ a = ξ' a := by
  obtain ⟨ζ, hin, hout⟩ := h.isValue hα hφ
  obtain ⟨ζ', hin', hout'⟩ := h'.isValue hα hφ
  obtain rfl := (existsUnique_takes_atOutput (σ := ComposableArrows.mk₁ f) hG g hs hα hmove hone
    hout.target).unique hout hout'
  exact (hin a ((hone a).2 rfl)).unique (hin' a ((hone a).2 rfl))

end Arrows

end SatakeTheory
