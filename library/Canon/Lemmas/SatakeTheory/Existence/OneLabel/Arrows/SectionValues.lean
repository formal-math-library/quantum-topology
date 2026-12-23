import Canon.InfinityCat.CorrespondenceFibre
import Canon.Lemmas.SatakeTheory.Existence.OneLabel.Arrows.SectionArrows

/-!
# Values of sections along a space over one place

Let the operator at a place of a diagram have one position and let the points over its identity go
to a space over the base.  CoCartesian sections along this space are objects over the place, and
their value on a space with points over the diagram is their pullback.

## Main definitions and results

* `SatakeTheory.PlacedPoints.pointsAt`: the points over one operation, with
  `SatakeTheory.PlacedPoints.identityPoints` those over the identity at a place.
* `SatakeTheory.Placed.atPlace`: functors to the objects over one place.
* `SatakeTheory.PlacedPoints.Evaluation.nonempty_atPlace_iso`: **the value of sections along a
  space**.
-/

noncomputable section

universe w

open CategoryTheory Limits Simplicial Opposite MonoidalCategory CartesianMonoidalCategory SSet
  InfinityCat InfinityCat.Operators LanglandsSpectral LanglandsTheory.Sections
open SSet.Truncated (HomotopyCategory mapHomotopyCategory)

namespace SatakeTheory

/-- The projection of a tuple of one object is an isomorphism. -/
theorem isIso_of_isOperatorTuple {E : Type*} [Category* E] {P : E ⥤ FinPtd.{w}} {n : ℕ} {x : E}
    {y : Fin n → E} {π : ∀ i, x ⟶ y i} (h : IsOperatorTuple P π) {i : Fin n} (hi : ∀ i', i' = i) :
    IsIso (π i) := by
  have := h i
  have : IsIso (FinPtd.rho.{w} n i) := ⟨(fun _ => some i : FinPtd.of.{w} 1 ⟶ FinPtd.of n),
    funext fun i' => by
      obtain rfl := hi i'
      exact congrArg (Option.bind · fun _ => some i') (if_pos rfl),
    funext fun _ => (if_pos rfl).trans (congrArg some (Subsingleton.elim (α := Fin 1) _ _))⟩
  exact Functor.IsStronglyCocartesian.isIso_of_base_isIso P (FinPtd.rho n i) (π i)

namespace PartValues

variable {J : Type w} [Category.{0} J] {π : J ⥤ FinPtd.{w}} {c : J} {S : SSet.{w}}
  {P : ((truncation 2).obj S).HomotopyCategory ⥤ FinPtd.{w}} {A : PartValues π P (constChain c 1)}
  {u : Δ[1] ⟶ S} (hA : A.functor = nerveToHo ⋙ mapHomotopyCategory ((truncation 2).map
    (SubOperation.levelMap (constChain c 1) ≫ u)))

include hA

/-- Values that depend on the levels alone are classes of edges. -/
theorem exists_map_eq {x y : SubOperation π (constChain c 1)} (φ : x ⟶ y) {y₀ y₁ : S _⦋0⦌}
    (e : Edge y₀ y₁) (he : e.edge = u.app (op ⦋1⦌) ((SubOperation.levelMap (constChain c 1)).app
      (op ⦋1⦌) (nerve.edgeMk φ).edge)) :
    ∃ e₀ e₁, A.functor.map φ = eqToHom e₀ ≫ HomotopyCategory.homMk e.toTruncated ≫ eqToHom e₁ := by
  let e' := (nerve.edgeMk φ).map (SubOperation.levelMap (constChain c 1) ≫ u)
  let mk := HomotopyCategory.mk (V := (truncation 2).obj S)
  obtain ⟨a, b, h⟩ : ∃ a b, A.functor.map φ =
    eqToHom a ≫ HomotopyCategory.homMk e'.toTruncated ≫ eqToHom b :=
      ⟨_, _, Functor.congr_hom hA φ⟩
  obtain ⟨a', b', h'⟩ : ∃ a' b', HomotopyCategory.homMk e'.toTruncated =
    eqToHom a' ≫ HomotopyCategory.homMk e.toTruncated ≫ eqToHom b' :=
      ⟨_, _, (TwoCells.eqToHom_homMk_eqToHom (E := S) e.toTruncated e'.toTruncated he
        (congrArg mk (e'.src_eq.symm.trans ((congrArg (S.δ 1) he.symm).trans e.src_eq)))
        (congrArg mk (e.tgt_eq.symm.trans ((congrArg (S.δ 0) he).trans e'.tgt_eq)))).symm⟩
  refine ⟨a.trans a', b'.trans b, ?_⟩
  rw [h, h']
  simp only [Category.assoc, eqToHom_trans, eqToHom_trans_assoc]

/-- An arrow between the tuples of the ends of a constant chain is the class of an edge. -/
theorem IsLevelMap.comp_eq {r : Fin (π.obj c).card} {y₀ y₁ : S _⦋0⦌} (e : Edge y₀ y₁)
    (he : e.edge = SSet.yonedaEquiv u) {T T' : ((truncation 2).obj S).HomotopyCategory}
    {p : ∀ b : Fin (π.obj c).card, T ⟶ A.functor.obj (position 0 b)}
    {p' : ∀ b : Fin (π.obj c).card, T' ⟶ A.functor.obj (position 1 b)} {f : T ⟶ T'}
    (hf : A.IsLevelMap (Fin.zero_le 1) p p' f) : ∃ e₀ e₁,
      f ≫ p' r ≫ eqToHom e₁ = p r ≫ eqToHom e₀ ≫ HomotopyCategory.homMk e.toTruncated := by
  obtain ⟨q, hq, h⟩ := hf.exists_input r
  have hab : positionMap π ((constChain c 1).map (homOfLE (Fin.zero_le 1))) r = some r := by
    rw [show (constChain c 1).map (homOfLE (Fin.zero_le 1)) = 𝟙 c from rfl]
    exact congrFun (positionMap_id π c) r
  have he' : e.edge = u.app (op ⦋1⦌) (stdSimplex.objEquiv.symm (𝟙 ⦋1⦌)) := he
  have key {x y : (Δ[1] : SSet.{w}) _⦋1⦌} (h : ∀ i, stdSimplex.asOrderHom x i =
      stdSimplex.asOrderHom y i) : x = y :=
    stdSimplex.objEquiv.injective (SimplexCategory.Hom.ext _ _ (OrderHom.ext _ _ (funext h)))
  obtain ⟨a₀, a₁, ha⟩ := exists_map_eq hA (toPosition (Fin.zero_le 1) hab) (Edge.id y₀) (by
    rw [← e.src_eq, he']
    exact (congrArg (S.σ 0) (NatTrans.naturality_apply u (SimplexCategory.δ 1).op _).symm).trans
      ((NatTrans.naturality_apply u (SimplexCategory.σ 0).op _).symm.trans
        (congrArg (u.app (op ⦋1⦌)) (key (Fin.forall_fin_two.2 ⟨rfl, rfl⟩)))))
  obtain ⟨b₀, b₁, hb⟩ := exists_map_eq hA (toOutput (Fin.zero_le 1) r) e
    (he'.trans (congrArg (u.app (op ⦋1⦌)) (key (Fin.forall_fin_two.2 ⟨rfl, rfl⟩))))
  refine ⟨a₁.symm, b₁.symm, ?_⟩
  have hi : HomotopyCategory.homMk (Edge.id y₀).toTruncated = 𝟙 _ := HomotopyCategory.homMk_id _
  rw [hi, Category.id_comp, eqToHom_trans] at ha
  rw [← Category.assoc, h, hb, ← hq r hab, ha]
  simp only [Category.assoc, eqToHom_trans, eqToHom_trans_assoc, eqToHom_refl, Category.comp_id]

end PartValues

variable {J O : Type w} [Category.{0} J] [Category.{0} O] {D : J ⥤ O} {π : O ⥤ FinPtd.{w}}

section

variable {𝒳 𝒜 : Type*} [Category* 𝒳] [Category* 𝒜] {P : 𝒳 ⥤ O}

/-- A functor to the objects over one place. -/
@[simps]
def Placed.atPlace (c : J) (S : 𝒜 ⥤ 𝒳) (h₀ : ∀ M, P.obj (S.obj M) = D.obj c)
    (h : ∀ {M N} (f : M ⟶ N), P.IsHomLift (𝟙 (D.obj c)) (S.map f)) : 𝒜 ⥤ Placed D P where
  obj M := ⟨c, S.obj M, h₀ M⟩
  map f := ⟨𝟙 c, S.map f, by rw [D.map_id]; exact h f⟩
  map_id M := Placed.Hom.ext rfl (S.map_id M)
  map_comp f g := Placed.Hom.ext (Category.comp_id _).symm (S.map_comp f g)

end

variable {B E W K L : SSet.{w}} {ω : W ⟶ nerve (Operation π)} {β : W ⟶ B}
  {p : E ⟶ B ⊗ NFin.{w}} {a : K ⟶ B} {a₁ : L ⟶ B}

/-- The values of a pullback of sections. -/
theorem uncurry_comp_sectionsPullback (f : K ⟶ L) (hf : f ≫ a₁ = a) {C : SSet.{w}}
    (u : C ⟶ sectionsOn p a₁) : MonoidalClosed.uncurry
        ((u ≫ sectionsPullback p f hf) ≫ (coCartesianSections p _).ι ≫ fst _ _) =
      f ▷ C ≫ MonoidalClosed.uncurry (u ≫ (coCartesianSections p _).ι ≫ fst _ _) := by
  rw [Category.assoc, reassoc_of% (sectionsPullback_ι p f hf), whiskerRight_fst,
    ← Category.assoc, ← Category.assoc, MonoidalClosed.uncurry_pre_app, Category.assoc]

namespace PlacedPoints

variable (H : PlacedPoints D ω β a)

/-- **The points over one operation** of the diagram. -/
def pointsAt (o : Operation (D ⋙ π)) {ρ : Operation π}
    (h : (Operation.along D π).obj o = ρ) : K ⟶ operationPoints ω ρ :=
  pullback.lift (stdSimplex.isTerminalObj₀.from _) (lift (𝟙 K) (SSet.const (nerveEquiv.symm o)) ≫
    H.points) (by
      rw [Category.assoc, H.points_toOperation, lift_snd_assoc]
      exact (SSet.comp_const _ _).trans ((SSet.const_comp _ _).trans (congrArg SSet.const
        (ComposableArrows.ext₀ h))).symm)

theorem pointsAt_snd (o : Operation (D ⋙ π)) {ρ : Operation π}
    (h : (Operation.along D π).obj o = ρ) : H.pointsAt o h ≫ pullback.snd _ _ =
      lift (𝟙 K) (SSet.const (nerveEquiv.symm o)) ≫ H.points :=
  pullback.lift_snd _ _ _

variable {c : J} {r : Fin (π.obj (D.obj c)).card}

variable (r) in
/-- **The points over the identity at a place.** -/
def identityPoints : K ⟶ operationPoints ω (Operation.identity (D.obj c) r) :=
  H.pointsAt (Operation.identity (π := D ⋙ π) c r)
    (congrArg (fun f => (⟨D.obj c, D.obj c, f, r⟩ : Operation π)) (D.map_id c))

theorem identityPoints_snd : H.identityPoints r ≫ pullback.snd _ _ = lift (𝟙 K) (SSet.const
    (nerveEquiv.symm (Operation.identity (π := D ⋙ π) c r))) ≫ H.points :=
  H.pointsAt_snd _ _

variable (j : operationPoints ω (Operation.identity (D.obj c) r) ⟶ L)
  (hj : j ≫ a₁ = pullback.snd _ _ ≫ β)

include hj in
theorem identityPoints_base : (H.identityPoints r ≫ j) ≫ a₁ = a := by
  rw [Category.assoc, hj, ← Category.assoc, identityPoints_snd, Category.assoc, H.points_base,
    lift_fst_assoc, Category.id_comp]

variable (p) in
/-- The pullback of sections to the space with points over the diagram. -/
abbrev pulledSections : (underlying (coCartesianSectionsProj p (a₁ ▷ NFin.{w})) : SSet.{w}) ⟶
    sectionsOn p a :=
  (underlying (coCartesianSectionsProj p (a₁ ▷ NFin.{w}))).ι ≫
    sectionsPullback p (H.identityPoints r ≫ j) (H.identityPoints_base j hj)

variable (hr : ∀ s, s = r)

section Values

variable {n : ℕ} (x : (underlying (coCartesianSectionsProj p (a₁ ▷ NFin.{w})) : SSet.{w}) _⦋n⦌)
  {s : partPoints ω (constChain c n ⋙ D) ⟶ E}
  (hs : IsCorrespondenceSection ω β p (constChain c n ⋙ D) s)
  {i : partPoints ω (constChain c n ⋙ D) ⟶ operationPoints ω (Operation.identity (D.obj c) r)}
  (hi : i ≫ pullback.snd _ _ = pullback.snd _ _)
  (hx : s = lift (i ≫ j) (pullback.fst _ _ ≫ SubOperation.levelMap _) ≫
    L ◁ SSet.yonedaEquiv.symm x ≫ sectionsEvaluation p a₁)

include hr hi

theorem partsPoints_comp_eq : partsPoints (nerveMap (SubOperation.along D π _))
    (H.path (constChain c n)) (H.path_toOperation _) ≫ i = fst _ _ ≫ H.identityPoints r := by
  refine pullback.hom_ext (SSet.stdSimplex.isTerminalObj₀.hom_ext _ _) ?_
  rw [Category.assoc, Category.assoc, hi, identityPoints_snd, pullback.lift_snd, path]
  refine Eq.trans ?_ (Category.assoc _ _ _)
  refine congrArg (· ≫ H.points) (CartesianMonoidalCategory.hom_ext _ _ ?_ ?_)
  · rw [whiskerLeft_fst, Category.assoc, lift_fst, Category.comp_id]
  · have h : nerveMap (SubOperation.toOperation (π := D ⋙ π) (constChain c n)) =
        SSet.const (nerveEquiv.symm (Operation.identity c r)) :=
      congrArg nerveMap (SubOperation.toOperation_constChain (π := D ⋙ π) hr n)
    rw [whiskerLeft_snd, Category.assoc, lift_snd, h]
    exact (SSet.comp_const _ _).trans (SSet.comp_const _ _).symm

include hx

/-- The values of the section of a simplex of sections along a space. -/
theorem partsValue_eq : partsValue (nerveMap (SubOperation.along D π _)) (H.path (constChain c n))
      (H.path_toOperation _) a (H.path_base _) hs =
    (SubOperation.levelMap (π := D ⋙ π) (constChain c n) ≫ SSet.yonedaEquiv.symm x ≫
      (underlying (coCartesianSectionsProj p (a₁ ▷ NFin.{w}))).ι) ≫
        sectionsPullback p (H.identityPoints r ≫ j) (H.identityPoints_base j hj) := by
  refine coCartesianSections_hom_ext ?_ ?_
  · let l := SubOperation.levelMap (π := D ⋙ π) (constChain c n)
    have h : partsPoints (nerveMap (SubOperation.along D π _)) (H.path (constChain c n))
        (H.path_toOperation _) ≫ lift (i ≫ j) (pullback.fst _ _ ≫ SubOperation.levelMap _) =
          (H.identityPoints r ≫ j) ▷ _ ≫ L ◁ l := by
      refine CartesianMonoidalCategory.hom_ext _ _ ?_ ?_
      · rw [Category.assoc, lift_fst, ← Category.assoc, H.partsPoints_comp_eq hr hi, Category.assoc,
          Category.assoc, whiskerLeft_fst, whiskerRight_fst]
      · rw [Category.assoc, lift_snd, pullback.lift_fst_assoc, Category.assoc, Category.assoc,
          whiskerLeft_snd, whiskerRight_snd_assoc]
        rfl
    rw [uncurry_comp_sectionsPullback, uncurry_partsValue, hx, ← Category.assoc, h]
    simp only [Category.assoc, MonoidalClosed.uncurry_natural_left]
    rfl
  · have h : partsPositions (nerveMap (SubOperation.along D π (constChain c n))) =
        SSet.const (NFin.pt.{w} 1) :=
      congrArg nerveMap (SubOperation.toFinPtd_constChain (π := D ⋙ π) hr n)
    refine (partsValue_proj _ _ _ _ _ _).trans (h.trans ?_)
    refine Eq.trans ?_ ((Category.assoc _ _ _).trans
      (congrArg (_ ≫ ·) (sectionsPullback_proj p _ _))).symm
    rw [Category.assoc, Category.assoc, fibre_ι_comp, SSet.comp_const, SSet.comp_const]

end Values

variable [Quasicategory B] (hq : IsCoCartesianFamily p)

/-- **The values of a simplex of sections along a space** depend on the levels alone. -/
theorem simplexValues_ofSections {n : ℕ}
    (x : (underlying (coCartesianSectionsProj p (a₁ ▷ NFin.{w})) : SSet.{w}) _⦋n⦌)
    (h : ((correspondenceFamily.ofSections hr ω β p a₁ j hj).app _ x).1 = constChain c n ⋙ D) :
    (H.simplexValues hq ((correspondenceFamily.ofSections hr ω β p a₁ j hj).app _ x) h).functor =
      nerveToHo ⋙ mapHomotopyCategory ((truncation 2).map
        (SubOperation.levelMap (π := D ⋙ π) (constChain c n) ≫ SSet.yonedaEquiv.symm x ≫
          H.pulledSections p j hj)) := by
  have key : ∀ (σ : ComposableArrows O n) {s : partPoints ω σ ⟶ E}
      (hs : IsCorrespondenceSection ω β p σ s) (h : σ = constChain c n ⋙ D)
      (i : partPoints ω σ ⟶ operationPoints ω (Operation.identity (D.obj c) r)),
      i ≫ pullback.snd _ _ = pullback.snd _ _ →
      s = lift (i ≫ j) (pullback.fst _ _ ≫ SubOperation.levelMap _) ≫
        L ◁ SSet.yonedaEquiv.symm x ≫ sectionsEvaluation p a₁ →
      (H.simplexValues (d := op ⦋n⦌) hq ⟨σ, s, hs⟩ h).functor = nerveToHo ⋙ mapHomotopyCategory
        ((truncation 2).map (SubOperation.levelMap (π := D ⋙ π) (constChain c n) ≫
          SSet.yonedaEquiv.symm x ≫ H.pulledSections p j hj)) := by
    rintro σ s hs rfl i hi hx
    exact congrArg (fun u => nerveToHo ⋙ mapHomotopyCategory ((truncation 2).map u))
      (H.partsValue_eq j hj hr x hs hi hx)
  exact key _ _ h (partPoints.toIdentity hr ω n) (pullback.lift_snd _ _ _) rfl

/-- The value of an object of sections along a space. -/
theorem simplexValues_obj
    (x : (underlying (coCartesianSectionsProj p (a₁ ▷ NFin.{w})) : SSet.{w}) _⦋0⦌)
    (h : ((correspondenceFamily.ofSections hr ω β p a₁ j hj).app _ x).1 = constChain c 0 ⋙ D) :
    (H.simplexValues hq ((correspondenceFamily.ofSections hr ω β p a₁ j hj).app _ x) h).functor.obj
      (PartValues.position 0 r) =
        HomotopyCategory.mk ((H.pulledSections p j hj).app _ x) := by
  refine (Functor.congr_obj (H.simplexValues_ofSections j hj hr hq x h) _).trans ?_
  refine congrArg (HomotopyCategory.mk (V := (truncation 2).obj (sectionsOn p a)))
    (congrArg ((H.pulledSections p j hj).app (op ⦋0⦌)) ?_)
  refine Eq.trans (congrArg ((SSet.yonedaEquiv.symm x).app (op ⦋0⦌)) ?_)
    (SSet.yonedaEquiv.apply_symm_apply x)
  exact stdSimplex.objEquiv.injective (SimplexCategory.Hom.ext _ _ (OrderHom.ext _ _ (funext
    fun _ => Subsingleton.elim (α := Fin 1) _ _)))

namespace Evaluation

variable {H hq} (V : H.Evaluation hq)

/-- The object over a place of a simplex. -/
abbrev ofVertex {σ : ComposableArrows J 0} (z : CorrespondenceSimplex ω β p (op ⦋0⦌))
    (h : z.1 = σ ⋙ D) : PlacedSections D ω β p :=
  ⟨σ.obj 0, HomotopyCategory.mk (V := (SSet.truncation 2).obj (correspondenceFamily ω β p)) z,
    congrArg (fun F : ComposableArrows O 0 => F.obj 0) h⟩

/-- The projections onto the values of a simplex. -/
def projOf {σ : ComposableArrows J 0} (z : CorrespondenceSimplex ω β p (op ⦋0⦌))
    (h : z.1 = σ ⋙ D) (b : Fin ((D ⋙ π).obj (σ.obj 0)).card) :
    V.functor.obj (ofVertex z h) ⟶
      (H.simplexValues hq z h).functor.obj (PartValues.position 0 b) :=
  match z, h with
  | ⟨_, s⟩, rfl => V.proj s.2 b

theorem isLevelTuple_projOf {σ : ComposableArrows J 0} (z : CorrespondenceSimplex ω β p (op ⦋0⦌))
    (h : z.1 = σ ⋙ D) : (H.simplexValues hq z h).IsLevelTuple 0 (V.projOf z h) := by
  obtain ⟨_, s⟩ := z
  cases h
  exact V.isLevelTuple s.2

/-- The value of an edge over one place whose values depend on the levels alone. -/
theorem map_comp_projOf {z₀ z₁ : (correspondenceFamily ω β p) _⦋0⦌} (e : Edge z₀ z₁)
    (h : e.edge.1 = constChain c 1 ⋙ D) (h₀ : z₀.1 = constChain c 0 ⋙ D)
    (h₁ : z₁.1 = constChain c 0 ⋙ D) (φ : ofVertex z₀ h₀ ⟶ ofVertex z₁ h₁)
    (hφ : φ.place = 𝟙 c) (hφ' : φ.hom = HomotopyCategory.homMk e.toTruncated)
    {u : Δ[1] ⟶ sectionsOn p a} (hA : (H.simplexValues hq e.edge h).functor =
      nerveToHo ⋙ mapHomotopyCategory ((truncation 2).map
        (SubOperation.levelMap (π := D ⋙ π) (constChain c 1) ≫ u)))
    {y₀ y₁ : (sectionsOn p a : SSet.{w}) _⦋0⦌} (f : Edge y₀ y₁)
    (hf : f.edge = SSet.yonedaEquiv u) : ∃ e₀ e₁,
      V.functor.map φ ≫ V.projOf z₁ h₁ r ≫ eqToHom e₁ =
        V.projOf z₀ h₀ r ≫ eqToHom e₀ ≫ HomotopyCategory.homMk f.toTruncated := by
  obtain ⟨⟨_, s⟩, rfl, rfl⟩ := e
  cases h
  obtain rfl : φ = ofEdge (constChain c 1) s.2 := Placed.Hom.ext hφ hφ'
  obtain ⟨e₀, e₁, k⟩ := (V.isLevelMap s.2).comp_eq (r := r) hA f hf
  have key {C : Type w} [Category.{w} C] {T T' x₀ x₁ x₂ x₀' x₁' x₂' : C} {f : T ⟶ T'} {i : T' ⟶ x₀'}
      {i' : T ⟶ x₀} {h : x₀ = x₁} {h' : x₁ = x₂} {l : x₀' = x₁'} {l' : x₁' = x₂'} {g : x₂ ⟶ x₂'}
      (k : f ≫ (i ≫ eqToHom l) ≫ eqToHom l' = (i' ≫ eqToHom h) ≫ eqToHom h' ≫ g) :
      f ≫ i ≫ eqToHom (l.trans l') = i' ≫ eqToHom (h.trans h') ≫ g := by
    simpa using k
  exact ⟨_, _, key k⟩

/-- The constant chain at the value of a place. -/
theorem constChain_comp (D : J ⥤ O) (c : J) (n : ℕ) :
    constChain (D.obj c) n = constChain c n ⋙ D :=
  CategoryTheory.Functor.ext (fun _ => rfl) fun _ _ _ =>
    (D.map_id c).symm.trans ((Category.id_comp _).trans (Category.comp_id _)).symm

omit [Quasicategory B] in
/-- The object of a section along a space lies over one place. -/
theorem ofSections_chain
    (v : (underlying (coCartesianSectionsProj p (a₁ ▷ NFin.{w})) : SSet.{w}) _⦋0⦌) :
    ((correspondenceFamily.ofSections hr ω β p a₁ j hj).app _ v).1 = constChain c 0 ⋙ D :=
  constChain_comp D c 0

/-- The object over the place of a section along a space. -/
abbrev ofSectionsAt (x : ((truncation 2).obj (underlying (coCartesianSectionsProj p
    (a₁ ▷ NFin.{w})) : SSet.{w})).HomotopyCategory) : PlacedSections D ω β p :=
  ofVertex _ (ofSections_chain j hj hr x.as.as)

/-- The projection onto the value of sections along a space over one place. -/
def sectionsProj (x : ((truncation 2).obj (underlying (coCartesianSectionsProj p (a₁ ▷ NFin.{w})) :
    SSet.{w})).HomotopyCategory) : V.functor.obj (ofSectionsAt j hj hr x) ⟶
      (mapHomotopyCategory ((truncation 2).map (H.pulledSections p j hj))).obj x :=
  V.projOf _ (ofSections_chain j hj hr x.as.as) r ≫
    eqToHom (H.simplexValues_obj j hj hr hq x.as.as _)

theorem isIso_sectionsProj (x) : IsIso (V.sectionsProj j hj hr x) :=
  have := isIso_of_isOperatorTuple (V.isLevelTuple_projOf _
    (ofSections_chain j hj hr x.as.as)).isOperatorTuple (i := r) hr
  inferInstanceAs (IsIso (V.projOf _ (ofSections_chain j hj hr x.as.as) r ≫
    eqToHom (H.simplexValues_obj j hj hr hq x.as.as _)))

/-- **The value of sections along a space over one place** is their pullback, naturally. -/
theorem map_comp_sectionsProj
    [Quasicategory (underlying (coCartesianSectionsProj p (a₁ ▷ NFin.{w})) : SSet.{w})]
    {x y : ((truncation 2).obj (underlying (coCartesianSectionsProj p (a₁ ▷ NFin.{w})) :
      SSet.{w})).HomotopyCategory} (ψ : x ⟶ y) {φ : ofSectionsAt j hj hr x ⟶ ofSectionsAt j hj hr y}
    (hφ : φ.place = 𝟙 c) (hφ' : φ.hom = (mapHomotopyCategory ((truncation 2).map
      (correspondenceFamily.ofSections hr ω β p a₁ j hj))).map ψ) :
    V.functor.map φ ≫ V.sectionsProj j hj hr y = V.sectionsProj j hj hr x ≫
      (mapHomotopyCategory ((truncation 2).map (H.pulledSections p j hj))).map ψ := by
  let F := correspondenceFamily.ofSections hr ω β p a₁ j hj
  let G := mapHomotopyCategory ((truncation 2).map (H.pulledSections p j hj))
  obtain ⟨e, he⟩ := TwoCells.exists_homMk_eq
    (E := underlying (coCartesianSectionsProj p (a₁ ▷ NFin.{w}))) (x := x.as.as) (y := y.as.as) ψ
  obtain ⟨e₀, e₁, h⟩ := V.map_comp_projOf (r := r) (e.map F) (constChain_comp D c 1)
    (ofSections_chain j hj hr _) (ofSections_chain j hj hr _) φ hφ
    (hφ'.trans (congrArg (mapHomotopyCategory ((truncation 2).map F)).map he).symm)
    (H.simplexValues_ofSections j hj hr hq e.edge _) (e.map (H.pulledSections p j hj))
    ((SSet.yonedaEquiv_comp _ _).trans (congrArg ((H.pulledSections p j hj).app _)
      (SSet.yonedaEquiv.apply_symm_apply _))).symm
  have he' : G.map ψ = HomotopyCategory.homMk (e.map (H.pulledSections p j hj)).toTruncated :=
    (congrArg G.map he).symm
  exact h.trans ((Category.assoc _ _ _).symm.trans (congrArg (_ ≫ ·) he'.symm))

/-- **The value of sections along a space over one place** is their pullback. -/
theorem nonempty_atPlace_iso {𝒜 : Type*} [Category* 𝒜]
    [Quasicategory (underlying (coCartesianSectionsProj p (a₁ ▷ NFin.{w})) : SSet.{w})]
    (R : 𝒜 ⥤ ((truncation 2).obj (underlying (coCartesianSectionsProj p (a₁ ▷ NFin.{w})) :
      SSet.{w})).HomotopyCategory) (S : 𝒜 ⥤ FamilyHo ω β p)
    (hS : R ⋙ mapHomotopyCategory ((truncation 2).map
      (correspondenceFamily.ofSections hr ω β p a₁ j hj)) = S) (h₀ h) :
    Nonempty (Placed.atPlace c S h₀ h ⋙ V.functor ≅
      R ⋙ mapHomotopyCategory ((truncation 2).map (H.pulledSections p j hj))) := by
  subst hS
  exact ⟨NatIso.ofComponents (fun M => @asIso _ _ _ _ _ (V.isIso_sectionsProj j hj hr (R.obj M)))
    fun f => V.map_comp_sectionsProj j hj hr (R.map f) (φ := (Placed.atPlace c _ h₀ h).map f)
      rfl rfl⟩

end Evaluation

end PlacedPoints

end SatakeTheory

end
