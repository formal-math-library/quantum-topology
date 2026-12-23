import Canon.Lemmas.InfinityCat.NerveFullSubcategory
import Canon.Lemmas.LanglandsTheory.Sections.OperationTransport
import Canon.Lemmas.SatakeTheory.Tori.Scalars.Automorphic.OperationTransports

/-!
# Maps of the spaces over two families of operations

Two families of operations of which a third one is a part on both sides have the same points when
these lift backwards to the third.  Where one of the families has no such part the points of the
other one are given by an extension.

## Main definitions and results

* `SatakeTheory.PointChange`: maps of the spaces with their paths.
* `SatakeTheory.PointChange.exists_of_lifts`: they exist.
* `SatakeTheory.PointChange.exists_paths`: the paths at an operation.
* `SatakeTheory.PointChange.isEquivalence_sections`: they are equivalences on sections.
-/

universe u

open CategoryTheory Limits SSet Simplicial Opposite MonoidalCategory CartesianMonoidalCategory
  InfinityCat LanglandsTheory LanglandsTheory.Sections LanglandsSpectral

noncomputable section

namespace SatakeTheory

variable {O : Type u} [Category.{0} O] {π : O ⥤ FinPtd.{u}} {B E W : SSet.{u}}
  {ω : W ⟶ nerve (Operation π)} {β : W ⟶ B} {p : E ⟶ B ⊗ NFin.{u}}

/-- There is a transport of points along every map of operations. -/
theorem exists_operationTransport (hW : leftFibrations (lift ω β)) {ρ ρ' : Operation π}
    (f : ρ ⟶ ρ') : ∃ (h : operationPoints ω ρ ⟶ operationPoints ω ρ')
      (H : operationPoints ω ρ ⊗ Δ[1] ⟶ W), h ≫ operationPoints.base ω β ρ' =
        operationPoints.base ω β ρ ∧ H ≫ ω = snd _ _ ≫ operationEdge f ∧
      H ≫ β = fst _ _ ≫ operationPoints.base ω β ρ ∧ ι₀ ≫ H = pullback.snd _ _ ∧
      ι₁ ≫ H = h ≫ pullback.snd _ _ := by
  have := leftAnodyne_ι₀ (operationPoints ω ρ) _ hW
  have e₀ : pullback.snd _ ω ≫ lift ω β = (ι₀ : operationPoints ω ρ ⟶ _) ≫
      lift (snd _ _ ≫ operationEdge f) (fst _ _ ≫ operationPoints.base ω β ρ) := by
    rw [comp_lift, comp_lift, ι₀_fst_assoc, ← pullback.condition]
    refine congrArg₂ lift ?_ rfl
    rw [← Category.assoc, ι₀_snd, SSet.const_comp, yonedaEquiv_symm_app_zero,
      (nerve.edgeMk f).src_eq]
    exact SSet.comp_const _ _
  have sq : CommSq (pullback.snd _ ω) (ι₀ : operationPoints ω ρ ⟶ _) (lift ω β) _ := ⟨e₀⟩
  have h₁ : sq.lift ≫ ω = snd _ _ ≫ operationEdge f := by simpa using sq.fac_right =≫ fst _ _
  have h₂ : sq.lift ≫ β = fst _ _ ≫ operationPoints.base ω β ρ := by
    simpa using sq.fac_right =≫ snd _ _
  refine ⟨pullback.lift (SSet.stdSimplex.isTerminalObj₀.from _) (ι₁ ≫ sq.lift) ?_, sq.lift, ?_, h₁,
    h₂, sq.fac_left, (pullback.lift_snd _ _ _).symm⟩
  · rw [Category.assoc, h₁, ← Category.assoc, ι₁_snd, SSet.const_comp, yonedaEquiv_symm_app_one,
      (nerve.edgeMk f).tgt_eq]
    exact SSet.comp_const _ _
  · rw [pullback.lift_snd_assoc, Category.assoc, h₂, ι₁_fst_assoc]

/-- **A map of points with paths to transports is an equivalence on sections.** -/
theorem isEquivalence_sectionsFunctor_of_paths [Quasicategory (B ⊗ NFin.{u})]
    (hp : IsCoCartesianFibration p) (hW : leftFibrations (lift ω β))
    {P : Arrow (Operation π) → Prop} (hl : LiftsBackwardsAlong ω β P)
    {ρ ρ' ρ'' : Operation π} {f : ρ' ⟶ ρ} {f' : ρ' ⟶ ρ''} (h₁ : P (Arrow.mk (𝟙 ρ')))
    (hf : P (Arrow.mk f)) (hf' : P (Arrow.mk f'))
    {y : operationPoints ω ρ ⟶ operationPoints ω ρ'}
    (hy : y ≫ operationPoints.base ω β ρ' = operationPoints.base ω β ρ)
    {Hy : operationPoints ω ρ ⊗ Δ[1] ⟶ W} (hyω : Hy ≫ ω = snd _ _ ≫ operationEdge f)
    (hyβ : Hy ≫ β = fst _ _ ≫ operationPoints.base ω β ρ) (hy₀ : ι₀ ≫ Hy = y ≫ pullback.snd _ _)
    (hy₁ : ι₁ ≫ Hy = pullback.snd _ _)
    {a : operationPoints ω ρ ⟶ operationPoints ω ρ''}
    (ha : a ≫ operationPoints.base ω β ρ'' = operationPoints.base ω β ρ)
    {Ha : operationPoints ω ρ ⊗ Δ[1] ⟶ W} (haω : Ha ≫ ω = snd _ _ ≫ operationEdge f')
    (haβ : Ha ≫ β = fst _ _ ≫ operationPoints.base ω β ρ) (ha₀ : ι₀ ≫ Ha = y ≫ pullback.snd _ _)
    (ha₁ : ι₁ ≫ Ha = a ≫ pullback.snd _ _) :
    (sectionsFunctor p a ha).IsEquivalence := by
  have key : ∀ {σ : Operation π} {g : ρ' ⟶ σ}, P (Arrow.mk g) →
      ∀ {K : operationPoints ω ρ ⊗ Δ[1] ⟶ W} {b : operationPoints ω ρ ⟶ operationPoints ω σ}
        (hb : b ≫ operationPoints.base ω β σ = operationPoints.base ω β ρ),
        K ≫ ω = snd _ _ ≫ operationEdge g → K ≫ β = fst _ _ ≫ operationPoints.base ω β ρ →
        ι₀ ≫ K = y ≫ pullback.snd _ _ → ι₁ ≫ K = b ≫ pullback.snd _ _ →
          ∃ F : SectionsHo p (operationPoints.base ω β σ) ⥤
              SectionsHo p (operationPoints.base ω β ρ'),
            F.IsEquivalence ∧ Nonempty (F ⋙ sectionsFunctor p y hy ≅ sectionsFunctor p b hb) := by
    intro σ g hg K b hb hK hKβ hK₀ hK₁
    obtain ⟨t, T, ht, hT, hTβ, hT₀, hT₁⟩ := exists_operationTransport hW g
    have := isEquivalence_sectionsFunctor_transport hp hW g (fun C θ hθ A w hw hA => hl θ
      (fun c => by rcases hθ c with h | h <;> rw [h] <;> assumption) A w hw hA) t ht T hT hTβ hT₀
      hT₁
    obtain ⟨r, hr₀, hr₁, hr⟩ := exists_homotopy_ends (operationPoints.base ω β ρ) g hW
      (y ▷ Δ[1] ≫ T) K (by rw [Category.assoc, hT, whiskerRight_snd_assoc]) hK
      (by rw [Category.assoc, hTβ, whiskerRight_fst_assoc, hy]) hKβ
      (by rw [ι₀_comp_assoc, hT₀, hK₀]) (y ≫ t) b (by rw [ι₁_comp_assoc, hT₁, Category.assoc]) hK₁
    obtain ⟨e⟩ := nonempty_sectionsFunctor_iso hp r hr hr₀ hr₁
      (by rw [Category.assoc, ht, hy]) hb
    exact ⟨sectionsFunctor p t ht, this, ⟨eqToIso (sectionsFunctor_comp p _ _ _ _) ≪≫ e⟩⟩
  obtain ⟨F, hF, ⟨e⟩⟩ := key hf (b := 𝟙 _) (Category.id_comp _) hyω hyβ hy₀
    (hy₁.trans (Category.id_comp _).symm)
  obtain ⟨F', hF', ⟨e'⟩⟩ := key hf' ha haω haβ ha₀ ha₁
  rw [sectionsFunctor_id] at e
  have : (F ⋙ sectionsFunctor p y hy).IsEquivalence := Functor.isEquivalence_of_iso e.symm
  have : (sectionsFunctor p y hy).IsEquivalence := Functor.isEquivalence_of_comp_left F _
  exact Functor.isEquivalence_of_iso e'

variable {J : Type u} [Category.{0} J] {T K L : J ⥤ Operation π}

/-- The value of a constant map to a nerve. -/
theorem const_nerveMap {D : Type u} [Category.{0} D] (F : J ⥤ D) (Z : SSet.{u}) (κ : J) :
    (SSet.const (nerveEquiv.symm κ) : Z ⟶ nerve J) ≫ nerveMap F =
      SSet.const (nerveEquiv.symm (F.obj κ)) :=
  (SSet.const_comp _ _).trans (congrArg SSet.const (ComposableArrows.ext₀ rfl))

variable (ω K) in
/-- The points over an operation of a family. -/
def familyPointsAt (κ : J) : operationPoints ω (K.obj κ) ⟶ pullback (nerveMap K) ω :=
  pullback.lift (SSet.const (nerveEquiv.symm κ)) (pullback.snd _ _)
    ((const_nerveMap K _ κ).trans ((SSet.comp_const _ _).symm.trans pullback.condition))

lemma familyPointsAt_fst (κ : J) :
    familyPointsAt ω K κ ≫ pullback.fst _ _ = SSet.const (nerveEquiv.symm κ) :=
  pullback.lift_fst _ _ _

lemma familyPointsAt_snd (κ : J) : familyPointsAt ω K κ ≫ pullback.snd _ _ = pullback.snd _ _ :=
  pullback.lift_snd _ _ _

/-- A map between the spaces over two families of operations, over one of them. -/
def changeAt (α : pullback (nerveMap K) ω ⟶ W) (hα : α ≫ ω = pullback.fst _ _ ≫ nerveMap L)
    (κ : J) : operationPoints ω (K.obj κ) ⟶ operationPoints ω (L.obj κ) :=
  pullback.lift (SSet.stdSimplex.isTerminalObj₀.from _) (familyPointsAt ω K κ ≫ α) (by
    rw [Category.assoc, hα, ← Category.assoc, familyPointsAt_fst, const_nerveMap]
    exact SSet.comp_const _ _)

/-- Maps to the nerve of a full subcategory are determined by those to the whole. -/
theorem hom_ext_nerveMap_ι (N : ObjectProperty J) {Z : SSet.{u}}
    {a b : Z ⟶ nerve N.FullSubcategory} (h : a ≫ nerveMap N.ι = b ≫ nerveMap N.ι) : a = b := by
  have h' : a ≫ nerveToFull N = b ≫ nerveToFull N :=
    (cancel_mono (InfinityCat.fullSubcomplex (nerve J) (nerveVertices N)).ι).1 h
  exact congrArg (· ≫ fullToNerve N) h'

/-- The cylinder of a natural transformation at an object. -/
theorem const_whiskerRight_nerveHomotopy {D : SSet.{u}} {F G : J ⥤ Operation π} (τ : F ⟶ G)
    (κ : J) : (SSet.const (nerveEquiv.symm κ) : D ⟶ nerve J) ▷ Δ[1] ≫ nerveHomotopy τ =
      snd _ _ ≫ operationEdge (τ.app κ) := by
  rw [← nerveArrowCylinder_arrowsOf, const_nerveMap]
  exact nerveArrowCylinder_const_arrow (τ.app κ)

lemma changeAt_base {α : pullback (nerveMap K) ω ⟶ W}
    {hα : α ≫ ω = pullback.fst _ _ ≫ nerveMap L} (hβ : α ≫ β = pullback.snd _ _ ≫ β) (κ : J) :
    changeAt α hα κ ≫ operationPoints.base ω β (L.obj κ) = operationPoints.base ω β (K.obj κ) := by
  rw [changeAt, pullback.lift_snd_assoc, Category.assoc, hβ, ← Category.assoc, familyPointsAt_snd]

variable (N : ObjectProperty J)

variable (ω K) in
/-- The points over the operations of a family in a class. -/
abbrev pointsOf : SSet.{u} :=
  InfinityCat.fullSubcomplex (pullback (nerveMap K) ω)
    {c | N (nerveEquiv ((pullback.fst (nerveMap K) ω).app _ c))}

variable (ω K) in
/-- The points over the operations of a family in a class, among all. -/
abbrev pointsOfι : pointsOf ω K N ⟶ pullback (nerveMap K) ω :=
  Subcomplex.ι _

variable (ω K) in
/-- The operations in the class. -/
def pointsOf.operation : pointsOf ω K N ⟶ nerve N.FullSubcategory :=
  toNerveFull N (pointsOfι ω K N ≫ pullback.fst _ _) fun c =>
    (vertex_mem_fullSubcomplex_iff c.1).1 c.2

lemma pointsOf.operation_ι :
    pointsOf.operation ω K N ≫ nerveMap N.ι = pointsOfι ω K N ≫ pullback.fst _ _ :=
  toNerveFull_ι _ _ _

variable (τ : T ⟶ K) {N} (τ' : N.ι ⋙ T ⟶ N.ι ⋙ L)

variable (ω β) in
/-- A map from the spaces over a family of operations to those over another one, by paths from a
third one before both where this is one. -/
structure PointChange where
  /-- The map. -/
  map : pullback (nerveMap K) ω ⟶ W
  /-- The path to a point from one over the third operation. -/
  back : pullback (nerveMap K) ω ⊗ Δ[1] ⟶ W
  /-- The path from there to the value. -/
  forth : pointsOf ω K N ⊗ Δ[1] ⟶ W
  map_operation : map ≫ ω = pullback.fst _ _ ≫ nerveMap L
  map_base : map ≫ β = pullback.snd _ _ ≫ β
  back_operation : back ≫ ω = pullback.fst _ _ ▷ Δ[1] ≫ nerveHomotopy τ
  back_base : back ≫ β = fst _ _ ≫ pullback.snd _ _ ≫ β
  ι₁_back : ι₁ ≫ back = pullback.snd _ _
  forth_operation : forth ≫ ω = pointsOf.operation ω K N ▷ Δ[1] ≫ nerveHomotopy τ'
  forth_base : forth ≫ β = fst _ _ ≫ pointsOfι ω K N ≫ pullback.snd _ _ ≫ β
  ι₀_forth : ι₀ ≫ forth = pointsOfι ω K N ≫ ι₀ ≫ back
  ι₁_forth : ι₁ ≫ forth = pointsOfι ω K N ≫ map

namespace PointChange

variable {τ τ'} (c : PointChange ω β τ τ')

/-- **The paths of the map at an operation** of the class, to a point over the third one and from
there to the value. -/
theorem exists_paths {κ : J} (hκ : N κ) :
    ∃ (y : operationPoints ω (K.obj κ) ⟶ operationPoints ω (T.obj κ))
      (P P' : operationPoints ω (K.obj κ) ⊗ Δ[1] ⟶ W),
      y ≫ operationPoints.base ω β (T.obj κ) = operationPoints.base ω β (K.obj κ) ∧
      (P ≫ ω = snd _ _ ≫ operationEdge (τ.app κ) ∧
        P ≫ β = fst _ _ ≫ operationPoints.base ω β (K.obj κ) ∧
        ι₀ ≫ P = y ≫ pullback.snd _ _ ∧ ι₁ ≫ P = pullback.snd _ _) ∧
      P' ≫ ω = snd _ _ ≫ operationEdge (τ'.app ⟨κ, hκ⟩) ∧
        P' ≫ β = fst _ _ ≫ operationPoints.base ω β (K.obj κ) ∧
        ι₀ ≫ P' = y ≫ pullback.snd _ _ ∧
        ι₁ ≫ P' = changeAt c.map c.map_operation κ ≫ pullback.snd _ _ := by
  let j : pullback (nerveMap K) ω ⟶ nerve J := pullback.fst _ _
  let i := pointsOfι ω K N
  let q := familyPointsAt ω K κ
  have hq : q ≫ j = SSet.const (nerveEquiv.symm κ) := familyPointsAt_fst κ
  have hqs : q ≫ pullback.snd _ _ = pullback.snd _ _ := familyPointsAt_snd κ
  let q₀ : operationPoints ω (K.obj κ) ⟶ pointsOf ω K N :=
    Subcomplex.lift q (range_le_fullSubcomplex q fun z => by
      have e : (q ≫ j).app _ z = nerveEquiv.symm κ := by rw [hq]; rfl
      change N (nerveEquiv ((q ≫ j).app _ z))
      rw [e]
      exact hκ)
  have hq₀ : q₀ ≫ i = q := Subcomplex.lift_ι _ _
  have hqj : q₀ ≫ pointsOf.operation ω K N = SSet.const (nerveEquiv.symm ⟨κ, hκ⟩) := by
    refine hom_ext_nerveMap_ι N ?_
    rw [const_nerveMap, Category.assoc, pointsOf.operation_ι, ← Category.assoc, hq₀]
    exact hq
  have l₀ω : ι₀ ≫ c.back ≫ ω = j ≫ nerveMap T := by
    rw [c.back_operation, ι₀_comp_assoc, ι₀_nerveHomotopy]
  refine ⟨pullback.lift (SSet.stdSimplex.isTerminalObj₀.from _) (q ≫ ι₀ ≫ c.back) ?_,
    q ▷ Δ[1] ≫ c.back, q₀ ▷ Δ[1] ≫ c.forth, ?_, ⟨?_, ?_, ?_, ?_⟩, ?_, ?_, ?_, ?_⟩
  · rw [Category.assoc, Category.assoc, l₀ω, ← Category.assoc, hq, const_nerveMap]
    exact SSet.comp_const _ _
  · rw [pullback.lift_snd_assoc, Category.assoc, Category.assoc, c.back_base, ι₀_fst_assoc,
      ← Category.assoc, hqs]
  · rw [Category.assoc, c.back_operation, ← Category.assoc, ← comp_whiskerRight, hq,
      const_whiskerRight_nerveHomotopy]
  · rw [Category.assoc, c.back_base, whiskerRight_fst_assoc, ← Category.assoc q, hqs]
  · rw [ι₀_comp_assoc, pullback.lift_snd]
  · rw [ι₁_comp_assoc, c.ι₁_back, hqs]
  · rw [Category.assoc, c.forth_operation, ← Category.assoc, ← comp_whiskerRight, hqj,
      const_whiskerRight_nerveHomotopy]
  · rw [Category.assoc, c.forth_base, whiskerRight_fst_assoc, ← Category.assoc q₀, hq₀,
      ← Category.assoc q, hqs]
  · rw [ι₀_comp_assoc, c.ι₀_forth, pullback.lift_snd, ← Category.assoc, hq₀]
  · rw [ι₁_comp_assoc, c.ι₁_forth, ← Category.assoc, hq₀]
    exact (pullback.lift_snd _ _ _).symm

/-- **The map is an equivalence on sections** where objects lift backwards. -/
theorem isEquivalence_sections [Quasicategory (B ⊗ NFin.{u})] (hp : IsCoCartesianFibration p)
    (hW : leftFibrations (lift ω β)) {P : Arrow (Operation π) → Prop}
    (hl : LiftsBackwardsAlong ω β P) {κ : J} (hκ : N κ) (h₁ : P (Arrow.mk (𝟙 (T.obj κ))))
    (hτ : P (Arrow.mk (τ.app κ))) (hτ' : P (Arrow.mk (τ'.app ⟨κ, hκ⟩))) :
    (sectionsFunctor p (changeAt c.map c.map_operation κ)
      (changeAt_base c.map_base κ)).IsEquivalence := by
  obtain ⟨_, _, _, hy, ⟨hω, hβ, h₀, h₁'⟩, hω', hβ', h₀', h₁''⟩ := c.exists_paths hκ
  exact isEquivalence_sectionsFunctor_of_paths hp hW hl h₁ hτ hτ' hy hω hβ h₀ h₁' _ hω' hβ' h₀' h₁''

variable (τ τ')

/-- **A map of the spaces over two families of operations** with a third before both. -/
theorem exists_of_lifts (hW : leftFibrations (lift ω β)) {P : Arrow (Operation π) → Prop}
    (hl : LiftsBackwardsAlong ω β P) (hτ : ∀ κ, P (Arrow.mk (τ.app κ)))
    {S : ObjectProperty J} (hS : ∀ κ, S κ → N κ)
    (hSτ : ∀ κ, S κ → Arrow.mk (τ.app κ) = Arrow.mk (𝟙 (K.obj κ)))
    (hSτ' : ∀ κ : N.FullSubcategory, S κ.obj →
      Arrow.mk (τ'.app κ) = Arrow.mk (𝟙 (L.obj κ.obj)))
    (hext : ∀ α₀ : pointsOf ω K N ⟶ W, α₀ ≫ lift ω β = pointsOfι ω K N ≫
        lift (pullback.fst _ _ ≫ nerveMap L) (pullback.snd _ _ ≫ β) →
      ∃ α : pullback (nerveMap K) ω ⟶ W, pointsOfι ω K N ≫ α = α₀ ∧
        α ≫ lift ω β = lift (pullback.fst _ _ ≫ nerveMap L) (pullback.snd _ _ ≫ β)) :
    ∃ c : PointChange ω β τ τ', ∀ {C : SSet.{u}} (f : C ⟶ pullback (nerveMap K) ω),
      (∀ z : C _⦋0⦌, S (nerveEquiv ((f ≫ pullback.fst _ _).app _ z))) →
        f ≫ c.map = f ≫ pullback.snd _ _ := by
  let M : SSet.{u} := pullback (nerveMap K) ω
  let j : M ⟶ nerve J := pullback.fst _ _
  let A : M.Subcomplex := InfinityCat.fullSubcomplex M {z | S (nerveEquiv (j.app _ z))}
  obtain ⟨l, l₁, lA, lω, lβ⟩ := exists_backward τ j A
    (fun z hz => hSτ _ ((vertex_mem_fullSubcomplex_iff z).1 hz)) hl (fun z => hτ _)
    (w := pullback.snd _ _) pullback.condition.symm
  let i := pointsOfι ω K N
  let j₀ := pointsOf.operation ω K N
  have hj₀ : j₀ ≫ nerveMap N.ι = i ≫ j := pointsOf.operation_ι N
  let A₀ : Subcomplex (pointsOf ω K N) := InfinityCat.fullSubcomplex _
    {z | S (nerveEquiv ((i ≫ j).app _ z))}
  obtain ⟨m, m₀, mA, mω, mβ⟩ := exists_forward τ' j₀ A₀
    (fun z hz => hSτ' _ ((vertex_mem_fullSubcomplex_iff z).1 hz)) hW
    (w := i ≫ ι₀ ≫ l) (by
      rw [Category.assoc, Category.assoc, lω, ι₀_comp_assoc, ι₀_nerveHomotopy, ← Category.assoc,
        ← hj₀, Category.assoc]
      rfl)
  have m₁ω : (ι₁ ≫ m) ≫ ω = i ≫ j ≫ nerveMap L := by
    rw [Category.assoc, mω, ι₁_comp_assoc, ι₁_nerveHomotopy]
    exact (Category.assoc j₀ (nerveMap N.ι) (nerveMap L)).symm.trans
      ((congrArg (· ≫ nerveMap L) hj₀).trans (Category.assoc _ _ _))
  replace mβ : m ≫ β = fst _ _ ≫ i ≫ pullback.snd _ _ ≫ β := by
    rw [mβ, Category.assoc, Category.assoc, lβ, ι₀_fst_assoc]
  have m₁β : (ι₁ ≫ m) ≫ β = i ≫ pullback.snd _ _ ≫ β := by rw [Category.assoc, mβ, ι₁_fst_assoc]
  obtain ⟨α, hα₀, hα⟩ := hext (ι₁ ≫ m) (by rw [comp_lift, comp_lift, m₁ω, m₁β])
  refine ⟨⟨α, l, m, by simpa using hα =≫ fst _ _, by simpa using hα =≫ snd _ _, lω, lβ, l₁, mω, mβ,
    m₀, hα₀.symm⟩, fun {C} f hf => ?_⟩
  have hfN : ∀ z : C _⦋0⦌, N (nerveEquiv ((f ≫ j).app _ z)) := fun z => hS _ (hf z)
  let f₀ : C ⟶ pointsOf ω K N := Subcomplex.lift f (range_le_fullSubcomplex f hfN)
  have hf₀ : f₀ ≫ i = f := Subcomplex.lift_ι _ _
  let f₁ : C ⟶ A₀ := Subcomplex.lift f₀ (range_le_fullSubcomplex f₀ hf)
  let f₂ : C ⟶ A := Subcomplex.lift f (range_le_fullSubcomplex f hf)
  have e₁ : A₀.ι ≫ ι₁ ≫ m = A₀.ι ≫ i ≫ ι₀ ≫ l := by
    rw [← ι₁_comp_assoc, mA, ι₁_fst_assoc]
  have e₂ : A.ι ≫ ι₀ ≫ l = A.ι ≫ pullback.snd _ _ := by
    rw [← ι₀_comp_assoc, lA, ι₀_fst_assoc]
  calc f ≫ α = f₀ ≫ i ≫ α := by rw [← hf₀, Category.assoc]
    _ = f₁ ≫ A₀.ι ≫ ι₁ ≫ m := congrArg (f₀ ≫ ·) hα₀
    _ = f₁ ≫ A₀.ι ≫ i ≫ ι₀ ≫ l := congrArg (f₁ ≫ ·) e₁
    _ = f₂ ≫ A.ι ≫ ι₀ ≫ l := rfl
    _ = f₂ ≫ A.ι ≫ pullback.snd _ _ := congrArg (f₂ ≫ ·) e₂
    _ = f ≫ pullback.snd _ _ := rfl

end PointChange

end SatakeTheory

end
