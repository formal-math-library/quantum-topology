import Canon.Lemmas.MainEquivalence.Families.RootReading
import Canon.Lemmas.MainEquivalence.Families.UniversalReadings

/-!
# Universal edges read at points over one operation

An edge of a family on correspondences has a universal value at an output.  At points over one
operation where all sections of the family are seen, the edge is read as a universal arrow of tuples
followed by an arrow of sections that is universal for an inverse image.  The object in one position
at its end is read as the value at this position.

## Main results

* `SatakeTheory.MainEquivalence.exists_ofSections_rootReading`: objects in one position.
* `SatakeTheory.MainEquivalence.exists_universalFactor_rootReading`: edges with a universal value.
-/

universe w

open CategoryTheory Limits Simplicial Opposite MonoidalCategory CartesianMonoidalCategory SSet
  InfinityCat LanglandsSpectral LanglandsTheory SatakeTheory.CoarseFunctor LanglandsTheory.Sections
open SSet.Truncated (HomotopyCategory)
open InfinityCat.SymmetricMonoidalInfinityCategory

noncomputable section

namespace SatakeTheory.MainEquivalence

section Single

variable {B E Z : SSet.{w}} {b : Z ⟶ B} {p : E ⟶ B ⊗ NFin.{w}}

/-- **The objects in one position are single sections**, with the values of the object. -/
theorem exists_ofSections_of_values (M : (constantFamily b p) _⦋0⦌)
    (hM : (constantFamily.proj b p).app _ M = nerveEquiv.symm (FinPtd.of.{w} 1)) :
    ∃ m, (constantFamily.ofSections b p).app (op ⦋0⦌) m = M ∧
      ∀ x, m.1 = (constantValues M.2.2).app (op ⦋0⦌) (nerveEquiv.symm x) := by
  obtain ⟨m, rfl⟩ := exists_ofSections_of_proj M hM
  refine ⟨m, rfl, fun x => ?_⟩
  have h := constantValues_ofSections m
  rw [SSet.yonedaEquiv_symm_zero, SSet.const_comp, SSet.comp_const] at h
  exact (const_app_zero _ _).symm.trans
    (ConcreteCategory.congr_hom (NatTrans.congr_app h (op ⦋0⦌)) (nerveEquiv.symm x)).symm

end Single

theorem sectionsPullback_sectionsPullback {B E K K' K'' : SSet.{w}} {p : E ⟶ B ⊗ NFin.{w}}
    {a : K ⟶ B} {a' : K' ⟶ B} {a'' : K'' ⟶ B} (f : K' ⟶ K) (hf : f ≫ a = a') (g : K'' ⟶ K')
    (hg : g ≫ a' = a'') (v : (sectionsOn p a) _⦋0⦌) :
    (sectionsPullback p g hg).app _ ((sectionsPullback p f hf).app _ v) =
      (sectionsPullback p (g ≫ f) (by rw [Category.assoc, hf, hg])).app _ v := by
  rw [← sectionsPullback_comp p f hf g hg]
  rfl

section Change

variable {B E K W' : SSet.{w}} {b : K ⟶ B} {p : E ⟶ B ⊗ NFin.{w}} {O' : Type w}
  [Category.{0} O'] {π' : O' ⥤ FinPtd.{w}} {n m : ℕ} {σ : ComposableArrows FinPtd.{w} n}
  {σ' : ComposableArrows O' m} {ω' : W' ⟶ nerve (Operation π')} {β' : W' ⟶ B}
  (Φ : partPoints (constantOperations K) σ ⟶ partPoints ω' σ')
  (F : SubOperation (𝟭 FinPtd.{w}) σ ⥤ SubOperation π' σ')
  (hΦ : Φ ≫ pullback.fst _ _ = pullback.fst _ _ ≫ nerveMap F)
  (hΦβ : Φ ≫ pullback.snd _ _ ≫ β' = pullback.snd _ _ ≫ snd _ _ ≫ b)
  (hF : F ⋙ SubOperation.toFinPtd σ' = SubOperation.toFinPtd σ)
  {s : partPoints (constantOperations K) σ ⟶ E} {s' : partPoints ω' σ' ⟶ E}
  (hs : IsCorrespondenceSection (constantOperations K) (snd _ _ ≫ b) p σ s)
  (hs' : IsCorrespondenceSection ω' β' p σ' s') (hss : Φ ≫ s' = s)

include hF hss in
/-- The values over one space are those of the parts, read at its points. -/
theorem constantValues_eq_sectionsPullback (x : SubOperation (𝟭 FinPtd.{w}) σ) :
    (constantValues hs).app (op ⦋0⦌) (nerveEquiv.symm x) =
      (sectionsPullback p (constantPointsAt Φ F hΦ x) (constantPointsAt_base Φ F hΦ hΦβ x)).app _
        (SSet.yonedaEquiv (partValue (F.obj x) hs')) := by
  refine (sectionsPullback_partValue hs x).symm.trans ((congrArg ((sectionsPullback p
    (constantPartPoint K x) (constantPartPoint_base x)).app (op ⦋0⦌))
      (partValue_partChange Φ F hΦ hΦβ hF hs hs' hss x).symm).trans ?_)
  exact sectionsPullback_sectionsPullback (partChange Φ F hΦ x) (partChange_base Φ F hΦ hΦβ x)
    (constantPartPoint K x) (constantPartPoint_base x) _

end Change

section Values

variable {O : Type w} [Category.{0} O] {π : O ⥤ FinPtd.{w}} {B E W K : SSet.{w}}
  {ω : W ⟶ nerve (Operation π)} {β : W ⟶ B} {a : K ⟶ B} {p : E ⟶ B ⊗ NFin.{w}}

/-- The value of a section at the end of an edge is that of its last object. -/
theorem sectionsPullback_endValue {χ : ComposableArrows O 1} {s : partPoints ω χ ⟶ E}
    {hs : IsCorrespondenceSection ω β p χ s} {χ₀ : ComposableArrows O 0} {s₀ : partPoints ω χ₀ ⟶ E}
    {hs₀ : IsCorrespondenceSection ω β p χ₀ s₀}
    (h : (correspondenceFamily ω β p).δ 0 (⟨χ, s, hs⟩ : (correspondenceFamily ω β p) _⦋1⦌) =
      ⟨χ₀, s₀, hs₀⟩) {c : Fin (π.obj (χ.obj 1)).card} {c₀ : Fin (π.obj (χ₀.obj 0)).card}
    (hc : (c : ℕ) = c₀) (j : K ⟶ partSpace ω (endPart c)) (hj : j ≫ partSpace.base ω β _ = a)
    (j₀ : K ⟶ partSpace ω (⟨0, 0, 0, le_rfl, le_rfl, c₀⟩ : SubOperation π χ₀))
    (hj₀ : j₀ ≫ partSpace.base ω β _ = a) (hjj : j ≫ pullback.snd _ _ = j₀ ≫ pullback.snd _ _) :
    (sectionsPullback p j hj).app _ (SSet.yonedaEquiv (partValue (endPart c) hs)) =
      (sectionsPullback p j₀ hj₀).app _ (SSet.yonedaEquiv (partValue _ hs₀)) := by
  cases h
  obtain rfl : c = c₀ := Fin.ext hc
  obtain rfl : j = j₀ := pullback.hom_ext (SSet.stdSimplex.isTerminalObj₀.hom_ext _ _) hjj
  let τ : Fin 1 →o Fin 2 := (SimplexCategory.δ (0 : Fin 2)).toOrderHom
  have e := partValue_restrict τ hs
    (⟨0, 0, 0, le_rfl, le_rfl, c⟩ : SubOperation π (χ.whiskerLeft τ.monotone.functor))
  exact congrArg (fun v => (sectionsPullback p j hj).app _ (SSet.yonedaEquiv v)) e.symm

end Values

variable {O : Type w} [Category.{0} O] {π : O ⥤ FinPtd.{w}} {B E W K K' : SSet.{w}}
  {ω : W ⟶ nerve (Operation π)} {β : W ⟶ B} {a : K ⟶ B} {a' : K' ⟶ B} {p : E ⟶ B ⊗ NFin.{w}}
  {ρ : Operation π} (P : UnderFamily ω β a ρ)

/-- The points over one of the operations under the given one. -/
def underPoint (u : Under ρ) : K ⟶ operationPoints ω u.right :=
  pullback.lift (SSet.stdSimplex.isTerminalObj₀.from _)
    (lift (𝟙 K) (SSet.const (nerveEquiv.symm u)) ≫ P.path) (by
      rw [Category.assoc, P.path_toOperation, lift_snd_assoc]
      refine (SSet.comp_const _ _).trans (Eq.trans ?_ (SSet.const_comp _ _).symm)
      exact congrArg SSet.const (ComposableArrows.ext₀ rfl))

theorem underPoint_base (u : Under ρ) : underPoint P u ≫ operationPoints.base ω β _ = a := by
  refine (pullback.lift_snd_assoc _ _ _ β).trans ?_
  rw [Category.assoc, P.path_base, lift_fst_assoc, Category.id_comp]

variable {n : ℕ} {σ : ComposableArrows (RootTuple ρ) n}

theorem constantPointsAt_root (x : SubOperation (𝟭 FinPtd.{w}) (σ ⋙ RootTuple.part ρ)) :
    constantPointsAt (partPoints.span (RootTuple.positions ρ) (rootTuplePoints P)
      (rootTuplePoints_operation P) σ) (SubOperation.span (RootTuple.positions ρ) σ)
        (partPoints.span_fst _ _ _ σ) x =
      underPoint P ((SubOperation.toKeptOperation (RootTuple.positions ρ) σ ⋙
        RootTuple.toUnder ρ).obj x) := by
  refine (congrArg (constantPartPoint K x ≫ ·) (partChange_span (RootTuple.positions ρ)
    (rootTuplePoints P) (rootTuplePoints_operation P) σ x)).trans ?_
  refine pullback.hom_ext (SSet.stdSimplex.isTerminalObj₀.hom_ext _ _) ?_
  refine (Category.assoc _ _ _).trans ((congrArg (constantPartPoint K x ≫ ·)
    (pullback.lift_snd _ _ _)).trans (Eq.trans ?_ (pullback.lift_snd _ _ _).symm))
  refine (congrArg (constantPartPoint K x ≫ ·) (Category.assoc _ _ _).symm).trans
    ((Category.assoc _ _ _).symm.trans (congrArg (· ≫ P.path)
      (CartesianMonoidalCategory.hom_ext _ _ ?_ ?_)))
  · refine Eq.trans ?_ (lift_fst _ _).symm
    refine (Category.assoc _ _ _).trans ((congrArg (constantPartPoint K x ≫ ·)
      ((Category.assoc _ _ _).trans ((congrArg (_ ≫ ·) (lift_fst _ _)).trans
        (pullback.lift_snd_assoc _ _ _ _)))).trans ?_)
    exact constantPartPoint_snd K x
  · refine Eq.trans ?_ (lift_snd _ _).symm
    refine (Category.assoc _ _ _).trans ((congrArg (constantPartPoint K x ≫ ·)
      ((Category.assoc _ _ _).trans ((congrArg (_ ≫ ·) (lift_snd _ _)).trans
        (pullback.lift_fst_assoc _ _ _ _)))).trans ?_)
    refine (congrArg (constantPartPoint K x ≫ ·) (SSet.const_comp _ _)).trans
      ((SSet.comp_const _ _).trans ?_)
    exact congrArg SSet.const (ComposableArrows.ext₀ rfl)

/-- The operation of one of the positions of a tuple. -/
abbrev rootVertex (Z : RootTuple ρ) (c : Fin Z.tuple.part.card) : Under ρ :=
  (RootTuple.toUnder ρ).obj ⟨Z, Z, 𝟙 Z, c⟩

/-- A position of a tuple, as a part. -/
abbrev vertexPart (Z : RootTuple ρ) (c : Fin Z.tuple.part.card) :
    SubOperation π (ComposableArrows.mk₀ Z ⋙ RootTuple.operator ρ) :=
  ⟨0, 0, 0, le_rfl, le_rfl, Z.tuple.position c⟩

/-- The value of an object in one position, read at the points over one operation. -/
theorem exists_ofSections_rootReading {Z : RootTuple ρ} (hZ : Z.tuple.part = FinPtd.of 1)
    {z : (pullback (nerveMap (RootTuple.operator ρ)) (correspondenceFamily.proj ω β p)) _⦋0⦌}
    (hz : (pullback.fst (nerveMap (RootTuple.operator ρ))
      (correspondenceFamily.proj ω β p)).app _ z = ComposableArrows.mk₀ Z)
    {s : partPoints ω (ComposableArrows.mk₀ Z ⋙ RootTuple.operator ρ) ⟶ E}
    (hs : IsCorrespondenceSection ω β p (ComposableArrows.mk₀ Z ⋙ RootTuple.operator ρ) s)
    (hz' : (pullback.snd (nerveMap (RootTuple.operator ρ))
      (correspondenceFamily.proj ω β p)).app _ z =
        ⟨ComposableArrows.mk₀ Z ⋙ RootTuple.operator ρ, s, hs⟩) (c : Fin Z.tuple.part.card) :
    ∃ n, (constantFamily.ofSections a p).app _ n = (rootReading p P).app _ z ∧
      n.1 = (sectionsPullback p (underPoint P (rootVertex Z c)) (underPoint_base P _)).app _
        (SSet.yonedaEquiv (partValue (vertexPart Z c) hs)) := by
  let ι := RootTuple.positions ρ
  let σ := ComposableArrows.mk₀ Z
  have hs₁ := hs.comp_span ι p (rootTuplePoints P) (rootTuplePoints_operation P)
    (rootTuplePoints_base P)
  let M : (constantFamily a p) _⦋0⦌ := ⟨σ ⋙ RootTuple.part ρ, _, hs₁⟩
  have hM : (rootReading p P).app _ z = M :=
    correspondenceFamily.span_app ι p (rootTuplePoints P) (rootTuplePoints_operation P)
      (rootTuplePoints_base P) z σ hz ⟨s, hs⟩ hz'
  obtain ⟨n, hn, hv⟩ := exists_ofSections_of_values M (ComposableArrows.ext₀ hZ)
  let x : SubOperation (𝟭 FinPtd.{w}) (σ ⋙ RootTuple.part ρ) := ⟨0, 0, 0, le_rfl, le_rfl, c⟩
  have hα := rootTuplePoints_operation P
  have hΦβ : partPoints.span ι (rootTuplePoints P) hα σ ≫ pullback.snd _ _ ≫ β =
      pullback.snd _ _ ≫ snd _ _ ≫ a := by
    refine (pullback.lift_snd_assoc _ _ _ _).trans ((Category.assoc _ _ _).trans ?_)
    exact (congrArg (_ ≫ ·) (rootTuplePoints_base P)).trans
      (pullback.lift_snd_assoc _ _ _ _)
  refine ⟨n, hn.trans hM.symm, (hv x).trans ((constantValues_eq_sectionsPullback
    (partPoints.span ι (rootTuplePoints P) hα σ) (SubOperation.span ι σ)
      (partPoints.span_fst _ _ _ σ) hΦβ (SubOperation.keep_toFinPtd ι σ) hs₁ hs rfl x).trans ?_)⟩
  have key : ∀ {j j' : K ⟶ operationPoints ω (rootVertex Z c).right} (_ : j = j')
      (hj : j ≫ operationPoints.base ω β _ = a) (hj' : j' ≫ operationPoints.base ω β _ = a),
      (sectionsPullback p j hj).app _ (SSet.yonedaEquiv (partValue (vertexPart Z c) hs)) =
        (sectionsPullback p j' hj').app _ (SSet.yonedaEquiv (partValue (vertexPart Z c) hs)) := by
    rintro _ _ rfl _ _
    rfl
  exact key (constantPointsAt_root P x) _ _

variable {σ : ComposableArrows (RootTuple ρ) 1}
  [Quasicategory B] {s : partPoints ω (σ ⋙ RootTuple.operator ρ) ⟶ E}
  (hs : IsCorrespondenceSection ω β p (σ ⋙ RootTuple.operator ρ) s)

variable (σ) in
/-- A chosen position at the end of an arrow, as a position of the tuple. -/
abbrev rootPosition (c : Fin ((RootTuple.part ρ).obj (σ.obj 1)).card) :
    Fin (π.obj ((RootTuple.operator ρ).obj (σ.obj 1))).card :=
  (RootTuple.positions ρ).toFun (σ.obj 1) c

variable (σ) in
/-- The operation of an output of an arrow, up to a level. -/
abbrev rootOutput (i : Fin 2) (c : Fin ((RootTuple.part ρ).obj (σ.obj 1)).card) : Under ρ :=
  (RootTuple.toUnder ρ).obj ⟨σ.obj i, σ.obj 1, σ.map (homOfLE (Fin.le_last i)), c⟩

/-- **An edge with a universal value, read at points over one operation**, is a universal arrow of
tuples followed by an arrow of sections that is universal for the pullback of sections. -/
theorem exists_universalFactor_rootReading (hq : IsCoCartesianFamily p)
    (hW : leftFibrations (lift ω β)) (ha : leftFibrations a)
    {e : (pullback (nerveMap (RootTuple.operator ρ)) (correspondenceFamily.proj ω β p)) _⦋1⦌}
    (he : (pullback.fst (nerveMap (RootTuple.operator ρ))
      (correspondenceFamily.proj ω β p)).app _ e = σ)
    (he' : (pullback.snd (nerveMap (RootTuple.operator ρ))
      (correspondenceFamily.proj ω β p)).app _ e = ⟨σ ⋙ RootTuple.operator ρ, s, hs⟩)
    (c : Fin ((RootTuple.part ρ).obj (σ.obj 1)).card)
    (hu : IsUniversalValue hs (pushHom (π := π) (σ := σ ⋙ RootTuple.operator ρ)
      (rootPosition σ c)) (𝟙 _))
    (h₀ : (sectionsFunctor p (underPoint P (rootOutput σ 0 c))
      (underPoint_base P _)).IsEquivalence)
    (j : K' ⟶ operationPoints ω (rootOutput σ 1 c).right)
    (hj : j ≫ operationPoints.base ω β _ = a') (h₁ : (sectionsFunctor p j hj).IsEquivalence)
    (q : K ⟶ K') (hqb : q ≫ a' = a) (hqj : q ≫ j = underPoint P (rootOutput σ 1 c))
    {f : sectionsOn p a' ⟶ sectionsOn p a} (hfq : sectionsPullback p q hqb = f)
    (hf : IsSymmetricMonoidalFunctor ⟨_, _, hq.isSymmetricMonoidal_sections a'⟩
      ⟨_, _, hq.isSymmetricMonoidal_sections a⟩ f)
    {n : (underlying (coCartesianSectionsProj p (a' ▷ NFin.{w})) : SSet.{w}) _⦋0⦌}
    (hn : n.1 = (sectionsPullback p j hj).app _ (SSet.yonedaEquiv (partValue
      (endPart (π := π) (σ := σ ⋙ RootTuple.operator ρ) (rootPosition σ c)) hs)))
    {x : (constantFamily a p) _⦋0⦌}
    (r : Edge x ((constantFamily.ofSections a p).app _ ((underlyingFunctor hf).hom.app _ n)))
    (hr : r.edge = (rootReading p P).app _ e) :
    ∃ (m : (underlying (coCartesianSectionsProj p (a ▷ NFin.{w})) : SSet.{w}) _⦋0⦌)
      (θ : Edge x ((constantFamily.ofSections a p).app _ m))
      (d : Edge m ((underlyingFunctor hf).hom.app _ n)),
      (constantFamily.proj a p).app _ θ.edge = (constantFamily.proj a p).app _ r.edge ∧
      IsCoCartesianEdge (constantFamily.proj a p) θ.edge ∧
      Nonempty (Edge.CompStruct θ (d.map (constantFamily.ofSections a p)) r) ∧
      (HoCat.functor (underlyingFunctor hf)).IsUniversalArrowTo
          (N := HomotopyCategory.mk n) (HomotopyCategory.homMk d.toTruncated) := by
  have hr' := hr.trans (correspondenceFamily.span_app (RootTuple.positions ρ) p
    (rootTuplePoints P) (rootTuplePoints_operation P) (rootTuplePoints_base P) e σ he ⟨s, hs⟩ he')
  have := quasicategory_tensor_NFin B
  let ι := RootTuple.positions ρ
  have hα := rootTuplePoints_operation P
  have hΦβ : partPoints.span ι (rootTuplePoints P) hα σ ≫ pullback.snd _ _ ≫ β =
      pullback.snd _ _ ≫ snd _ _ ≫ a := by
    refine (pullback.lift_snd_assoc _ _ _ _).trans ((Category.assoc _ _ _).trans ?_)
    exact (congrArg (_ ≫ ·) (rootTuplePoints_base P)).trans
      (pullback.lift_snd_assoc _ _ _ _)
  have h₂ : (sectionsFunctor p (constantPointsAt (partPoints.span ι (rootTuplePoints P) hα σ)
      (SubOperation.span ι σ) (partPoints.span_fst _ _ _ σ)
        (startPart (π := 𝟭 FinPtd.{w}) (σ := σ ⋙ RootTuple.part ρ) c))
          (constantPointsAt_base _ _ _ hΦβ _)).IsEquivalence :=
    (congrArg CategoryTheory.Functor.IsEquivalence (sectionsFunctor_congr p
      (constantPointsAt_root P _) _ (underPoint_base P _))).mpr h₀
  have hs₁ := hs.comp_span ι p (rootTuplePoints P) hα (rootTuplePoints_base P)
  have hqj' := hqj.trans (constantPointsAt_root P (σ := σ) (endPart (π := 𝟭 FinPtd.{w})
    (σ := σ ⋙ RootTuple.part ρ) c)).symm
  refine exists_universalFactor (σ := σ ⋙ RootTuple.part ρ) (σ' := σ ⋙ RootTuple.operator ρ)
    (partPoints.span ι (rootTuplePoints P) hα σ)
    (SubOperation.span ι σ) (partPoints.span_fst _ _ _ σ) hΦβ (SubOperation.keep_toFinPtd ι σ)
    hs₁ hs rfl hq ha hW c h₂ j hj h₁ q hqb ?_ ?_ hfq hf ?_ r ?_
  · exact hqj'
  · exact hu
  · exact hn
  · exact hr'

end SatakeTheory.MainEquivalence

end
