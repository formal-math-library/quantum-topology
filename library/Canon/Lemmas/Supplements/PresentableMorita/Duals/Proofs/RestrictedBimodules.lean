import Canon.InfinityCat.PresentableFibration
import Canon.Lemmas.InfinityCat.CartesianEdgeDual
import Canon.Lemmas.InfinityCat.RestrictionOfScalars.Sections
import Canon.Lemmas.InfinityCat.SectionKan.CartesianRestriction
import Canon.Lemmas.InfinityCat.UnitalLifts.AlgebrasWithUnit
import Canon.Lemmas.Supplements.PresentableMorita.Duals.Proofs.EndHomotopies
import Canon.Lemmas.Supplements.PresentableMorita.Duals.Proofs.RestrictionIsofibrations

/-!
# Restriction of bimodules along maps of algebras

Algebras of a shape are restricted to two disjoint parts of it, its ends.  A map of pairs of
algebras at the ends into the ends of an algebra lifts to a Cartesian map into that algebra, which
is invertible at the letters that cross from one end to the other.

## Main results

* `Supplements.exists_cartesian_lift_restrAlg`
* `Supplements.isCartesianFibration_lift_restrAlg`
-/

universe u

open CategoryTheory Simplicial MonoidalCategory Opposite HigherCat HigherCat.Bridge InfinityCat
  InfinityCat.EndClass InfinityCat.KanExtension
open CartesianMonoidalCategory (lift fst snd lift_fst lift_snd)
open SSet hiding core coreMap kanComplex_core rlp_coreMap coreMap_id coreMap_comp
open Checks.MoritaMapping (overMap mono_overMap overMap_app_ne)
open FieldTheoryResults.DefectTriple

noncomputable section

namespace Supplements

variable {n : ℕ} {C : SSet.{u}} {p : C ⟶ NDelta.{u} n} {I J : Fin n → SimplexCategory}

/-- An object over a shape lies over a part of it. -/
def LiesOver (f : I ⟶ J) (x : OverShape.{u} J) : Prop :=
  ∃ l, l ≫ (DeltaN.lift.{u} n).map f = x.unop.hom

/-- The objects over a part are closed under arrows. -/
theorem LiesOver.of_hom {f : I ⟶ J} {x y : OverShape.{u} J} (g : x ⟶ y) (h : LiesOver f x) :
    LiesOver f y := by
  obtain ⟨l, hl⟩ := h
  exact ⟨g.unop.left ≫ l, (Category.assoc _ _ _).trans
    ((congrArg (g.unop.left ≫ ·) hl).trans (Over.w g.unop))⟩

/-- A map between simplices factors through a monomorphism whose image contains its image. -/
theorem exists_fac_of_range_le {a b c : SimplexCategory} (f : a ⟶ c) [Mono f] (g : b ⟶ c)
    (h : ∀ x, g x ∈ Set.range f) : ∃ l, l ≫ f = g := by
  choose l hl using h
  have hf : StrictMono f := f.toOrderHom.monotone.strictMono_of_injective
    (SimplexCategory.mono_iff_injective.1 inferInstance)
  refine ⟨SimplexCategory.Hom.mk ⟨l, fun x y hxy => hf.le_iff_le.1 ?_⟩, ?_⟩
  · rw [hl, hl]
    exact g.toOrderHom.monotone hxy
  · ext x : 3
    exact hl x

/-- The source of an active arrow lies over a convex part if the target does. -/
theorem LiesOver.of_isActive {f : I ⟶ J} (hf : ∀ i, Mono (f i))
    (hc : ∀ i, (Set.range (f i)).OrdConnected) {x y : OverShape.{u} J} (g : x ⟶ y)
    (hg : DeltaN.IsActive g.unop.left) (h : LiesOver f y) : LiesOver f x := by
  obtain ⟨l, hl⟩ := h
  have key : ∀ i, ∃ l', l' ≫ f i = x.unop.hom i := fun i => by
    have := hf i
    have e : g.unop.left i ≫ x.unop.hom i = l i ≫ f i :=
      congrFun ((Over.w g.unop).trans hl.symm) i
    have e₀ := congrArg (fun k => k.toOrderHom 0) e
    have e₁ := congrArg (fun k => k.toOrderHom (Fin.last _)) e
    refine exists_fac_of_range_le (f i) _ fun z => (hc i).out (x := x.unop.hom i 0)
      (y := x.unop.hom i (Fin.last _)) ⟨l i 0, ?_⟩ ⟨l i (Fin.last _), ?_⟩
        ⟨(x.unop.hom i).toOrderHom.monotone (Fin.zero_le z),
          (x.unop.hom i).toOrderHom.monotone (Fin.le_last z)⟩
    · exact e₀.symm.trans (congrArg (x.unop.hom i).toOrderHom (hg i).1)
    · exact e₁.symm.trans (congrArg (x.unop.hom i).toOrderHom (hg i).2)
  choose l' hl' using key
  exact ⟨l', funext hl'⟩

variable {f₁ f₂ : I ⟶ J} (hf₁ : ∀ i, Mono (f₁ i)) (hf₂ : ∀ i, Mono (f₂ i))
  (hc₁ : ∀ i, (Set.range (f₁ i)).OrdConnected) (hc₂ : ∀ i, (Set.range (f₂ i)).OrdConnected)

/-- The objects that lie over one of two ends. -/
abbrev OverEnds (f₁ f₂ : I ⟶ J) (x : OverShape.{u} J) : Prop :=
  LiesOver f₁ x ∨ LiesOver f₂ x

include hf₁ hf₂ hc₁ hc₂ in
/-- The objects over two convex ends are a class of ends. -/
theorem isEndClass_overEnds : IsEndClass (OverEnds.{u} f₁ f₂) where
  of_hom g h := h.imp (.of_hom g) (.of_hom g)
  of_isActive g hg h := h.imp (.of_isActive hf₁ hc₁ g hg) (.of_isActive hf₂ hc₂ g hg)

include hf₁ hf₂ in
/-- The chains over the two ends. -/
theorem chainsIn_overEnds : chainsIn.{0, u} (opClass (OverEnds.{u} f₁ f₂)) =
    Subcomplex.range (overMap.{u} f₁) ⊔ Subcomplex.range (overMap.{u} f₂) := by
  have key : ∀ {f : I ⟶ J} (_ : ∀ i, Mono (f i)) {d : SimplexCategoryᵒᵖ}
      (x : ComposableArrows (OverShape.{u} J) d.unop.len), LiesOver f (x.obj 0) →
        (x : (nerve (OverShape.{u} J)).obj d) ∈ (Subcomplex.range (overMap.{u} f)).obj d :=
    fun {f} hf d x h => by
      have : Mono ((DeltaN.lift.{u} n).map f) := ⟨fun a b h => funext fun i =>
        have := hf i
        (cancel_mono (f i)).1 (congrFun h i)⟩
      exact exists_nerveMap_overMap_eq ((DeltaN.lift.{u} n).map f) x
        fun k => h.of_hom (x.map (homOfLE (Fin.zero_le k)))
  have key' : ∀ {f : I ⟶ J} {d : SimplexCategoryᵒᵖ} (z : (NDelta.over.{u} I).obj d)
      (k : Fin (d.unop.len + 1)), LiesOver f
        (((overMap.{u} f).app d z : ComposableArrows (OverShape.{u} J) d.unop.len).obj k) :=
    fun {f d} z k => ⟨(((z : ComposableArrows (OverShape.{u} I) d.unop.len).obj k).unop.hom), rfl⟩
  ext d x
  refine ⟨fun h => (h 0).imp (key hf₁ x) (key hf₂ x), ?_⟩
  rintro (⟨z, rfl⟩ | ⟨z, rfl⟩) k
  exacts [Or.inl (key' z k), Or.inr (key' z k)]

/-- Algebras send inert edges to coCartesian ones. -/
theorem isCoCartesianEdge_app {A : NDelta.over.{u} I ⟶ C}
    (hA : IsDeltaAlg (NDelta.overProj.{u} I) p A) {w : (NDelta.over.{u} I) _⦋1⦌}
    (hw : NDelta.IsInertEdge ((NDelta.overProj.{u} I).app _ w)) :
    IsCoCartesianEdge p (A.app (op ⦋1⦌) w) := by
  obtain ⟨x, y, f, rfl⟩ := ComposableArrows.mk₁_surjective w
  exact hA.2 _ (isCoCartesianEdge_nerveMap_over_forget_op _ f) hw

section Sections

variable {K V S : SSet.{u}} {q : V ⟶ S} {v : K ⟶ S} {P : Set (((ihom K).obj V) _⦋0⦌)}

/-- The homotopy of a degenerate edge of sections is constant. -/
theorem sectionHomotopy_σ (s : (fullSections q v P : SSet.{u}) _⦋0⦌) :
    sectionHomotopy ((fullSections q v P : SSet.{u}).σ 0 s) =
      fst _ _ ≫ (homVertexEquiv K V).symm s.1 := by
  have e : SSet.yonedaEquiv.symm ((fullSections q v P : SSet.{u}).σ 0 s) = SSet.const s := by
    rw [Equiv.symm_apply_eq]
    exact congrArg (fun f : ⦋1⦌ ⟶ ⦋0⦌ => (fullSections q v P : SSet.{u}).map f.op s)
      (Subsingleton.elim _ _)
  rw [sectionHomotopy, e, SSet.const_comp]
  refine Eq.trans ?_ (uncurry_const_homVertexEquiv _)
  rw [Equiv.apply_symm_apply]
  rfl

/-- The homotopy of an edge of sections at a fixed time. -/
theorem sectionHomotopy_const (e : (fullSections q v P : SSet.{u}) _⦋1⦌)
    (t : (Δ[1] : SSet.{u}) _⦋0⦌) {d : SimplexCategoryᵒᵖ} (z : K.obj d) :
    (sectionHomotopy e).app d (z, (SSet.const t : K ⟶ Δ[1]).app d z) =
      ((homVertexEquiv K V).symm ((SSet.yonedaEquiv.symm e).app _ t).1).app d z :=
  (congrArg (fun φ : K ⟶ V => φ.app d z) (homVertexEquiv_symm_app_lift
    (SSet.yonedaEquiv.symm e ≫ (fullSections q v P).ι) t)).symm

/-- The homotopy of an edge of sections at a fixed vertex. -/
theorem sectionHomotopy_vertex (e : (fullSections q v P : SSet.{u}) _⦋1⦌) (k : K _⦋0⦌)
    (t : (Δ[1] : SSet.{u}) _⦋1⦌) (ht : t = stdSimplex.objEquiv.symm (𝟙 _)) :
    (sectionHomotopy e).app _ (K.σ 0 k, t) = (evalVertex V k).app _ e.1 := by
  subst ht
  refine (congrArg (fun φ : K ⊗ Δ[1] ⟶ V => φ.app (op ⦋1⦌) (K.σ 0 k, _))
    (MonoidalClosed.uncurry_eq _)).trans ?_
  have h₁ : K.σ 0 k = (SSet.const k : (ihom K).obj V ⟶ K).app (op ⦋1⦌) e.1 :=
    congrArg (fun f : ⦋1⦌ ⟶ ⦋0⦌ => K.map f.op k) (Subsingleton.elim _ _)
  have h₂ : (SSet.yonedaEquiv (SSet.yonedaEquiv.symm e)).1 = e.1 :=
    congrArg Subtype.val (SSet.yonedaEquiv.apply_symm_apply e)
  exact congrArg₂ (fun a b => ((ihom.ev K).app V).app (op ⦋1⦌) (a, b)) h₁ h₂

end Sections

/-- Cartesian edges stay so when the base is read otherwise. -/
theorem isCartesianEdge_comp_iso {X S S' : SSet.{u}} {q : X ⟶ S} (φ : S ⟶ S') [IsIso φ]
    {e : X _⦋1⦌} (he : SSet.IsCartesianEdge q e) : SSet.IsCartesianEdge (q ≫ φ) e :=
  fun n σ τ hσ sq => by
    obtain ⟨⟨l⟩⟩ := he n σ (τ ≫ inv φ) hσ ⟨by
      rw [← Category.assoc, ← sq.w, Category.assoc, Category.assoc, IsIso.hom_inv_id,
        Category.comp_id]⟩
    exact ⟨⟨{
      l := l.l
      fac_left := l.fac_left
      fac_right := by
        rw [← Category.assoc, l.fac_right, Category.assoc, IsIso.inv_hom_id, Category.comp_id] }⟩⟩

/-- Cartesian lifts with a property are kept when the base is read otherwise. -/
theorem exists_cartesian_lift_comp_iso {X S S' : SSet.{u}} {R : X ⟶ S} {Φ : S ⟶ S'} (hΦ : IsIso Φ)
    {G : X ⟶ S'} (hG : G = R ≫ Φ) {T : X _⦋1⦌ → Prop} {y : X _⦋0⦌}
    (H : ∀ f : S _⦋1⦌, S.δ 0 f = R.app _ y → ∃ e : X _⦋1⦌, X.δ 0 e = y ∧ R.app _ e = f ∧
      SSet.IsCartesianEdge R e ∧ T e) (f : S' _⦋1⦌) (hf : S'.δ 0 f = G.app _ y) :
    ∃ e : X _⦋1⦌, X.δ 0 e = y ∧ G.app _ e = f ∧ SSet.IsCartesianEdge G e ∧ T e := by
  subst hG
  obtain ⟨e, hy, hef, hc, hT⟩ := H ((inv Φ).app _ f) ((δ_naturality_apply (inv Φ) 0 f).symm.trans
    ((congrArg ((inv Φ).app _) hf).trans (ConcreteCategory.congr_hom
      (NatTrans.congr_app (IsIso.hom_inv_id Φ) (op ⦋0⦌)) (R.app _ y))))
  exact ⟨e, hy, (congrArg (Φ.app _) hef).trans (ConcreteCategory.congr_hom
    (NatTrans.congr_app (IsIso.inv_hom_id Φ) (op ⦋1⦌)) f), isCartesianEdge_comp_iso Φ hc, hT⟩

section Lifts

variable {P : ∀ I : Fin n → SimplexCategory, (NDelta.over.{u} I ⟶ C) → Prop}

/-- The algebras with a property, as vertices. -/
abbrev predSet (P : ∀ I : Fin n → SimplexCategory, (NDelta.over.{u} I ⟶ C) → Prop)
    (I : Fin n → SimplexCategory) : Set (((ihom (NDelta.over.{u} I)).obj C) _⦋0⦌) :=
  {x | P I ((homVertexEquiv _ C).symm x)}

/-- The words over two ends. -/
abbrev endsPart (f₁ f₂ : I ⟶ J) : (NDelta.over.{u} J).Subcomplex :=
  Subcomplex.range (overMap.{u} f₁) ⊔ Subcomplex.range (overMap.{u} f₂)

/-- The marked edges are inert. -/
theorem isInertEdge_of_mem_legEdges {Z : OverShape.{u} J → Prop}
    {x : (nerve (OverShape.{u} J) ⊗ Δ[1] : SSet.{u}) _⦋1⦌} (hx : x ∈ legEdges Z) :
    NDelta.IsInertEdge ((NDelta.overProj.{u} J).app _ x.1) := by
  obtain ⟨b, c, rfl⟩ := eq_timed_leg hx
  rw [timed_fst]
  exact DeltaN.isInert_cellHom _ c

variable (hA : ∀ (I : Fin n → SimplexCategory) (M : NDelta.over.{u} I ⟶ C), P I M →
    IsDeltaAlg (NDelta.overProj.{u} I) p M)

include hA

/-- Identities of algebras send the marked edges to coCartesian ones. -/
theorem isMarkedHomotopy_σ (Z : OverShape.{u} J → Prop)
    (s : (fullSections p (NDelta.overProj.{u} J) (predSet P J) : SSet.{u}) _⦋0⦌) :
    IsMarkedHomotopy (legEdges Z)
      ((fullSections p (NDelta.overProj.{u} J) (predSet P J) : SSet.{u}).σ 0 s) := fun x hx => by
  rw [sectionHomotopy_σ]
  exact isCoCartesianEdge_app (hA _ _ ((vertex_mem_fullSubcomplex_iff _).1 s.2.2))
    (isInertEdge_of_mem_legEdges hx)

/-- Pairs of algebras send the inert edges over the two ends to coCartesian ones. -/
theorem isCoCartesianEdge_of_pairCondition
    {s : ((ihom (endsPart.{u} f₁ f₂ : SSet.{u})).obj C) _⦋0⦌}
    (hs : s ∈ pairCondition (overMap.{u} f₁) (overMap.{u} f₂) (predSet P I) (predSet P I))
    (x : (endsPart.{u} f₁ f₂ : SSet.{u}) _⦋1⦌)
    (hx : NDelta.IsInertEdge ((NDelta.overProj.{u} J).app _ x.1)) :
    IsCoCartesianEdge p (((homVertexEquiv _ C).symm s).app _ x) := by
  obtain ⟨x, ⟨w, hw⟩ | ⟨w, hw⟩⟩ := x
  · have ha := isCoCartesianEdge_app (w := w) (hA _ _ hs.1)
      ((congrArg (fun z => NDelta.IsInertEdge ((NDelta.overProj.{u} J).app _ z)) hw).mpr hx)
    rw [InfinityCat.homVertexEquiv_symm_pre_app] at ha
    exact (congrArg (fun z => IsCoCartesianEdge p (((homVertexEquiv _ C).symm s).app _ z))
      (Subtype.ext hw)).mp ha
  · have ha := isCoCartesianEdge_app (w := w) (hA _ _ hs.2)
      ((congrArg (fun z => NDelta.IsInertEdge ((NDelta.overProj.{u} J).app _ z)) hw).mpr hx)
    rw [InfinityCat.homVertexEquiv_symm_pre_app] at ha
    exact (congrArg (fun z => IsCoCartesianEdge p (((homVertexEquiv _ C).symm s).app _ z))
      (Subtype.ext hw)).mp ha

include hf₁ hf₂

/-- Maps of pairs of algebras send the marked edges over the two ends to coCartesian ones. -/
theorem isCoCartesianEdge_sectionHomotopy
    (f : (fullSections p ((endsPart.{u} f₁ f₂).ι ≫ NDelta.overProj.{u} J)
      (pairCondition (overMap.{u} f₁) (overMap.{u} f₂) (predSet P I) (predSet P I)) :
        SSet.{u}) _⦋1⦌)
    {x : (nerve (OverShape.{u} J) ⊗ Δ[1] : SSet.{u}) _⦋1⦌} (hx : x ∈ legEdges (OverEnds f₁ f₂))
    (hxU : x.1 ∈ (endsPart.{u} f₁ f₂).obj (op ⦋1⦌)) :
    IsCoCartesianEdge p ((sectionHomotopy f).app _ (⟨x.1, hxU⟩, x.2)) := by
  have hin := isInertEdge_of_mem_legEdges hx
  obtain ⟨b, c, rfl⟩ := eq_timed_leg hx
  have hz : OverEnds f₁ f₂ (cellOver b.1 c) :=
    ((congrArg (fun U : (nerve (OverShape.{u} J)).Subcomplex => _ ∈ U.obj (op ⦋1⦌))
      (chainsIn_overEnds hf₁ hf₂)).mpr hxU : _ ∈ (chainsIn _).obj _) 1
  let t : (Δ[1] : SSet.{u}) _⦋0⦌ := SSet.stdSimplex.obj₀Equiv.symm b.2
  have ht : (timed (leg (OverEnds f₁ f₂) ⟨b⟩ c).hom).2 =
      (SSet.const t : (endsPart.{u} f₁ f₂ : SSet.{u}) ⟶ Δ[1]).app (op ⦋1⦌) ⟨_, hxU⟩ := by
    refine SSet.stdSimplex.ext _ _ fun l => ?_
    fin_cases l
    exacts [rfl, if_pos hz]
  refine (congrArg (IsCoCartesianEdge p) ((congrArg (fun s => (sectionHomotopy f).app (op ⦋1⦌)
    (⟨_, hxU⟩, s)) ht).trans (sectionHomotopy_const f t ⟨_, hxU⟩))).mpr ?_
  exact isCoCartesianEdge_of_pairCondition hA
    ((vertex_mem_fullSubcomplex_iff _).1 ((SSet.yonedaEquiv.symm f).app _ t).2.2) _ hin

variable (h : PredStable p P) (hp : IsDeltaMonoidal n p)
  (hJ : ∀ M : NDelta.over.{u} J ⟶ C, IsDeltaAlg (NDelta.overProj.{u} J) p M → P J M)

include hc₁ hc₂ hp hJ

/-- Maps of pairs of algebras at the two ends lift to Cartesian maps of algebras. -/
theorem exists_cartesian_lift_restrict
    (hPQ : ∀ s ∈ predSet P J, (sections p (NDelta.overProj.{u} J)).obj (op ⦋0⦌) s →
      ((MonoidalClosed.pre (endsPart.{u} f₁ f₂).ι).app C).app _ s ∈
        pairCondition (overMap.{u} f₁) (overMap.{u} f₂) (predSet P I) (predSet P I))
    (y : (fullSections p (NDelta.overProj.{u} J) (predSet P J) : SSet.{u}) _⦋0⦌)
    (f : (fullSections p ((endsPart.{u} f₁ f₂).ι ≫ NDelta.overProj.{u} J)
      (pairCondition (overMap.{u} f₁) (overMap.{u} f₂) (predSet P I) (predSet P I)) :
        SSet.{u}) _⦋1⦌)
    (hf : (fullSections p ((endsPart.{u} f₁ f₂).ι ≫ NDelta.overProj.{u} J) _ : SSet.{u}).δ 0 f =
      (SectionKan.restrict (q := p) (endsPart.{u} f₁ f₂).ι rfl hPQ).app _ y) :
    ∃ e : (fullSections p (NDelta.overProj.{u} J) (predSet P J) : SSet.{u}) _⦋1⦌,
      (fullSections p (NDelta.overProj.{u} J) (predSet P J) : SSet.{u}).δ 0 e = y ∧
      (SectionKan.restrict (q := p) (endsPart.{u} f₁ f₂).ι rfl hPQ).app _ e = f ∧
      SSet.IsCartesianEdge (SectionKan.restrict (q := p) (endsPart.{u} f₁ f₂).ι rfl hPQ) e ∧
      ∀ g : DeltaN.corolla.{u} n ⟶ DeltaN.of J, ¬ OverEnds f₁ f₂ (op (Over.mk g)) →
        C.IsInvertibleEdge ((evalVertex C (nerveEquiv.symm (op (Over.mk g)))).app _ e.1) := by
  have hst := EndClass.isStablyExtendable (isEndClass_overEnds.{u} hf₁ hf₂ hc₁ hc₂) hp
  rw [chainsIn_overEnds hf₁ hf₂] at hst
  obtain ⟨e, hy, hef, heM⟩ := hst.exists_lift hPQ (isMarkedHomotopy_σ hA _) y f hf
    (fun x hx hxU => isCoCartesianEdge_sectionHomotopy hf₁ hf₂ hA f hx hxU) (fun F hF hFM _ _ => by
      change P J _
      rw [homVertexEquiv_symm_app_lift, MonoidalClosed.uncurry_curry]
      exact hJ _ (isDeltaAlg_start hp hF hFM))
  refine ⟨e, hy, hef, hst.isCartesianEdge_restrict hPQ (isMarkedHomotopy_σ hA _) heM,
    fun g hg => ?_⟩
  have hi := isInvertibleEdge_of_legEdges hp (sectionHomotopy_comp e) heM hg
  have e₀ : timed (x := (op (Over.mk g), 0)) (y := (op (Over.mk g), 1))
      (𝟙 _, homOfLE (Fin.zero_le _)) = ((nerve (OverShape.{u} J)).σ 0
        (nerveEquiv.symm (op (Over.mk g))), stdSimplex.objEquiv.symm (𝟙 _)) := by
    refine Prod.ext ((timed_fst _).trans (ComposableArrows.ext₁ rfl rfl rfl)) ?_
    refine SSet.stdSimplex.ext _ _ fun l => ?_
    fin_cases l <;> rfl
  exact (congrArg C.IsInvertibleEdge ((congrArg ((sectionHomotopy e).app (op ⦋1⦌)) e₀).trans
    (sectionHomotopy_vertex e _ _ rfl))).mp hi

variable {k : Fin n} (hne : ∀ x y, f₁ k x ≠ f₂ k y)

include hne

/-- **Restriction along maps of algebras.** Maps into the two ends of an algebra lift to a Cartesian
map that is invertible at the letters over neither end. -/
theorem exists_cartesian_lift_restrAlg (y : (predAlg p P J : SSet.{u}) _⦋0⦌)
    (e : ((predAlg p P I : SSet.{u}) ⊗ (predAlg p P I : SSet.{u})) _⦋1⦌)
    (he : ((predAlg p P I : SSet.{u}) ⊗ (predAlg p P I : SSet.{u})).δ 0 e =
      (lift (restrAlg h f₁) (restrAlg h f₂)).app _ y) :
    ∃ e' : (predAlg p P J : SSet.{u}) _⦋1⦌, (predAlg p P J : SSet.{u}).δ 0 e' = y ∧
      (lift (restrAlg h f₁) (restrAlg h f₂)).app _ e' = e ∧
      SSet.IsCartesianEdge (lift (restrAlg h f₁) (restrAlg h f₂)) e' ∧
      ∀ g : DeltaN.corolla.{u} n ⟶ DeltaN.of J, ¬ OverEnds f₁ f₂ (op (Over.mk g)) →
        C.IsInvertibleEdge ((evalVertex C (nerveEquiv.symm (op (Over.mk g)))).app _ e'.1) := by
  have := mono_overMap.{u} f₁ hf₁
  have := mono_overMap.{u} f₂ hf₂
  have hPQ := pairCondition_of_restrict (q := p) (v := NDelta.overProj.{u} J) (C := predSet P J)
    (A := predSet P I) (B := predSet P I) (overMap.{u} f₁) (overMap.{u} f₂) (pred_pre_overMap h f₁)
    (pred_pre_overMap h f₂)
  let R := SectionKan.restrict (q := p) (v := NDelta.overProj.{u} J) (endsPart.{u} f₁ f₂).ι rfl hPQ
  let Φ := toSectionPairs (q := p) (v := NDelta.overProj.{u} J) (u₁ := NDelta.overProj.{u} I)
    (u₂ := NDelta.overProj.{u} I) (A := predSet P I) (B := predSet P I) (overMap.{u} f₁)
    (overMap.{u} f₂) rfl rfl
  have hr : lift (restrAlg h f₁) (restrAlg h f₂) = R ≫ Φ :=
    lift_restrict_eq (q := p) (v := NDelta.overProj.{u} J) (u₁ := NDelta.overProj.{u} I)
      (u₂ := NDelta.overProj.{u} I) (C := predSet P J) (A := predSet P I) (B := predSet P I)
      (overMap.{u} f₁) (overMap.{u} f₂) rfl rfl (pred_pre_overMap h f₁) (pred_pre_overMap h f₂)
  have hΦ : IsIso Φ := isIso_toSectionPairs _ _ (overMap_app_ne hne) rfl rfl
  exact exists_cartesian_lift_comp_iso hΦ hr (fun f hf =>
    exists_cartesian_lift_restrict hf₁ hf₂ hc₁ hc₂ hA hp hJ hPQ y f hf) e he

/-- **Restriction along maps of algebras**: algebras are a Cartesian fibration over the pairs of
algebras at two convex ends of their shape. -/
theorem isCartesianFibration_lift_restrAlg :
    InfinityCat.IsCartesianFibration (lift (restrAlg h f₁) (restrAlg h f₂)) := by
  have := hp.isCoCartesianFibration.1
  have := mono_overMap.{u} f₁ hf₁
  have := mono_overMap.{u} f₂ hf₂
  refine ⟨innerFibration_restrictPair (q := p) (v := NDelta.overProj J) (overMap.{u} f₁)
    (overMap.{u} f₂) (overMap_app_ne hne) rfl rfl (pred_pre_overMap h f₁)
      (pred_pre_overMap h f₂), fun y e he => ?_⟩
  obtain ⟨e', hy, hee, hc, -⟩ :=
    exists_cartesian_lift_restrAlg hf₁ hf₂ hc₁ hc₂ hA h hp hJ hne y e he
  exact ⟨e', hy, hee, (isCartesianEdge_iff_isCoCartesianEdge_op _).1 hc⟩

end Lifts

end Supplements

end
