import Canon.Lemmas.SatakeTheory.CoarseFunctor.Cover.DiagramTStructure
import Canon.Lemmas.SatakeTheory.CoarseFunctor.Gluing.Proofs.RestrictedSections

/-!
# t-structures descend

Let coCartesian sections over `K` descend to a diagram of bases over `K`.  If the sections over the
members of the diagram have t-structures that restriction along the diagram keeps, the sections over
`K` have one: objects are read and truncated on the members.

## Main results

* `SatakeTheory.MainEquivalence.isTStructure_of_values`: t-structures on sections.
* `SatakeTheory.MainEquivalence.exists_tStructure_of_descends`: t-structures descend.
-/

universe v u

open CategoryTheory SSet Simplicial MonoidalCategory CartesianMonoidalCategory Opposite Triangulated
open InfinityCat InfinityCat.Monadicity InfinityCat.replacement
open InfinityCat.MarkedPair (sectionsOver sectionsOverValue restriction familyOver Descends)

noncomputable section

namespace SatakeTheory.MainEquivalence

open CoarseFunctor

section

variable {X S K C : SSet.{u}} [Quasicategory S] [Quasicategory K] {q : X ⟶ S} {v : K ⟶ S}
  {E : K _⦋0⦌ → SSet.{u}} {V : ∀ c, E c ⟶ (fibre q (v.app _ c) : SSet.{u})}
  {P Q : ∀ c, Set ((E c) _⦋0⦌)}

/-- **The t-structure on sections**, from t-structures on infinity-categories that are equivalent to
the fibres. -/
theorem isTStructure_of_values (hq : IsCoCartesianFibration q) (hV : ∀ c, IsEquivalence (V c))
    (ht : ∀ c, IsTStructure (E c) (P c) (Q c))
    (hT : ∀ {c d : K _⦋0⦌} (e : Edge c d), ∃ F, IsAssociatedFunctor q (e.map v) F ∧
      ∃ T : E c ⟶ E d, SSet.PreservesSmallColimits.{v} T ∧
        AreNaturallyEquivalent (V c ≫ F) (T ≫ V d) ∧ (∀ x ∈ P c, T.app _ x ∈ P d) ∧
        ∀ x ∈ Q c, T.app _ x ∈ Q d)
    {R : C ⟶ sectionsOver q v} (hR : IsEquivalence R) {ρ : ∀ c, C ⟶ E c}
    (hρ : ∀ c, R ≫ sectionsOverValue q v c = ρ c ≫ V c) :
    IsTStructure C {x | ∀ c, (ρ c).app _ x ∈ P c} {x | ∀ c, (ρ c).app _ x ∈ Q c} := by
  have hQ (c) : Quasicategory (fibre q (v.app _ c) : SSet.{u}) := (hV c).2.1
  have h := isTStructure_sectionsOver hq (fun c => isTStructure_image (hV c) (ht c)) (v := v)
    fun {c d} e => by
      obtain ⟨F, hF, T, hTc, hFT, hTP, hTQ⟩ := hT e
      have hFc := preservesSmallColimits_of_square (hV c) (hV d) hFT hTc
      refine ⟨F, hF, (preservesSmallColimits_iff _).1 hFc _ fun n => ?_, fun x hx =>
        isZeroVertex_app_of_preservesSmallColimits hFc
          (isTStructure_image (hV d) (ht d)).isStableCategory.exists_zero hx,
        fun x => mem_image_of_square hFT hTP, fun x => mem_image_of_square hFT hTQ⟩
      have : Finite ((Λ[2, 0] : SSet.{u}).obj n) := Subtype.finite
      exact Countable.toSmall _
  have hmem {A : ∀ c, Set ((E c) _⦋0⦌)} (hA : ∀ c {x y : (E c) _⦋0⦌},
      Nonempty (hoObj x ≅ hoObj y) → x ∈ A c → y ∈ A c) :
      R.app _ ⁻¹' {s | ∀ c, (sectionsOverValue q v c).app _ s ∈
        {y | ∃ x ∈ A c, Nonempty (hoObj ((V c).app _ x) ≅ hoObj y)}} =
      {x | ∀ c, (ρ c).app _ x ∈ A c} := by
    refine Set.ext fun x => forall_congr' fun c => ?_
    have hx : (sectionsOverValue q v c).app _ (R.app _ x) = (V c).app _ ((ρ c).app _ x) :=
      congrArg (fun φ : C ⟶ _ => φ.app (op ⦋0⦌) x) (hρ c)
    have := isEquivalence_hoFunctor_map (hV c)
    rw [hx]
    exact ⟨fun ⟨a, ha, e⟩ => hA c ⟨(hoFunctor.map (V c)).toFunctor.preimageIso e.some⟩ ha,
      fun h => ⟨_, h, ⟨Iso.refl _⟩⟩⟩
  exact hmem (fun c => (ht c).connective_of_iso) ▸ hmem (fun c => (ht c).coconnective_of_iso) ▸
    h.preimage hR

end

variable {J : Type u} [SmallCategory J]

/-- The maps of a diagram of infinity-categories are the transports of its relative nerve. -/
theorem carries_relativeNerve {F : J ⥤ SSet.{u}} (hF : ∀ j, Quasicategory (F.obj j))
    {Φ : ∀ j, F.obj j ⟶ (fibre (Export.relativeNerve.proj F) (nerveEquiv.symm j) : SSet.{u})}
    (hΦ : ∀ j, Φ j ≫ (fibre _ _).ι = valueIncl F j) {i j : J} (f : i ⟶ j) {E E' : SSet.{u}}
    {d : E ⟶ F.obj i} {d' : E' ⟶ F.obj j} {T : E ⟶ E'} (hT : T ≫ d' = d ≫ F.map f) :
    Carries (Export.relativeNerve.proj F) f (d ≫ Φ i) (T ≫ d' ≫ Φ j) := by
  refine ⟨d ▷ Δ[1] ≫ pushHom F f, ⟨?_, fun x => ?_⟩, ?_, ?_⟩
  · rw [Category.assoc, pushHom_proj, whiskerRight_snd_assoc]
    rfl
  · rw [lift_whiskerRight_assoc, const_comp]
    exact isCoCartesianEdge_pushHom f hF _
  · rw [ι₀_comp_assoc, ι₀_pushHom, Category.assoc, hΦ]
  · rw [ι₁_comp_assoc, ι₁_pushHom, Category.assoc, Category.assoc, hΦ, reassoc_of% hT]

variable {P : Jᵒᵖ ⥤ SSet.{u}} {K X S : SSet.{u}} [Quasicategory S] {q : X ⟶ S} {v : K ⟶ S}
  {ε : P ⟶ (Functor.const Jᵒᵖ).obj K} (hq : IsCoCartesianFibration q)

omit [Quasicategory S] in
/-- The start of the edge of an identity. -/
theorem ι₀_lift_homEdge (A : SSet.{u}) (i : J) :
    ι₀ ≫ lift (snd A Δ[1] ≫ SSet.yonedaEquiv.symm (homEdge (𝟙 i))) (fst A Δ[1]) =
      lift (SSet.const (objVertex i)) (𝟙 A) := by
  rw [comp_lift, ι₀_fst, ι₀_snd_assoc, const_comp, yonedaEquiv_symm_app_zero]
  exact congrArg (lift · _) (congrArg SSet.const (ComposableArrows.ext₀ rfl))

/-- The values of the sections of the relative nerve that an object over the base gives. -/
theorem lift_const_baseValues (i : J) :
    lift (SSet.const (objVertex i)) (𝟙 _) ≫ baseValues v ε hq =
      restriction q (ε.app (op i)) (rfl : _ = levelBase ε v i) ≫
        valueIncl (sectionsDiagram q v ε) i := by
  have key (r : (sectionsOver q v : SSet.{u}) ⟶ (sectionsDiagram q v ε).obj i) :
      ι₀ ≫ r ▷ Δ[1] ≫ pushHom (sectionsDiagram q v ε) (𝟙 i) =
        r ≫ valueIncl (sectionsDiagram q v ε) i := by
    rw [ι₀_comp_assoc, ι₀_pushHom]
  refine Eq.trans ?_ (key _)
  rw [← baseValues_edge (ε := ε) (v := v) hq (𝟙 i), ← ι₀_lift_homEdge, Category.assoc]

include hq in
/-- **t-structures descend**: if sections over the base are the limit of those over a diagram, and
the sections over the members are infinity-categories with t-structures that restriction keeps, they
have a t-structure, read on the members. -/
theorem exists_tStructure_of_descends [UnivLE.{v, u}] (hd : Descends q v (desc ε)) {C : SSet.{u}}
    (hC : IsStableCategory C) {c : C ⟶ sectionsOver q v} (hc : IsEquivalence c) {E : J → SSet.{u}}
    (hE : ∀ j, IsStableCategory (E j)) {d : ∀ j, E j ⟶ (sectionsDiagram q v ε).obj j}
    (hdj : ∀ j, IsEquivalence (d j)) {r : ∀ j, C ⟶ E j}
    (hr : ∀ j, r j ≫ d j = c ≫ restriction q (ε.app (op j)) (rfl : _ = levelBase ε v j))
    (hrc : ∀ j, SSet.PreservesSmallColimits.{v} (r j)) (t : ∀ j, TStructure (StableHomotopy (hE j)))
    (hT : ∀ {i j : J} (f : i ⟶ j), ∃ T : E i ⟶ E j, SSet.PreservesSmallColimits.{v} T ∧
      T ≫ d j = d i ≫ (sectionsDiagram q v ε).map f ∧
      (∀ M, (t i).le 0 M → (t j).le 0 ((StableHomotopy.map (hE i) (hE j) T).obj M)) ∧
      ∀ M, (t i).ge 0 M → (t j).ge 0 ((StableHomotopy.map (hE i) (hE j) T).obj M)) :
    ∃ T : TStructure (StableHomotopy hC),
      (∀ n M, T.le n M ↔ ∀ j, (t j).le n ((StableHomotopy.map hC (hE j) (r j)).obj M)) ∧
      ∀ n M, T.ge n M ↔ ∀ j, (t j).ge n ((StableHomotopy.map hC (hE j) (r j)).obj M) := by
  let F := sectionsDiagram q v ε
  have hF : ∀ j, Quasicategory (F.obj j) := fun j => MarkedPair.quasicategory_sectionsOver hq.1 _
  have := hC.quasicategory
  have := innerFibration_proj F hF
  have hq' : IsCoCartesianFibration (Export.relativeNerve.proj F) := by
    have h := isCoCartesianFibration_proj_comp hF (𝟙 (nerve J))
    rwa [Category.comp_id] at h
  choose Φ hΦ using RelativeNerve.exists_fibreIso F
  have hV (c : (nerve J) _⦋0⦌) : ∃ V : E (nerveEquiv c) ⟶
      (fibre (Export.relativeNerve.proj F) ((𝟙 (nerve J) : nerve J ⟶ _).app _ c) : SSet.{u}),
      IsEquivalence V ∧ V ≫ (fibre _ _).ι = d _ ≫ valueIncl F (nerveEquiv c) := by
    obtain ⟨j, rfl⟩ := nerveEquiv.symm.surjective c
    have := hF j
    have h : IsEquivalence (Φ j).hom := isEquivalence_of_isIso _
    exact ⟨d j ≫ (Φ j).hom, (hdj j).comp h,
      (Category.assoc _ _ _).trans (congrArg (d j ≫ ·) (hΦ j))⟩
  choose V hV hVι using hV
  have h := isTStructure_of_values.{v} hq' hV
    (fun c => isTStructure_of_stableHomotopy (hE (nerveEquiv c)) (t _)) (fun {c c'} e => ?_)
    (hc.comp (isEquivalence_baseSectionsMap hq hd)) (ρ := fun c => r (nerveEquiv c)) fun c => ?_
  · obtain ⟨T, hP, hQ⟩ := exists_tStructure_stableHomotopy hC h
    choose _ _ using fun i =>
      StableHomotopy.exists_isTriangulated_map (hC := hC) (hD := hE i) (hrc i)
    let F (i : J) := StableHomotopy.map hC (hE i) (r i)
    exact ⟨T, fun n M => (le_iff_le_zero T n M).trans ((hP (M⟦n⟧).as.as).trans
        (nerveEquiv.forall_congr fun i => (le_map_iff (t _) (F _) n M).symm)),
      fun n M => (ge_iff_ge_zero T n M).trans ((hQ (M⟦n⟧).as.as).trans
        (nerveEquiv.forall_congr fun i => (ge_map_iff (t _) (F _) n M).symm))⟩
  · obtain ⟨i, rfl⟩ := nerveEquiv.symm.surjective c
    obtain ⟨j, rfl⟩ := nerveEquiv.symm.surjective c'
    obtain ⟨f, rfl⟩ := nerve.edgeMk_surjective e
    obtain ⟨T, hTc, hTd, hTP, hTQ⟩ := hT f
    obtain ⟨F', hF'⟩ := IsAssociatedFunctor.exists_of_isCoCartesianFibration hq' (nerve.edgeMk f)
    have e (i : J) : V (nerveEquiv.symm i) = d i ≫ (Φ i).hom :=
      (cancel_mono (fibre _ _).ι).1 ((hVι _).trans
        ((congrArg (d i ≫ ·) (hΦ i).symm).trans (Category.assoc _ _ _).symm))
    refine ⟨F', hF', T, hTc, ?_, fun x hx => hTP _ hx, fun x hx => hTQ _ hx⟩
    rw [e, e]
    exact (carries_comp hF' _).unique hq' (carries_relativeNerve hF hΦ f hTd)
  · obtain ⟨j, rfl⟩ := nerveEquiv.symm.surjective c
    refine (cancel_mono (fibre _ _).ι).1 ((comp_sectionsOverValue_ι _ _).trans ?_)
    have e : lift (SSet.const (objVertex j)) (c ≫ baseSectionsMap v ε hq) ≫
        familyOver (Export.relativeNerve.proj F) (𝟙 (nerve J)) =
          c ≫ lift (SSet.const (objVertex j)) (𝟙 _) ≫ baseValues v ε hq := by
      rw [lift_whiskerLeft_assoc, Category.id_comp, comp_lift_assoc, comp_const]
    refine e.trans ((congrArg (c ≫ ·) (lift_const_baseValues (ε := ε) (v := v) hq j)).trans ?_)
    refine Eq.trans ?_ ((congrArg (r j ≫ ·) (hVι (nerveEquiv.symm j)).symm).trans
      (Category.assoc _ _ _).symm)
    exact (Category.assoc _ _ _).symm.trans ((congrArg (· ≫ valueIncl F j) (hr j).symm).trans
      (Category.assoc _ _ _))

end SatakeTheory.MainEquivalence

end
