import Canon.Lemmas.InfinityCat.AdjunctionIdRetract
import Canon.Lemmas.InfinityCat.CoCartesianTargets
import Canon.Lemmas.InfinityCat.ExactOfPreservesColimits
import Canon.Lemmas.InfinityCat.MarkedDescent.BaseChange
import Canon.Lemmas.InfinityCat.MarkedDescent.InvertibleSections
import Canon.Lemmas.InfinityCat.Stable.StablePullbacks
import Canon.Lemmas.InfinityCat.StableSections.SectionsOverValues
import Canon.Lemmas.InfinityCat.StableSections.TStructure
import Canon.Lemmas.SatakeTheory.Tori.Fibres.CarriedColimits

/-!
# t-structures on sections

A coCartesian fibration with stable fibres, whose transports preserve small colimits, has a stable
infinity-category of coCartesian sections over every infinity-category over its base.  If the fibres
carry t-structures and the transports keep the connective and the coconnective objects, the sections
with connective and coconnective values are a t-structure: sections are truncated value by value.

So an infinity-category that is the limit of a diagram of stable infinity-categories with
t-structures has a t-structure that is computed at every member of the diagram.

## Main results

* `SatakeTheory.CoarseFunctor.isTStructure_sectionsOver`: sections over a given map.
* `SatakeTheory.CoarseFunctor.isTStructure_of_sections`: limits of diagrams.
-/

universe v u

open CategoryTheory SSet Simplicial MonoidalCategory CartesianMonoidalCategory Opposite
open Limits (pullback pullback.fst pullback.snd)
open InfinityCat InfinityCat.MarkedPair

namespace SatakeTheory.CoarseFunctor

section

variable {X S : SSet.{u}} [Quasicategory S] {q : X ⟶ S}

/-- A functor associated to an edge carries the start of a coCartesian edge to its end. -/
theorem mem_of_isCoCartesianEdge (hq : IsCoCartesianFibration q) {s t : S _⦋0⦌} {f : Edge s t}
    {F : (fibre q s : SSet.{u}) ⟶ fibre q t} (hF : IsAssociatedFunctor q f F)
    {B : Set ((fibre q t : SSet.{u}) _⦋0⦌)}
    (hB : ∀ {x y : (fibre q t : SSet.{u}) _⦋0⦌}, Nonempty (hoObj x ≅ hoObj y) → x ∈ B → y ∈ B)
    {e : X _⦋1⦌} (he : IsCoCartesianEdge q e) (hef : q.app _ e = f.edge)
    {x : (fibre q s : SSet.{u}) _⦋0⦌} {y : (fibre q t : SSet.{u}) _⦋0⦌} (hx : X.δ 1 e = x.1)
    (hy : X.δ 0 e = y.1) (h : F.app _ x ∈ B) : y ∈ B := by
  obtain ⟨h', ⟨hp, hc⟩, h₀, h₁⟩ := hF
  refine hB (hq.nonempty_iso_of_isCoCartesianEdge (hc x) he ?_ ?_ ?_ hy) h
  · rw [hef, ← SSet.yonedaEquiv_comp, Category.assoc, hp, lift_snd_assoc, Category.id_comp]
    exact (SSet.yonedaEquiv.apply_symm_apply _).symm
  · rw [δ_one_component, h₀, hx]
    rfl
  · rw [δ_zero_component, h₁]
    rfl

end

variable {X S K : SSet.{u}} [Quasicategory S] [Quasicategory K] {q : X ⟶ S} {v : K ⟶ S}
  {P Q : ∀ c : K _⦋0⦌, Set ((fibre q (v.app _ c) : SSet.{u}) _⦋0⦌)}

/-- **The t-structure on sections**, from t-structures on the fibres that the transports keep. -/
theorem isTStructure_sectionsOver (hq : IsCoCartesianFibration q)
    (ht : ∀ c, IsTStructure (fibre q (v.app _ c) : SSet.{u}) (P c) (Q c))
    (hF : ∀ {c d : K _⦋0⦌} (f : Edge c d), ∃ F, IsAssociatedFunctor q (f.map v) F ∧
      PreservesColimitsOfShape (Λ[2, 0] : SSet.{u}) F ∧
      (∀ x, IsZeroVertex (fibre q (v.app _ c) : SSet.{u}) x →
        IsZeroVertex (fibre q (v.app _ d) : SSet.{u}) (F.app _ x)) ∧
      (∀ x ∈ P c, F.app _ x ∈ P d) ∧ ∀ x ∈ Q c, F.app _ x ∈ Q d) :
    IsTStructure (sectionsOver q v) {s | ∀ c, (sectionsOverValue q v c).app _ s ∈ P c}
      {s | ∀ c, (sectionsOverValue q v c).app _ s ∈ Q c} := by
  have sq : IsPullback (pullback.fst q v) (pullback.snd q v) q v := IsPullback.of_hasPullback q v
  set M := pullback q v
  set θ : M ⟶ X := pullback.fst q v
  set p : M ⟶ K := pullback.snd q v
  have hp : IsCoCartesianFibration p := hq.of_isPullback sq
  have := hp.1
  have hst (c : K _⦋0⦌) : IsStableCategory (fibre p c : SSet.{u}) :=
    isStableCategory_of_iso (fibreIsoOfIsPullback sq c).symm (ht c).isStableCategory
  obtain ⟨i, hi⟩ : ∃ i : K ⟶ K, i = 𝟙 K := ⟨_, rfl⟩
  have hic (c : K _⦋0⦌) : i.app _ c = c := by rw [hi]; rfl
  have hiv : i ≫ v = v := by rw [hi, Category.id_comp]
  choose e he using fun c => exists_fibre_iso_of_isPullback sq (congrArg (v.app _) (hic c))
  have hθ (c : K _⦋0⦌) (w : (fibre p (i.app _ c) : SSet.{u}) _⦋0⦌) :
      ((e c).hom.app _ w).1 = θ.app _ w.1 := by
    have h := ConcreteCategory.congr_hom (NatTrans.congr_app (he c) (op ⦋0⦌)) w
    exact h
  obtain ⟨F, hFi, hFf⟩ : ∃ F : sectionsOver p i ⟶ sectionsOver q v, IsIso F ∧
      K ◁ F ≫ sectionFamily q (fst K Δ[0] ≫ v) (stdSimplex.obj₀Equiv.symm 0) =
        sectionFamily p (fst K Δ[0] ≫ i) (stdSimplex.obj₀Equiv.symm 0) ≫ θ := by
    have h := exists_isIso_sectionsOver_of_isPullback sq hq i
    rwa [hiv] at h
  have hval (c) : sectionsOverValue p i c ≫ (e c).hom = F ≫ sectionsOverValue q v c := by
    rw [← cancel_mono (fibre q (v.app _ c)).ι, Category.assoc, Category.assoc, he,
      ← Category.assoc, sectionsOverValue, sectionsOverValue, Subcomplex.lift_ι,
      Subcomplex.lift_ι, Category.assoc]
    refine (congrArg (_ ≫ ·) hFf.symm).trans ?_
    simp only [← Category.assoc]
    refine congrArg (· ≫ _) ?_
    rw [lift_whiskerLeft, comp_lift, comp_const, Category.id_comp, Category.comp_id]
  let B (A : ∀ c : K _⦋0⦌, Set ((fibre q (v.app _ c) : SSet.{u}) _⦋0⦌)) : Set (M _⦋0⦌) :=
    {z | ∃ (c : K _⦋0⦌) (w : (fibre p (i.app _ c) : SSet.{u}) _⦋0⦌), w.1 = z ∧
      (e c).hom.app _ w ∈ A c}
  have hB (A : ∀ c : K _⦋0⦌, Set ((fibre q (v.app _ c) : SSet.{u}) _⦋0⦌)) (c : K _⦋0⦌)
      (w : (fibre p (i.app _ c) : SSet.{u}) _⦋0⦌) : w.1 ∈ B A ↔ (e c).hom.app _ w ∈ A c := by
    refine ⟨fun ⟨c', w', hw, h⟩ => ?_, fun h => ⟨c, w, rfl, h⟩⟩
    obtain rfl : c' = c := (hic c').symm.trans (((vertex_mem_fibre_iff p _ w'.1).1 w'.2).symm.trans
      ((congrArg (p.app _) hw).trans (((vertex_mem_fibre_iff p _ w.1).1 w.2).trans (hic c))))
    obtain rfl : w' = w := Subtype.ext hw
    exact h
  have hedge (A : ∀ c : K _⦋0⦌, Set ((fibre q (v.app _ c) : SSet.{u}) _⦋0⦌))
      (hA : ∀ c {x y : (fibre q (v.app _ c) : SSet.{u}) _⦋0⦌},
        Nonempty (hoObj x ≅ hoObj y) → x ∈ A c → y ∈ A c)
      (hAF : ∀ {c d : K _⦋0⦌} (f : Edge c d), ∃ F, IsAssociatedFunctor q (f.map v) F ∧
        ∀ x ∈ A c, F.app _ x ∈ A d) (a : M _⦋1⦌) (ha : IsCoCartesianEdge p a)
      (h : M.δ 1 a ∈ B A) : M.δ 0 a ∈ B A := by
    let f : Edge (K.δ 1 (p.app _ a)) (K.δ 0 (p.app _ a)) := Edge.mk' (p.app _ a)
    have hmem (l : Fin 2) : M.δ l a ∈ (fibre p (i.app _ (K.δ l (p.app _ a)))).obj (op ⦋0⦌) :=
      (vertex_mem_fibre_iff p _ _).2 ((SSet.δ_naturality_apply p l a).trans (hic _).symm)
    obtain ⟨F, hF, hFA⟩ := hAF f
    refine (hB A _ ⟨_, hmem 0⟩).2 (mem_of_isCoCartesianEdge hq hF (hA _) (e := θ.app _ a)
      (x := (e _).hom.app _ ⟨_, hmem 1⟩)
      ((Straightening.isCoCartesianEdge_app_iff_of_isPullback hq sq a).2 ha) ?_ ?_ ?_
      (hFA _ ((hB A _ ⟨_, hmem 1⟩).1 h)))
    · exact (ConcreteCategory.congr_hom (NatTrans.congr_app sq.w (op ⦋1⦌)) a)
    · exact (SSet.δ_naturality_apply θ 1 a).symm.trans (hθ _ ⟨_, hmem 1⟩).symm
    · exact (SSet.δ_naturality_apply θ 0 a).symm.trans (hθ _ ⟨_, hmem 0⟩).symm
  let j := (MarkedPair.sectionsAt p (fst K Δ[0] ≫ i) (stdSimplex.obj₀Equiv.symm 0)).ι
  have : IsIso j := isIso_sectionsOver_ι p i
  have : Quasicategory M := quasicategory_of_innerFibration p
  have hset (A : ∀ c : K _⦋0⦌, Set ((fibre q (v.app _ c) : SSet.{u}) _⦋0⦌)) (c : K _⦋0⦌) :
      (e c).hom.app _ ⁻¹' A c = fibreMembers p (B A) (i.app _ c) :=
    Set.ext fun w => (hB A c w).symm
  have h := isTStructure_coCartesianSections (P := B P) (Q := B Q) (M := i) hp
    (fun c => by
      have := (hst (i.app _ c)).quasicategory
      rw [← hset P c, ← hset Q c]
      exact (ht c).preimage (isEquivalence_of_isIso (e c).hom))
    (hedge P (fun c => (ht c).connective_of_iso) fun f =>
      let ⟨F, h, _, _, hF, _⟩ := hF f
      ⟨F, h, hF⟩)
    (fun a _ ha _ => hedge Q (fun c => (ht c).coconnective_of_iso) (fun f =>
      let ⟨F, h, _, _, _, hF⟩ := hF f
      ⟨F, h, hF⟩) a ha) hst
    (fun c => exists_isFinalCone_of_isStableCategory (hst c))
    (fun c => by
      have := (hst c).quasicategory
      exact hasColimitsOfShape_of_hasFiniteColimits (hasFiniteColimits_of_stable (hst c)) _)
    (fun {c d} f => by
      obtain ⟨F, hF, hFc, hF₀, -⟩ := hF f
      refine ⟨_, hF.of_isPullback sq f, fun h x hh => ?_, fun x hx => ?_⟩
      · have h' := (isColimitCocone_comp_iso_iff (fibreIsoOfIsPullback sq d).inv _ _).2
          (hFc _ _ ((isColimitCocone_comp_iso_iff (fibreIsoOfIsPullback sq c).hom _ _).2 hh))
        rwa [Category.assoc, Category.assoc] at h'
      · have := fun c => (hst c).quasicategory
        have := fun c => (ht c).isStableCategory.quasicategory
        exact (isEquivalence_of_isIso (fibreIsoOfIsPullback sq d).inv).isZeroVertex_app
          (hF₀ _ ((isEquivalence_of_isIso (fibreIsoOfIsPullback sq c).hom).isZeroVertex_app hx)))
    (fun c => inv j ≫ sectionsOverValue p i c) fun c => by
      rw [Category.assoc, sectionsOverValue_comp_ι, IsIso.inv_hom_id_assoc]
  have := hq.1
  have := quasicategory_sectionsOver (q := q) inferInstance v
  have hmem (A : ∀ c : K _⦋0⦌, Set ((fibre q (v.app _ c) : SSet.{u}) _⦋0⦌)) :
      (inv F ≫ j).app (op ⦋0⦌) ⁻¹' {s | ∀ c, (inv j ≫ sectionsOverValue p i c).app _ s ∈
        fibreMembers p (B A) (i.app _ c)} = {s | ∀ c, (sectionsOverValue q v c).app _ s ∈ A c} := by
    refine Set.ext fun s => forall_congr' fun c => (hB A c _).trans ?_
    rw [← NatTrans.comp_app_apply, ← NatTrans.comp_app_apply]
    simp [hval]
  rw [← hmem P, ← hmem Q]
  exact h.preimage (isEquivalence_of_isIso (inv F ≫ j))

omit [Quasicategory S] [Quasicategory K] in
/-- The values of a family of sections. -/
theorem comp_sectionsOverValue_ι {C : SSet.{u}} (R : C ⟶ sectionsOver q v) (c : K _⦋0⦌) :
    (R ≫ sectionsOverValue q v c) ≫ (fibre q (v.app _ c)).ι =
      lift (SSet.const c) R ≫ familyOver q v := by
  have h : sectionsOverValue q v c ≫ (fibre q (v.app _ c)).ι =
      lift (SSet.const c) (𝟙 _) ≫ familyOver q v := Subcomplex.lift_ι _ _
  rw [Category.assoc, h, ← Category.assoc, comp_lift, comp_const, Category.comp_id]

/-- Equivalences carry t-structures. -/
theorem isTStructure_image {E B : SSet.{u}} {V : E ⟶ B} (hV : IsEquivalence V)
    {P Q : Set (E _⦋0⦌)} (h : IsTStructure E P Q) :
    IsTStructure B {y | ∃ x ∈ P, Nonempty (hoObj (V.app _ x) ≅ hoObj y)}
      {y | ∃ x ∈ Q, Nonempty (hoObj (V.app _ x) ≅ hoObj y)} := by
  obtain ⟨hE, hB, G, h₁, h₂⟩ := hV
  have hset {A : Set (E _⦋0⦌)}
      (hA : ∀ {x y : E _⦋0⦌}, Nonempty (hoObj x ≅ hoObj y) → x ∈ A → y ∈ A) :
      G.app _ ⁻¹' A = {y | ∃ x ∈ A, Nonempty (hoObj (V.app _ x) ≅ hoObj y)} := by
    ext y
    refine ⟨fun hy => ⟨_, hy, nonempty_hoObj_iso_of_areNaturallyEquivalent h₂ y⟩,
      fun ⟨x, hx, ⟨i⟩⟩ => hA ?_ hx⟩
    obtain ⟨j⟩ := nonempty_hoObj_iso_of_areNaturallyEquivalent h₁ x
    exact ⟨j ≪≫ (hoFunctor.map G).toFunctor.mapIso i⟩
  rw [← hset h.connective_of_iso, ← hset h.coconnective_of_iso]
  exact h.preimage ⟨hB, hE, V, h₂.symm, h₁.symm⟩

section

variable {E E' B B' : SSet.{u}} {V : E ⟶ B} {W : E' ⟶ B'} {T : E ⟶ E'} {F : B ⟶ B'}

/-- Preservation of small colimits passes along equivalences. -/
theorem preservesSmallColimits_of_square (hV : IsEquivalence V) (hW : IsEquivalence W)
    (h : AreNaturallyEquivalent (V ≫ F) (T ≫ W)) (hT : SSet.PreservesSmallColimits.{v} T) :
    SSet.PreservesSmallColimits.{v} F := by
  have := hW.1
  have := hW.2.1
  obtain ⟨hE, hB, G, h₁, h₂⟩ := hV
  have hG : IsEquivalence G := ⟨hB, hE, V, h₂.symm, h₁.symm⟩
  have e : AreNaturallyEquivalent F (G ≫ T ≫ W) := by
    have e := h₂.symm.comp_right F
    rw [Category.id_comp, Category.assoc] at e
    exact e.trans (h.comp_left G)
  exact (FoundationalLemmas.PrL.preservesSmallColimits_iff_of_areNaturallyEquivalent e).2
    (PresentableObj.preservesSmallColimits_comp hG.preservesSmallColimits
      (PresentableObj.preservesSmallColimits_comp hT hW.preservesSmallColimits))

/-- Members of an image are carried to members of an image. -/
theorem mem_image_of_square [Quasicategory B'] (h : AreNaturallyEquivalent (V ≫ F) (T ≫ W))
    {P : Set (E _⦋0⦌)} {P' : Set (E' _⦋0⦌)} (hT : ∀ x ∈ P, T.app _ x ∈ P') {y : B _⦋0⦌}
    (hy : ∃ x ∈ P, Nonempty (hoObj (V.app _ x) ≅ hoObj y)) :
    ∃ x ∈ P', Nonempty (hoObj (W.app _ x) ≅ hoObj (F.app _ y)) := by
  obtain ⟨x, hx, ⟨i⟩⟩ := hy
  obtain ⟨j⟩ := nonempty_hoObj_iso_of_areNaturallyEquivalent h x
  exact ⟨_, hT x hx, ⟨j.symm ≪≫ (hoFunctor.map F).toFunctor.mapIso i⟩⟩

end

section

variable {I D : Type u} [Category.{0} I] [Category.{0} D] {A : SSet.{u}} {q : A ⟶ nerve D}

/-- A functor that describes transport on given fibres is associated to the edge. -/
theorem exists_isAssociatedFunctor_of_carries (hq : IsCoCartesianFibration q) {x y : D}
    {f : x ⟶ y} {E E' : SSet.{u}} {V : E ⟶ (fibre q (nerveEquiv.symm x) : SSet.{u})}
    {W : E' ⟶ (fibre q (nerveEquiv.symm y) : SSet.{u})} {T : E ⟶ E'}
    (hT : Carries q f V (T ≫ W)) {s t : (nerve D) _⦋0⦌} {e : Edge s t}
    (he : e.edge = ComposableArrows.mk₁ f) {V' : E ⟶ (fibre q s : SSet.{u})}
    (hV : V' ≫ (fibre q s).ι = V ≫ (fibre q _).ι) {W' : E' ⟶ (fibre q t : SSet.{u})}
    (hW : W' ≫ (fibre q t).ι = W ≫ (fibre q _).ι) :
    ∃ F, IsAssociatedFunctor q e F ∧ AreNaturallyEquivalent (V' ≫ F) (T ≫ W') := by
  obtain rfl : s = nerveEquiv.symm x :=
    e.src_eq.symm.trans ((congrArg _ he).trans (ComposableArrows.ext₀ rfl))
  obtain rfl : t = nerveEquiv.symm y :=
    e.tgt_eq.symm.trans ((congrArg _ he).trans (ComposableArrows.ext₀ rfl))
  obtain rfl : e = nerve.edgeMk f := Edge.ext he
  obtain rfl : V' = V := (cancel_mono _).1 hV
  obtain rfl : W' = W := (cancel_mono _).1 hW
  obtain ⟨F, hF⟩ := IsAssociatedFunctor.exists_of_isCoCartesianFibration hq (nerve.edgeMk f)
  exact ⟨F, hF, (carries_comp hF V').unique hq hT⟩

variable {G : I ⥤ D} {C : SSet.{u}} {E : I → SSet.{u}}
  {V : ∀ i, E i ⟶ (fibre q (nerveEquiv.symm (G.obj i)) : SSet.{u})} {P Q : ∀ i, Set ((E i) _⦋0⦌)}

/-- **The t-structure of a diagram of stable infinity-categories.**  If an infinity-category
consists of the sections of a family over a diagram, t-structures on the members that the transports
keep give a t-structure on it, which is computed member by member. -/
theorem isTStructure_of_sections (hq : IsCoCartesianFibration q) (hV : ∀ i, IsEquivalence (V i))
    (ht : ∀ i, IsTStructure (E i) (P i) (Q i))
    (hT : ∀ {i j : I} (f : i ⟶ j), ∃ T : E i ⟶ E j, SSet.PreservesSmallColimits.{v} T ∧
      Carries q (G.map f) (V i) (T ≫ V j) ∧ (∀ x ∈ P i, T.app _ x ∈ P j) ∧
      ∀ x ∈ Q i, T.app _ x ∈ Q j)
    {R : C ⟶ sectionsOver q (nerveMap G)} (hR : IsEquivalence R) {ρ : ∀ i, C ⟶ E i}
    (hρ : ∀ i, lift (SSet.const (nerveEquiv.symm i)) R ≫ familyOver q (nerveMap G) =
      ρ i ≫ V i ≫ (fibre q _).ι) :
    IsTStructure C {x | ∀ i, (ρ i).app _ x ∈ P i} {x | ∀ i, (ρ i).app _ x ∈ Q i} := by
  have := hq.1
  have hv (c : (nerve I) _⦋0⦌) : ∃ V' : E (nerveEquiv c) ⟶
      (fibre q ((nerveMap G).app _ c) : SSet.{u}), IsEquivalence V' ∧
        V' ≫ (fibre q _).ι = V (nerveEquiv c) ≫ (fibre q _).ι := by
    have hs : (nerveMap G).app _ c = nerveEquiv.symm (G.obj (nerveEquiv c)) :=
      ComposableArrows.ext₀ rfl
    rw [hs]
    exact ⟨_, hV _, rfl⟩
  choose V' hV' hVι using hv
  have hF {c d : (nerve I) _⦋0⦌} (e : Edge c d) :
      ∃ F, IsAssociatedFunctor q (e.map (nerveMap G)) F ∧
      ∃ T : E (nerveEquiv c) ⟶ E (nerveEquiv d), SSet.PreservesSmallColimits.{v} T ∧
        AreNaturallyEquivalent (V' c ≫ F) (T ≫ V' d) ∧
        (∀ x ∈ P (nerveEquiv c), T.app _ x ∈ P (nerveEquiv d)) ∧
        ∀ x ∈ Q (nerveEquiv c), T.app _ x ∈ Q (nerveEquiv d) := by
    obtain ⟨i, rfl⟩ := nerveEquiv.symm.surjective c
    obtain ⟨j, rfl⟩ := nerveEquiv.symm.surjective d
    obtain ⟨f, rfl⟩ := nerve.edgeMk_surjective e
    obtain ⟨T, hTc, hTf, hTP, hTQ⟩ := hT f
    obtain ⟨F, hF, hFT⟩ := exists_isAssociatedFunctor_of_carries hq hTf
      (e := (nerve.edgeMk f).map (nerveMap G)) (nerveMap_app_mk₁ G f) (hVι (nerveEquiv.symm i))
      (hVι (nerveEquiv.symm j))
    exact ⟨F, hF, T, hTc, hFT, hTP, hTQ⟩
  have h := isTStructure_sectionsOver hq (fun c => isTStructure_image (hV' c) (ht _))
    (v := nerveMap G) fun {c d} e => by
      obtain ⟨F, hF, T, hTc, hFT, hTP, hTQ⟩ := hF e
      have := (hV' c).2.1
      have := (hV' d).2.1
      have hFc := preservesSmallColimits_of_square (hV' c) (hV' d) hFT hTc
      refine ⟨F, hF, (preservesSmallColimits_iff _).1 hFc _ fun n => ?_, fun x hx =>
        isZeroVertex_app_of_preservesSmallColimits hFc
          (isTStructure_image (hV' d) (ht _)).isStableCategory.exists_zero hx,
        fun x => mem_image_of_square hFT hTP, fun x => mem_image_of_square hFT hTQ⟩
      have : Finite ((Λ[2, 0] : SSet.{u}).obj n) := Subtype.finite
      exact Countable.toSmall _
  have hval (i : I) : R ≫ sectionsOverValue q (nerveMap G) (nerveEquiv.symm i) =
      ρ i ≫ V' (nerveEquiv.symm i) :=
    (cancel_mono (fibre q _).ι).1 ((comp_sectionsOverValue_ι R _).trans ((hρ i).trans
      ((congrArg (ρ i ≫ ·) (hVι (nerveEquiv.symm i)).symm).trans (Category.assoc _ _ _).symm)))
  have hmem {A : ∀ i, Set ((E i) _⦋0⦌)} (hA : ∀ i {x y : (E i) _⦋0⦌},
      Nonempty (hoObj x ≅ hoObj y) → x ∈ A i → y ∈ A i) :
      R.app _ ⁻¹' {s | ∀ c, (sectionsOverValue q (nerveMap G) c).app _ s ∈
        {y | ∃ x ∈ A (nerveEquiv c), Nonempty (hoObj ((V' c).app _ x) ≅ hoObj y)}} =
      {x | ∀ i, (ρ i).app _ x ∈ A i} := by
    ext x
    have hx (i : I) : (sectionsOverValue q (nerveMap G) (nerveEquiv.symm i)).app _ (R.app _ x) =
        (V' (nerveEquiv.symm i)).app _ ((ρ i).app _ x) :=
      congrArg (fun φ : C ⟶ _ => φ.app (op ⦋0⦌) x) (hval i)
    refine ⟨fun h i => ?_, fun h c => ?_⟩
    · obtain ⟨a, ha, e⟩ := h (nerveEquiv.symm i)
      rw [hx] at e
      have := isEquivalence_hoFunctor_map (hV' (nerveEquiv.symm i))
      exact hA i ⟨(hoFunctor.map (V' (nerveEquiv.symm i))).toFunctor.preimageIso e.some⟩ ha
    · obtain ⟨i, rfl⟩ := nerveEquiv.symm.surjective c
      refine ⟨(ρ i).app _ x, h i, ?_⟩
      rw [hx]
      exact ⟨Iso.refl _⟩
  exact hmem (fun i => (ht i).connective_of_iso) ▸ hmem (fun i => (ht i).coconnective_of_iso) ▸
    h.preimage hR

end

end SatakeTheory.CoarseFunctor
