import Canon.Lemmas.InfinityCat.PullbackHomotopyIndex
import Canon.Lemmas.SatakeTheory.Tori.Equivalence.ValueComparison

/-!
# The evaluation of universal colours

The universal colours of an embedding by the orbit of an object `y` have an arrow from their value
on `y` to the given object.  Every arrow from the value of other colours on `y`, after a map of
colours, comes from one arrow to the universal ones.  This is stated on homotopy categories, where
the value of colours is the end of a strongly cocartesian arrow.

See more: Lurie, *Higher algebra*, Section 7.3.2.

## Main results

* `SatakeTheory.IsTransportOf.exists_natTrans`: transports on homotopy categories.
* `SatakeTheory.existsUnique_hom_of_adjunction`: the universal property of a right adjoint whose left
  adjoint is given by transports.
* `SatakeTheory.OrbitEmbedding.exists_evaluation`: the evaluation of universal colours.
-/

universe w

open CategoryTheory SSet Simplicial MonoidalCategory CartesianMonoidalCategory Opposite Limits
  InfinityCat LanglandsStatement
open InfinityCat.SegalFibration (mapHo mapHo_comp mapHo_comp_indexFunctor homotopyHo)
open SSet.Truncated (HomotopyCategory)

noncomputable section

namespace SatakeTheory

section Transport

variable {O D : Type w} [Category.{0} O] [Category.{0} D] {K Y : SSet.{w}} {q : Y ⟶ nerve O}
  {F G : D ⥤ O} {α : F ⟶ G} {t : K ⟶ nerve D} {s e : K ⟶ Y}

/-- The arrow below a component of a transport. -/
theorem component_transport {H : K ⊗ Δ[1] ⟶ Y}
    (hH : H ≫ q = t ▷ Δ[1] ≫ InfinityCat.nerveHomotopy α) (k : K _⦋0⦌) :
    q.app _ (SSet.yonedaEquiv (lift (SSet.const k) (𝟙 Δ[1]) ≫ H)) =
      ComposableArrows.mk₁ (α.app (nerveEquiv (t.app _ k))) := by
  rw [← SSet.yonedaEquiv_comp, Category.assoc, hH, lift_whiskerRight_assoc, SSet.const_comp,
    ← nerveEquiv.symm_apply_apply (t.app _ k), component_nerveHomotopy, Equiv.apply_symm_apply]

/-- **A transport on homotopy categories** is a transformation by strongly cocartesian arrows. -/
theorem IsTransportOf.exists_natTrans [Quasicategory Y] (h : IsTransportOf q α t s e) :
    ∃ τ : mapHo s ⟶ mapHo e, ∀ k, (indexFunctor q).IsStronglyCocartesian
      (α.app ((indexFunctor t).obj k)) (τ.app k) := by
  obtain ⟨H, hH, h₀, h₁, hc⟩ := h
  refine ⟨homotopyHo H h₀ h₁, fun k => ?_⟩
  obtain ⟨k, rfl⟩ := HomotopyCategory.mk_surjective k
  exact IsCoCartesianEdge.isStronglyCocartesian_homMk (e := MapEdge.component H h₀ h₁ k) (hc k) _
    (component_transport hH k)

end Transport

section Adjunction

open Functor

variable {ℛ ℰ 𝒩 ℳ ℒ 𝒮 𝒬 : Type*} [Category* ℛ] [Category* ℰ] [Category* 𝒩] [Category* ℳ]
  [Category* ℒ] [Category* 𝒮] [Category* 𝒬] {r : ℛ ⥤ 𝒮} {q : ℰ ⥤ 𝒬} {n : 𝒩 ⥤ ℒ} {m : ℳ ⥤ ℒ}
  {c : ℒ ⥤ 𝒮} {l : ℒ ⥤ 𝒬} {b : 𝒮 ⥤ 𝒬} {α : c ⋙ b ⟶ l} {Φ : 𝒩 ⥤ ℛ} {Ψ : ℳ ⥤ ℰ} {B : ℛ ⥤ ℰ}
  {F : 𝒩 ⥤ ℳ} {G : ℳ ⥤ 𝒩}

/-- **The universal property of a right adjoint over the base** whose left adjoint is transport
along a transformation `α`: arrows from the image of an object `Z` to an object `M`, over the
composite of the image of `f` with `α`, come from one arrow over `f` to the value at `M`. -/
theorem existsUnique_hom_of_adjunction (hN : IsPullbackFunctor Φ n c r)
    (hM : IsPullbackFunctor Ψ m l q) (adj : F ⊣ G)
    (hF : ∀ {V V' : 𝒩} {X : ℒ} (φ : V ⟶ V'), n.IsHomLift (𝟙 X) φ → m.IsHomLift (𝟙 X) (F.map φ))
    (hG : ∀ {M M' : ℳ} {X : ℒ} (φ : M ⟶ M'), m.IsHomLift (𝟙 X) φ → n.IsHomLift (𝟙 X) (G.map φ))
    (hη : ∀ V, n.IsHomLift (𝟙 (n.obj V)) (adj.unit.app V))
    (hε : ∀ M, m.IsHomLift (𝟙 (m.obj M)) (adj.counit.app M))
    (τ : Φ ⋙ B ⟶ F ⋙ Ψ) (hτ : ∀ V, q.IsStronglyCocartesian (α.app (n.obj V)) (τ.app V))
    {M : ℳ} {X : ℒ} (hX : m.obj M = X) {Z Z' : ℛ} {P : 𝒮} {f : P ⟶ c.obj X} (σ : Z ⟶ Z')
    (hσ : r.IsStronglyCocartesian f σ) (hσ' : q.IsStronglyCocartesian (b.map f) (B.map σ))
    (ψ : B.obj Z ⟶ Ψ.obj M) (hψ : q.IsHomLift (b.map f ≫ α.app X) ψ) :
    ∃! φ : Z ⟶ Φ.obj (G.obj M), r.IsHomLift f φ ∧
      B.map φ ≫ τ.app (G.obj M) ≫ Ψ.map (adj.counit.app M) = ψ := by
  obtain ⟨V, hV, rfl⟩ := hN.exists_obj X Z' (IsHomLift.codomain_eq r f σ)
  have hτV : q.IsStronglyCocartesian (α.app X) (τ.app V) := hV ▸ hτ V
  have h₁ : m.IsHomLift (𝟙 X) (F.map (𝟙 V)) := hF _ (IsHomLift.id hV)
  have hFV : m.obj (F.obj V) = X := IsHomLift.codomain_eq m (𝟙 X) (F.map (𝟙 V))
  have h₂ : n.IsHomLift (𝟙 X) (G.map (𝟙 M)) := hG _ (IsHomLift.id hX)
  have hGM : n.obj (G.obj M) = X := IsHomLift.codomain_eq n (𝟙 X) (G.map (𝟙 M))
  have hεX : m.IsHomLift (𝟙 X) (adj.counit.app M) := hX ▸ hε M
  have hηX : n.IsHomLift (𝟙 X) (adj.unit.app V) := hV ▸ hη V
  have hc : q.IsStronglyCocartesian (b.map f ≫ α.app X) (B.map σ ≫ τ.app V) := inferInstance
  let ψ' := IsStronglyCocartesian.map q (b.map f ≫ α.app X) (B.map σ ≫ τ.app V) (g := 𝟙 _)
    (Category.comp_id _).symm ψ
  obtain ⟨χ, ⟨hχ, eχ⟩, hu⟩ := hM.existsUnique_hom (𝟙 X) hFV hX ψ' (by
    rw [l.map_id]
    infer_instance)
  have key (ω : V ⟶ G.obj M) : B.map (σ ≫ Φ.map ω) ≫ τ.app (G.obj M) ≫ Ψ.map (adj.counit.app M) =
      (B.map σ ≫ τ.app V) ≫ Ψ.map ((adj.homEquiv V M).symm ω) := by
    have := τ.naturality_assoc ω (Ψ.map (adj.counit.app M))
    dsimp at this
    simp [Adjunction.homEquiv_counit, this]
  have hid {φ : Φ.obj V ⟶ Φ.obj (G.obj M)} : r.IsHomLift (c.map (𝟙 X)) φ ↔
      r.IsHomLift (𝟙 (c.obj X)) φ := by rw [c.map_id]
  refine ⟨σ ≫ Φ.map (adj.homEquiv V M χ), ⟨?_, ?_⟩, fun φ ⟨hφ, eφ⟩ => ?_⟩
  · have h : n.IsHomLift (𝟙 X) (adj.homEquiv V M χ) := by
      have := hG χ hχ
      rw [Adjunction.homEquiv_unit]
      infer_instance
    have := hid.1 (hN.isHomLift_map (𝟙 X) _ h)
    infer_instance
  · rw [key, Equiv.symm_apply_apply, eχ]
    exact IsStronglyCocartesian.fac ..
  · let φ' := IsStronglyCocartesian.map r f σ (g := 𝟙 _) (Category.comp_id _).symm φ
    obtain ⟨ω, ⟨hω, eω⟩, -⟩ := hN.existsUnique_hom (𝟙 X) hV hGM φ' (hid.2 inferInstance)
    have e : φ = σ ≫ Φ.map ω := by
      rw [eω]
      exact (IsStronglyCocartesian.fac ..).symm
    have h : m.IsHomLift (𝟙 X) ((adj.homEquiv V M).symm ω) := by
      have := hF ω hω
      rw [Adjunction.homEquiv_counit]
      infer_instance
    rw [e, ← hu _ ⟨h, ?_⟩, Equiv.apply_symm_apply]
    have := hM.isHomLift_map (𝟙 X) _ h
    rw [l.map_id] at this
    exact IsStronglyCocartesian.map_uniq q (b.map f ≫ α.app X) (B.map σ ≫ τ.app V)
      (Category.comp_id _).symm ψ _ (by rw [← key, ← e, eφ])

end Adjunction

namespace OrbitEmbedding

open LabelledOperator

variable {E R : SSet.{w}} {q : E ⟶ nerve PlainOperator.{w}} {r : R ⟶ nerve FactorisationOperad.{w}}
  {col : E ⟶ R} {y : (fibre q (nerveEquiv.symm (PlainOperator.moduleObject 0)) : SSet.{w}) _⦋0⦌}
  (Y : OrbitEmbedding q r col y)

/-- **The evaluation of universal colours**: an arrow from their value on `y` to the given object,
such that all arrows from values of colours come from one arrow to the universal colours. -/
theorem exists_evaluation (hq : IsCoCartesianFibration q) (hr : IsCoCartesianFibration r) :
    ∃ ev : (hoFunctor.map (Y.adjoint ≫ pullback.fst _ _ ≫ Y.beside)).toFunctor ⟶
        (hoFunctor.map (pullback.fst q (nerveMap relabel))).toFunctor,
      ∀ (M : hoFunctor.obj (relabelled q)) {X : LabelledOperator.{w}},
        (indexFunctor (pullback.snd q (nerveMap relabel))).obj M = X →
        (indexFunctor q).IsHomLift (act.app X) (ev.app M) ∧
        ∀ (Z : hoFunctor.obj R) {P : FactorisationOperad.{w}} (f : P ⟶ colours.obj X)
          (ψ : (hoFunctor.map Y.beside).toFunctor.obj Z ⟶ _),
          (indexFunctor q).IsHomLift (PlainOperator.besideModule.map f ≫ act.app X) ψ →
          ∃! φ : Z ⟶ (hoFunctor.map (Y.adjoint ≫ pullback.fst _ _)).toFunctor.obj M,
            (indexFunctor r).IsHomLift f φ ∧
              (hoFunctor.map Y.beside).toFunctor.map φ ≫ ev.app M = ψ := by
  have := hq.1
  have := hr.1
  have : Quasicategory E := quasicategory_of_innerFibration q
  have : Quasicategory R := quasicategory_of_innerFibration r
  have := Y.quasicategory_newColours
  have := Y.quasicategory_relabelled
  have hN := isPullbackFunctor_homotopy r colours.{w}
  have hM := isPullbackFunctor_homotopy q relabel.{w}
  obtain ⟨τ₀, hτ₀⟩ := Y.isTransportOf_orbit.exists_natTrans
  let τ : mapHo (pullback.fst r (nerveMap colours)) ⋙ mapHo Y.beside ⟶
      mapHo Y.orbit ⋙ mapHo (pullback.fst q (nerveMap relabel)) :=
    eqToHom (mapHo_comp _ _).symm ≫ τ₀ ≫ eqToHom (mapHo_comp _ _)
  have hτ (V) : τ.app V = τ₀.app V := by
    simp only [τ, NatTrans.comp_app, eqToHom_app]
    exact (Category.id_comp _).trans (Category.comp_id _)
  let a : mapHo Y.orbit ⊣ mapHo Y.adjoint := Y.adjunction.homotopyCategoryAdjunction
  let ev : mapHo (Y.adjoint ≫ pullback.fst _ _ ≫ Y.beside) ⟶
      mapHo (pullback.fst q (nerveMap relabel)) :=
    eqToHom ((mapHo_comp _ _).trans (congrArg (mapHo Y.adjoint ⋙ ·) (mapHo_comp _ _))) ≫
      Functor.whiskerLeft (mapHo Y.adjoint) τ ≫ (Functor.associator _ _ _).inv ≫
        Functor.whiskerRight a.counit _ ≫ (Functor.leftUnitor _).hom
  have hev (M) : ev.app M = τ.app ((mapHo Y.adjoint).obj M) ≫
      (mapHo (pullback.fst q (nerveMap relabel))).map (a.counit.app M) := by
    simp only [ev, NatTrans.comp_app, eqToHom_app, Functor.associator_inv_app,
      Functor.leftUnitor_hom_app, Functor.whiskerLeft_app, Functor.whiskerRight_app]
    refine (Category.id_comp _).trans (congrArg (τ.app _ ≫ ·) ?_)
    exact (Category.id_comp _).trans (Category.comp_id _)
  -- the universal colours and their values lie over the operators
  have eF : mapHo Y.orbit ⋙ indexFunctor (pullback.snd q (nerveMap relabel)) =
      indexFunctor (pullback.snd r (nerveMap colours)) :=
    (mapHo_comp_indexFunctor _ _).trans (congrArg indexFunctor Y.orbit_comp)
  have eG : mapHo Y.adjoint ⋙ indexFunctor (pullback.snd r (nerveMap colours)) =
      indexFunctor (pullback.snd q (nerveMap relabel)) :=
    (mapHo_comp_indexFunctor _ _).trans (congrArg indexFunctor Y.isOver.2.1)
  have hF {V V' : ((truncation 2).obj (newColours r)).HomotopyCategory} {X : LabelledOperator.{w}}
      (φ : V ⟶ V')
      (hφ : (indexFunctor (pullback.snd r (nerveMap colours))).IsHomLift (𝟙 X) φ) :
      (indexFunctor (pullback.snd q (nerveMap relabel))).IsHomLift (𝟙 X)
        ((mapHo Y.orbit).map φ) := by
    rw [← eF] at hφ
    exact isHomLift_map_of_comp _ _ _ _
  have hG {M M' : ((truncation 2).obj (relabelled q)).HomotopyCategory} {X : LabelledOperator.{w}}
      (φ : M ⟶ M')
      (hφ : (indexFunctor (pullback.snd q (nerveMap relabel))).IsHomLift (𝟙 X) φ) :
      (indexFunctor (pullback.snd r (nerveMap colours))).IsHomLift (𝟙 X)
        ((mapHo Y.adjoint).map φ) := by
    rw [← eG] at hφ
    exact isHomLift_map_of_comp _ _ _ _
  have hl (M : ((truncation 2).obj (relabelled q)).HomotopyCategory) {X : LabelledOperator.{w}}
      (hX : (indexFunctor (pullback.snd q (nerveMap relabel))).obj M = X) :
      (indexFunctor q).IsHomLift (act.app X) (ev.app M) := by
    have h₁ := hτ₀ ((mapHo Y.adjoint).obj M)
    rw [show (indexFunctor (pullback.snd r (nerveMap colours))).obj ((mapHo Y.adjoint).obj M) = X
      from (Functor.congr_obj eG M).trans hX, ← hτ] at h₁
    have h₂ : (indexFunctor q).IsHomLift (𝟙 (relabel.obj X))
        ((mapHo (pullback.fst q (nerveMap relabel))).map (a.counit.app M)) := by
      rw [← relabel.map_id]
      exact hM.isHomLift_map (𝟙 X) _ (hX ▸ Y.isOver.isHomLift_counit M)
    rw [hev]
    exact @IsHomLift.comp_lift_id_right _ _ _ _ (indexFunctor q) _ _ _ _ _ (act.app X) _
      h₁.toIsHomLift _ h₂
  refine ⟨ev, fun M X hX => ⟨hl M hX, fun Z P f ψ hψ => ?_⟩⟩
  obtain ⟨z, rfl⟩ := HomotopyCategory.mk_surjective Z
  have hP : (indexFunctor r).obj (HomotopyCategory.mk z) = P := by
    have h := IsHomLift.domain_eq (indexFunctor q)
      (PlainOperator.besideModule.map f ≫ act.app X) ψ
    have hb : (indexFunctor q).obj ((mapHo Y.beside).obj (HomotopyCategory.mk z)) =
        PlainOperator.besideModule.obj ((indexFunctor r).obj (HomotopyCategory.mk z)) :=
      congrArg (fun φ : R ⟶ nerve PlainOperator => nerveEquiv (φ.app _ z)) Y.beside_comp
    exact congrArg PlainOperator.points (hb.symm.trans h)
  subst hP
  obtain ⟨z', e, he, hec⟩ := hr.exists_edge z f
  have he' : q.app _ (e.map Y.beside).edge =
      ComposableArrows.mk₁ (PlainOperator.besideModule.map f) :=
    (congrArg (fun φ : R ⟶ nerve PlainOperator => φ.app _ e.edge) Y.beside_comp).trans
      ((congrArg ((nerveMap PlainOperator.besideModule).app _) he).trans
        (InfinityCat.nerveMap_app_mk₁ _ f))
  have h := existsUnique_hom_of_adjunction (b := PlainOperator.besideModule) (α := act) hN hM a hF
    hG Y.isOver.isHomLift_unit Y.isOver.isHomLift_counit τ (fun V => (hτ V).symm ▸ hτ₀ V) hX
      (HomotopyCategory.homMk e.toTruncated) (hec.isStronglyCocartesian_homMk f he)
        (IsCoCartesianEdge.isStronglyCocartesian_homMk (e := e.map Y.beside)
          (Y.isCoCartesianEdge_beside hec) _ he') ψ hψ
  rw [← hev M] at h
  exact h

end OrbitEmbedding

end SatakeTheory
