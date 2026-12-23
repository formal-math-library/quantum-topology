import Canon.Lemmas.MainEquivalence.TensorLinear.CouniversalArrows
import Canon.Lemmas.SatakeTheory.CoarseFunctor.Existence.ArrowFamilies
import Canon.Lemmas.SatakeTheory.CoarseFunctor.Uniqueness.FamilyPairs
import Canon.Lemmas.SatakeTheory.Tori.Equivalence.ValueComparison
import Canon.Lemmas.SatakeTheory.Tori.Orbit.LabelledPairs
import Canon.Lemmas.SatakeTheory.Tori.Orbit.OrbitColimits

/-!
# Families of couniversal arrows

Let two functors over a base have right adjoints, and let the second functor be the first one
followed by a map `A`.  Arrows `A ρ ⟶ ρ₁` over the base that are couniversal for `A` identify the
values of the right adjoints at `ρ` and `ρ₁`.

For a map `Φ` of families of modules that keeps couniversal arrows such arrows come from modules
without labels: couniversal arrows `Φ (g y) ⟶ i y` of these are pulled back to new labels.

See more: Lurie, *Higher algebra*, Section 4.7.4.

## Main results

* `SatakeTheory.CoarseFunctor.equivalent_adjoint_of_couniversal`: values of right adjoints.
* `SatakeTheory.CoarseFunctor.exists_newLabels`: modules without labels at fixed new labels.
* `SatakeTheory.CoarseFunctor.exists_couniversal_pairs`: couniversal arrows at all new labels.
-/

universe w

open CategoryTheory SSet Simplicial MonoidalCategory CartesianMonoidalCategory Opposite Limits
  InfinityCat LanglandsStatement LanglandsTheory SatakeTheory.ModuleFibre
open InfinityCat.SegalFibration (mapHo homotopyHo)
open SSet.Truncated (HomotopyCategory)
open SatakeTheory.ColourEmbedding (relabelledMap relabelledMap_snd)

noncomputable section

namespace SatakeTheory.CoarseFunctor

attribute [local instance] quasicategory_fibre

section Adjoints

variable {B : SSet.{w}} {M N N₁ : SSet.QCat.{w}} {m : M.obj ⟶ B} {n : N.obj ⟶ B}
  {n₁ : N₁.obj ⟶ B} [InnerFibration m] [InnerFibration n] [InnerFibration n₁] {F : M ⟶ N}
  {G : N ⟶ M} {adj : InfinityCat.Adjunction F G} {F₁ : M ⟶ N₁} {G₁ : N₁ ⟶ M}
  {adj₁ : InfinityCat.Adjunction F₁ G₁} {A : N.obj ⟶ N₁.obj}

/-- **Right adjoints agree on couniversal arrows**: let the left adjoint `F₁` be `F` followed by
`A`.  Arrows `A ρ ⟶ ρ₁` that are couniversal for `A` identify the values of the right adjoints at
`ρ` and `ρ₁`. -/
theorem equivalent_adjoint_of_couniversal (hadj : adj.IsOver m n) (hadj₁ : adj₁.IsOver m n₁)
    (hA : A ≫ n₁ = n) (h : AreNaturallyEquivalentOver n₁ F₁.hom (F.hom ≫ A)) {K : SSet.{w}}
    {b : K ⟶ B} {ρ : K ⟶ N.obj} (hρ : ρ ≫ n = b) {ρ₁ : K ⟶ N₁.obj} {κ : K ⊗ Δ[1] ⟶ N₁.obj}
    (κ₀ : ι₀ ≫ κ = ρ ≫ A) (κ₁ : ι₁ ≫ κ = ρ₁) (hκ : κ ≫ n₁ = fst _ _ ≫ b)
    (hβ : ∀ (k : K _⦋0⦌) (s : B _⦋0⦌) (z : (fibre n s : SSet.{w}) _⦋0⦌), ρ.app _ k = z.1 →
      ∀ (w : (fibre n₁ s : SSet.{w}) _⦋0⦌) (e : Edge ((fibreMap A hA s).app _ z) w),
        e.edge.1 = SSet.yonedaEquiv (lift (SSet.const k) (𝟙 Δ[1]) ≫ κ) →
        ∀ V, Function.Bijective fun
          g : V ⟶ HomotopyCategory.mk (V := (truncation 2).obj (fibre n s : SSet.{w})) z =>
          (mapHo (fibreMap A hA s)).map g ≫ HomotopyCategory.homMk e.toTruncated) :
    AreNaturallyEquivalentOver m (ρ ≫ G.hom) (ρ₁ ≫ G₁.hom) := by
  obtain ⟨θ, θ₀, θ₁, hθ, hu⟩ := exists_adjunct_family hadj hadj₁ (Category.id_comp m) hA
    ((Category.id_comp F₁.hom).symm ▸ h) hρ κ₀ κ₁ hκ fun k s z hz w e he v => hβ k s z hz w e he _
  refine ⟨‹_›, θ, by rw [θ₀, Category.comp_id], θ₁, ?_, fun k => ?_⟩
  · rw [hθ, Category.assoc, hadj.2.1, hρ]
  obtain ⟨x, y, e, -, he, hb⟩ := hu k
  rw [Category.assoc, hadj.2.1, hρ]
  refine ⟨e.edge, he, ?_⟩
  have hI : IsIso (HomotopyCategory.homMk e.toTruncated) := by
    refine (isIso_iff_yoneda_map_bijective _).2 fun V => ?_
    obtain ⟨v, rfl⟩ := HomotopyCategory.mk_surjective V
    refine (congrArg Function.Bijective (funext fun f => ?_)).mpr (hb v)
    obtain ⟨f, rfl⟩ := TwoCells.exists_homMk_eq f
    rfl
  obtain ⟨I⟩ := SSet.nonempty_invStruct_of_isIso_homMk _ hI
  exact isInvertibleEdge_of_edge_eq (f := e) rfl ⟨I.inv, I.inv, ⟨I.homInvId⟩, ⟨I.invHomId⟩⟩

end Adjoints

variable {E₁ E₂ R N : SSet.{w}} {q₁ : E₁ ⟶ nerve PlainOperator.{w}}
  {q₂ : E₂ ⟶ nerve PlainOperator.{w}} {r : R ⟶ nerve FactorisationOperad.{w}} {col₁ : E₁ ⟶ R}
  {col₂ : E₂ ⟶ R} {S : LabelledOperator.{w}} {m : ℕ}

/-- **Modules without labels at fixed new labels.**  They form pairs with these labels, and their
pullback consists of modules whose labels are the new ones. -/
theorem exists_newLabels (Y : ColourEmbedding q₁ r col₁)
    (hS : S = ⟨PlainOperator.moduleObject 0, m, Fin.elim0⟩) :
    ∃ (j : modulesOver q₁ 0 ⟶ matchedPairs q₁ (nerveMap LabelledOperator.proj))
      (p : modulesOver q₁ 0 ⟶
        fibre (pullback.snd q₁ (nerveMap LabelledOperator.relabel)) (nerveEquiv.symm S))
      (i : (fibre (pullback.snd q₁ (nerveMap LabelledOperator.relabel)) (nerveEquiv.symm S) :
        SSet.{w}) ≅ modulesOver q₁ (m + 1)),
      j ≫ (matchedPairs _ _).ι ≫ fst _ _ = (fibre q₁ _).ι ∧
      j ≫ (matchedPairs _ _).ι ≫ snd _ _ = SSet.const (nerveEquiv.symm S) ∧
      p ≫ (fibre _ _).ι = j ≫ Y.restrict ∧
      i.hom ≫ (fibre q₁ _).ι = (fibre _ _).ι ≫ pullback.fst _ _ ∧
      Carries q₁ (x := PlainOperator.moduleObject 0) (y := PlainOperator.moduleObject (m + 1))
        (relabelModule ⟨FinPtd.of 0, Fin.elim0⟩ Fin.elim0) (𝟙 _) (p ≫ i.hom) := by
  subst hS
  let s : (nerve LabelledOperator.{w}) _⦋0⦌ :=
    nerveEquiv.symm ⟨PlainOperator.moduleObject 0, m, Fin.elim0⟩
  have hj : (fibre q₁ (nerveEquiv.symm (PlainOperator.moduleObject 0))).ι ≫ q₁ =
      SSet.const s ≫ nerveMap LabelledOperator.proj :=
    (fibre_ι_comp _ _).trans ((congrArg SSet.const (ComposableArrows.ext₀ rfl)).trans
      (const_comp _ _).symm)
  let j : modulesOver q₁ 0 ⟶ matchedPairs q₁ (nerveMap LabelledOperator.proj) := matchedPair _ _ hj
  have h₁ : j ≫ (matchedPairs _ _).ι ≫ fst _ _ = (fibre q₁ _).ι := matchedPair_fst _ _ hj
  have h₂ : j ≫ (matchedPairs _ _).ι ≫ snd _ _ = SSet.const s := matchedPair_snd _ _ hj
  have hp : (j ≫ Y.restrict) ≫ pullback.snd _ _ = SSet.const s := by
    rw [Category.assoc, Y.restrict_comp, h₂]
  let p : modulesOver q₁ 0 ⟶ fibre (pullback.snd q₁ (nerveMap LabelledOperator.relabel)) s :=
    Subcomplex.lift _ (range_le_fibre _ _ _ hp)
  have h₃ : p ≫ (fibre _ s).ι = j ≫ Y.restrict := Subcomplex.lift_ι _ _
  obtain ⟨i, hi⟩ := exists_fibre_iso_of_isPullback
    (IsPullback.of_hasPullback q₁ (nerveMap LabelledOperator.relabel)) (s := s)
    (v := nerveEquiv.symm (PlainOperator.moduleObject (m + 1))) (ComposableArrows.ext₀ rfl)
  have h := (Y.isTransportOf_restrict.comp_left j).of_eq h₂
    (h₁.trans (Category.id_comp (fibre q₁ (nerveEquiv.symm (PlainOperator.moduleObject 0))).ι).symm)
    (e' := (p ≫ i.hom) ≫ (fibre q₁ _).ι) (by rw [Category.assoc, hi, reassoc_of% h₃])
  exact ⟨j, p, i, h₁, h₂, h₃, hi, h.carries⟩

variable {Φ : E₁ ⟶ E₂} (hΦ : Φ ≫ q₂ = q₁)

/-- The object. -/
theorem pairsMap_fst : pairsMap Φ hΦ ≫ (matchedPairs _ _).ι ≫ fst _ _ =
    (matchedPairs _ _).ι ≫ fst _ _ ≫ Φ := by
  rw [reassoc_of% pairsMap_ι hΦ, whiskerRight_fst]

/-- The labels. -/
theorem pairsMap_snd : pairsMap Φ hΦ ≫ (matchedPairs _ _).ι ≫ snd _ _ =
    (matchedPairs _ _).ι ≫ snd _ _ := by
  rw [reassoc_of% pairsMap_ι hΦ, whiskerRight_snd]

/-- **Couniversal arrows of modules without labels at all new labels.**  Let the map of families
`Φ` keep couniversal arrows.  Arrows `c` from the values of `Φ` at `g y` to `i y` that are
couniversal and natural in `y` give couniversal arrows between the pullbacks of these modules,
natural in `y` and in the new labels. -/
theorem exists_couniversal_pairs (hq₁ : IsCoCartesianFibration q₁)
    (hq₂ : IsCoCartesianFibration q₂)
    (hc : ∀ e, IsCoCartesianEdge q₁ e → IsCoCartesianEdge q₂ (Φ.app _ e))
    (hκ : KeepsCouniversalArrows hΦ) (Y₁ : ColourEmbedding q₁ r col₁)
    (Y₂ : ColourEmbedding q₂ r col₂) {σ : N ⟶ nerve PlainOperator.{w}}
    (hσ : σ = SSet.const (nerveEquiv.symm (PlainOperator.moduleObject 0)))
    {g : N ⟶ modulesOver q₁ 0} (hg : (g ≫ (fibre q₁ _).ι) ≫ q₁ = σ) {i : N ⟶ modulesOver q₂ 0}
    (hi : (i ≫ (fibre q₂ _).ι) ≫ q₂ = σ) {c : N ⊗ Δ[1] ⟶ modulesOver q₂ 0}
    (c₀ : ι₀ ≫ c = g ≫ InfinityCat.fibreMap Φ hΦ _) (c₁ : ι₁ ≫ c = i)
    (hu : ∀ (y : N _⦋0⦌) (M), Function.Bijective fun
      f : M ⟶ (mapHo g).obj (HomotopyCategory.mk y) =>
        (mapHo (InfinityCat.fibreMap Φ hΦ _)).map f ≫
          HomotopyCategory.homMk (MapEdge.component c c₀ c₁ y).toTruncated) :
    ∃ κ : (matchedPairs σ (nerveMap LabelledOperator.proj) : SSet.{w}) ⊗ Δ[1] ⟶ relabelled q₂,
      ι₀ ≫ κ = (pairsMap _ hg ≫ Y₁.restrict) ≫ relabelledMap Φ hΦ ∧
      ι₁ ≫ κ = pairsMap _ hi ≫ Y₂.restrict ∧
      κ ≫ pullback.snd _ _ = fst _ _ ≫ (matchedPairs _ _).ι ≫ snd _ _ ∧
      ∀ (k : (matchedPairs σ (nerveMap LabelledOperator.proj) : SSet.{w}) _⦋0⦌)
        (s : (nerve LabelledOperator.{w}) _⦋0⦌)
        (z : (fibre (pullback.snd q₁ (nerveMap LabelledOperator.relabel)) s : SSet.{w}) _⦋0⦌),
        (pairsMap _ hg ≫ Y₁.restrict).app _ k = z.1 →
        ∀ (w) (e : Edge ((fibreMap (relabelledMap Φ hΦ) (relabelledMap_snd hΦ) s).app _ z) w),
          e.edge.1 = SSet.yonedaEquiv (lift (SSet.const k) (𝟙 Δ[1]) ≫ κ) →
          ∀ V, Function.Bijective fun
            g : V ⟶ HomotopyCategory.mk (V := (truncation 2).obj (fibre _ s : SSet.{w})) z =>
            (mapHo (fibreMap (relabelledMap Φ hΦ) (relabelledMap_snd hΦ) s)).map g ≫
              HomotopyCategory.homMk e.toTruncated := by
  have := hq₁.1
  have := hq₂.1
  have := (IsCoCartesianFibration.of_isPullback (IsPullback.of_hasPullback q₂
    (nerveMap LabelledOperator.relabel)) hq₂).1
  have := Y₂.quasicategory_relabelled
  obtain ⟨-, H, H₀, H₁, hH, hHi⟩ := equivalent_restrict hΦ Y₁ Y₂ hq₂ hc
  let K : SSet.{w} := matchedPairs σ (nerveMap LabelledOperator.proj)
  let π : K ⟶ N := (matchedPairs σ (nerveMap LabelledOperator.proj)).ι ≫ fst _ _
  let t : K ⟶ nerve LabelledOperator.{w} :=
    (matchedPairs σ (nerveMap LabelledOperator.proj)).ι ≫ snd _ _
  have ht : π ≫ σ = t ≫ nerveMap LabelledOperator.proj :=
    SSet.hom_ext fun n => ConcreteCategory.hom_ext _ _ fun z => z.2
  have hT : ((π ▷ Δ[1] ≫ c) ≫ (fibre q₂ _).ι) ≫ q₂ =
      (fst _ _ ≫ t) ≫ nerveMap LabelledOperator.proj := by
    rw [Category.assoc (fst _ _), ← ht, hσ]
    exact ((Category.assoc _ _ _).trans (congrArg (_ ≫ ·) (fibre_ι_comp _ _))).trans
      ((comp_const _ _).trans ((congrArg (fst _ _ ≫ ·) (comp_const _ _)).trans
        (comp_const _ _)).symm)
  let T : K ⊗ Δ[1] ⟶ matchedPairs q₂ (nerveMap LabelledOperator.proj) := matchedPair _ _ hT
  have hΦι : InfinityCat.fibreMap Φ hΦ _ ≫ (fibre q₂ _).ι = (fibre q₁ (nerveEquiv.symm
    (PlainOperator.moduleObject 0))).ι ≫ Φ := Subcomplex.lift_ι _ _
  have T₀ : ι₀ ≫ T = pairsMap _ hg ≫ pairsMap Φ hΦ := by
    refine matchedPairs_hom_ext ?_ ?_
    · rw [Category.assoc, matchedPair_fst, Category.assoc, Category.assoc, ι₀_comp_assoc,
        reassoc_of% c₀, hΦι, Category.assoc, pairsMap_fst, reassoc_of% pairsMap_fst hg]
    · rw [Category.assoc, matchedPair_snd, ι₀_fst_assoc, Category.assoc, pairsMap_snd, pairsMap_snd]
  have T₁ : ι₁ ≫ T = pairsMap _ hi := by
    refine matchedPairs_hom_ext ?_ ?_
    · rw [Category.assoc, matchedPair_fst, Category.assoc, ι₁_comp_assoc, reassoc_of% c₁,
        pairsMap_fst]
      simp only [π, Category.assoc]
    · rw [Category.assoc, matchedPair_snd, ι₁_fst_assoc, pairsMap_snd]
  have ha : (pairsMap _ hg ▷ Δ[1] ≫ H) ≫ pullback.snd _ _ = fst _ _ ≫ t := by
    rw [Category.assoc, hH, whiskerRight_fst_assoc, Category.assoc, relabelledMap_snd,
      Y₁.restrict_comp, pairsMap_snd]
  have hb : (T ≫ Y₂.restrict) ≫ pullback.snd _ _ = fst _ _ ≫ t := by
    rw [Category.assoc, Y₂.restrict_comp, matchedPair_snd]
  obtain ⟨κ, κ₀, κ₁, hκ', -, eκ⟩ := exists_comp_over (q := pullback.snd q₂ _) (t := t)
    (f := pairsMap _ hg ≫ Y₁.restrict ≫ relabelledMap Φ hΦ)
    (g := pairsMap _ hg ≫ pairsMap Φ hΦ ≫ Y₂.restrict) (h := pairsMap _ hi ≫ Y₂.restrict)
    (by rw [ι₀_comp_assoc, H₀]) (by rw [ι₁_comp_assoc, H₁])
    (by rw [reassoc_of% T₀]) (by rw [reassoc_of% T₁]) ha hb
  refine ⟨κ, κ₀.trans (Category.assoc _ _ _).symm, κ₁, hκ', fun k s z hz w e he V => ?_⟩
  obtain ⟨⟨y, s'⟩, hk⟩ := k
  obtain rfl : s' = s := by
    refine Eq.trans ?_ ((vertex_mem_fibre_iff _ _ _).1 z.2)
    rw [← hz]
    refine congrArg (fun g => g.app (op ⦋0⦌) ⟨(y, s'), hk⟩)
      (show t = (pairsMap _ hg ≫ Y₁.restrict) ≫ _ from ?_)
    rw [Category.assoc, Y₁.restrict_comp, pairsMap_snd]
  obtain ⟨S, rfl⟩ := nerveEquiv.symm.surjective s'
  obtain ⟨m, hS⟩ : ∃ m, S = ⟨PlainOperator.moduleObject 0, m, Fin.elim0⟩ := by
    obtain ⟨X, m, l⟩ := S
    obtain rfl : X = PlainOperator.moduleObject 0 := by
      refine nerveEquiv.symm.injective (Eq.trans (ComposableArrows.ext₀ rfl) (Eq.trans (b :=
        σ.app _ y) (Eq.symm hk) ?_))
      rw [hσ]
      exact const_app_zero _ _
    exact ⟨m, congrArg _ (funext fun i => i.elim0)⟩
  obtain ⟨j₁, p₁, i₁, hj₁, hs₁, hp₁, hi₁, hC₁⟩ := exists_newLabels Y₁ hS
  obtain ⟨j₂, p₂, i₂, hj₂, hs₂, hp₂, hi₂, hC₂⟩ := exists_newLabels Y₂ hS
  let t₁ := (matchedPairs q₁ (nerveMap LabelledOperator.proj.{w})).ι ≫ snd _ _
  have hρ : (Y₁.restrict ≫ relabelledMap Φ hΦ) ≫ pullback.snd _ _ = t₁ := by
    rw [Category.assoc, relabelledMap_snd, Y₁.restrict_comp]
  have hρ' : (pairsMap Φ hΦ ≫ Y₂.restrict) ≫ pullback.snd _ _ = t₁ := by
    rw [Category.assoc, Y₂.restrict_comp, pairsMap_snd]
  rw [hρ] at hH
  let s : (nerve LabelledOperator.{w}) _⦋0⦌ := nerveEquiv.symm S
  let jl : modulesOver q₁ 0 ⟶ fibre t₁ s := Subcomplex.lift j₁ (range_le_fibre _ _ _ hs₁)
  have hjl : jl ≫ (fibre t₁ s).ι = j₁ := Subcomplex.lift_ι _ _
  have hι {X Y : SSet.{w}} {π : X ⟶ nerve LabelledOperator.{w}} {π' : Y ⟶ nerve _} (f : X ⟶ Y)
      (h : f ≫ π' = π) : fibreMap f h s ≫ (fibre π' s).ι = (fibre π s).ι ≫ f :=
    Subcomplex.lift_ι _ _
  have hjj : j₁ ≫ pairsMap Φ hΦ = InfinityCat.fibreMap Φ hΦ _ ≫ j₂ := by
    refine matchedPairs_hom_ext ?_ ?_
    · rw [Category.assoc, pairsMap_fst, reassoc_of% hj₁, Category.assoc, hj₂, hΦι]
    · rw [Category.assoc, pairsMap_snd, hs₁, Category.assoc, hs₂]
      exact (comp_const _ _).symm
  have H₀' : ι₀ ≫ jl ▷ Δ[1] ≫ fibreTransformation H hH s =
      p₁ ≫ fibreMap (relabelledMap Φ hΦ) (relabelledMap_snd hΦ) s := by
    rw [ι₀_comp_assoc, ι₀_fibreTransformation hH s hρ H₀,
      ← cancel_mono (fibre (pullback.snd q₂ (nerveMap LabelledOperator.relabel)) s).ι,
      Category.assoc, hι, reassoc_of% hjl, Category.assoc, hι, reassoc_of% hp₁]
  have H₁' : ι₁ ≫ jl ▷ Δ[1] ≫ fibreTransformation H hH s = InfinityCat.fibreMap Φ hΦ _ ≫ p₂ := by
    rw [ι₁_comp_assoc, ι₁_fibreTransformation hH s hρ' H₁,
      ← cancel_mono (fibre (pullback.snd q₂ (nerveMap LabelledOperator.relabel)) s).ι,
      Category.assoc, hι, reassoc_of% hjl, Category.assoc, hp₂, reassoc_of% hjj]
  have := quasicategory_fibre (pullback.snd q₂ (nerveMap LabelledOperator.relabel)) s
  have hI : IsIso (homotopyHo _ H₀' H₁') := by
    have (v : (modulesOver q₁ 0) _⦋0⦌) :
        IsIso ((homotopyHo _ H₀' H₁').app (HomotopyCategory.mk v)) := by
      have u₀ := ι₀_fibreTransformation hH s hρ H₀
      have u₁ := ι₁_fibreTransformation hH s hρ' H₁
      have h := isIso_fibreTransformation hρ hH hHi s (jl.app _ v) u₀ u₁
      have h' := (MapEdge.isInvertibleTransformation_iff_at _ u₀ u₁ (jl.app _ v)).2 h
      refine (MapEdge.isInvertibleTransformation_iff_at _ H₀' H₁' v).1 ?_
      rwa [lift_whiskerRight_assoc, const_comp]
    have (v : HomotopyCategory ((truncation 2).obj (modulesOver q₁ 0))) :
      IsIso ((homotopyHo _ H₀' H₁').app v) := this v.1.as
    exact NatIso.isIso_of_isIso_app _
  have hA : i₁.inv ≫ fibreMap (relabelledMap Φ hΦ) (relabelledMap_snd hΦ) s ≫ i₂.hom =
      InfinityCat.fibreMap Φ hΦ (nerveEquiv.symm (PlainOperator.moduleObject (m + 1))) := by
    have e : InfinityCat.fibreMap Φ hΦ (nerveEquiv.symm (PlainOperator.moduleObject (m + 1))) ≫
      (fibre q₂ _).ι = (fibre q₁ _).ι ≫ Φ := Subcomplex.lift_ι _ _
    have e' : relabelledMap Φ hΦ ≫ pullback.fst _ _ = pullback.fst _ _ ≫ Φ :=
      pullback.lift_fst _ _ _
    rw [Iso.inv_comp_eq, ← cancel_mono (fibre q₂ (nerveEquiv.symm (PlainOperator.moduleObject
      (m + 1)))).ι, Category.assoc, hi₂, reassoc_of% hι, e', Category.assoc, e, reassoc_of% hi₁]
  have := quasicategory_fibre q₁ (nerveEquiv.symm (PlainOperator.moduleObject 0))
  have := quasicategory_fibre q₂ (nerveEquiv.symm (PlainOperator.moduleObject 0))
  have key := bijective_mapHo_comp_homotopyHo i₁ i₂ H₀' H₁' hI
    (F := (mapHo g).obj (HomotopyCategory.mk y))
    (ε := HomotopyCategory.homMk (MapEdge.component c c₀ c₁ y).toTruncated)
    (by
      rw [hA]
      exact fun α W => hκ hC₁ hC₂ α _ (hu y) W) V
  have e₁ : (pairsMap _ hg).app _ ⟨(y, s), hk⟩ = j₁.app _ (g.app _ y) := by
    refine Subtype.ext (Prod.ext ?_ ?_)
    · exact (congrArg (fun f => f.app (op ⦋0⦌) (g.app _ y)) hj₁).symm
    · exact ((congrArg (fun f => f.app (op ⦋0⦌) (g.app _ y)) hs₁).trans (const_app_zero _ _)).symm
  have e₂ : (pairsMap _ hi).app _ ⟨(y, s), hk⟩ = j₂.app _ (i.app _ y) := by
    refine Subtype.ext (Prod.ext ?_ ?_)
    · exact (congrArg (fun f => f.app (op ⦋0⦌) (i.app _ y)) hj₂).symm
    · exact ((congrArg (fun f => f.app (op ⦋0⦌) (i.app _ y)) hs₂).trans (const_app_zero _ _)).symm
  obtain rfl : z = p₁.app _ (g.app _ y) := Subtype.ext (hz.symm.trans
    ((congrArg (Y₁.restrict.app _) e₁).trans
      (congrArg (fun f => f.app (op ⦋0⦌) (g.app _ y)) hp₁).symm))
  obtain rfl : w = p₂.app _ (i.app _ y) := by
    refine e.tgt_eq.symm.trans (Subtype.ext ?_)
    refine (congrArg ((relabelled q₂).δ 0) he).trans ((MapEdge.component κ κ₀ κ₁ _).tgt_eq.trans ?_)
    exact (congrArg (Y₂.restrict.app _) e₂).trans
      (congrArg (fun f => f.app (op ⦋0⦌) (i.app _ y)) hp₂).symm
  refine (congrArg Function.Bijective (funext fun _ => congrArg (_ ≫ ·) ?_)).mpr key
  have t₀ : (pairsMap _ hg ≫ Y₁.restrict ≫ relabelledMap Φ hΦ) ≫ pullback.snd _ _ = t := by
    rw [Category.assoc, hρ, pairsMap_snd]
  have t₁ : (pairsMap _ hg ≫ pairsMap Φ hΦ ≫ Y₂.restrict) ≫ pullback.snd _ _ = t := by
    rw [Category.assoc, hρ', pairsMap_snd]
  have t₂ : (pairsMap _ hi ≫ Y₂.restrict) ≫ pullback.snd _ _ = t := by
    rw [Category.assoc, Y₂.restrict_comp, pairsMap_snd]
  have a₀ := ι₀_fibreTransformation ha s t₀ (by rw [ι₀_comp_assoc, H₀])
  have a₁ := ι₁_fibreTransformation ha s t₁ (by rw [ι₁_comp_assoc, H₁])
  have b₀ := ι₀_fibreTransformation hb s t₁ (by rw [reassoc_of% T₀])
  have b₁ := ι₁_fibreTransformation hb s t₂ (by rw [reassoc_of% T₁])
  have c₀' := ι₀_fibreTransformation hκ' s t₀ κ₀
  have c₁' := ι₁_fibreTransformation hκ' s t₂ κ₁
  let k : K _⦋0⦌ := ⟨(y, s), hk⟩
  let k' : (fibre t s : SSet.{w}) _⦋0⦌ := ⟨k, (vertex_mem_fibre_iff _ _ _).2 rfl⟩
  have hT' : lift (SSet.const k) (𝟙 Δ[1]) ≫ T = (lift (SSet.const y) (𝟙 Δ[1]) ≫ c) ≫ j₂ := by
    refine matchedPairs_hom_ext ?_ ?_
    · rw [Category.assoc, matchedPair_fst, Category.assoc, lift_whiskerRight_assoc, const_comp,
        Category.assoc _ j₂, hj₂, Category.assoc]
      rfl
    · rw [Category.assoc, matchedPair_snd, lift_fst_assoc, const_comp, Category.assoc, hs₂]
      exact (comp_const _ _).symm
  refine homMk_eq_comp (e₁ := MapEdge.component _ H₀' H₁' _)
    (e₂ := (MapEdge.component c c₀ c₁ y).map p₂)
    (f := MapEdge.component _ c₀' c₁' k') (f₁ := MapEdge.component _ a₀ a₁ k')
    (f₂ := MapEdge.component _ b₀ b₁ k') ?_ ?_ ?_
    (congrArg (fun t => t.app (HomotopyCategory.mk k')) (eκ s a₀ a₁ b₀ b₁ c₀' c₁'))
  · exact Subtype.ext (he.trans (Adjunction.component_edge_of_comp_ι
      (fibreTransformation_ι κ hκ' s) k').symm)
  · refine Subtype.ext (Eq.trans ?_ (Adjunction.component_edge_of_comp_ι
      (fibreTransformation_ι _ ha s) k').symm)
    refine (congrArg Subtype.val (HoCat.component_whiskerRight (fibreTransformation H hH s) jl
      (g.app _ y))).trans ((Adjunction.component_edge_of_comp_ι
        (fibreTransformation_ι H hH s) _).trans
          (Eq.trans ?_ (HoCat.component_whiskerRight H (pairsMap _ hg) k).symm))
    exact congrArg (fun x => SSet.yonedaEquiv (lift (SSet.const x) (𝟙 Δ[1]) ≫ H)) e₁.symm
  · refine Subtype.ext (Eq.trans ?_ (Adjunction.component_edge_of_comp_ι
      (fibreTransformation_ι _ hb s) k').symm)
    refine (congrArg (fun g => g.app (op ⦋1⦌) (MapEdge.component c c₀ c₁ y).edge) hp₂).trans ?_
    exact congrArg (fun f => SSet.yonedaEquiv (f ≫ Y₂.restrict)) hT'.symm

end SatakeTheory.CoarseFunctor
