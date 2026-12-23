import Canon.Lemmas.SatakeTheory.CoarseFunctor.Uniqueness.RightAdjointMate

/-!
# Adjuncts of families of couniversal arrows

Let functors `T` and `A` over a base commute with left adjoints `F` and `F₁` over it.  An arrow
`A ρ ⟶ ρ₁` of families over the base has an adjunct, an arrow `T (G ρ) ⟶ G₁ ρ₁` of the values of the
right adjoints.  If the first arrow is couniversal for `A` at every object of the base, the second
is couniversal for `T`.

See more: Lurie, *Higher algebra*, Section 4.7.4 and Proposition 7.3.2.5.

## Main results

* `SatakeTheory.CoarseFunctor.exists_adjunct_family`: the adjunct and its universal property.
-/

universe u

open CategoryTheory SSet Simplicial MonoidalCategory CartesianMonoidalCategory Opposite InfinityCat
open InfinityCat.SegalFibration (mapHo homotopyHo)
open SSet.Truncated (HomotopyCategory)

noncomputable section

namespace SatakeTheory.CoarseFunctor

section Categories

variable {C D C₁ D₁ : Type*} [Category* C] [Category* D] [Category* C₁] [Category* D₁] {F : C ⥤ D}
  {G : D ⥤ C} (adj : F ⊣ G) {F₁ : C₁ ⥤ D₁} {G₁ : D₁ ⥤ C₁} (adj₁ : F₁ ⊣ G₁) (T : C ⥤ C₁)
  (A : D ⥤ D₁)

/-- The adjunct of an arrow out of a value of `A` is couniversal for `T` if the arrow is so
for `A`. -/
theorem bijective_map_comp_adjunct {V : C} {z : D} {w : D₁} {κ : A.obj z ⟶ w}
    {τ : F₁.obj (T.obj V) ⟶ A.obj (F.obj V)}
    {τ' : F₁.obj (T.obj (G.obj z)) ⟶ A.obj (F.obj (G.obj z))} (hi : IsIso τ)
    (hτ : ∀ f : V ⟶ G.obj z, F₁.map (T.map f) ≫ τ' = τ ≫ A.map (F.map f))
    (h : Function.Bijective fun g : F.obj V ⟶ z => A.map g ≫ κ) :
    Function.Bijective fun f : V ⟶ G.obj z => T.map f ≫ adj₁.unit.app (T.obj (G.obj z)) ≫
      G₁.map ((τ' ≫ A.map (adj.counit.app z)) ≫ κ) := by
  have key : (fun f : V ⟶ G.obj z => T.map f ≫ adj₁.unit.app (T.obj (G.obj z)) ≫
      G₁.map ((τ' ≫ A.map (adj.counit.app z)) ≫ κ)) =
        adj₁.homEquiv (T.obj V) w ∘ (fun g : A.obj (F.obj V) ⟶ w => τ ≫ g) ∘
          (fun g : F.obj V ⟶ z => A.map g ≫ κ) ∘ (adj.homEquiv V z).symm := by
    funext f
    have h₁ := adj₁.unit_naturality_assoc (T.map f)
      (G₁.map ((τ' ≫ A.map (adj.counit.app z)) ≫ κ))
    rw [← h₁, ← G₁.map_comp, Category.assoc, reassoc_of% hτ f]
    simp [Adjunction.homEquiv_unit, Adjunction.homEquiv_counit]
  rw [key]
  exact (adj₁.homEquiv _ _).bijective.comp (((asIso τ).symm.homFromEquiv.bijective).comp
    (h.comp (adj.homEquiv V z).symm.bijective))

end Categories

attribute [local instance] quasicategory_fibre

local instance (C : SSet.QCat.{u}) : Quasicategory C.obj := C.property

section

variable {K X S : SSet.{u}} {p : X ⟶ S} [InnerFibration p] {t : K ⟶ S} {H : K ⊗ Δ[1] ⟶ X}

/-- Equivalences over the base are invertible on the fibres. -/
theorem isIso_fibreTransformation {f : K ⟶ X} (hf : f ≫ p = t) (hH : H ≫ p = fst _ _ ≫ t)
    (hi : ∀ k : K _⦋0⦌, ∃ e : (fibre p ((f ≫ p).app _ k) : SSet.{u}) _⦋1⦌,
      e.1 = SSet.yonedaEquiv (lift (SSet.const k) (𝟙 Δ[1]) ≫ H) ∧
        InfinityCat.IsInvertibleEdge (Edge.mk' e))
    (s : S _⦋0⦌) (v : (fibre t s : SSet.{u}) _⦋0⦌) {f' g'} (u₀ u₁) :
    IsIso ((homotopyHo (f := f') (g := g') (fibreTransformation H hH s) u₀ u₁).app
      (HomotopyCategory.mk v)) := by
  refine (MapEdge.isInvertibleTransformation_iff_at _ u₀ u₁ v).1 ?_
  have h : ∃ e : (fibre p s : SSet.{u}) _⦋1⦌,
      e.1 = SSet.yonedaEquiv (lift (SSet.const v.1) (𝟙 Δ[1]) ≫ H) ∧
        InfinityCat.IsInvertibleEdge (Edge.mk' e) := by
    have h := hi v.1
    rwa [hf, (vertex_mem_fibre_iff _ _ _).1 v.2] at h
  obtain ⟨e, he, hei⟩ := h
  exact isInvertibleEdge_of_edge_eq (f := Edge.mk' e) (Subtype.ext (he.trans
    (Adjunction.component_edge_of_comp_ι (fibreTransformation_ι H hH s) v).symm)) hei

end

variable {B : SSet.{u}} {M N M₁ N₁ : SSet.QCat.{u}} {m : M.obj ⟶ B} {n : N.obj ⟶ B}
  {m₁ : M₁.obj ⟶ B} {n₁ : N₁.obj ⟶ B} [InnerFibration m] [InnerFibration n] [InnerFibration m₁]
  [InnerFibration n₁] {F : M ⟶ N} {G : N ⟶ M} {adj : InfinityCat.Adjunction F G}
  {F₁ : M₁ ⟶ N₁} {G₁ : N₁ ⟶ M₁} {adj₁ : InfinityCat.Adjunction F₁ G₁} {T : M.obj ⟶ M₁.obj}
  {A : N.obj ⟶ N₁.obj}

/-- **The adjunct of a family of couniversal arrows** is such a family: an arrow `κ` from the values
`A ρ` to `ρ₁` gives one from the values `T (G ρ)` of the right adjoint to `G₁ ρ₁`. -/
theorem exists_adjunct_family (hadj : adj.IsOver m n) (hadj₁ : adj₁.IsOver m₁ n₁)
    (hT : T ≫ m₁ = m) (hA : A ≫ n₁ = n)
    (h : AreNaturallyEquivalentOver n₁ (T ≫ F₁.hom) (F.hom ≫ A)) {K : SSet.{u}} {b : K ⟶ B}
    {ρ : K ⟶ N.obj} (hρ : ρ ≫ n = b) {ρ₁ : K ⟶ N₁.obj} {κ : K ⊗ Δ[1] ⟶ N₁.obj}
    (κ₀ : ι₀ ≫ κ = ρ ≫ A) (κ₁ : ι₁ ≫ κ = ρ₁) (hκ : κ ≫ n₁ = fst _ _ ≫ b)
    (hβ : ∀ (k : K _⦋0⦌) (s : B _⦋0⦌) (z : (fibre n s : SSet.{u}) _⦋0⦌), ρ.app _ k = z.1 →
      ∀ (w : (fibre n₁ s : SSet.{u}) _⦋0⦌) (e : Edge ((fibreMap A hA s).app _ z) w),
        e.edge.1 = SSet.yonedaEquiv (lift (SSet.const k) (𝟙 Δ[1]) ≫ κ) →
        ∀ v : (fibre m s : SSet.{u}) _⦋0⦌, Function.Bijective fun
          g : (mapHo (fibreMap F.hom hadj.1 s)).obj (HomotopyCategory.mk v) ⟶
            HomotopyCategory.mk z =>
          (mapHo (fibreMap A hA s)).map g ≫ HomotopyCategory.homMk e.toTruncated) :
    ∃ θ : K ⊗ Δ[1] ⟶ M₁.obj, ι₀ ≫ θ = ρ ≫ G.hom ≫ T ∧ ι₁ ≫ θ = ρ₁ ≫ G₁.hom ∧
      θ ≫ m₁ = fst _ _ ≫ b ∧
      ∀ k : K _⦋0⦌, ∃ (x : (fibre m (b.app _ k) : SSet.{u}) _⦋0⦌)
        (y : (fibre m₁ (b.app _ k) : SSet.{u}) _⦋0⦌) (e : Edge ((fibreMap T hT _).app _ x) y),
        x.1 = (ρ ≫ G.hom).app _ k ∧
        e.edge.1 = SSet.yonedaEquiv (lift (SSet.const k) (𝟙 Δ[1]) ≫ θ) ∧
        ∀ z, Function.Bijective fun
          f : HomotopyCategory.mk (V := (truncation 2).obj (fibre m _ : SSet.{u})) z ⟶
            HomotopyCategory.mk x =>
          (mapHo (fibreMap T hT _)).map f ≫ HomotopyCategory.homMk e.toTruncated := by
  obtain ⟨-, a, a₀, a₁, ha, hai⟩ := h
  have hTF : (T ≫ F₁.hom) ≫ n₁ = m := by rw [Category.assoc, hadj₁.1, hT]
  have hFA : (F.hom ≫ A) ≫ n₁ = m := by rw [Category.assoc, hA, hadj.1]
  rw [hTF] at ha
  -- the arrow on the modules
  have ha' : ((ρ ≫ G.hom) ▷ Δ[1] ≫ a) ≫ n₁ = fst _ _ ≫ b := by
    rw [Category.assoc, ha, whiskerRight_fst_assoc, Category.assoc, hadj.2.1, hρ]
  have hc : (ρ ▷ Δ[1] ≫ adj.counit ≫ A) ≫ n₁ = fst _ _ ≫ b := by
    rw [Category.assoc, Category.assoc, hA, hadj.2.2.2.1, whiskerRight_fst_assoc, hρ]
  obtain ⟨c, c₀, c₁, hc', -, ec⟩ := exists_comp_over (f := ρ ≫ G.hom ≫ T ≫ F₁.hom)
    (g := ρ ≫ G.hom ≫ F.hom ≫ A) (h := ρ ≫ A) (by rw [ι₀_comp_assoc, a₀, Category.assoc])
    (by rw [ι₁_comp_assoc, a₁, Category.assoc])
    (by rw [ι₀_comp_assoc, ← Category.assoc ι₀, adj.ι₀_counit, Category.assoc])
    (by rw [ι₁_comp_assoc, ← Category.assoc ι₁, adj.ι₁_counit, Category.id_comp]) ha' hc
  obtain ⟨d, d₀, d₁, hd, -, ed⟩ := exists_comp_over c₀ c₁ κ₀ κ₁ hc' hκ
  have hu : ((ρ ≫ G.hom ≫ T) ▷ Δ[1] ≫ adj₁.unit) ≫ m₁ = fst _ _ ≫ b := by
    rw [Category.assoc, hadj₁.2.2.1, whiskerRight_fst_assoc, Category.assoc, Category.assoc, hT,
      hadj.2.1, hρ]
  have hd' : (d ≫ G₁.hom) ≫ m₁ = fst _ _ ≫ b := by
    rw [Category.assoc, hadj₁.2.1, hd]
  obtain ⟨θ, θ₀, θ₁, hθ, -, eθ⟩ := exists_comp_over (f := ρ ≫ G.hom ≫ T)
    (g := (ρ ≫ G.hom ≫ T) ≫ F₁.hom ≫ G₁.hom) (h := ρ₁ ≫ G₁.hom)
    (by rw [ι₀_comp_assoc, adj₁.ι₀_unit]; exact Category.comp_id _)
    (by rw [ι₁_comp_assoc, adj₁.ι₁_unit]) (by rw [reassoc_of% d₀]; simp only [Category.assoc])
    (by rw [reassoc_of% d₁]) hu hd'
  refine ⟨θ, θ₀, θ₁, hθ, fun k => ?_⟩
  generalize hk : b.app _ k = s
  have hι {X Y : SSet.{u}} {π : X ⟶ B} {π' : Y ⟶ B} (f : X ⟶ Y) (h : f ≫ π' = π) :
      fibreMap f h s ≫ (fibre π' s).ι = (fibre π s).ι ≫ f := Subcomplex.lift_ι _ _
  have hρ₁ : ρ₁ ≫ n₁ = b := by rw [← κ₁, Category.assoc, hκ, ι₁_fst_assoc]
  let k' : (fibre b s : SSet.{u}) _⦋0⦌ := ⟨k, (vertex_mem_fibre_iff _ _ _).2 hk⟩
  let ρs := fibreMap ρ hρ s
  obtain ⟨A₀, -, hA₀⟩ := hadj.exists_fibreAdjunction_unit s
  obtain ⟨A₁, hA₁, -⟩ := hadj₁.exists_fibreAdjunction_unit s
  let gs := fibreMap G.hom hadj.2.1 s
  let fs := fibreMap F.hom hadj.1 s
  let ts := fibreMap T hT s
  let as := fibreMap A hA s
  let fs₁ := fibreMap F₁.hom hadj₁.1 s
  let gs₁ := fibreMap G₁.hom hadj₁.2.1 s
  -- the transformations on the fibre
  have ea' : fibreTransformation _ ha' s = (ρs ≫ gs) ▷ Δ[1] ≫ fibreTransformation a ha s := by
    rw [← cancel_mono (fibre n₁ s).ι, fibreTransformation_ι, Category.assoc, fibreTransformation_ι,
      ← comp_whiskerRight_assoc, ← comp_whiskerRight_assoc, Category.assoc, hι, reassoc_of% hι]
  have eco : fibreTransformation _ hc s = ρs ▷ Δ[1] ≫ A₀.counit ≫ as := by
    rw [← cancel_mono (fibre n₁ s).ι, fibreTransformation_ι, Category.assoc, Category.assoc, hι,
      reassoc_of% hA₀, ← comp_whiskerRight_assoc, ← comp_whiskerRight_assoc, hι]
  have hs : fibreMap (ρ ≫ G.hom ≫ T) (by rw [Category.assoc, Category.assoc, hT, hadj.2.1, hρ]) s =
      ρs ≫ gs ≫ ts := by
    rw [← cancel_mono (fibre m₁ s).ι, hι, Category.assoc, Category.assoc, hι, reassoc_of% hι,
      reassoc_of% hι]
  have eu : fibreTransformation _ hu s = (ρs ≫ gs ≫ ts) ▷ Δ[1] ≫ A₁.unit := by
    rw [← cancel_mono (fibre m₁ s).ι, fibreTransformation_ι, Category.assoc, hA₁,
      ← comp_whiskerRight_assoc, ← comp_whiskerRight_assoc, ← hs, hι]
  have ed' : fibreTransformation _ hd' s = fibreTransformation d hd s ≫ gs₁ := by
    rw [← cancel_mono (fibre m₁ s).ι, fibreTransformation_ι, Category.assoc, hι,
      reassoc_of% fibreTransformation_ι]
  -- their ends
  have a₀' := ι₀_fibreTransformation ha s hTF a₀
  have a₁' := ι₁_fibreTransformation ha s hFA a₁
  have comp₁ : fibreMap (T ≫ F₁.hom) hTF s = ts ≫ fs₁ := by
    rw [← cancel_mono (fibre n₁ s).ι, hι, Category.assoc, hι, reassoc_of% hι]
  have comp₂ : fibreMap (F.hom ≫ A) hFA s = fs ≫ as := by
    rw [← cancel_mono (fibre n₁ s).ι, hι, Category.assoc, hι, reassoc_of% hι]
  rw [comp₁] at a₀'
  rw [comp₂] at a₁'
  have t₀ : ι₀ ≫ fibreTransformation θ hθ s = ρs ≫ gs ≫ ts :=
    (ι₀_fibreTransformation hθ s _ θ₀).trans hs
  have t₁ : ι₁ ≫ fibreTransformation θ hθ s = fibreMap ρ₁ hρ₁ s ≫ gs₁ := by
    refine (ι₁_fibreTransformation hθ s (by rw [Category.assoc, hadj₁.2.1, hρ₁]) θ₁).trans ?_
    rw [← cancel_mono (fibre m₁ s).ι, hι, Category.assoc, hι, reassoc_of% hι]
  refine ⟨gs.app _ (ρs.app _ k'), gs₁.app _ ((fibreMap ρ₁ hρ₁ s).app _ k'),
    MapEdge.component (fibreTransformation θ hθ s) t₀ t₁ k', rfl,
    Adjunction.component_edge_of_comp_ι (fibreTransformation_ι θ hθ s) k', fun v => ?_⟩
  let τ := homotopyHo (fibreTransformation a ha s) a₀' a₁'
  have hτi := isIso_fibreTransformation hTF ha hai s v a₀' a₁'
  have hs₂ : fibreMap (ρ ≫ A) (by rw [Category.assoc, hA, hρ]) s = ρs ≫ as := by
    rw [← cancel_mono (fibre n₁ s).ι, hι, Category.assoc, hι, reassoc_of% hι]
  have κ₀' := (ι₀_fibreTransformation hκ s _ κ₀).trans hs₂
  have κ₁' := ι₁_fibreTransformation hκ s hρ₁ κ₁
  let κ' := homotopyHo (fibreTransformation κ hκ s) κ₀' κ₁'
  have key := bijective_map_comp_adjunct A₀.homotopyCategoryAdjunction A₁.homotopyCategoryAdjunction
    (mapHo ts) (mapHo as) (V := HomotopyCategory.mk v)
    (z := HomotopyCategory.mk (ρs.app (op ⦋0⦌) k'))
    (w := HomotopyCategory.mk ((fibreMap ρ₁ hρ₁ s).app (op ⦋0⦌) k'))
    (κ := κ'.app (HomotopyCategory.mk k')) (τ := τ.app (HomotopyCategory.mk v))
    (τ' := τ.app ((mapHo gs).obj (HomotopyCategory.mk (ρs.app (op ⦋0⦌) k')))) hτi
    (fun f => by
      obtain ⟨f, rfl⟩ := TwoCells.exists_homMk_eq f
      exact τ.naturality (HomotopyCategory.homMk f.toTruncated))
    (hβ k s _ rfl _ (MapEdge.component (fibreTransformation κ hκ s) κ₀' κ₁' k')
      (Adjunction.component_edge_of_comp_ι (fibreTransformation_ι κ hκ s) k') v)
  refine (congrArg Function.Bijective (funext fun f => congrArg ((mapHo ts).map f ≫ ·) ?_)).mpr key
  have hσ : (ρ ≫ G.hom ≫ T ≫ F₁.hom) ≫ n₁ = b := by rw [← d₀, Category.assoc, hd, ι₀_fst_assoc]
  have hs₁ : fibreMap (ρ ≫ G.hom ≫ T ≫ F₁.hom) hσ s = ρs ≫ gs ≫ ts ≫ fs₁ := by
    have h := congrArg (· ≫ fs₁) hs
    simp only [Category.assoc] at h
    rw [← h, ← cancel_mono (fibre n₁ s).ι, hι, Category.assoc, hι, reassoc_of% hι]
    simp only [Category.assoc]
  have d₀' := (ι₀_fibreTransformation hd s hσ d₀).trans hs₁
  have d₁' := ι₁_fibreTransformation hd s hρ₁ d₁
  have c₀' := (ι₀_fibreTransformation hc' s hσ c₀).trans hs₁
  have c₁' := (ι₁_fibreTransformation hc' s _ c₁).trans hs₂
  have e₁ := eθ s (f' := ρs ≫ gs ≫ ts) (g' := (ρs ≫ gs ≫ ts) ≫ fs₁ ≫ gs₁)
    (h' := fibreMap ρ₁ hρ₁ s ≫ gs₁)
    (by rw [eu, ι₀_comp_assoc, A₁.ι₀_unit]; exact Category.comp_id _)
    (by rw [eu, ι₁_comp_assoc, A₁.ι₁_unit]; rfl) (by rw [ed', reassoc_of% d₀']; rfl)
    (by rw [ed', reassoc_of% d₁']) t₀ t₁
  have e₂ := ed s c₀' c₁' κ₀' κ₁' d₀' d₁'
  have e₃ := ec s (f' := ρs ≫ gs ≫ ts ≫ fs₁) (g' := ρs ≫ gs ≫ fs ≫ as) (h' := ρs ≫ as)
    (by rw [ea', ι₀_comp_assoc, a₀', Category.assoc])
    (by rw [ea', ι₁_comp_assoc, a₁', Category.assoc])
    (by rw [eco, ι₀_comp_assoc, ← Category.assoc ι₀, A₀.ι₀_counit]; rfl)
    (by rw [eco, ι₁_comp_assoc, ← Category.assoc ι₁, A₀.ι₁_counit]; rfl) c₀' c₁'
  -- their values at the given object
  refine ((congrArg (fun θ => θ.app (HomotopyCategory.mk k')) e₁).trans
    (congrArg₂ (· ≫ ·) ?_ ?_))
  · exact congrArg (fun d => HomotopyCategory.homMk d) (Truncated.Edge.ext ((congrArg (fun h =>
      SSet.yonedaEquiv (lift (SSet.const k') (𝟙 Δ[1]) ≫ h)) eu).trans
        (HoCat.component_whiskerRight A₁.unit _ k')))
  have f₂ : (homotopyHo (fibreTransformation d hd s) d₀' d₁').app (HomotopyCategory.mk k') =
      (τ.app ((mapHo gs).obj (HomotopyCategory.mk (ρs.app (op ⦋0⦌) k'))) ≫ (mapHo as).map
        (A₀.homotopyCategoryAdjunction.counit.app (HomotopyCategory.mk (ρs.app (op ⦋0⦌) k')))) ≫
          κ'.app (HomotopyCategory.mk k') := by
    refine (congrArg (fun θ => θ.app (HomotopyCategory.mk k')) e₂).trans
      (congrArg (· ≫ _) ((congrArg (fun θ => θ.app (HomotopyCategory.mk k')) e₃).trans
        (congrArg₂ (· ≫ ·) ?_ ?_)))
    · exact congrArg (fun d => HomotopyCategory.homMk d) (Truncated.Edge.ext ((congrArg (fun h =>
        SSet.yonedaEquiv (lift (SSet.const k') (𝟙 Δ[1]) ≫ h)) ea').trans
          (HoCat.component_whiskerRight (fibreTransformation a ha s) _ k')))
    · exact congrArg (fun d => HomotopyCategory.homMk d) (Truncated.Edge.ext ((congrArg (fun h =>
        SSet.yonedaEquiv (lift (SSet.const k') (𝟙 Δ[1]) ≫ h)) eco).trans
          (HoCat.component_whiskerRight (A₀.counit ≫ as) _ k')))
  refine Eq.trans ?_ (congrArg (mapHo gs₁).map f₂)
  exact congrArg (fun d => HomotopyCategory.homMk d) (Truncated.Edge.ext (congrArg (fun h =>
    SSet.yonedaEquiv (lift (SSet.const k') (𝟙 Δ[1]) ≫ h)) ed'))

end SatakeTheory.CoarseFunctor
