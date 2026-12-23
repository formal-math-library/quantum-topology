import Canon.Lemmas.InfinityCat.AdjunctionOverFibreClasses
import Canon.Lemmas.InfinityCat.CoCartesianHomotopy
import Canon.Lemmas.InfinityCat.Operators.BaseChangeClass
import Canon.Lemmas.InfinityCat.SegalFibrationHomotopy

/-!
# Mates of transformations of left adjoints

Let two functors out of a family have right adjoints over the base, and let a transformation over
the base go from the one to the other followed by a functor `Φ`.  It has a mate, a transformation of
the right adjoints over the base.  At an object the mate is invertible exactly if the transformation
followed by the values of `Φ` is bijective on the morphisms into the object.

See more: Lurie, *Higher algebra*, Section 4.7.4 and Proposition 7.3.2.6.

## Main definitions and results

* `SatakeTheory.CoarseFunctor.fibreTransformation`: a transformation over the base, on a fibre.
* `SatakeTheory.CoarseFunctor.exists_comp_over`: transformations over the base compose.
* `SatakeTheory.CoarseFunctor.exists_mate_over`: the mate, and its values on the fibres.
* `SatakeTheory.CoarseFunctor.equivalent_adjoint_of_bijective`: right adjoints are compared where the
  transformation is universal.
-/

universe u

open CategoryTheory SSet Simplicial MonoidalCategory CartesianMonoidalCategory Opposite InfinityCat
open InfinityCat.SegalFibration (mapHo homotopyHo)
open SSet.Truncated (HomotopyCategory)

noncomputable section

namespace SatakeTheory.CoarseFunctor

section Transformations

variable {K X S : SSet.{u}} {q : X ⟶ S} {t : K ⟶ S}

/-- A family of maps over the base, for instance a transformation, on the fibres over a vertex. -/
def fibreTransformation {L : SSet.{u}} (T : K ⊗ L ⟶ X) (hT : T ≫ q = fst _ _ ≫ t) (s : S _⦋0⦌) :
    (fibre t s : SSet.{u}) ⊗ L ⟶ fibre q s :=
  Subcomplex.lift ((fibre t s).ι ▷ L ≫ T) (range_le_fibre _ _ _ (by
    rw [Category.assoc, hT, whiskerRight_fst_assoc, fibre_ι_comp, comp_const]))

/-- It is the restriction of the family. -/
theorem fibreTransformation_ι {L : SSet.{u}} (T : K ⊗ L ⟶ X) (hT : T ≫ q = fst _ _ ≫ t)
    (s : S _⦋0⦌) : fibreTransformation T hT s ≫ (fibre q s).ι = (fibre t s).ι ▷ L ≫ T :=
  Subcomplex.lift_ι _ _

/-- It starts at the map of fibres of the source. -/
theorem ι₀_fibreTransformation {T : K ⊗ Δ[1] ⟶ X} (hT : T ≫ q = fst _ _ ≫ t) (s : S _⦋0⦌)
    {f : K ⟶ X} (hf : f ≫ q = t) (h : ι₀ ≫ T = f) :
    ι₀ ≫ fibreTransformation T hT s = fibreMap f hf s := by
  rw [← cancel_mono (fibre q s).ι, Category.assoc, fibreTransformation_ι, ι₀_comp_assoc, h,
    fibreMap, Subcomplex.lift_ι]

/-- It ends at the map of fibres of the target. -/
theorem ι₁_fibreTransformation {T : K ⊗ Δ[1] ⟶ X} (hT : T ≫ q = fst _ _ ≫ t) (s : S _⦋0⦌)
    {f : K ⟶ X} (hf : f ≫ q = t) (h : ι₁ ≫ T = f) :
    ι₁ ≫ fibreTransformation T hT s = fibreMap f hf s := by
  rw [← cancel_mono (fibre q s).ι, Category.assoc, fibreTransformation_ι, ι₁_comp_assoc, h,
    fibreMap, Subcomplex.lift_ι]

/-- A prism composes the transformations on homotopy categories of its sides. -/
theorem homotopyHo_comp [Quasicategory X] {f g h : K ⟶ X} {a b c : K ⊗ Δ[1] ⟶ X}
    {a₀ : ι₀ ≫ a = f} {a₁ : ι₁ ≫ a = g} {b₀ : ι₀ ≫ b = g} {b₁ : ι₁ ≫ b = h} {c₀ : ι₀ ≫ c = f}
    {c₁ : ι₁ ≫ c = h} {σ : K ⊗ Δ[2] ⟶ X} (h₂ : K ◁ stdSimplex.δ 2 ≫ σ = a)
    (h₀ : K ◁ stdSimplex.δ 0 ≫ σ = b) (h₁ : K ◁ stdSimplex.δ 1 ≫ σ = c) :
    homotopyHo c c₀ c₁ = homotopyHo a a₀ a₁ ≫ homotopyHo b b₀ b₁ := by
  ext x
  obtain ⟨k, rfl⟩ := HomotopyCategory.mk_surjective x
  obtain ⟨s⟩ := MapEdge.nonempty_compStruct_component (a₀ := a₀) (a₁ := a₁) (b₀ := b₀) (b₁ := b₁)
    (c₀ := c₀) (c₁ := c₁) h₂ h₀ h₁ k
  exact (HomotopyCategory.homMk_comp_homMk s.toTruncated).symm

/-- A transformation is invertible after a map if its values on homotopy categories are. -/
theorem isInvertibleTransformation_comp_iff [Quasicategory X] {Y : SSet.{u}} [Quasicategory Y]
    {f g : K ⟶ X} {H : K ⊗ Δ[1] ⟶ X} (H₀ : ι₀ ≫ H = f) (H₁ : ι₁ ≫ H = g) (φ : X ⟶ Y) :
    IsInvertibleTransformation (H ≫ φ) ↔
      ∀ k : K _⦋0⦌, IsIso ((mapHo φ).map ((homotopyHo H H₀ H₁).app (HomotopyCategory.mk k))) :=
  MapEdge.isInvertibleTransformation_iff (f := f ≫ φ) (g := g ≫ φ) _
    (by rw [← Category.assoc, H₀]) (by rw [← Category.assoc, H₁])

/-- **Transformations over the base compose**, on each fibre as well. -/
theorem exists_comp_over [Quasicategory X] [InnerFibration q] {f g h : K ⟶ X}
    {a b : K ⊗ Δ[1] ⟶ X} (a₀ : ι₀ ≫ a = f) (a₁ : ι₁ ≫ a = g) (b₀ : ι₀ ≫ b = g) (b₁ : ι₁ ≫ b = h)
    (ha : a ≫ q = fst _ _ ≫ t) (hb : b ≫ q = fst _ _ ≫ t) :
    ∃ (c : K ⊗ Δ[1] ⟶ X) (c₀ : ι₀ ≫ c = f) (c₁ : ι₁ ≫ c = h) (hc : c ≫ q = fst _ _ ≫ t),
      homotopyHo c c₀ c₁ = homotopyHo a a₀ a₁ ≫ homotopyHo b b₀ b₁ ∧
      ∀ (s : S _⦋0⦌) [Quasicategory (fibre q s : SSet.{u})] {f' g' h'} (a₀ a₁ b₀ b₁ c₀ c₁),
        homotopyHo (f := f') (g := h') (fibreTransformation c hc s) c₀ c₁ =
          homotopyHo (fibreTransformation a ha s) a₀ a₁ ≫
            homotopyHo (f := g') (fibreTransformation b hb s) b₀ b₁ := by
  obtain ⟨σ, hσ₂, hσ₀, hσ⟩ := exists_prism_over a b (a₁.trans b₀.symm) (fst _ _ ≫ t)
    (by rw [whiskerLeft_fst_assoc, ha]) (by rw [whiskerLeft_fst_assoc, hb])
  have c₀ : ι₀ ≫ K ◁ stdSimplex.δ 1 ≫ σ = f := by
    rw [← a₀, ← hσ₂, ← Category.assoc, ← Category.assoc]
    refine congrArg (· ≫ σ) (CartesianMonoidalCategory.hom_ext _ _ (by simp) ?_)
    ext ⟨⟨m⟩⟩ x i
    rfl
  have c₁ : ι₁ ≫ K ◁ stdSimplex.δ 1 ≫ σ = h := by
    rw [← b₁, ← hσ₀, ← Category.assoc, ← Category.assoc]
    refine congrArg (· ≫ σ) (CartesianMonoidalCategory.hom_ext _ _ (by simp) ?_)
    ext ⟨⟨m⟩⟩ x i
    rfl
  refine ⟨K ◁ stdSimplex.δ 1 ≫ σ, c₀, c₁, by rw [Category.assoc, hσ, whiskerLeft_fst_assoc],
    homotopyHo_comp hσ₂ hσ₀ rfl, fun s _ f' g' h' _ _ _ _ _ _ => ?_⟩
  let ρ : (fibre t s : SSet.{u}) ⊗ Δ[2] ⟶ fibre q s :=
    Subcomplex.lift ((fibre t s).ι ▷ Δ[2] ≫ σ) (range_le_fibre _ _ _ (by
      rw [Category.assoc, hσ, whiskerRight_fst_assoc, fibre_ι_comp, comp_const]))
  have hρ : ρ ≫ (fibre q s).ι = (fibre t s).ι ▷ Δ[2] ≫ σ := Subcomplex.lift_ι _ _
  have key (i : Fin 3) {e : K ⊗ Δ[1] ⟶ X} (he : e ≫ q = fst _ _ ≫ t)
      (h : K ◁ stdSimplex.δ i ≫ σ = e) :
      _ ◁ stdSimplex.δ i ≫ ρ = fibreTransformation e he s := by
    rw [← cancel_mono (fibre q s).ι, Category.assoc, hρ, fibreTransformation_ι,
      whisker_exchange_assoc, h]
  exact homotopyHo_comp (key 2 _ hσ₂) (key 0 _ hσ₀) (key 1 _ rfl)

end Transformations

section Categories

variable {C D E : Type*} [Category* C] [Category* D] [Category* E] {F : C ⥤ D} {G : D ⥤ C}
  (adj : F ⊣ G) {F' : C ⥤ E} {G' : E ⥤ C} (adj' : F' ⊣ G') (Φ : D ⥤ E)

/-- The mate of a transformation of left adjoints is tested by morphisms out of the values of the
left adjoints. -/
theorem bijective_comp_mate_iff {V : C} {z : D} {τ : F'.obj V ⟶ Φ.obj (F.obj V)}
    {τ' : F'.obj (G.obj z) ⟶ Φ.obj (F.obj (G.obj z))}
    (hτ : ∀ f : V ⟶ G.obj z, F'.map f ≫ τ' = τ ≫ Φ.map (F.map f)) :
    (Function.Bijective fun f : V ⟶ G.obj z => f ≫ adj'.unit.app (G.obj z) ≫ G'.map τ' ≫
        G'.map (Φ.map (adj.counit.app z))) ↔
      Function.Bijective fun g : F.obj V ⟶ z => τ ≫ Φ.map g := by
  have key : (fun f : V ⟶ G.obj z => f ≫ adj'.unit.app (G.obj z) ≫ G'.map τ' ≫
      G'.map (Φ.map (adj.counit.app z))) =
        adj'.homEquiv V (Φ.obj z) ∘ (fun g : F.obj V ⟶ z => τ ≫ Φ.map g) ∘
          (adj.homEquiv V z).symm := by
    funext f
    have h := adj'.unit_naturality_assoc f (G'.map τ' ≫ G'.map (Φ.map (adj.counit.app z)))
    simp only [← Functor.map_comp, reassoc_of% hτ f] at h
    simp only [Function.comp_apply, Adjunction.homEquiv_unit, Adjunction.homEquiv_counit,
      ← Functor.map_comp, ← h]
  rw [key, (adj'.homEquiv V (Φ.obj z)).comp_bijective,
    (adj.homEquiv V z).symm.bijective.of_comp_iff]

omit adj adj' in
/-- In a commutative pentagon whose other sides are invertible after a functor, the first side is so
too. -/
theorem isIso_map_of_comp_eq {V W X Y Z : C} {f : V ⟶ W} {e : W ⟶ Z} {t : V ⟶ X} {g : X ⟶ Y}
    {i : Y ⟶ Z} (h : f ≫ e = t ≫ g ≫ i) (he : IsIso (F.map e)) (ht : IsIso (F.map t))
    (hg : IsIso (F.map g)) (hi : IsIso i) : IsIso (F.map f) := by
  have h := congrArg F.map h
  rw [F.map_comp, F.map_comp, F.map_comp] at h
  have : IsIso (F.map f ≫ F.map e) := h ▸ inferInstance
  exact IsIso.of_isIso_comp_right _ (F.map e)

end Categories

variable {B : SSet.{u}} {M N P : SSet.QCat.{u}} {m : M.obj ⟶ B} {n : N.obj ⟶ B} {p : P.obj ⟶ B}
  [InnerFibration m] [InnerFibration n] [InnerFibration p] {F : M ⟶ N} {G : N ⟶ M}
  {adj : InfinityCat.Adjunction F G} {F' : M ⟶ P} {G' : P ⟶ M} {adj' : InfinityCat.Adjunction F' G'}

attribute [local instance] quasicategory_fibre

local instance (C : SSet.QCat.{u}) : Quasicategory C.obj := C.property

/-- **The mate of a transformation of left adjoints over the base**, a transformation of the right
adjoints.  On fibres it is tested by morphisms out of the values of the left adjoints. -/
theorem exists_mate_over (hadj : adj.IsOver m n) (hadj' : adj'.IsOver m p) {Φ : N.obj ⟶ P.obj}
    (hΦ : Φ ≫ p = n) {τ : M.obj ⊗ Δ[1] ⟶ P.obj} (τ₀ : ι₀ ≫ τ = F'.hom) (τ₁ : ι₁ ≫ τ = F.hom ≫ Φ)
    (hτ : τ ≫ p = fst _ _ ≫ m) :
    ∃ (T : N.obj ⊗ Δ[1] ⟶ M.obj) (T₀ : ι₀ ≫ T = G.hom) (T₁ : ι₁ ≫ T = Φ ≫ G'.hom)
      (hT : T ≫ m = fst _ _ ≫ n), (∀ z : N.obj _⦋0⦌,
        (mapHo F'.hom).map ((homotopyHo T T₀ T₁).app (HomotopyCategory.mk z)) ≫
            adj'.homotopyCategoryAdjunction.counit.app (HomotopyCategory.mk (Φ.app _ z)) =
          (homotopyHo τ τ₀ τ₁).app (HomotopyCategory.mk (G.hom.app _ z)) ≫
            (mapHo Φ).map (adj.homotopyCategoryAdjunction.counit.app (HomotopyCategory.mk z))) ∧
      ∀ (s : B _⦋0⦌) (v : (fibre m s : SSet.{u}) _⦋0⦌)
        (z : (fibre n s : SSet.{u}) _⦋0⦌) (T₀ T₁ τ₀ τ₁),
        (Function.Bijective fun f : HomotopyCategory.mk v ⟶
              (mapHo (fibreMap G.hom hadj.2.1 s)).obj (HomotopyCategory.mk z) =>
            f ≫ (homotopyHo (g := fibreMap Φ hΦ s ≫ fibreMap G'.hom hadj'.2.1 s)
              (fibreTransformation T hT s) T₀ T₁).app (HomotopyCategory.mk z)) ↔
          Function.Bijective fun g : (mapHo (fibreMap F.hom hadj.1 s)).obj (HomotopyCategory.mk v) ⟶
              HomotopyCategory.mk z =>
            (homotopyHo (f := fibreMap F'.hom hadj'.1 s)
              (g := fibreMap F.hom hadj.1 s ≫ fibreMap Φ hΦ s)
              (fibreTransformation τ hτ s) τ₀ τ₁).app (HomotopyCategory.mk v) ≫
                (mapHo (fibreMap Φ hΦ s)).map g := by
  obtain ⟨hF, hG, hη, hε, -⟩ := id hadj
  obtain ⟨hF', hG', hη', -⟩ := id hadj'
  have ha : (G.hom ▷ Δ[1] ≫ adj'.unit) ≫ m = fst _ _ ≫ n := by
    rw [Category.assoc, hη', whiskerRight_fst_assoc, hG]
  have hb : (G.hom ▷ Δ[1] ≫ τ ≫ G'.hom) ≫ m = fst _ _ ≫ n := by
    rw [Category.assoc, Category.assoc, hG', hτ, whiskerRight_fst_assoc, hG]
  have hc : (adj.counit ≫ Φ ≫ G'.hom) ≫ m = fst _ _ ≫ n := by
    rw [Category.assoc, Category.assoc, hG', hΦ, hε]
  obtain ⟨T, T₀, T₁, hT, eT, e⟩ := exists_comp_over (f := G.hom) (g := G.hom ≫ F'.hom ≫ G'.hom)
    (h := G.hom ≫ F.hom ≫ Φ ≫ G'.hom) (by rw [ι₀_comp_assoc, adj'.ι₀_unit, Category.comp_id])
    (by rw [ι₁_comp_assoc, adj'.ι₁_unit]) (by rw [ι₀_comp_assoc, reassoc_of% τ₀])
    (by rw [ι₁_comp_assoc, reassoc_of% τ₁]) ha hb
  obtain ⟨T', T'₀, T'₁, hT', eT', e'⟩ := exists_comp_over (h := Φ ≫ G'.hom) T₀ T₁
    (by rw [← Category.assoc, adj.ι₀_counit, Category.assoc])
    (by rw [← Category.assoc, adj.ι₁_counit, Category.id_comp]) hT hc
  refine ⟨T', T'₀, T'₁, hT', fun z => ?_, fun s v z u₀ u₁ w₀ w₁ => ?_⟩
  · have e₁ := congrArg (fun θ => θ.app (HomotopyCategory.mk z)) eT'
    have e₂ := congrArg (fun θ => θ.app (HomotopyCategory.mk z)) eT
    refine Eq.trans (congrArg (fun f => (mapHo F'.hom).map f ≫ _) (e₁.trans
      ((congrArg (· ≫ _) e₂).trans ((Category.assoc _ _ _).trans (congrArg₂ (· ≫ ·) ?_
        (congrArg₂ (· ≫ ·) ?_ ?_))))))
        (CategoryTheory.Adjunction.map_unit_comp_comp_counit adj'.homotopyCategoryAdjunction
          ((homotopyHo τ τ₀ τ₁).app (HomotopyCategory.mk (G.hom.app _ z)))
            ((mapHo Φ).map (adj.homotopyCategoryAdjunction.counit.app (HomotopyCategory.mk z))))
    · exact congrArg (fun d => HomotopyCategory.homMk d) (Truncated.Edge.ext
        (HoCat.component_whiskerRight adj'.unit _ z))
    · exact congrArg (fun d => HomotopyCategory.homMk d) (Truncated.Edge.ext
        (HoCat.component_whiskerRight (τ ≫ _) _ z))
    · rfl
  obtain ⟨A, -, hA⟩ := hadj.exists_fibreAdjunction_unit s
  obtain ⟨A', hA', -⟩ := hadj'.exists_fibreAdjunction_unit s
  have hι {X Y : SSet.{u}} {π : X ⟶ B} {π' : Y ⟶ B} (f : X ⟶ Y) (h : f ≫ π' = π) :
      fibreMap f h s ≫ (fibre π' s).ι = (fibre π s).ι ≫ f := Subcomplex.lift_ι _ _
  have ea : fibreTransformation _ ha s = fibreMap G.hom hG s ▷ Δ[1] ≫ A'.unit := by
    rw [← cancel_mono (fibre m s).ι, fibreTransformation_ι, Category.assoc, hA',
      ← comp_whiskerRight_assoc, ← comp_whiskerRight_assoc, hι]
  have eb : fibreTransformation _ hb s = fibreMap G.hom hG s ▷ Δ[1] ≫
      fibreTransformation τ hτ s ≫ fibreMap G'.hom hG' s := by
    rw [← cancel_mono (fibre m s).ι, fibreTransformation_ι, Category.assoc, Category.assoc, hι,
      reassoc_of% fibreTransformation_ι, ← comp_whiskerRight_assoc, ← comp_whiskerRight_assoc, hι]
  have ec : fibreTransformation _ hc s =
      A.counit ≫ fibreMap Φ hΦ s ≫ fibreMap G'.hom hG' s := by
    rw [← cancel_mono (fibre m s).ι, fibreTransformation_ι, Category.assoc, Category.assoc, hι,
      reassoc_of% hι, reassoc_of% hA]
  let θ := homotopyHo (fibreTransformation τ hτ s) w₀ w₁
  have key := bijective_comp_mate_iff A.homotopyCategoryAdjunction A'.homotopyCategoryAdjunction
    (mapHo (fibreMap Φ hΦ s)) (V := HomotopyCategory.mk v) (z := HomotopyCategory.mk z)
    (τ := θ.app (HomotopyCategory.mk v))
    (τ' := θ.app ((mapHo (fibreMap G.hom hG s)).obj (HomotopyCategory.mk z))) fun f => by
      obtain ⟨a, rfl⟩ := TwoCells.exists_homMk_eq f
      exact θ.naturality _
  refine Iff.trans (iff_of_eq (congrArg Function.Bijective (funext fun f =>
    congrArg (f ≫ ·) ?_))) key
  have b₁ : ι₁ ≫ fibreTransformation _ hb s =
      fibreMap G.hom hG s ≫ fibreMap F.hom hF s ≫ fibreMap Φ hΦ s ≫ fibreMap G'.hom hG' s := by
    rw [eb, ι₁_comp_assoc, reassoc_of% w₁]
  have a₁ : ι₁ ≫ fibreTransformation _ ha s =
      fibreMap G.hom hG s ≫ fibreMap F'.hom hF' s ≫ fibreMap G'.hom hG' s := by
    rw [ea, ι₁_comp_assoc, A'.ι₁_unit]
    rfl
  have t₁ : ι₁ ≫ fibreTransformation T hT s =
      fibreMap G.hom hG s ≫ fibreMap F.hom hF s ≫ fibreMap Φ hΦ s ≫ fibreMap G'.hom hG' s := by
    rw [← cancel_mono (fibre m s).ι, Category.assoc, fibreTransformation_ι, ι₁_comp_assoc, T₁]
    simp only [Category.assoc, hι, reassoc_of% hι]
  have e₁ := e s (by rw [ea, ι₀_comp_assoc, A'.ι₀_unit]; exact Category.comp_id _) a₁
    (by rw [eb, ι₀_comp_assoc, reassoc_of% w₀]) b₁ (ι₀_fibreTransformation hT s hG T₀) t₁
  have e₂ := e' s (ι₀_fibreTransformation hT s hG T₀) t₁
    (by rw [ec, ← Category.assoc, A.ι₀_counit]; rfl)
    (by rw [ec, ← Category.assoc, A.ι₁_counit]; exact Category.id_comp _) u₀ u₁
  refine (congrArg (fun θ => θ.app (HomotopyCategory.mk z)) e₂).trans ?_
  refine (congrArg (fun θ => θ.app (HomotopyCategory.mk z) ≫ _) e₁).trans ?_
  refine (Category.assoc _ _ _).trans (congrArg₂ (· ≫ ·) ?_ (congrArg₂ (· ≫ ·) ?_ ?_))
  · exact congrArg (fun d => HomotopyCategory.homMk d) (Truncated.Edge.ext ((congrArg (fun h =>
      SSet.yonedaEquiv (lift (SSet.const z) (𝟙 Δ[1]) ≫ h)) ea).trans
        (HoCat.component_whiskerRight A'.unit _ z)))
  · exact congrArg (fun d => HomotopyCategory.homMk d) (Truncated.Edge.ext ((congrArg (fun h =>
      SSet.yonedaEquiv (lift (SSet.const z) (𝟙 Δ[1]) ≫ h)) eb).trans
        (HoCat.component_whiskerRight (fibreTransformation τ hτ s ≫ _) _ z)))
  · exact congrArg (fun d => HomotopyCategory.homMk d) (Truncated.Edge.ext (congrArg (fun h =>
      SSet.yonedaEquiv (lift (SSet.const z) (𝟙 Δ[1]) ≫ h)) ec))

/-- **Values of right adjoints are compared** by a transformation of the left adjoints over the base
where it is universal. -/
theorem equivalent_adjoint_of_bijective (hadj : adj.IsOver m n) (hadj' : adj'.IsOver m p)
    {Φ : N.obj ⟶ P.obj} (hΦ : Φ ≫ p = n) {τ : M.obj ⊗ Δ[1] ⟶ P.obj} (τ₀ : ι₀ ≫ τ = F'.hom)
    (τ₁ : ι₁ ≫ τ = F.hom ≫ Φ) (hτ : τ ≫ p = fst _ _ ≫ m) {K : SSet.{u}} (ρ : K ⟶ N.obj)
    (h : ∀ (k : K _⦋0⦌) (s : B _⦋0⦌) (z : (fibre n s : SSet.{u}) _⦋0⦌), ρ.app _ k = z.1 →
      ∀ (v : (fibre m s : SSet.{u}) _⦋0⦌) (τ₀ τ₁), Function.Bijective fun g :
        (mapHo (fibreMap F.hom hadj.1 s)).obj (HomotopyCategory.mk v) ⟶ HomotopyCategory.mk z =>
          (homotopyHo (f := fibreMap F'.hom hadj'.1 s)
            (g := fibreMap F.hom hadj.1 s ≫ fibreMap Φ hΦ s)
            (fibreTransformation τ hτ s) τ₀ τ₁).app (HomotopyCategory.mk v) ≫
              (mapHo (fibreMap Φ hΦ s)).map g) :
    AreNaturallyEquivalentOver m (ρ ≫ G.hom) (ρ ≫ Φ ≫ G'.hom) := by
  obtain ⟨T, T₀, T₁, hT, -, key⟩ := exists_mate_over hadj hadj' hΦ τ₀ τ₁ hτ
  refine ⟨‹_›, ρ ▷ Δ[1] ≫ T, by rw [ι₀_comp_assoc, T₀], by rw [ι₁_comp_assoc, T₁], ?_, fun k => ?_⟩
  · rw [Category.assoc, hT, whiskerRight_fst_assoc, Category.assoc, hadj.2.1]
  have hs : ((ρ ≫ G.hom) ≫ m).app _ k = n.app _ (ρ.app _ k) := by
    rw [Category.assoc, hadj.2.1]
    rfl
  rw [hs]
  let s := n.app _ (ρ.app _ k)
  let z : (fibre n s : SSet.{u}) _⦋0⦌ := ⟨ρ.app _ k, (vertex_mem_fibre_iff _ _ _).2 rfl⟩
  let hι {X Y : SSet.{u}} {π : X ⟶ B} {π' : Y ⟶ B} (f : X ⟶ Y) (h : f ≫ π' = π) :
      fibreMap f h s ≫ (fibre π' s).ι = (fibre π s).ι ≫ f := Subcomplex.lift_ι _ _
  have u₀ := ι₀_fibreTransformation hT s hadj.2.1 T₀
  have u₁ : ι₁ ≫ fibreTransformation T hT s = fibreMap Φ hΦ s ≫ fibreMap G'.hom hadj'.2.1 s := by
    rw [← cancel_mono (fibre m s).ι, Category.assoc, fibreTransformation_ι, ι₁_comp_assoc, T₁,
      Category.assoc, hι, reassoc_of% hι]
  have w₀ := ι₀_fibreTransformation hτ s hadj'.1 τ₀
  have w₁ : ι₁ ≫ fibreTransformation τ hτ s = fibreMap F.hom hadj.1 s ≫ fibreMap Φ hΦ s := by
    rw [← cancel_mono (fibre p s).ι, Category.assoc, fibreTransformation_ι, ι₁_comp_assoc, τ₁,
      Category.assoc, hι, reassoc_of% hι]
  have : IsIso ((homotopyHo (fibreTransformation T hT s) u₀ u₁).app (HomotopyCategory.mk z)) := by
    refine (isIso_iff_yoneda_map_bijective _).2 fun V => ?_
    obtain ⟨v, rfl⟩ := HomotopyCategory.mk_surjective V
    exact (key s v z u₀ u₁ w₀ w₁).2 (h k s z rfl v w₀ w₁)
  refine ⟨SSet.yonedaEquiv (lift (SSet.const z) (𝟙 Δ[1]) ≫ fibreTransformation T hT s), ?_,
    (MapEdge.isInvertibleTransformation_iff_at _ u₀ u₁ z).2 this⟩
  rw [Adjunction.component_edge_of_comp_ι (fibreTransformation_ι T hT s),
    HoCat.component_whiskerRight]

end SatakeTheory.CoarseFunctor

end
