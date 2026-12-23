import Canon.DerivedGeometry.PointPrestack
import Canon.DerivedGeometry.PrestackProduct
import Canon.Lemmas.InfinityCat.CartesianEquivalenceOver
import Canon.Lemmas.InfinityCat.EquivalenceCalculus
import Canon.Lemmas.InfinityCat.EquivalenceOverBase
import Canon.Lemmas.InfinityCat.EquivalenceOverFibres
import Canon.Lemmas.InfinityCat.LeftFibrationLocality
import Canon.Lemmas.InfinityCat.PathFibreProduct.StrictCones
import Canon.Lemmas.InfinityCat.TrivialFibrationEquivalence
import Canon.Lemmas.InfinityCat.UniversalMapFactor
import Canon.Lemmas.LanglandsTheory.Hecke.SegalJoin.Cylinder

/-!
# Fibre products along a graph

The points of `X` over a point `g` of `V`, each with a point of `W` joined to its image under
`h : X ⟶ W`, are the points of `X` over `g`.  So if the points of `P` are the pairs of points of `G`
with one image in `Q`, those with a given second point form such a fibre product.

## Main results

* `SSet.VerticalPath.exists_pair`: vertical paths of a product are pairs of vertical paths.
* `DerivedGeometry.Prestack.exists_trivialFibration_graph`: the fibre product along a graph.
* `DerivedGeometry.Prestack.exists_isEquivalence_graph`: fibres of pairs with one image.
-/

noncomputable section

universe u

open CategoryTheory Limits Simplicial MonoidalCategory CartesianMonoidalCategory SSet InfinityCat

namespace SSet.VerticalPath

variable {E E' B T : SSet.{u}} {p : E ⟶ B} {p' : E' ⟶ B}

/-- Vertical paths of a product are determined by their two parts. -/
theorem hom_ext_prod {q : pullback p p' ⟶ B} {h : pullback.fst p p' ≫ p = q}
    {h' : pullback.snd p p' ≫ p' = q} {γ δ : T ⟶ VerticalPath q}
    (h₁ : γ ≫ map _ h = δ ≫ map _ h) (h₂ : γ ≫ map _ h' = δ ≫ map _ h') : γ = δ := by
  refine hom_ext _ (pullback.hom_ext ?_ ?_)
  · simpa only [comp_whiskerRight, Category.assoc, map_ev] using
      congrArg (fun z ↦ z ▷ Δ[1] ≫ ev p) h₁
  · simpa only [comp_whiskerRight, Category.assoc, map_ev] using
      congrArg (fun z ↦ z ▷ Δ[1] ≫ ev p') h₂

/-- Two vertical paths over one family of the base are a vertical path of the product. -/
theorem exists_pair {q : pullback p p' ⟶ B} (h : pullback.fst p p' ≫ p = q)
    (h' : pullback.snd p p' ≫ p' = q) (γ : T ⟶ VerticalPath p) (γ' : T ⟶ VerticalPath p')
    (w : γ ≫ proj p = γ' ≫ proj p') :
    ∃ δ : T ⟶ VerticalPath q, δ ≫ map _ h = γ ∧ δ ≫ map _ h' = γ' := by
  let Φ : T ⊗ Δ[1] ⟶ pullback p p' := pullback.lift (γ ▷ Δ[1] ≫ ev p) (γ' ▷ Δ[1] ≫ ev p') (by
    rw [Category.assoc, Category.assoc, ev_comp, ev_comp, whiskerRight_fst_assoc,
      whiskerRight_fst_assoc, w])
  have hΦ : Φ ≫ q = fst _ _ ≫ γ ≫ proj p := by
    rw [← h, pullback.lift_fst_assoc, Category.assoc, ev_comp, whiskerRight_fst_assoc]
  refine ⟨curry q Φ hΦ, hom_ext _ ?_, hom_ext _ ?_⟩
  · rw [comp_whiskerRight, Category.assoc, map_ev, ← Category.assoc, whiskerRight_curry_ev,
      pullback.lift_fst]
  · rw [comp_whiskerRight, Category.assoc, map_ev, ← Category.assoc, whiskerRight_curry_ev,
      pullback.lift_snd]

end SSet.VerticalPath

namespace DerivedGeometry.Prestack

variable {k : Type u} [CommRing k] {X V W : Prestack k}

/-- **A point joined to an image is no datum**: the points of `X` over `g` with a point of `W`
joined to their image in `W` are trivially fibred over the points of `X` over `g`. -/
theorem exists_trivialFibration_graph (f : X ⟶ V) (h : X ⟶ W) (g : point k ⟶ V) :
    ∃ M : fibreProduct (prod.lift f h) (prod.lift (toPoint W ≫ g) (𝟙 W)) ⟶ fibreProduct f g,
      M ≫ fibreProduct.fst _ _ = fibreProduct.fst _ _ ∧
        (MorphismProperty.monomorphisms SSet.{u + 1}).rlp M.hom.left := by
  let r := prod.lift (toPoint W ≫ g) (𝟙 W)
  let p₁ := (prod.fst V W).hom
  let p₂ := (prod.snd V W).hom
  have f₁ : (prod.lift f h).hom.left ≫ p₁.left = f.hom.left := pullback.lift_fst _ _ _
  have f₂ : (prod.lift f h).hom.left ≫ p₂.left = h.hom.left := pullback.lift_snd _ _ _
  have r₁ : r.hom.left ≫ p₁.left = W.obj.hom ≫ g.hom.left := pullback.lift_fst _ _ _
  have r₂ : r.hom.left ≫ p₂.left = 𝟙 _ := pullback.lift_snd _ _ _
  obtain ⟨M, h₁, -, h₃⟩ := LanglandsTheory.Hecke.exists_fibreProduct_conj
    (f := prod.lift f h) (g := r) (f' := f) (g' := g) (𝟙 X) (toPoint W) (prod.fst V W)
    (ObjectProperty.hom_ext _ (Over.OverMorphism.ext ((Category.id_comp _).trans f₁.symm)))
    (ObjectProperty.hom_ext _ (Over.OverMorphism.ext r₁.symm))
  rw [Category.comp_id] at h₁
  refine ⟨M, h₁, ?_⟩
  have e₁ : M.hom.left ≫ (fibreProduct.fst f g).hom.left =
      (fibreProduct.fst (prod.lift f h) r).hom.left := fibreProduct.left_congr h₁
  have e₃ : M.hom.left ≫ fibreProduct.path f g =
      fibreProduct.path (prod.lift f h) r ≫ VerticalPath.map p₁.left (Over.w p₁) := by
    refine VerticalPath.hom_ext _ ?_
    rw [comp_whiskerRight, comp_whiskerRight, Category.assoc, Category.assoc, VerticalPath.map_ev]
    exact h₃.trans (Category.assoc _ _ _)
  intro S T i hi
  refine ⟨fun {top bot} cs => ?_⟩
  let x := bot ≫ (fibreProduct.fst f g).hom.left
  obtain ⟨β, β₁, β₂⟩ : ∃ β : T ⟶ VerticalPath W.obj.hom,
      i ≫ β = top ≫ fibreProduct.path (prod.lift f h) r ≫ VerticalPath.map p₂.left (Over.w p₂) ∧
        β ≫ VerticalPath.source W.obj.hom = x ≫ h.hom.left := by
    have := W.2.rlp_monomorphisms_source i hi
    have cs' : CommSq (top ≫ fibreProduct.path (prod.lift f h) r ≫ VerticalPath.map p₂.left
        (Over.w p₂)) i (VerticalPath.source W.obj.hom) (x ≫ h.hom.left) := ⟨by
      simp only [x, Category.assoc, VerticalPath.map_source, ← reassoc_of% cs.w, reassoc_of% e₁,
        reassoc_of% fibreProduct.path_source, f₂]⟩
    exact ⟨cs'.lift, cs'.fac_left, cs'.fac_right⟩
  have hx : x ≫ X.obj.hom = bot ≫ (fibreProduct f g).obj.hom := by
    rw [Category.assoc, Over.w (fibreProduct.fst f g).hom]
  have hβ : β ≫ VerticalPath.proj W.obj.hom = x ≫ X.obj.hom := by
    rw [← VerticalPath.source_comp, reassoc_of% β₂, Over.w h.hom]
  have hs : (fibreProduct.snd f g).hom.left = (fibreProduct f g).obj.hom :=
    (Category.comp_id _).symm.trans (Over.w (fibreProduct.snd f g).hom)
  have hg : (bot ≫ fibreProduct.path f g) ≫ VerticalPath.target V.obj.hom =
      (x ≫ X.obj.hom) ≫ g.hom.left := by
    rw [Category.assoc, fibreProduct.path_target]
    exact (Category.assoc _ _ _).symm.trans (congrArg (· ≫ g.hom.left)
      ((congrArg (bot ≫ ·) hs).trans hx.symm))
  obtain ⟨γ, hγ₁, hγ₂⟩ : ∃ γ : T ⟶ VerticalPath (prod V W).obj.hom,
      γ ≫ VerticalPath.map p₁.left (Over.w p₁) = bot ≫ fibreProduct.path f g ∧
        γ ≫ VerticalPath.map p₂.left (Over.w p₂) = β :=
    VerticalPath.exists_pair (Over.w p₁) (Over.w p₂) _ _ (by
      rw [hβ, ← VerticalPath.source_comp, Category.assoc, reassoc_of% fibreProduct.path_source,
        Over.w f.hom, Category.assoc])
  let y := β ≫ VerticalPath.target W.obj.hom
  have hy : x ≫ X.obj.hom = y ≫ W.obj.hom := by
    rw [← hβ, Category.assoc, VerticalPath.target_comp]
  have hγs : γ ≫ VerticalPath.source _ = x ≫ (prod.lift f h).hom.left := by
    refine pullback.hom_ext (f := V.obj.hom) (g := W.obj.hom) ?_ ?_
    · change _ ≫ p₁.left = _ ≫ p₁.left
      rw [Category.assoc, ← VerticalPath.map_source p₁.left (Over.w p₁), reassoc_of% hγ₁,
        fibreProduct.path_source, Category.assoc, f₁, Category.assoc]
    · change _ ≫ p₂.left = _ ≫ p₂.left
      rw [Category.assoc, ← VerticalPath.map_source p₂.left (Over.w p₂), reassoc_of% hγ₂, β₂, ← f₂]
      exact (Category.assoc _ _ _).symm
  have hγt : γ ≫ VerticalPath.target _ = y ≫ r.hom.left := by
    refine pullback.hom_ext (f := V.obj.hom) (g := W.obj.hom) ?_ ?_
    · change _ ≫ p₁.left = _ ≫ p₁.left
      rw [Category.assoc, ← VerticalPath.map_target p₁.left (Over.w p₁), reassoc_of% hγ₁]
      refine (Category.assoc _ _ _).symm.trans (hg.trans ((congrArg (· ≫ g.hom.left) hy).trans ?_))
      exact (Category.assoc _ _ _).trans ((congrArg (y ≫ ·) r₁).symm.trans
        (Category.assoc _ _ _).symm)
    · change _ ≫ p₂.left = _ ≫ p₂.left
      rw [Category.assoc, ← VerticalPath.map_target p₂.left (Over.w p₂), reassoc_of% hγ₂,
        Category.assoc, r₂, Category.comp_id]
  obtain ⟨φ, φ₁, φ₂, φ₃⟩ := fibreProduct.exists_liftLeft (prod.lift f h) r x y γ hy hγs hγt
  refine ⟨⟨⟨φ, fibreProduct.hom_ext_left ?_ ?_ ?_, fibreProduct.hom_ext_left ?_ ?_ ?_⟩⟩⟩
  · rw [Category.assoc, φ₁, ← e₁, reassoc_of% cs.w]
  · rw [Category.assoc, φ₂, reassoc_of% β₁, VerticalPath.map_target,
      reassoc_of% fibreProduct.path_target, r₂, Category.comp_id]
  · rw [Category.assoc, φ₃]
    refine VerticalPath.hom_ext_prod (h := Over.w p₁) (h' := Over.w p₂) ?_ ?_
    · refine (Category.assoc _ _ _).trans ((congrArg (i ≫ ·) hγ₁).trans ?_)
      rw [← reassoc_of% cs.w, e₃]
      exact (Category.assoc _ _ _).symm
    · exact (Category.assoc _ _ _).trans ((congrArg (i ≫ ·) hγ₂).trans
        (β₁.trans (Category.assoc _ _ _).symm))
  · rw [Category.assoc, e₁, φ₁]
  · have e : (φ ≫ M.hom.left) ≫ (fibreProduct f g).obj.hom =
        bot ≫ (fibreProduct f g).obj.hom := by
      rw [← hx, ← φ₁, Category.assoc, Category.assoc, Over.w M.hom,
        Over.w (fibreProduct.fst _ r).hom]
    exact (congrArg (_ ≫ ·) hs).trans (e.trans (congrArg (bot ≫ ·) hs).symm)
  · rw [Category.assoc, e₃, reassoc_of% φ₃, hγ₁]

/-- On a fibre product the images of the two points are joined by the path. -/
theorem fibreProduct.areNaturallyEquivalentOver {U : Prestack k} (f : X ⟶ V) (g : U ⟶ V) :
    AreNaturallyEquivalentOver V.proj (fibreProduct.fst f g ≫ f).hom.left
      (fibreProduct.snd f g ≫ g).hom.left := by
  have := animatedAlgebras.quasicategory k
  exact areNaturallyEquivalentOver_of_overHomotopy (T := (fibreProduct f g).obj) V.property
    (pathFibreProduct.homotopy f.hom g.hom) (pathFibreProduct.ι₀_homotopy _ _)
    (pathFibreProduct.ι₁_homotopy _ _) (fibreProduct.homotopy_proj f g)

/-- **Fibres of pairs with one image.**  If the points of `P` are the pairs of points of `G` with
one image under `q`, those with second point `p` are the points of `G` over the image of `p`. -/
theorem exists_isEquivalence_graph {K P G Q T : Prestack k} {q : G ⟶ Q} (κ : G ⟶ T)
    {e : P ⟶ fibreProduct q q} (he : IsEquivalence e.hom.left) {p : point k ⟶ G} {s : K ⟶ P}
    (hs : IsPullback s.hom.left (toPoint K).hom.left (e ≫ fibreProduct.snd q q).hom.left p.hom.left)
    (hP : leftFibrations (e ≫ fibreProduct.snd q q).hom.left) :
    ∃ t : K ⟶ fibreProduct (prod.lift q κ) (prod.lift (toPoint T ≫ p ≫ q) (𝟙 T)),
      IsEquivalence t.hom.left ∧ t ≫ fibreProduct.fst _ _ = s ≫ e ≫ fibreProduct.fst q q := by
  have := animatedAlgebras.quasicategory k
  have hq (Y : Prestack k) : Quasicategory Y.obj.left :=
    have := Y.property.innerFibration
    quasicategory_of_innerFibration Y.obj.hom
  have := hq G
  have hG := leftFibrations.isCoCartesianFibration (fibreProduct.leftFibrations_snd q q)
  obtain ⟨e', h₁, h₂⟩ := (he.isEquivalenceOver (leftFibrations.isCoCartesianFibration hP) hG
    rfl).exists_baseChange (leftFibrations.isCoCartesianFibration hP) hG hs
    (fibreProduct.isPullback_mapRight_snd q q p)
  obtain ⟨M, hM, hM'⟩ := exists_trivialFibration_graph q κ (p ≫ q)
  obtain ⟨t₀, ht₀⟩ : ∃ t₀, t₀ ≫ M.hom.left = e' := by
    have := hM' (initial.to K.obj.left) (MorphismProperty.monomorphisms.infer_property _)
    have cs : CommSq (initial.to _) (initial.to K.obj.left) M.hom.left e' :=
      ⟨initial.hom_ext _ _⟩
    exact ⟨cs.lift, cs.fac_right⟩
  have ht : t₀ ≫ (fibreProduct (prod.lift q κ) (prod.lift (toPoint T ≫ p ≫ q) (𝟙 T))).obj.hom =
      K.obj.hom := by
    rw [← Over.w M.hom, reassoc_of% ht₀, ← Over.w (fibreProduct.snd q (p ≫ q)).hom]
    exact (congrArg (e' ≫ ·) (Category.comp_id _)).trans h₂.1
  have := hq K
  have := hq (fibreProduct q (p ≫ q))
  have := hq (fibreProduct (prod.lift q κ) (prod.lift (toPoint T ≫ p ≫ q) (𝟙 T)))
  refine ⟨ObjectProperty.homMk (Over.homMk t₀ ht), IsEquivalence.of_comp_right
    (isEquivalence_of_trivialFibration M.hom.left fun _ ↦
      hM' _ (MorphismProperty.monomorphisms.infer_property _)) (ht₀.symm ▸ h₂.isEquivalence),
    ObjectProperty.hom_ext _ (Over.OverMorphism.ext ?_)⟩
  have h₃ : (fibreProduct.mapRight q p rfl).hom.left ≫ (fibreProduct.fst q q).hom.left =
      (fibreProduct.fst q (p ≫ q)).hom.left :=
    fibreProduct.left_congr (fibreProduct.mapRight_fst p rfl)
  change t₀ ≫ (fibreProduct.fst _ _).hom.left = s.hom.left ≫ e.hom.left ≫ _
  rw [← fibreProduct.left_congr hM, ← reassoc_of% h₁]
  exact (Category.assoc _ _ _).symm.trans
    ((congrArg (· ≫ _) ht₀).trans (congrArg (e' ≫ ·) h₃.symm))

end DerivedGeometry.Prestack
