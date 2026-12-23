import Canon.Lemmas.DerivedGeometry.PullbackOfEquivalence
import Canon.Lemmas.InfinityCat.PathFibreProduct.Invariance
import Canon.Lemmas.IntegralTransform.Surface.Proofs.MappingLoops
import Canon.Lemmas.LanglandsStatement.LocalSystems.NilpTorusSupport
import Canon.Lemmas.SatakeTheory.Existence.Middle.FibreProductCube

/-!
# Fibre products by paths of equivalent cospans

Two cospans of prestacks whose corners are pointwise equivalent, compatibly up to homotopy, have
pointwise equivalent fibre products by paths, strictly over the outer corners.  Pointwise
equivalent prestacks have pointwise equivalent local systems.

## Main results

* `DerivedGeometry.Prestack.exists_isPointwiseEquivalence_fibreProduct`: equivalent cospans.
* `MainEquivalence.isPointwiseEquivalence_localSystemsMap`: local systems.
-/

universe u

open CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory Simplicial SSet
  AlgebraicGeometry
open InfinityCat (AreNaturallyEquivalentOver pathFibreProduct)

noncomputable section

namespace DerivedGeometry.Prestack

variable {k : Type u} [CommRing k] {X U V X' U' V' : Prestack k} {f : X ⟶ V} {g : U ⟶ V}
  {f' : X' ⟶ V'} {g' : U' ⟶ V'} {a : X ⟶ X'} {b : U ⟶ U'} {c : V ⟶ V'}

/-- A map of cospans by pointwise equivalences gives one of fibre products by paths. -/
theorem exists_isPointwiseEquivalence_of_comm (ha : IsPointwiseEquivalence a)
    (hb : IsPointwiseEquivalence b) (hc : IsPointwiseEquivalence c) (h₁ : f ≫ c = a ≫ f')
    (h₂ : g ≫ c = b ≫ g') :
    ∃ θ : fibreProduct f g ⟶ fibreProduct f' g', IsPointwiseEquivalence θ ∧
      θ ≫ fibreProduct.fst f' g' = fibreProduct.fst f g ≫ a ∧
      θ ≫ fibreProduct.snd f' g' = fibreProduct.snd f g ≫ b ∧
      θ.hom.left ≫ fibreProduct.path f' g' =
        fibreProduct.path f g ≫ VerticalPath.map c.hom.left (Over.w c.hom) := by
  have e₁ : f.hom ≫ c.hom = a.hom ≫ f'.hom := congrArg (·.hom) h₁
  have e₂ : g.hom ≫ c.hom = b.hom ≫ g'.hom := congrArg (·.hom) h₂
  refine ⟨ObjectProperty.homMk (pathFibreProduct.mapTerms a.hom b.hom c.hom e₁ e₂), fun A =>
    pathFibreProduct.isWeakEquivalence_mapTerms_fibre X.2 U.2 V.2 X'.2 U'.2 V'.2 _ _ _ e₁ e₂ A
      (ha A) (hb A) (hc A),
    ObjectProperty.hom_ext _ (pathFibreProduct.mapTerms_fst a.hom b.hom c.hom e₁ e₂),
    ObjectProperty.hom_ext _ (pathFibreProduct.mapTerms_snd a.hom b.hom c.hom e₁ e₂),
    VerticalPath.hom_ext _ ?_⟩
  rw [comp_whiskerRight_assoc, comp_whiskerRight_assoc, VerticalPath.map_ev]
  exact (pathFibreProduct.mapTerms_homotopy a.hom b.hom c.hom e₁ e₂).trans (Category.assoc _ _ _)

/-- **Equivalent cospans have equivalent fibre products by paths**, strictly over the outer
corners. -/
theorem exists_isPointwiseEquivalence_fibreProduct (ha : IsPointwiseEquivalence a)
    (hb : IsPointwiseEquivalence b) (hc : IsPointwiseEquivalence c)
    (h₁ : AreNaturallyEquivalentOver V'.proj (Hom.points (f ≫ c)) (Hom.points (a ≫ f')))
    (h₂ : AreNaturallyEquivalentOver V'.proj (Hom.points (g ≫ c)) (Hom.points (b ≫ g'))) :
    ∃ θ : fibreProduct f g ⟶ fibreProduct f' g', IsPointwiseEquivalence θ ∧
      θ ≫ fibreProduct.fst f' g' = fibreProduct.fst f g ≫ a ∧
      θ ≫ fibreProduct.snd f' g' = fibreProduct.snd f g ≫ b := by
  -- the two homotopies are maps to the paths of `V'`
  let P : Prestack k := ⟨Over.mk (VerticalPath.proj V'.obj.hom), by
    change leftFibrations (VerticalPath.proj V'.obj.hom)
    rw [← VerticalPath.source_comp]
    exact leftHornInclusions.rlp.comp_mem _ _
      (leftFibrations.of_rlp_monomorphisms V'.2.rlp_monomorphisms_source) V'.2⟩
  let s : P ⟶ V' := ObjectProperty.homMk
    (Over.homMk (VerticalPath.source V'.obj.hom) (VerticalPath.source_comp V'.obj.hom))
  let t : P ⟶ V' := ObjectProperty.homMk
    (Over.homMk (VerticalPath.target V'.obj.hom) (VerticalPath.target_comp V'.obj.hom))
  have hs : (MorphismProperty.monomorphisms SSet.{u + 1}).rlp (Hom.points s) :=
    V'.2.rlp_monomorphisms_source
  have ht : (MorphismProperty.monomorphisms SSet.{u + 1}).rlp (Hom.points t) :=
    V'.2.rlp_monomorphisms_target
  have key : ∀ {Y : Prestack k} {m n : Y ⟶ V'},
      AreNaturallyEquivalentOver V'.proj (Hom.points m) (Hom.points n) →
        ∃ p : Y ⟶ P, p ≫ s = m ∧ p ≫ t = n := by
    rintro Y m n ⟨-, H, H₀, H₁, hH, -⟩
    have hH' : H ≫ V'.obj.hom = fst _ _ ≫ Y.proj :=
      hH.trans (congrArg (fst _ _ ≫ ·) (Hom.points_proj m))
    have h₀ : VerticalPath.curry V'.obj.hom H hH' ≫ VerticalPath.source V'.obj.hom =
        Hom.points m := by
      rw [VerticalPath.comp_source, VerticalPath.whiskerRight_curry_ev, H₀]
    exact ⟨ObjectProperty.homMk (Over.homMk (VerticalPath.curry V'.obj.hom H hH') (by
        change _ ≫ VerticalPath.proj V'.obj.hom = _
        rw [← VerticalPath.source_comp, reassoc_of% h₀]
        exact Hom.points_proj m)),
      ObjectProperty.hom_ext _ (Over.OverMorphism.ext h₀),
      ObjectProperty.hom_ext _ (Over.OverMorphism.ext (by
        change VerticalPath.curry V'.obj.hom H hH' ≫ VerticalPath.target V'.obj.hom = _
        rw [VerticalPath.comp_target, VerticalPath.whiskerRight_curry_ev, H₁]))⟩
  obtain ⟨p, hp₁, hp₂⟩ := key h₁
  obtain ⟨q, hq₁, hq₂⟩ := key h₂
  -- the fibre product by paths of the homotopies is equivalent to both
  obtain ⟨α, hα, hα₁, hα₂, hα₃⟩ := exists_isPointwiseEquivalence_of_comm (f := f) (g := g)
    (isPointwiseEquivalence_id X) (isPointwiseEquivalence_id U) hc
    (Category.id_comp _).symm (Category.id_comp _).symm
  obtain ⟨β, hβ, hβ₁, hβ₂, hβ₃⟩ := exists_isPointwiseEquivalence_of_comm (f := p) (g := q)
    (f' := f ≫ c) (g' := g ≫ c)
    (isPointwiseEquivalence_id X) (isPointwiseEquivalence_id U) (isPointwiseEquivalence_of_rlp hs)
    (hp₁.trans (Category.id_comp _).symm) (hq₁.trans (Category.id_comp _).symm)
  obtain ⟨γ, hγ, hγ₁, hγ₂, -⟩ := exists_isPointwiseEquivalence_of_comm ha hb
    (isPointwiseEquivalence_of_rlp ht) hp₂ hq₂
  obtain ⟨σ, e₁, e₂, hσ⟩ : ∃ σ : fibreProduct f g ⟶ fibreProduct p q,
      σ ≫ fibreProduct.fst p q = fibreProduct.fst f g ∧
        σ ≫ fibreProduct.snd p q = fibreProduct.snd f g ∧ σ ≫ β = α := by
    let x := (fibreProduct.fst f g).hom.left ≫ p.hom.left
    let y := (fibreProduct.snd f g).hom.left ≫ q.hom.left
    have hp : p.hom.left ≫ VerticalPath.source V'.obj.hom = f.hom.left ≫ c.hom.left :=
      fibreProduct.left_congr hp₁
    have hq : q.hom.left ≫ VerticalPath.source V'.obj.hom = g.hom.left ≫ c.hom.left :=
      fibreProduct.left_congr hq₁
    have hxy : x ≫ P.obj.hom = y ≫ P.obj.hom := by
      rw [Category.assoc, Category.assoc, Over.w p.hom, Over.w q.hom,
        Over.w (fibreProduct.fst f g).hom, Over.w (fibreProduct.snd f g).hom]
    obtain ⟨L, -, hL⟩ := InfinityCat.exists_lift_of_rlp_mono
      (VerticalPath.rlp_monomorphisms_map_ends s.hom.left (Over.w s.hom) P.2 V'.2 hs)
      (⊥ : (fibreProduct f g).obj.left.Subcomplex).ι (Subcomplex.isInitialBot.to _)
      (pullback.lift (fibreProduct.path f g ≫ VerticalPath.map c.hom.left (Over.w c.hom))
        (pullback.lift x y hxy) (by
          apply pullback.hom_ext
          · rw [Category.assoc, Category.assoc, Category.assoc, VerticalPath.ends_fst,
              VerticalPath.map_source, VerticalPath.endsMap_fst, pullback.lift_fst_assoc,
              reassoc_of% fibreProduct.path_source f g, ← hp]
            exact (Category.assoc _ _ _).symm
          · rw [Category.assoc, Category.assoc, Category.assoc, VerticalPath.ends_snd,
              VerticalPath.map_target, VerticalPath.endsMap_snd, pullback.lift_snd_assoc,
              reassoc_of% fibreProduct.path_target f g, ← hq]
            exact (Category.assoc _ _ _).symm)) (Subcomplex.isInitialBot.hom_ext _ _)
    have hL₁ : L ≫ VerticalPath.map s.hom.left (Over.w s.hom) =
        fibreProduct.path f g ≫ VerticalPath.map c.hom.left (Over.w c.hom) := by
      simpa only [Category.assoc, pullback.lift_fst] using hL =≫ pullback.fst _ _
    have hL₂ : L ≫ VerticalPath.ends P.obj.hom = pullback.lift x y hxy := by
      simpa only [Category.assoc, pullback.lift_snd] using hL =≫ pullback.snd _ _
    obtain ⟨σ, σ₁, σ₂, σ₃⟩ := fibreProduct.exists_liftLeft p q (fibreProduct.fst f g).hom.left
      (fibreProduct.snd f g).hom.left L
      ((Over.w (fibreProduct.fst f g).hom).trans (Over.w (fibreProduct.snd f g).hom).symm)
      (by rw [← VerticalPath.ends_fst, reassoc_of% hL₂, pullback.lift_fst])
      (by rw [← VerticalPath.ends_snd, reassoc_of% hL₂, pullback.lift_snd])
    let τ : fibreProduct f g ⟶ fibreProduct p q := ObjectProperty.homMk (Over.homMk σ (by
      rw [← Over.w (fibreProduct.fst p q).hom, reassoc_of% σ₁, Over.w]))
    have τ₁ : τ ≫ fibreProduct.fst p q = fibreProduct.fst f g :=
      ObjectProperty.hom_ext _ (Over.OverMorphism.ext σ₁)
    have τ₂ : τ ≫ fibreProduct.snd p q = fibreProduct.snd f g :=
      ObjectProperty.hom_ext _ (Over.OverMorphism.ext σ₂)
    refine ⟨τ, τ₁, τ₂, fibreProduct.hom_ext ?_ ?_ ?_⟩
    · rw [Category.assoc, hβ₁, reassoc_of% τ₁, hα₁]
    · rw [Category.assoc, hβ₂, reassoc_of% τ₂, hα₂]
    · rw [hα₃, ← hL₁, ← σ₃, Category.assoc, ← hβ₃]
      exact Category.assoc _ _ _
  exact ⟨σ ≫ γ, (hβ.of_comp_right (hσ ▸ hα)).comp hγ,
    by rw [Category.assoc, hγ₁, reassoc_of% e₁], by rw [Category.assoc, hγ₂, reassoc_of% e₂]⟩

end DerivedGeometry.Prestack

namespace MainEquivalence

open DerivedGeometry DerivedGeometry.Prestack LanglandsStatement

variable {k : Type u} [Field k] {X : Over (Spec (CommRingCat.of k))}

/-- A pointwise equivalence of the values gives one of local systems. -/
theorem isPointwiseEquivalence_localSystemsMap {Z Y : Prestack k} {c : Z ⟶ Y}
    (hc : IsPointwiseEquivalence c) : IsPointwiseEquivalence (localSystemsMap X c) := by
  have := animatedAlgebras.quasicategory k
  obtain ⟨-, g, hg, h₁, h₂⟩ := InfinityCat.isEquivalenceOver_of_isWeakEquivalence_fibres Z.property
    Y.property c.hom hc
  exact isWeakEquivalence_fibre_of_isEquivalence _ (isEquivalence_localSystemsMap X
    (g := ObjectProperty.homMk (Over.homMk g hg))
    (InfinityCat.CatTransfer.areNaturallyEquivalentOver_symm
      (leftFibrations.isCoCartesianFibration Z.property) h₁) h₂)

end MainEquivalence

end
