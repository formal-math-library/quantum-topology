import Canon.Lemmas.DerivedGeometry.UnderlyingScheme.DiscreteEdges
import Canon.Lemmas.SatakeTheory.RankOne.DerivedGeometry.DeRhamLine.ReductionClass
import Canon.Lemmas.SatakeTheory.RankOne.DerivedGeometry.SmoothCrystals.Points.ReductionPoints
import Canon.Lemmas.SatakeTheory.RankOne.DerivedGeometry.SmoothCrystals.QCohComparison.LiftedPoints

/-!
# The map to the reduced components at discrete algebras

Two natural quotients by nilradicals agree: at `k[X]` they differ by an automorphism commuting
with all endomorphisms.  So at a discrete algebra the natural map `A → (π₀ A)_red` of animated
algebras is, up to homotopy and after passing to the resolution, the quotient by the nilradical.

## Main results

* `DerivedGeometry.natTrans_eq_of_ker_eq_nilradical`: uniqueness.
* `DerivedGeometry.nonempty_compStruct_toReduction`: the map at discrete algebras.
-/

universe u

open CategoryTheory Simplicial MonoidalCategory CartesianMonoidalCategory Opposite SSet InfinityCat

noncomputable section

namespace SatakeTheory.RankOne.DerivedGeometry

open _root_.DerivedGeometry

/-- A natural transformation out of the identity of algebras with all its maps quotients by
nilradicals is determined by its target functor. -/
theorem natTrans_eq_of_ker_eq_nilradical {k : Type u} [Field k] [Infinite k]
    {R : CommAlgCat.{u} k ⥤ CommAlgCat.{u} k} {α β : 𝟭 (CommAlgCat.{u} k) ⟶ R}
    (hα : ∀ A, Function.Surjective (α.app A).hom ∧ RingHom.ker (α.app A).hom = nilradical A)
    (hβ : ∀ A, Function.Surjective (β.app A).hom ∧ RingHom.ker (β.app A).hom = nilradical A) :
    α = β := by
  let U := CommAlgCat.of k (Polynomial k)
  have hU : ∀ {γ : 𝟭 (CommAlgCat.{u} k) ⟶ R}, (∀ A, Function.Surjective (γ.app A).hom ∧
      RingHom.ker (γ.app A).hom = nilradical A) → IsIso (γ.app U) := fun {γ} hγ => by
    have h := (hγ U).2
    rw [nilradical_eq_zero, Ideal.zero_eq_bot] at h
    exact (ConcreteCategory.isIso_iff_bijective _).2
      ⟨(RingHom.injective_iff_ker_eq_bot _).2 h, (hγ U).1⟩
  have := hU hα
  have := hU hβ
  have hσ : α.app U ≫ inv (β.app U) = 𝟙 U := eq_id_of_forall_comm (Iso.refl _) _ fun f => by
    have h₁ := α.naturality f
    have h₂ := β.naturality f
    simp only [Functor.id_map] at h₁ h₂
    rw [reassoc_of% h₁, Category.assoc]
    congr 1
    rw [IsIso.comp_inv_eq, Category.assoc, h₂, IsIso.inv_hom_id_assoc]
  have e : α.app U = β.app U := by
    rw [IsIso.comp_inv_eq] at hσ
    exact hσ.trans (Category.id_comp _)
  refine NatTrans.ext (funext fun A => CommAlgCat.hom_ext (AlgHom.ext fun a => ?_))
  let f : U ⟶ A := CommAlgCat.ofHom (Polynomial.aeval a)
  have hX : f.hom (Polynomial.X : Polynomial k) = a := Polynomial.aeval_X a
  have h₁ := congr(($(α.naturality f)).hom (Polynomial.X : Polynomial k))
  have h₂ := congr(($(β.naturality f)).hom (Polynomial.X : Polynomial k))
  change (α.app A).hom (f.hom Polynomial.X) = (R.map f).hom ((α.app U).hom Polynomial.X) at h₁
  change (β.app A).hom (f.hom Polynomial.X) = (R.map f).hom ((β.app U).hom Polynomial.X) at h₂
  rw [hX] at h₁ h₂
  rw [h₁, h₂, e]

/-- The component edge of a homotopy followed by a map to a nerve. -/
theorem componentEdge_comp_edge {K B : SSet.{u + 1}} {D : Type (u + 1)} [Category.{u} D]
    (h : K ⊗ Δ[1] ⟶ B) (p : B ⟶ nerve D) {q₀ q₁ : K ⟶ nerve D} (h₀ : ι₀ ≫ h ≫ p = q₀)
    (h₁ : ι₁ ≫ h ≫ p = q₁) (a : K _⦋0⦌) :
    (InfinityCat.componentEdge (h ≫ p) h₀ h₁ a).edge =
      p.app _ (SSet.yonedaEquiv (lift (SSet.const a) (𝟙 Δ[1]) ≫ h)) := by
  refine (component_eq_app_σ (h ≫ p) a).symm.trans ?_
  rw [← Category.assoc, SSet.yonedaEquiv_comp]

/-- The component edge of a homotopy of a map, followed by a map to a nerve. -/
theorem componentEdge_whiskerRight_edge {K A B : SSet.{u + 1}} {D : Type (u + 1)} [Category.{u} D]
    (f : K ⟶ A) (h : A ⊗ Δ[1] ⟶ B) (p : B ⟶ nerve D) {q₀ q₁ : K ⟶ nerve D}
    (h₀ : ι₀ ≫ f ▷ Δ[1] ≫ h ≫ p = q₀) (h₁ : ι₁ ≫ f ▷ Δ[1] ≫ h ≫ p = q₁) (a : K _⦋0⦌) :
    (InfinityCat.componentEdge (f ▷ Δ[1] ≫ h ≫ p) h₀ h₁ a).edge =
      p.app _ (SSet.yonedaEquiv (lift (SSet.const (f.app _ a)) (𝟙 Δ[1]) ≫ h)) := by
  refine (component_eq_app_σ (f ▷ Δ[1] ≫ h ≫ p) a).symm.trans ?_
  rw [lift_whiskerRight_assoc, SSet.const_comp, ← Category.assoc, SSet.yonedaEquiv_comp]

variable {k : Type u} [Field k] [CharZero k]

variable (k) in
/-- The quotient by the nilradical, read in the reduced components of the resolution. -/
def toResolvedReduction : 𝟭 (CommAlgCat.{u} k) ⟶ resolvedReduction k :=
  CommAlgCat.toReduction.{u} k ≫ (resolvedReductionIso k).inv

variable (k) in
/-- On nerves the components of the resolutions are a functor. -/
theorem resolvedPoints_piZero :
    (resolvedPoints k ≫ toAnimated k) ≫ animatedAlgebras.piZero k =
      nerveMap (resolvedSemifree k ⋙ RanContractible.semifreePiZero k) := by
  have h₁ : ∀ {A B C D E : SSet.{u + 1}} (a : A ⟶ B) (b : B ⟶ C) (c : C ⟶ D) (d : D ⟶ E),
      ((a ≫ b) ≫ c) ≫ d = a ≫ b ≫ c ≫ d := fun a b c d => by simp only [Category.assoc]
  have h₂ : ∀ {A B C : Type (u + 1)} [Category.{u} A] [Category.{u} B] [Category.{u} C]
      (F : A ⥤ B) (G : B ⥤ C), nerveMap F ≫ nerveMap G = nerveMap (F ⋙ G) := fun _ _ => rfl
  exact (h₁ (nerveMap (resolvedSemifree k)) (CoherentNerve.ofNerve (semifreeAlgebras k).Obj)
    (toAnimated k) (animatedAlgebras.piZero k)).trans
      ((congrArg (nerveMap (resolvedSemifree k) ≫ ·) (RanContractible.ofNerve_piZero k)).trans
        (h₂ _ _))

variable (k) in
/-- On nerves the reduced components of the resolutions, as discrete algebras. -/
theorem resolvedPoints_reducedPoints :
    (resolvedPoints k ≫ toAnimated k) ≫ animatedAlgebras.reducedPoints k =
      nerveMap (resolvedReduction k) ≫ animatedAlgebras.ofAlgebraFunctor k := by
  calc _ = ((resolvedPoints k ≫ toAnimated k) ≫ animatedAlgebras.piZero k) ≫
        nerveMap (CommAlgCat.nilradicalReduction k) ≫ animatedAlgebras.ofAlgebraFunctor k := by
        simp only [animatedAlgebras.reducedPoints, animatedAlgebras.reducedPiZero, Category.assoc]
    _ = (nerveMap (resolvedSemifree k ⋙ RanContractible.semifreePiZero k) ≫
        nerveMap (CommAlgCat.nilradicalReduction k)) ≫ animatedAlgebras.ofAlgebraFunctor k := by
        rw [resolvedPoints_piZero, Category.assoc]
    _ = nerveMap ((resolvedSemifree k ⋙ RanContractible.semifreePiZero k) ⋙
        CommAlgCat.nilradicalReduction k) ≫ animatedAlgebras.ofAlgebraFunctor k := rfl
    _ = _ := congrArg (fun F => nerveMap F ≫ animatedAlgebras.ofAlgebraFunctor k)
        (Functor.assoc (resolvedSemifree k) (RanContractible.semifreePiZero k)
          (CommAlgCat.nilradicalReduction k))

variable (D : DiscreteHomotopy k) {θ : animatedAlgebras k ⊗ Δ[1] ⟶ animatedAlgebras k}
  (hθ : animatedAlgebras.IsReductionTransformation k θ)
  {Φ : CommAlgCat.{u} k ⥤ CommAlgCat.{u} k}
  (hΦ : animatedAlgebras.ofAlgebraFunctor k ≫ animatedAlgebras.piZero k = nerveMap Φ)

include hΦ in
/-- The discrete homotopy starts at the components of the discrete algebras. -/
theorem discreteHomotopy_piZero₀ :
    ι₀ ≫ D.hom ≫ animatedAlgebras.piZero k = nerveMap Φ := by
  rw [← Category.assoc, D.ι₀_hom]
  exact hΦ

/-- The discrete homotopy ends at the components of the resolutions. -/
theorem discreteHomotopy_piZero₁ :
    ι₁ ≫ D.hom ≫ animatedAlgebras.piZero k =
      nerveMap (resolvedSemifree k ⋙ RanContractible.semifreePiZero k) := by
  rw [← Category.assoc, D.ι₁_hom]
  exact resolvedPoints_piZero k

include hθ in
/-- The reduction transformation at resolutions starts at their components. -/
theorem reductionHomotopy_piZero₀ :
    ι₀ ≫ (resolvedPoints k ≫ toAnimated k) ▷ Δ[1] ≫ θ ≫ animatedAlgebras.piZero k =
      nerveMap (resolvedSemifree k ⋙ RanContractible.semifreePiZero k) := by
  rw [ι₀_comp_assoc, ← Category.assoc ι₀ θ, hθ.1, Category.id_comp]
  exact resolvedPoints_piZero k

include hθ hΦ in
/-- The reduction transformation at resolutions ends at their reduced components. -/
theorem reductionHomotopy_piZero₁ :
    ι₁ ≫ (resolvedPoints k ≫ toAnimated k) ▷ Δ[1] ≫ θ ≫ animatedAlgebras.piZero k =
      nerveMap (resolvedReduction k ⋙ Φ) := by
  rw [ι₁_comp_assoc, ← Category.assoc ι₁ θ, hθ.2.1, ← Category.assoc,
    resolvedPoints_reducedPoints, Category.assoc, hΦ]
  rfl

/-- The composite of the discrete homotopy and the reduction transformation on components. -/
theorem piZero_composite_eq (ε : Φ ≅ 𝟭 _) (A : CommAlgCat.{u} k) :
    (homotopyTransformation _ (discreteHomotopy_piZero₀ D hΦ) (discreteHomotopy_piZero₁ D)).app A ≫
      (homotopyTransformation _ (reductionHomotopy_piZero₀ hθ)
        (reductionHomotopy_piZero₁ hθ hΦ)).app A =
      Φ.map ((toResolvedReduction k).app A) := by
  let α := homotopyTransformation _ (discreteHomotopy_piZero₀ D hΦ) (discreteHomotopy_piZero₁ D)
  let β := homotopyTransformation _ (reductionHomotopy_piZero₀ hθ)
    (reductionHomotopy_piZero₁ hθ hΦ)
  let p := animatedAlgebras.piZero k
  have hα : ∀ B, IsIso (α.app B) := fun B => isIso_homEquiv_of_isInvertibleEdge
    (isInvertibleEdge_of_edge_eq (f := (Edge.mk' _).map p)
      (componentEdge_comp_edge D.hom p _ _ (nerveEquiv.symm B)).symm
      ((D.invertible (nerveEquiv.symm B)).map p))
  have hβ : ∀ B, Function.Surjective (β.app B).hom ∧ RingHom.ker (β.app B).hom =
      nilradical ((resolvedSemifree k ⋙ RanContractible.semifreePiZero k).obj B) := fun B => by
    refine surjective_and_ker_eq_nilradical_homEquiv
      (e := InfinityCat.componentEdge _ (reductionHomotopy_piZero₀ hθ)
        (reductionHomotopy_piZero₁ hθ hΦ)
        (nerveEquiv.symm B)) ?_
    have key : ∀ x y : ComposableArrows (CommAlgCat.{u} k) 1, x = y →
        Function.Surjective y.hom.hom ∧ RingHom.ker y.hom.hom = nilradical y.left →
        Function.Surjective x.hom.hom ∧ RingHom.ker x.hom.hom = nilradical x.left := by
      rintro _ _ rfl h
      exact h
    exact key _ _ (componentEdge_whiskerRight_edge _ θ _ _ _ _) (hθ.2.2 _)
  let γ : 𝟭 (CommAlgCat.{u} k) ⟶ resolvedReduction k :=
    { app := fun B => ε.inv.app B ≫ α.app B ≫ β.app B ≫ ε.hom.app ((resolvedReduction k).obj B)
      naturality := fun B B' f => by
        simp only [Functor.id_map]
        have hε := ε.inv.naturality f
        simp only [Functor.id_map] at hε
        rw [reassoc_of% hε, reassoc_of% (α.naturality f),
          reassoc_of% (β.naturality f), ε.hom.naturality]
        simp only [Category.assoc, Functor.id_map] }
  have hγ : γ = toResolvedReduction k := by
    refine natTrans_eq_of_ker_eq_nilradical (fun B => ?_) fun B => ?_
    · have := hα B
      exact surjective_and_ker_eq_nilradical_conj ((ε.app B).symm ≪≫ asIso (α.app B))
        (ε.app ((resolvedReduction k).obj B)) (hβ B) (Category.assoc _ _ _).symm
    · exact surjective_and_ker_eq_nilradical_conj (Iso.refl _)
        ((resolvedReductionIso k).app B).symm
        (f := (CommAlgCat.toReduction.{u} k).app B)
        ⟨Ideal.Quotient.mkₐ_surjective k (nilradical (B : Type u)),
          Ideal.Quotient.mkₐ_ker k (nilradical (B : Type u))⟩ (Category.id_comp _).symm
  change α.app A ≫ β.app A = _
  rw [← cancel_mono (ε.hom.app ((resolvedReduction k).obj A)), ε.hom.naturality, ← hγ]
  simp [γ]

/-- A map of algebras whose discrete edge is the composite of the two homotopies is the quotient
by the nilradical on components. -/
theorem piZero_map_eq_of_compStruct (A : CommAlgCat.{u} k) (f : A ⟶ (resolvedReduction k).obj A)
    {hA}
    (s : Edge.CompStruct (MapEdge.component D.hom D.ι₀_hom D.ι₁_hom (nerveEquiv.symm A))
      ((MapEdge.component θ hθ.1 hθ.2.1
        ((resolvedPoints k ≫ toAnimated k).app (op ⦋0⦌) (nerveEquiv.symm A))).ofEq rfl hA)
      ((nerve.edgeMk f).map (animatedAlgebras.ofAlgebraFunctor k))) :
    Φ.map f = (homotopyTransformation _ (discreteHomotopy_piZero₀ D hΦ)
        (discreteHomotopy_piZero₁ D)).app A ≫
      (homotopyTransformation _ (reductionHomotopy_piZero₀ hθ)
        (reductionHomotopy_piZero₁ hθ hΦ)).app A := by
  have he : ∀ {X Y Z : SSet.{u + 1}} {F : X ⟶ Y} {p : Y ⟶ Z} {G : X ⟶ Z} (_ : F ≫ p = G)
      {x y : X _⦋0⦌} (e : Edge x y), ((e.map F).map p).edge = (e.map G).edge := by
    rintro _ _ _ _ _ _ rfl _ _ _
    rfl
  let p := animatedAlgebras.piZero k
  let c : Edge ((nerveMap Φ).app (op ⦋0⦌) (nerveEquiv.symm A))
      ((nerveMap (resolvedReduction k ⋙ Φ)).app (op ⦋0⦌) (nerveEquiv.symm A)) :=
    ((nerve.edgeMk f).map (nerveMap Φ)).ofEq rfl (ComposableArrows.ext₀ rfl)
  have s' : Edge.CompStruct
      (InfinityCat.componentEdge (D.hom ≫ p) (discreteHomotopy_piZero₀ D hΦ)
        (discreteHomotopy_piZero₁ D)
        (nerveEquiv.symm A))
      (InfinityCat.componentEdge ((resolvedPoints k ≫ toAnimated k) ▷ Δ[1] ≫ θ ≫ p)
        (reductionHomotopy_piZero₀ hθ) (reductionHomotopy_piZero₁ hθ hΦ) (nerveEquiv.symm A)) c :=
    (s.map p).ofEq (componentEdge_comp_edge D.hom p _ _ _).symm
      (componentEdge_whiskerRight_edge _ θ p _ _ _).symm
      (he hΦ (nerve.edgeMk f))
  exact (nerve.homEquiv_edgeMk_map_nerveMap f Φ).symm.trans (nerve.homEquiv_comp s').symm

omit hΦ in
/-- **At a discrete algebra the map to the reduced components is the quotient by the
nilradical**, up to homotopy. -/
theorem nonempty_compStruct_toReduction (A : CommAlgCat.{u} k)
    (hA : (animatedAlgebras.reducedPoints k).app (op ⦋0⦌)
          ((resolvedPoints k ≫ toAnimated k).app (op ⦋0⦌) (nerveEquiv.symm A)) =
        (animatedAlgebras.ofAlgebraFunctor k).app (op ⦋0⦌)
          (nerveEquiv.symm ((resolvedReduction k).obj A))) :
    Nonempty (Edge.CompStruct (MapEdge.component D.hom D.ι₀_hom D.ι₁_hom (nerveEquiv.symm A))
      ((MapEdge.component θ hθ.1 hθ.2.1
        ((resolvedPoints k ≫ toAnimated k).app (op ⦋0⦌) (nerveEquiv.symm A))).ofEq rfl hA)
      ((nerve.edgeMk ((toResolvedReduction k).app A)).map
        (animatedAlgebras.ofAlgebraFunctor k))) := by
  have := animatedAlgebras.quasicategory k
  obtain ⟨Φ, ⟨ε⟩, hΦ⟩ := exists_functor_ofAlgebraFunctor_piZero k
  have : Φ.Faithful := Functor.Faithful.of_iso ε.symm
  let p := animatedAlgebras.piZero k
  obtain ⟨c, hc⟩ := TwoCells.exists_homMk_eq
    (Truncated.HomotopyCategory.homMk (V := (truncation 2).obj (animatedAlgebras k))
        (MapEdge.component D.hom D.ι₀_hom D.ι₁_hom (nerveEquiv.symm A)).toTruncated ≫
      Truncated.HomotopyCategory.homMk (V := (truncation 2).obj (animatedAlgebras k))
        ((MapEdge.component θ hθ.1 hθ.2.1
          ((resolvedPoints k ≫ toAnimated k).app (op ⦋0⦌) (nerveEquiv.symm A))).ofEq
            rfl hA).toTruncated)
  obtain ⟨g, hg⟩ := exists_edge_ofAlgebraFunctor_homMk_eq c
  obtain ⟨s⟩ := (TwoCells.nonempty_compStruct_iff _ _
    (g.map (animatedAlgebras.ofAlgebraFunctor k))).2 (hc.symm.trans hg.symm)
  obtain ⟨f, rfl⟩ := nerve.edgeMk_surjective g
  suffices hfA : f = (toResolvedReduction k).app A by
    subst hfA
    exact ⟨s⟩
  exact Φ.map_injective
    ((piZero_map_eq_of_compStruct D hθ hΦ A f s).trans (piZero_composite_eq D hθ hΦ ε A))

end SatakeTheory.RankOne.DerivedGeometry

end
