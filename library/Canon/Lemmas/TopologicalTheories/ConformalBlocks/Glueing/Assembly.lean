/-
The assembly of the vacua modular functor from its laws on covariantly constant sections.
-/
import Canon.TopologicalTheories.ConformalBlocks.VacuaFunctor
import Canon.Lemmas.TopologicalTheories.ConformalBlocks.Morphisms.Composition
import Canon.Lemmas.TopologicalTheories.ConformalBlocks.Union.Equiv

/-!
# Assembly of the vacua modular functor

The covariantly constant sections of the vacua form a modular functor which is the one of the
vacua as soon as images of sections under morphisms exist once and compose, products of sections
identify the sections of a disjoint union with the tensor product, sewing identifies the sections
of a glued surface with the sums over the labels, and these identifications satisfy the laws of a
modular functor, all stated on sections.

## Main results

* `FarTopology.ConformalBlocks.IsSectionImage.add`,
  `FarTopology.ConformalBlocks.IsSectionImage.smul`: images are linear.
* `FarTopology.ConformalBlocks.exists_isVacuaIdentification_of_laws`: the assembly.
-/

noncomputable section

open scoped TensorProduct DirectSum Manifold
open CategoryTheory BordismB CFT MarkedSurface
open ModularFunctor (LabelSet)

namespace FarTopology.ConformalBlocks

variable {N : ℕ} {hN : 2 ≤ N} {K : ℕ}

/-- The image of a sum is the sum of the images. -/
theorem IsSectionImage.add {X Y : Labeled (LevelLabel hN K)} {f : X ⟶ Y}
    {Φ Φ' : sectionSpace X} {Ψ Ψ' : sectionSpace Y} (h : IsSectionImage f Φ Ψ)
    (h' : IsSectionImage f Φ' Ψ') : IsSectionImage f (Φ + Φ') (Ψ + Ψ') := by
  intro φ hφ m c c' hc u u' hp hk
  simp only [Submodule.coe_add, Pi.add_apply, smul_add, LinearMap.add_apply,
    h φ hφ m c c' hc u u' hp hk, h' φ hφ m c c' hc u u' hp hk]

/-- The image of a multiple is the multiple of the image. -/
theorem IsSectionImage.smul {X Y : Labeled (LevelLabel hN K)} {f : X ⟶ Y}
    {Φ : sectionSpace X} {Ψ : sectionSpace Y} (h : IsSectionImage f Φ Ψ) (a : ℂ) :
    IsSectionImage f (a • Φ) (a • Ψ) := by
  intro φ hφ m c c' hc u u' hp hk
  have e := h φ hφ m c c' hc u u' hp hk
  simp only [LinearMap.smul_apply, smul_eq_mul] at e
  simp only [SetLike.val_smul, Pi.smul_apply, LinearMap.smul_apply, smul_eq_mul, e]
  ring

variable
  (E : ∀ {S S' : MarkedSurface} {p q : S.points}
    {g : Module.RaySpace (TangentSpace (𝓡 2) (p : S.surface.carrier)) →
      Module.RaySpace (TangentSpace (𝓡 2) (q : S.surface.carrier))}
    (_ : S.Glueing p q g S') (l : S'.points → LevelLabel hN K),
    sectionSpace (Labeled.mk S' l) ≃ₗ[ℂ]
      ∀ μ, sectionSpace (Labeled.mk S (Glueing.label ‹_› l μ)))

/-- **The assembly.**  Sections with linear images, products and sewing which satisfy the laws
give the vacua modular functor. -/
theorem exists_isVacuaIdentification_of_laws
    (hfin : ∀ X : Labeled (LevelLabel hN K), Module.Finite ℂ (sectionSpace X))
    (himage : ∀ {X Y : Labeled (LevelLabel hN K)} (f : X ⟶ Y) (Φ : sectionSpace X),
      ∃! Ψ, IsSectionImage f Φ Ψ)
    (hid : ∀ (X : Labeled (LevelLabel hN K)) (Φ : sectionSpace X), IsSectionImage (𝟙 X) Φ Φ)
    (hcomp : ∀ {X Y Z : Labeled (LevelLabel hN K)} (f : X ⟶ Y) (g : Y ⟶ Z) (Φ : sectionSpace X)
      (Ψ : sectionSpace Y) (Ξ : sectionSpace Z),
      IsSectionImage f Φ Ψ → IsSectionImage g Ψ Ξ → IsSectionImage (f ≫ g) Φ Ξ)
    (P : ∀ X Y : Labeled (LevelLabel hN K),
      sectionSpace (X.sum Y) ≃ₗ[ℂ] sectionSpace X ⊗[ℂ] sectionSpace Y)
    (hP : ∀ X Y Ψ, labeledProduct X Y (P X Y Ψ) = Ψ)
    (hPmap : ∀ {X X' Y Y' : Labeled (LevelLabel hN K)} (f : X ⟶ X') (g : Y ⟶ Y')
      (h : X.sum Y ⟶ X'.sum Y'), h.toMorphism = Morphism.sum f.toMorphism g.toMorphism →
      ∀ (If : sectionSpace X →ₗ[ℂ] sectionSpace X') (Ig : sectionSpace Y →ₗ[ℂ] sectionSpace Y'),
        (∀ Φ, IsSectionImage f Φ (If Φ)) → (∀ Φ, IsSectionImage g Φ (Ig Φ)) →
          ∀ Φ Ψ, IsSectionImage h Φ Ψ → P X' Y' Ψ = TensorProduct.map If Ig (P X Y Φ))
    (hPassoc : ∀ (X Y Z : Labeled (LevelLabel hN K)) (Φ : sectionSpace ((X.sum Y).sum Z))
      (Ψ : sectionSpace (X.sum (Y.sum Z))), IsSectionImage (Labeled.sumAssoc X Y Z) Φ Ψ →
      TensorProduct.assoc ℂ (sectionSpace X) (sectionSpace Y) (sectionSpace Z)
          (TensorProduct.map (P X Y).toLinearMap LinearMap.id (P (X.sum Y) Z Φ)) =
        TensorProduct.map LinearMap.id (P Y Z).toLinearMap (P X (Y.sum Z) Ψ))
    (γ : SewingFamily hN K)
    (hγ : ∀ a, IsSewingElements hN a.weight (LabelSet.dual a).weight (γ a))
    (hE : ∀ {S S' : MarkedSurface} {p q : S.points}
      {g : Module.RaySpace (TangentSpace (𝓡 2) (p : S.surface.carrier)) →
        Module.RaySpace (TangentSpace (𝓡 2) (q : S.surface.carrier))}
      (G : S.Glueing p q g S') (m : ℕ) (c : PointedCurve S m), c.IsAdapted g →
      IsSewnNear G γ c (fun i : Σ l, sectionSpace (Labeled.mk S' l) => i.1)
        (fun i => i.2.1) fun i μ => (E G i.1 i.2 μ).1)
    (hEmap : ∀ {S S' T T' : MarkedSurface} {p q : S.points} {p₂ q₂ : T.points}
      {c : Module.RaySpace (TangentSpace (𝓡 2) (p : S.surface.carrier)) →
        Module.RaySpace (TangentSpace (𝓡 2) (q : S.surface.carrier))}
      {c₂ : Module.RaySpace (TangentSpace (𝓡 2) (p₂ : T.surface.carrier)) →
        Module.RaySpace (TangentSpace (𝓡 2) (q₂ : T.surface.carrier))}
      (G : S.Glueing p q c S') (G₂ : T.Glueing p₂ q₂ c₂ T') (l : S'.points → LevelLabel hN K)
      (l₂ : T'.points → LevelLabel hN K) (f' : Labeled.mk S' l ⟶ Labeled.mk T' l₂)
      (f : ∀ μ, Labeled.mk S (G.label l μ) ⟶ Labeled.mk T (G₂.label l₂ μ)),
      (∀ μ, G.IsGluedMorphism G₂ (f μ).toMorphism f'.toMorphism) →
      ∀ Φ Ψ, IsSectionImage f' Φ Ψ → ∀ μ, IsSectionImage (f μ) (E G l Φ μ) (E G₂ l₂ Ψ μ))
    (hEleft : ∀ {S S' T : MarkedSurface} {p q : S.points}
      {c : Module.RaySpace (TangentSpace (𝓡 2) (p : S.surface.carrier)) →
        Module.RaySpace (TangentSpace (𝓡 2) (q : S.surface.carrier))}
      {c' : Module.RaySpace (TangentSpace (𝓡 2) (S.sumInl T p : (S.union T).surface.carrier)) →
        Module.RaySpace (TangentSpace (𝓡 2) (S.sumInl T q : (S.union T).surface.carrier))}
      (G : S.Glueing p q c S')
      (G' : (S.union T).Glueing (S.sumInl T p) (S.sumInl T q) c' (S'.union T))
      (l : S'.points → LevelLabel hN K) (m : T.points → LevelLabel hN K)
      (ι : ∀ μ, Labeled.mk (S.union T)
        (G'.label ((Labeled.mk S' l).sum (Labeled.mk T m)).label μ) ⟶
          (Labeled.mk S (G.label l μ)).sum (Labeled.mk T m)),
      (∀ μ, (ι μ).toMorphism = Morphism.id (S.union T)) →
      (∀ y, G'.collapse y = Sum.map G.collapse id y) →
      ∀ Φ μ Ξ, IsSectionImage (ι μ) (E G' _ Φ μ) Ξ →
        P (Labeled.mk S (G.label l μ)) (Labeled.mk T m) Ξ =
          TensorProduct.map (LinearMap.proj μ ∘ₗ (E G l).toLinearMap) LinearMap.id
            (P (Labeled.mk S' l) (Labeled.mk T m) Φ))
    (hEright : ∀ {S S' T : MarkedSurface} {p q : S.points}
      {c : Module.RaySpace (TangentSpace (𝓡 2) (p : S.surface.carrier)) →
        Module.RaySpace (TangentSpace (𝓡 2) (q : S.surface.carrier))}
      {c' : Module.RaySpace (TangentSpace (𝓡 2) (T.sumInr S p : (T.union S).surface.carrier)) →
        Module.RaySpace (TangentSpace (𝓡 2) (T.sumInr S q : (T.union S).surface.carrier))}
      (G : S.Glueing p q c S')
      (G' : (T.union S).Glueing (T.sumInr S p) (T.sumInr S q) c' (T.union S'))
      (l : S'.points → LevelLabel hN K) (m : T.points → LevelLabel hN K)
      (ι : ∀ μ, Labeled.mk (T.union S)
        (G'.label ((Labeled.mk T m).sum (Labeled.mk S' l)).label μ) ⟶
          (Labeled.mk T m).sum (Labeled.mk S (G.label l μ))),
      (∀ μ, (ι μ).toMorphism = Morphism.id (T.union S)) →
      (∀ y, G'.collapse y = Sum.map id G.collapse y) →
      ∀ Φ μ Ξ, IsSectionImage (ι μ) (E G' _ Φ μ) Ξ →
        P (Labeled.mk T m) (Labeled.mk S (G.label l μ)) Ξ =
          TensorProduct.map LinearMap.id (LinearMap.proj μ ∘ₗ (E G l).toLinearMap)
            (P (Labeled.mk T m) (Labeled.mk S' l) Φ))
    (hEcomm : ∀ {S S₁ S₂ S₁₂ : MarkedSurface} {p q a b : S.points} {a₁ b₁ : S₁.points}
      {p₂ q₂ : S₂.points}
      {c : Module.RaySpace (TangentSpace (𝓡 2) (p : S.surface.carrier)) →
        Module.RaySpace (TangentSpace (𝓡 2) (q : S.surface.carrier))}
      {d : Module.RaySpace (TangentSpace (𝓡 2) (a : S.surface.carrier)) →
        Module.RaySpace (TangentSpace (𝓡 2) (b : S.surface.carrier))}
      {d₁ : Module.RaySpace (TangentSpace (𝓡 2) (a₁ : S₁.surface.carrier)) →
        Module.RaySpace (TangentSpace (𝓡 2) (b₁ : S₁.surface.carrier))}
      {c₂ : Module.RaySpace (TangentSpace (𝓡 2) (p₂ : S₂.surface.carrier)) →
        Module.RaySpace (TangentSpace (𝓡 2) (q₂ : S₂.surface.carrier))}
      (G₁ : S.Glueing p q c S₁) (G₁₂ : S₁.Glueing a₁ b₁ d₁ S₁₂) (G₂ : S.Glueing a b d S₂)
      (G₂₁ : S₂.Glueing p₂ q₂ c₂ S₁₂) (l : S₁₂.points → LevelLabel hN K)
      (ι : ∀ μ ν, Labeled.mk S (G₁.label (G₁₂.label l ν) μ) ⟶
        Labeled.mk S (G₂.label (G₂₁.label l μ) ν)),
      (∀ μ ν, (ι μ ν).toMorphism = Morphism.id S) →
      G₁.collapse a₁ = a → G₁.collapse b₁ = b → G₂.collapse p₂ = p → G₂.collapse q₂ = q →
      (∀ y ∉ Set.range G₁₂.seam, G₁₂.collapse y ∉ Set.range G₁.seam →
        G₁.collapse (G₁₂.collapse y) = G₂.collapse (G₂₁.collapse y)) →
      ∀ Φ μ ν, IsSectionImage (ι μ ν) (E G₁ (G₁₂.label l ν) (E G₁₂ l Φ ν) μ)
        (E G₂ (G₂₁.label l μ) (E G₂₁ l Φ μ) ν))
    (hempty : ∀ X : Labeled (LevelLabel hN K), IsEmpty X.toMarkedSurface.surface.carrier →
      Module.finrank ℂ (sectionSpace X) = 1)
    (hone : ∀ (P : Finset (ClosedOrientedManifold.sphere 2).carrier)
      (r : ∀ x : P, Module.RaySpace
        (TangentSpace (𝓡 2) (x : (ClosedOrientedManifold.sphere 2).carrier)))
      (l : P → LevelLabel hN K) (x : P), (∀ z : P, z = x) →
      (l x = LabelSet.one →
          Module.finrank ℂ (sectionSpace (Labeled.mk (markedSphere P r) l)) = 1) ∧
        (l x ≠ LabelSet.one →
          Module.finrank ℂ (sectionSpace (Labeled.mk (markedSphere P r) l)) = 0))
    (htwo : ∀ (P : Finset (ClosedOrientedManifold.sphere 2).carrier)
      (r : ∀ x : P, Module.RaySpace
        (TangentSpace (𝓡 2) (x : (ClosedOrientedManifold.sphere 2).carrier)))
      (l : P → LevelLabel hN K) (x y : P), x ≠ y → (∀ z : P, z = x ∨ z = y) →
      (l x = LabelSet.dual (l y) →
          Module.finrank ℂ (sectionSpace (Labeled.mk (markedSphere P r) l)) = 1) ∧
        (l x ≠ LabelSet.dual (l y) →
          Module.finrank ℂ (sectionSpace (Labeled.mk (markedSphere P r) l)) = 0)) :
    ∃ (V : BordismB.ModularFunctor (LevelLabel hN K)) (e : SectionIdentification V),
      IsVacuaIdentification V e := by
  classical
  have : Fintype (LevelLabel hN K) := Fintype.ofFinite _
  -- images as linear maps
  have hI : ∀ {X Y : Labeled (LevelLabel hN K)} (f : X ⟶ Y),
      ∃ I : sectionSpace X →ₗ[ℂ] sectionSpace Y, ∀ Φ, IsSectionImage f Φ (I Φ) := fun f =>
    ⟨{ toFun := fun Φ => (himage f Φ).exists.choose
       map_add' := fun Φ Φ' => (himage f _).unique (himage f _).exists.choose_spec
         ((himage f Φ).exists.choose_spec.add (himage f Φ').exists.choose_spec)
       map_smul' := fun a Φ => (himage f _).unique (himage f _).exists.choose_spec
         ((himage f Φ).exists.choose_spec.smul a) },
      fun Φ => (himage f Φ).exists.choose_spec⟩
  choose I hIs using @hI
  have heq : ∀ {X Y : Labeled (LevelLabel hN K)} (f : X ⟶ Y) (Φ : sectionSpace X) Ψ,
      IsSectionImage f Φ Ψ → I f Φ = Ψ := fun f Φ Ψ h => (himage f Φ).unique (hIs f Φ) h
  let V : BordismB.ModularFunctor (LevelLabel hN K) := {
    obj := fun X => FGModuleCat.of ℂ (sectionSpace X)
    map := fun f => FGModuleCat.ofHom (I f)
    map_id := fun X => FGModuleCat.hom_ext (LinearMap.ext fun Φ => heq _ _ _ (hid X Φ))
    map_comp := fun f g => FGModuleCat.hom_ext (LinearMap.ext fun Φ =>
      heq _ _ _ (hcomp f g Φ _ _ (hIs f Φ) (hIs g _)))
    unionIso := P
    unionIso_map := fun f g h hh x => hPmap f g h hh _ _ (hIs f) (hIs g) x _ (hIs h x)
    unionIso_assoc := fun X Y Z x => hPassoc X Y Z x _ (hIs _ x)
    glueIso := fun G l => (E G l).trans (DirectSum.linearEquivFunOnFintype ℂ _ _).symm
    glueIso_map := fun G G₂ l l₂ f' f hf x μ =>
        (heq _ _ _ (hEmap G G₂ l l₂ f' f hf x _ (hIs f' x) μ)).symm
    glueIso_glueingMap := fun G G₂ l l₂ f' ι hι hf x μ =>
        (heq _ _ _ (hEmap G G₂ l l₂ f' ι (fun ν => (hι ν).symm ▸ hf) x _ (hIs f' x) μ)).symm
    glueIso_sum_left := fun G G' l m ι hι hG x μ => hEleft G G' l m ι hι hG x μ _ (hIs _ _)
    glueIso_sum_right := fun G G' l m ι hι hG x μ => hEright G G' l m ι hι hG x μ _ (hIs _ _)
    glueIso_comm := fun G₁ G₁₂ G₂ G₂₁ l ι hι ha hb hp hq hG x μ ν =>
        heq _ _ _ (hEcomm G₁ G₁₂ G₂ G₂₁ l ι hι ha hb hp hq hG x μ ν)
    finrank_empty := hempty
    finrank_sphere_one := hone
    finrank_sphere_two := htwo
  }
  refine ⟨V, fun X => LinearEquiv.refl ℂ _, fun X Y f x => hIs f x, fun X Y x y =>
    isSectionProduct_iff.2 ?_, γ, hγ, fun S S' p q g G m c hc => ?_⟩
  · exact (congrArg (labeledProduct X Y) ((P X Y).apply_symm_apply (x ⊗ₜ y)).symm).trans
      (hP X Y ((P X Y).symm (x ⊗ₜ y)))
  · obtain ⟨h, hh, hev⟩ := hE G m c hc
    refine ⟨h, hh, ?_⟩
    filter_upwards [hev] with t ht i
    have key : ∀ μ, V.glueIso G i.1 i.2 μ = E G i.1 i.2 μ := fun μ =>
      congrFun ((DirectSum.linearEquivFunOnFintype ℂ _ _).apply_symm_apply (E G i.1 i.2)) μ
    rw [show (fun μ => ((LinearEquiv.refl ℂ _) (V.glueIso G i.1 i.2 μ)).1) =
      fun μ => (E G i.1 i.2 μ).1 from funext fun μ => congrArg Subtype.val (key μ)]
    exact ht i

end FarTopology.ConformalBlocks

end
