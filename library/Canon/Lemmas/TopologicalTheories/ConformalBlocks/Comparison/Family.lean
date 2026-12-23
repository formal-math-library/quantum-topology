/-
Comparisons of two modular functors on a class of marked surfaces.
-/
import Canon.Bordism.ModularFunctor
import Canon.Bordism.StandardMarkedSphere
import Canon.Lemmas.TopologicalTheories.ConformalBlocks.Comparison.SphereMoves

/-!
# Comparisons on a class of surfaces

A comparison of two modular functors on a class of marked surfaces is a family of linear maps which
are bijective, natural, multiplicative and compatible with the glueings inside the class.  Two
orders of glueing transport such maps alike.

## Main results

* `FarTopology.ConformalBlocks.glueTransport`: the map of a glued surface from the cut one.
* `FarTopology.ConformalBlocks.IsComparisonOn`: a comparison on a class of surfaces.
* `FarTopology.ConformalBlocks.glueTransport_eq_of_doubleCut`: two orders of glueing agree.
-/

noncomputable section

open CategoryTheory BordismB BordismB.MarkedSurface
open ModularFunctor (LabelSet)
open scoped TensorProduct DirectSum Manifold ContDiff

namespace FarTopology.ConformalBlocks

variable {Λ : Type} [LabelSet Λ] [Finite Λ]

/-- Every component of the surface has first cohomology of rank at most `2 * k`. -/
def HasRankLE (k : ℕ) (S : MarkedSurface) : Prop :=
  ∀ x : S.surface.carrier, Module.finrank ℤ (S.surface.componentClasses x) ≤ 2 * k

variable (V W : BordismB.ModularFunctor Λ)

/-- The map of the glued surface which the maps of the cut surface determine. -/
def glueTransport (I : ∀ X : Labeled Λ, V.obj X →ₗ[ℂ] W.obj X) {S S' : MarkedSurface}
    {p q : S.points}
    {c : Module.RaySpace (TangentSpace (𝓡 2) (p : S.surface.carrier)) →
      Module.RaySpace (TangentSpace (𝓡 2) (q : S.surface.carrier))}
    (G : S.Glueing p q c S') (l : S'.points → Λ) :
    V.obj (Labeled.mk S' l) →ₗ[ℂ] W.obj (Labeled.mk S' l) :=
  (W.glueIso G l).symm.toLinearMap ∘ₗ
    DirectSum.lmap (fun μ => I (Labeled.mk S (G.label l μ))) ∘ₗ (V.glueIso G l).toLinearMap

/-- The maps are a comparison of the two functors on the surfaces with the property `P`. -/
structure IsComparisonOn (P : MarkedSurface → Prop)
    (I : ∀ X : Labeled Λ, V.obj X →ₗ[ℂ] W.obj X) : Prop where
  /-- The maps are bijective. -/
  bijective : ∀ X : Labeled Λ, P X.toMarkedSurface → Function.Bijective (I X)
  /-- The maps commute with the morphisms. -/
  natural : ∀ (X Y : Labeled Λ) (f : X ⟶ Y), P X.toMarkedSurface → P Y.toMarkedSurface →
    ∀ x, I Y (V.map f x) = W.map f (I X x)
  /-- The maps are multiplicative. -/
  union : ∀ X Y : Labeled Λ, P X.toMarkedSurface → P Y.toMarkedSurface → ∀ x,
    W.unionIso X Y (I (X.sum Y) x) = TensorProduct.map (I X) (I Y) (V.unionIso X Y x)
  /-- The maps commute with the glueing isomorphisms. -/
  glue : ∀ {S S' : MarkedSurface} {p q : S.points}
    {c : Module.RaySpace (TangentSpace (𝓡 2) (p : S.surface.carrier)) →
      Module.RaySpace (TangentSpace (𝓡 2) (q : S.surface.carrier))}
    (G : S.Glueing p q c S') (l : S'.points → Λ), P S → P S' →
      I (Labeled.mk S' l) = glueTransport V W I G l

/-- The exchange of the two surfaces of a union acts as the exchange of factors. -/
def HasSymmetricUnion : Prop :=
  ∀ (X Y : Labeled Λ) (f : X.sum Y ⟶ Y.sum X) (φ : Morphism.MarkedDiffeo (X.sum Y).toMarkedSurface
      (Y.sum X).toMarkedSurface), f.toMorphism = ⟨Quot.mk _ φ, 0⟩ →
    (∀ x, φ.1 (Sum.inl x) = Sum.inr x) → (∀ y, φ.1 (Sum.inr y) = Sum.inl y) →
    ∀ z, V.unionIso Y X (V.map f z) =
      TensorProduct.comm ℂ (V.obj X) (V.obj Y) (V.unionIso X Y z)

/-- The labels `μ`, `b`, `b̂`, `μ̂`. -/
def loopLabels (μ b : Λ) : Fin 4 → Λ :=
  ![μ, b, LabelSet.dual b, LabelSet.dual μ]

/-- Pushing `b` round `μ` separates the labels: for some glueing of two spheres to
the four-pointed sphere along the great circle which cuts `μ`, `μ̂` off `b`, `b̂`, and for each two
labels some `b`, the double half turn of the first two points, read in the summand of the unit,
has different factors. -/
def SeparatesLabels : Prop :=
  ∃ (p q : ((standardSphere 3).union (standardSphere 3)).points)
    (c : Module.RaySpace (TangentSpace (𝓡 2) (p : ((standardSphere 3).union (standardSphere 3)).surface.carrier)) →
      Module.RaySpace (TangentSpace (𝓡 2) (q : ((standardSphere 3).union (standardSphere 3)).surface.carrier)))
    (G : ((standardSphere 3).union (standardSphere 3)).Glueing p q c (standardSphere 4)),
    Set.range G.seam = {x | x.1 1 = x.1 2} ∧
    (∀ j : Fin 4, (∃ x, G.collapse (standardNumbering 4 j).1 = Sum.inl x) ↔ j = 0 ∨ j = 3) ∧
    (∀ μ μ' : Λ, μ ≠ μ' → ∃ b : Λ, ∀ (f : ∀ ν, standardLabeled (loopLabels ν b) ⟶
        standardLabeled (loopLabels ν b)),
      (∀ ν, (f ν).toMorphism =
        ⟨Quot.mk _ ((halfTurn 4 (by norm_num) 0).trans (halfTurn 4 (by norm_num) 0)), 0⟩) → ∃ s : Λ → ℂ,
      (∀ (ν : Λ) (x : V.obj (standardLabeled (loopLabels ν b))),
        (∀ κ, κ ≠ LabelSet.one → V.glueIso G (standardLabeled (loopLabels ν b)).label x κ = 0) →
          V.glueIso G (standardLabeled (loopLabels ν b)).label (V.map (f ν) x) LabelSet.one =
            s ν • V.glueIso G (standardLabeled (loopLabels ν b)).label x LabelSet.one) ∧
      s μ ≠ s μ')

section DoubleCut

variable {V W}
variable {S S₁ S₂ S₁₂ : MarkedSurface} {p q a b : S.points} {a₁ b₁ : S₁.points} {p₂ q₂ : S₂.points}
  {c : Module.RaySpace (TangentSpace (𝓡 2) (p : S.surface.carrier)) →
    Module.RaySpace (TangentSpace (𝓡 2) (q : S.surface.carrier))}
  {d : Module.RaySpace (TangentSpace (𝓡 2) (a : S.surface.carrier)) →
    Module.RaySpace (TangentSpace (𝓡 2) (b : S.surface.carrier))}
  {d₁ : Module.RaySpace (TangentSpace (𝓡 2) (a₁ : S₁.surface.carrier)) →
    Module.RaySpace (TangentSpace (𝓡 2) (b₁ : S₁.surface.carrier))}
  {c₂ : Module.RaySpace (TangentSpace (𝓡 2) (p₂ : S₂.surface.carrier)) →
    Module.RaySpace (TangentSpace (𝓡 2) (q₂ : S₂.surface.carrier))}

omit [Finite Λ] in
/-- The two orders of glueing put the same labels on the surface which is glued twice. -/
theorem label_label_eq_of_doubleCut (G₁ : S.Glueing p q c S₁) (G₁₂ : S₁.Glueing a₁ b₁ d₁ S₁₂)
    (G₂ : S.Glueing a b d S₂) (G₂₁ : S₂.Glueing p₂ q₂ c₂ S₁₂) (ha : G₁.collapse a₁ = a)
    (hb : G₁.collapse b₁ = b) (hp : G₂.collapse p₂ = p) (hq : G₂.collapse q₂ = q)
    (hG : ∀ y ∉ Set.range G₁₂.seam, G₁₂.collapse y ∉ Set.range G₁.seam →
      G₁.collapse (G₁₂.collapse y) = G₂.collapse (G₂₁.collapse y))
    (l : S₁₂.points → Λ) (μ ν : Λ) (x : S.points) :
    G₁.label (G₁₂.label l ν) μ x = G₂.label (G₂₁.label l μ) ν x := by
  by_cases h1 : x = p
  · rw [h1, G₁.label_left, G₂.label_collapse _ ν p₂ p hp, G₂₁.label_left]
  by_cases h2 : x = q
  · rw [h2, G₁.label_right, G₂.label_collapse _ ν q₂ q hq, G₂₁.label_right]
  by_cases h3 : x = a
  · rw [h3, G₁.label_collapse _ μ a₁ a ha, G₁₂.label_left, G₂.label_left]
  by_cases h4 : x = b
  · rw [h4, G₁.label_collapse _ μ b₁ b hb, G₁₂.label_right, G₂.label_right]
  obtain ⟨z, hz, -⟩ := G₁.existsUnique_collapse_eq x h1 h2
  have hza : z ≠ a₁ := fun h => h3 (Subtype.ext (by rw [← hz, h, ha]))
  have hzb : z ≠ b₁ := fun h => h4 (Subtype.ext (by rw [← hz, h, hb]))
  obtain ⟨y, hy, -⟩ := G₁₂.existsUnique_collapse_eq z hza hzb
  have hys := ((G₁₂.mem_points_iff y).1 y.2).1
  have hzs := ((G₁.mem_points_iff z).1 z.2).1
  have hy' : G₂.collapse (G₂₁.collapse y) = x := by
    rw [← hG y hys (by rw [hy]; exact hzs), hy, hz]
  rw [G₁.label_collapse _ μ z x hz, G₁₂.label_collapse _ ν y z hy,
    G₂.label_collapse _ ν ⟨G₂₁.collapse y, ((G₂₁.mem_points_iff y).1 y.2).2⟩ x hy',
    G₂₁.label_collapse _ μ y ⟨G₂₁.collapse y, ((G₂₁.mem_points_iff y).1 y.2).2⟩ rfl]

/-- The component of a transported map is the map of the cut surface. -/
theorem glueIso_glueTransport_apply (I : ∀ X : Labeled Λ, V.obj X →ₗ[ℂ] W.obj X)
    (G : S.Glueing p q c S₁) (l : S₁.points → Λ) (x : V.obj (Labeled.mk S₁ l)) (μ : Λ) :
    W.glueIso G l (glueTransport V W I G l x) μ =
      I (Labeled.mk S (G.label l μ)) (V.glueIso G l x μ) := by
  simp [glueTransport]

/-- **Two orders of glueing transport alike.** -/
theorem glueTransport_eq_of_doubleCut (I : ∀ X : Labeled Λ, V.obj X →ₗ[ℂ] W.obj X)
    (G₁ : S.Glueing p q c S₁) (G₁₂ : S₁.Glueing a₁ b₁ d₁ S₁₂)
    (G₂ : S.Glueing a b d S₂) (G₂₁ : S₂.Glueing p₂ q₂ c₂ S₁₂) (ha : G₁.collapse a₁ = a)
    (hb : G₁.collapse b₁ = b) (hp : G₂.collapse p₂ = p) (hq : G₂.collapse q₂ = q)
    (hG : ∀ y ∉ Set.range G₁₂.seam, G₁₂.collapse y ∉ Set.range G₁.seam →
      G₁.collapse (G₁₂.collapse y) = G₂.collapse (G₂₁.collapse y))
    (hS : ∀ (l l' : S.points → Λ) (f : Labeled.mk S l ⟶ Labeled.mk S l'),
      ∀ x, I _ (V.map f x) = W.map f (I _ x))
    (h₁ : ∀ l, I (Labeled.mk S₁ l) = glueTransport V W I G₁ l)
    (h₂ : ∀ l, I (Labeled.mk S₂ l) = glueTransport V W I G₂ l) (l : S₁₂.points → Λ) :
    glueTransport V W I G₁₂ l = glueTransport V W I G₂₁ l := by
  have hlab := label_label_eq_of_doubleCut G₁ G₁₂ G₂ G₂₁ ha hb hp hq hG l
  let ι : ∀ μ ν, Labeled.mk S (G₁.label (G₁₂.label l ν) μ) ⟶
      Labeled.mk S (G₂.label (G₂₁.label l μ) ν) := fun μ ν =>
    ⟨Morphism.id S, Morphism.preservesLabels_of_mk
      ⟨Diffeomorph.refl (𝓡 2) S.surface.carrier ∞, Morphism.isMarkedDiffeo_refl S⟩ rfl
      fun x => (hlab μ ν x).symm⟩
  refine LinearMap.ext fun x => (W.glueIso G₂₁ l).injective (DFinsupp.ext fun μ => ?_)
  refine (W.glueIso G₂ (G₂₁.label l μ)).injective (DFinsupp.ext fun ν => ?_)
  rw [← W.glueIso_comm G₁ G₁₂ G₂ G₂₁ l ι (fun _ _ => rfl) ha hb hp hq hG _ μ ν,
    glueIso_glueTransport_apply, h₁, glueIso_glueTransport_apply, ← hS,
    V.glueIso_comm G₁ G₁₂ G₂ G₂₁ l ι (fun _ _ => rfl) ha hb hp hq hG x μ ν,
    glueIso_glueTransport_apply, h₂, glueIso_glueTransport_apply]

end DoubleCut

end FarTopology.ConformalBlocks
