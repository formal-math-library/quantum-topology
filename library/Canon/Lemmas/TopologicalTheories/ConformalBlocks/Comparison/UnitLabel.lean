/-
Spheres with a point of the unit label.
-/
import Canon.Lemmas.TopologicalTheories.ConformalBlocks.Comparison.CutLift
import Canon.Lemmas.TopologicalTheories.ConformalBlocks.StandardSpheres.Glueing
import Mathlib.LinearAlgebra.Dimension.Constructions

/-!
# Spheres with a point of the unit label

A point with the unit label does not count: the space of a three-pointed sphere with one point of
the unit label is a line when the other two labels are dual, and zero otherwise.

## Main results

* `FarTopology.ConformalBlocks.finrank_threeSphere_unit`: the three-pointed sphere with one point
  of the unit label.
* `FarTopology.ConformalBlocks.finrank_sphereSide`: a side of a glueing of two three-pointed
  spheres onto the four-pointed one, the glued label being the unit.
-/

noncomputable section

open CategoryTheory BordismB BordismB.MarkedSurface
open ModularFunctor (LabelSet)
open scoped TensorProduct DirectSum Manifold ContDiff

namespace FarTopology.ConformalBlocks

variable {Λ : Type} [LabelSet Λ] [Finite Λ] {V : BordismB.ModularFunctor Λ}

/-- The morphism given by the identity between equal labellings. -/
def idHom {S : MarkedSurface} {l l' : S.points → Λ} (h : l = l') :
    Labeled.mk S l ⟶ Labeled.mk S l' :=
  ⟨Morphism.id S, by subst h; exact Morphism.preservesLabels_id S l⟩

omit [LabelSet Λ] [Finite Λ] in
/-- Its morphism of marked surfaces is the identity. -/
theorem idHom_toMorphism {S : MarkedSurface} {l l' : S.points → Λ} (h : l = l') :
    (idHom h).toMorphism = Morphism.id S :=
  rfl

/-- The space of a surface whose labels are made of labellings of two summands, split. -/
def sumSplit (V : BordismB.ModularFunctor Λ) {S T : MarkedSurface} {l : (S.union T).points → Λ}
    {a : S.points → Λ} {b : T.points → Λ} (h : l = sumLabels a b) :
    V.obj (Labeled.mk (S.union T) l) ≃ₗ[ℂ] V.obj (Labeled.mk S a) ⊗[ℂ] V.obj (Labeled.mk T b) :=
  (LinearEquiv.ofBijective
      (V.map (idHom h : Labeled.mk (S.union T) l ⟶
        (Labeled.mk S a).sum (Labeled.mk T b))).hom.hom (bijective_map V _)).trans
    (V.unionIso (Labeled.mk S a) (Labeled.mk T b))

omit [Finite Λ] in
/-- Only the unit has the unit for its dual. -/
theorem eq_one_of_dual_eq_one {μ : Λ} (h : LabelSet.dual μ = LabelSet.one) : μ = LabelSet.one := by
  rw [← LabelSet.dual_dual μ, h, LabelSet.dual_one]

/-- The dimension of a glued surface is the sum of those of the cut surface. -/
theorem finrank_eq_sum_glueing [Fintype Λ] {S S' : MarkedSurface} {p q : S.points}
    {c : Module.RaySpace (TangentSpace (𝓡 2) (p : S.surface.carrier)) →
      Module.RaySpace (TangentSpace (𝓡 2) (q : S.surface.carrier))}
    (G : S.Glueing p q c S') (l : S'.points → Λ) :
    Module.finrank ℂ (V.obj (Labeled.mk S' l)) =
      ∑ μ, Module.finrank ℂ (V.obj (Labeled.mk S (G.label l μ))) := by
  rw [LinearEquiv.finrank_eq (V.glueIso G l)]
  exact Module.finrank_directSum (R := ℂ) fun μ => V.obj (Labeled.mk S (G.label l μ))

/-- The space of a disc is a line for the unit and zero for the other labels. -/
theorem finrank_disc (l : (standardSphere 1).points → Λ) :
    (l (standardNumbering 1 0) = LabelSet.one →
        Module.finrank ℂ (V.obj (Labeled.mk (standardSphere 1) l)) = 1) ∧
      (l (standardNumbering 1 0) ≠ LabelSet.one →
        Module.finrank ℂ (V.obj (Labeled.mk (standardSphere 1) l)) = 0) :=
  V.finrank_sphere_one (standardPoints 1) (standardRay 1) l (standardNumbering 1 0) fun z => by
    obtain ⟨j, rfl⟩ := (standardNumbering 1).surjective z
    rw [Fin.fin_one_eq_zero j]

/-- The space of a two-pointed sphere. -/
theorem finrank_annulus (l : (standardSphere 2).points → Λ) :
    (l (standardNumbering 2 0) = LabelSet.dual (l (standardNumbering 2 1)) →
        Module.finrank ℂ (V.obj (Labeled.mk (standardSphere 2) l)) = 1) ∧
      (l (standardNumbering 2 0) ≠ LabelSet.dual (l (standardNumbering 2 1)) →
        Module.finrank ℂ (V.obj (Labeled.mk (standardSphere 2) l)) = 0) :=
  V.finrank_sphere_two (standardPoints 2) (standardRay 2) l _ _
    (fun h => absurd ((standardNumbering 2).injective h) (by decide)) fun z => by
      obtain ⟨j, rfl⟩ := (standardNumbering 2).surjective z
      fin_cases j <;> simp

/-- **A point of the unit label does not count**: the space of a three-pointed sphere with the
unit at one point is a line when the two other labels are dual, and zero otherwise. -/
theorem finrank_threeSphere_unit (l : (standardSphere 3).points → Λ) (i : Fin 3)
    (hi : l (standardNumbering 3 i) = LabelSet.one) :
    (l (standardNumbering 3 (i + 1)) = LabelSet.dual (l (standardNumbering 3 (i + 2))) →
        Module.finrank ℂ (V.obj (Labeled.mk (standardSphere 3) l)) = 1) ∧
      (l (standardNumbering 3 (i + 1)) ≠ LabelSet.dual (l (standardNumbering 3 (i + 2))) →
        Module.finrank ℂ (V.obj (Labeled.mk (standardSphere 3) l)) = 0) := by
  cases nonempty_fintype Λ
  obtain ⟨c, hc⟩ := StandardSpheres.exists_isGlueingMap_pair (standardPoints 3) (standardPoints 1)
    (standardRay 3) (standardRay 1) (standardNumbering 3 i) (standardNumbering 1 0)
  obtain ⟨G, hG, -⟩ := StandardSpheres.exists_glueing_standardSphere_concat (m := 2) (n := 0) i
    (0 : Fin 1) c hc
  let l₂ : (standardSphere 2).points → Λ := fun y =>
    l (standardNumbering 3 (i + ((standardNumbering 2).symm y).succ))
  have hl₂ : ∀ s, l₂ (standardNumbering 2 s) = l (standardNumbering 3 (i + s.succ)) := fun s => by
    simp only [l₂, Equiv.symm_apply_apply]
  let disc : Λ → (standardSphere 1).points → Λ := fun μ _ => LabelSet.dual μ
  let three : Λ → (standardSphere 3).points → Λ := fun μ x =>
    G.label l₂ μ ((standardSphere 3).sumInl (standardSphere 1) x)
  have hone : three LabelSet.one = l := by
    funext x
    obtain ⟨k, rfl⟩ := (standardNumbering 3).surjective x
    by_cases hk : k = i
    · subst hk
      rw [hi]
      exact G.label_left _ _
    obtain ⟨s, rfl⟩ : ∃ s : Fin 2, k = i + s.succ :=
      (by decide : ∀ i k : Fin 3, k ≠ i → ∃ s : Fin 2, k = i + s.succ) i k hk
    have hs : G.collapse (standardNumbering 2 s).1 = ((standardSphere 3).sumInl (standardSphere 1)
        (standardNumbering 3 (i + s.succ))).1 := hG s
    exact (G.label_collapse l₂ _ (standardNumbering 2 s) _ hs).trans (hl₂ s)
  have hdisc : ∀ μ, (fun x => G.label l₂ μ ((standardSphere 3).sumInr (standardSphere 1) x)) =
      disc μ := fun μ => by
    funext x
    obtain ⟨j, rfl⟩ := (standardNumbering 1).surjective x
    rw [Fin.fin_one_eq_zero j]
    exact G.label_right _ _
  have hsum : ∀ μ, G.label l₂ μ = sumLabels (three μ) (disc μ) := fun μ => by
    rw [← hdisc μ]
    exact (sumLabels_restrict _).symm
  have key : Module.finrank ℂ (V.obj (Labeled.mk (standardSphere 2) l₂)) =
      Module.finrank ℂ (V.obj (Labeled.mk (standardSphere 3) l)) := by
    rw [finrank_eq_sum_glueing G l₂, Finset.sum_eq_single LabelSet.one]
    · rw [LinearEquiv.finrank_eq (sumSplit V (hsum LabelSet.one)), Module.finrank_tensorProduct,
        (finrank_disc (disc LabelSet.one)).1 LabelSet.dual_one, mul_one, hone]
    · intro μ _ hμ
      rw [LinearEquiv.finrank_eq (sumSplit V (hsum μ)), Module.finrank_tensorProduct,
        (finrank_disc (disc μ)).2 (mt eq_one_of_dual_eq_one hμ), mul_zero]
    · simp
  rw [← key]
  have h1 : i + (0 : Fin 2).succ = i + 1 := rfl
  have h2 : i + (1 : Fin 2).succ = i + 2 := rfl
  have := finrank_annulus (V := V) l₂
  rwa [hl₂, hl₂, h1, h2] at this

section Side

variable {p q : ((standardSphere 3).union (standardSphere 3)).points}
  {c : Module.RaySpace (TangentSpace (𝓡 2)
      (p : ((standardSphere 3).union (standardSphere 3)).surface.carrier)) →
    Module.RaySpace (TangentSpace (𝓡 2)
      (q : ((standardSphere 3).union (standardSphere 3)).surface.carrier))}
  {G : ((standardSphere 3).union (standardSphere 3)).Glueing p q c (standardSphere 4)}

/-- A side of the glueing `G` on which just the points numbered `j₀`, `j₁` lie carries, besides
them, one glued point, and with the unit there it has the space of those two. -/
theorem finrank_sphereSide
    (σ : (standardSphere 3).points → ((standardSphere 3).union (standardSphere 3)).points)
    (hσ : Function.Injective σ) {j₀ j₁ : Fin 4} (hj : j₀ ≠ j₁)
    (hside : ∀ j, (∃ x, G.collapse (standardPoint 4 j) = (σ x).1) ↔ j = j₀ ∨ j = j₁)
    (l : (standardSphere 4).points → Λ) :
    (l (standardNumbering 4 j₀) = LabelSet.dual (l (standardNumbering 4 j₁)) →
        Module.finrank ℂ (V.obj (Labeled.mk (standardSphere 3)
          fun x => G.label l LabelSet.one (σ x))) = 1) ∧
      (l (standardNumbering 4 j₀) ≠ LabelSet.dual (l (standardNumbering 4 j₁)) →
        Module.finrank ℂ (V.obj (Labeled.mk (standardSphere 3)
          fun x => G.label l LabelSet.one (σ x))) = 0) := by
  obtain ⟨x₀, hx₀⟩ := (hside j₀).2 (Or.inl rfl)
  obtain ⟨x₁, hx₁⟩ := (hside j₁).2 (Or.inr rfl)
  obtain ⟨k₀, rfl⟩ := (standardNumbering 3).surjective x₀
  obtain ⟨k₁, rfl⟩ := (standardNumbering 3).surjective x₁
  have hk : k₀ ≠ k₁ := fun h => hj ((standardNumbering 4).injective (Subtype.ext
    (G.bijOn_collapse.injOn ((G.mem_points_iff _).1 (standardNumbering 4 j₀).2).1
      ((G.mem_points_iff _).1 (standardNumbering 4 j₁).2).1
      (hx₀.trans ((congrArg (fun k => (σ (standardNumbering 3 k)).1) h).trans hx₁.symm)))))
  obtain ⟨i, hi⟩ := (by decide : ∀ a b : Fin 3, a ≠ b →
    ∃ i : Fin 3, (i + 1 = a ∧ i + 2 = b) ∨ (i + 1 = b ∧ i + 2 = a)) k₀ k₁ hk
  have hne : i ≠ k₀ ∧ i ≠ k₁ := (by decide : ∀ i a b : Fin 3,
    (i + 1 = a ∧ i + 2 = b) ∨ (i + 1 = b ∧ i + 2 = a) → i ≠ a ∧ i ≠ b) i k₀ k₁ hi
  set L := fun x => G.label l LabelSet.one (σ x) with hL
  have hi1 : L (standardNumbering 3 i) = LabelSet.one := by
    by_cases hp : σ (standardNumbering 3 i) = p
    · simp only [hL, hp, G.label_left]
    by_cases hq : σ (standardNumbering 3 i) = q
    · simp only [hL, hq, G.label_right, LabelSet.dual_one]
    obtain ⟨y, hy, -⟩ := G.existsUnique_collapse_eq _ hp hq
    obtain ⟨j, rfl⟩ := (standardNumbering 4).surjective y
    rcases (hside j).1 ⟨_, hy⟩ with rfl | rfl
    · exact absurd ((standardNumbering 3).injective (hσ (Subtype.ext (hy.symm.trans hx₀)))) hne.1
    · exact absurd ((standardNumbering 3).injective (hσ (Subtype.ext (hy.symm.trans hx₁)))) hne.2
  have h0 : L (standardNumbering 3 k₀) = l (standardNumbering 4 j₀) :=
    G.label_collapse l _ (standardNumbering 4 j₀) _ hx₀
  have h1 : L (standardNumbering 3 k₁) = l (standardNumbering 4 j₁) :=
    G.label_collapse l _ (standardNumbering 4 j₁) _ hx₁
  have key := finrank_threeSphere_unit (V := V) L i hi1
  rcases hi with ⟨e₁, e₂⟩ | ⟨e₁, e₂⟩ <;> rw [e₁, e₂, h0, h1] at key
  · exact key
  · exact ⟨fun h => key.1 (by rw [h, LabelSet.dual_dual]),
      fun h => key.2 fun h' => h (by rw [h', LabelSet.dual_dual])⟩

end Side

end FarTopology.ConformalBlocks
