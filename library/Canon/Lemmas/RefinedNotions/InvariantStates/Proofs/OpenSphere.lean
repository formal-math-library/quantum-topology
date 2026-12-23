/-
The boundary spheres of drawn balls and the standard sphere without its first point.
-/
import Canon.Lemmas.RefinedNotions.InvariantStates.FirstPoint
import Canon.Lemmas.RefinedNotions.InvariantStates.Proofs.Action

/-!
# The points on the boundary of a drawn ball

The letters of a word are points on the boundary of a drawn ball.  A parametrisation of the standard
sphere by this boundary carries the last letter, a transparent one, to its first point and the other
letters to the other points, in the opposite order.

## Main definitions and results

* `RefinedNotions.InvariantStates.letterMark`: the point of a letter.
* `RefinedNotions.InvariantStates.openSphere`: the standard sphere without its first point.
* `RefinedNotions.InvariantStates.exists_ballCylinder`: the parametrisation without the last letter.
-/

open BordismB BordismB.MarkedSurface CategoryTheory MonoidalCategory DGGPR Set Function
open DefectTQFT.MappingCylinder
open FarTopology.ConformalBlocks (SurfaceDecoration)
open FarTopology.ConformalBlocks.Skein BordismPresentation.ModularFunctor
open scoped Manifold ContDiff Topology

noncomputable section

namespace RefinedNotions.InvariantStates

section Marks

variable {C : Type 1}

/-- The point of the letter `V` in the place `k` of a word, on the boundary of a drawn ball. -/
def letterMark (k : ℕ) (V : C) : MarkedPoint C (ClosedOrientedManifold.sphere 2) where
  pt := facePoint (1 / 2, wordPos k + 1 / 2)
  positive := true
  vec := mfderiv 𝓘(ℝ, ℝ × ℝ) (𝓡 2) facePoint (1 / 2, wordPos k + 1 / 2) (1, 0)
  vec_ne_zero h := one_ne_zero (congrArg Prod.fst
    (injective_mfderiv_facePoint _ (h.trans (map_zero _).symm)) : (1 : ℝ) = 0)
  colour := V

/-- Different places are different points. -/
theorem letterMark_pt_injective {V W : C} {k l : ℕ}
    (h : (letterMark k V).pt = (letterMark l W).pt) : k = l := by
  have h' : wordPos k + 1 / 2 = wordPos l + 1 / 2 := congrArg Prod.snd (injective_facePoint h)
  have h2 : ((1 : ℝ) / 2) ^ k = (1 / 2) ^ l := by
    simp only [wordPos] at h'
    linarith
  exact pow_right_injective₀ (by norm_num) (by norm_num) h2

/-- The points of a word on the boundary of a drawn ball. -/
theorem marks_faceSphere {N : ℕ} (c : Fin N → C) :
    (faceSphere (RibbonDiagramB.boundary (wordRow (List.ofFn c)))).marks =
      range fun k : Fin N => letterMark k (c k) := by
  have key {k : ℕ} {V : C} (a : (RibbonDiagramB.boundary (wordRow (List.ofFn c))).pts)
      (ha : a.1 = (((1 / 2 : ℝ), wordPos k + 1 / 2), ((1 : ℝ), (0 : ℝ)), V, true)) :
      faceMark (RibbonDiagramB.boundary (wordRow (List.ofFn c))) a = letterMark k V := by
    obtain ⟨a, h⟩ := a
    subst ha
    rfl
  refine Subset.antisymm ?_ ?_
  · rintro _ ⟨⟨a, ha⟩, rfl⟩
    have h := ha
    rw [boundary_wordRow_pts] at h
    obtain ⟨k, hk⟩ := h
    exact ⟨k.cast List.length_ofFn,
      ((key ⟨a, ha⟩ hk.symm).trans (congrArg _ (List.get_ofFn c k))).symm⟩
  · rintro _ ⟨k, rfl⟩
    have h : (((1 / 2 : ℝ), wordPos k + 1 / 2), ((1 : ℝ), (0 : ℝ)), c k, true) ∈
        (RibbonDiagramB.boundary (wordRow (List.ofFn c))).pts := by
      rw [boundary_wordRow_pts]
      exact ⟨k.cast List.length_ofFn.symm, by simp⟩
    exact ⟨⟨_, h⟩, key ⟨_, h⟩ rfl⟩

end Marks

variable {C : Type 1} [Category.{0} C] [MonoidalCategory C] [RightRigidCategory C] {n : ℕ}
  {δ : SurfaceDecoration (standardSphere (n + 1))}

/-- The standard sphere with the colours of a row on the points after the first. -/
abbrev openSphere (δ : SurfaceDecoration (standardSphere (n + 1))) (X : Fin n → C) :
    DecoratedSurface C :=
  δ.decorate (fun p => rowColour X ((standardNumbering (n + 1)).symm p))
    {standardNumbering (n + 1) 0}ᶜ

/-- A diffeomorphism that fixes the first point and carries colours to equal ones has a mapping
cylinder without this point. -/
theorem exists_openCylinder
    (φ : Morphism.MarkedDiffeo (standardSphere (n + 1)) (standardSphere (n + 1)))
    (h₀ : φ.1 (standardPoint (n + 1) 0) = standardPoint (n + 1) 0) {X Y : Fin n → C}
    {p : Fin (n + 1) → Fin (n + 1)}
    (hp : ∀ k, φ.1 (standardPoint (n + 1) k) = standardPoint (n + 1) (p k))
    (hc : ∀ k, rowColour Y (p k) = rowColour X k) :
    ∃ M : DecoratedCobordism (openSphere δ X) (openSphere δ Y), M.IsMappingCylinder φ.1 := by
  refine exists_cylinder_of_preserves _ φ.2.1
    (FarTopology.ConformalBlocks.sameRays_decorate φ (fun x => ?_) fun x => not_congr ?_)
  · obtain ⟨k, rfl⟩ := (standardNumbering (n + 1)).surjective x
    have e : (⟨φ.1 (standardNumbering (n + 1) k).1, (φ.2.apply_mem_points_iff _).2
        (standardNumbering (n + 1) k).2⟩ : (standardSphere (n + 1)).points) =
          standardNumbering (n + 1) (p k) := Subtype.ext (hp k)
    refine (congrArg (fun y => rowColour Y ((standardNumbering (n + 1)).symm y)) e).trans ?_
    refine (congrArg (rowColour Y) (_root_.Equiv.symm_apply_apply _ _)).trans ((hc k).trans ?_)
    exact (congrArg (rowColour X) (_root_.Equiv.symm_apply_apply _ _)).symm
  · exact ⟨fun h => Subtype.ext (φ.1.injective ((congrArg Subtype.val h).trans h₀.symm)),
      fun h => Subtype.ext
        ((congrArg (fun y : (standardSphere (n + 1)).points => φ.1 y) h).trans h₀)⟩

section Parametrisation

variable (hC : ∃ A : C, A ≠ 𝟙_ C)
  {g : (ClosedOrientedManifold.sphere 2).carrier ≃ₘ^∞⟮𝓡 2, 𝓡 2⟯
    (standardSphere (n + 1)).surface.carrier}
  (hg : ∀ X : Fin n → C, ∃ K : DecoratedCobordism (faceSphere (RibbonDiagramB.boundary
    (wordRow (rowWord X)))) (colouredSphere δ (rowColour X)), K.IsMappingCylinder g)

include hC hg

/-- A map that carries the ends of drawn balls to the points of the sphere, whatever the colours,
carries the last one to the first point. -/
theorem apply_letterMark_last (V : C) : g (letterMark n V).pt = standardPoint (n + 1) 0 := by
  obtain ⟨A, hA⟩ := hC
  obtain ⟨K, hK⟩ := hg fun _ => A
  have hm : letterMark n (𝟙_ C) ∈ (faceSphere (RibbonDiagramB.boundary
      (wordRow (rowWord fun _ : Fin n => A)))).marks := by
    rw [rowWord, marks_faceSphere]
    exact ⟨Fin.last n, by simp [rowColour]⟩
  obtain ⟨_, ⟨y, -, rfl⟩, hpt, -, hcol, -⟩ :=
    (sameRays_of_isMappingCylinder hK).1 _ (mem_image_of_mem _ hm)
  obtain ⟨j, rfl⟩ := (standardNumbering (n + 1)).surjective y
  have hcol : rowColour (fun _ : Fin n => A) j = 𝟙_ C :=
    (congrArg (rowColour fun _ => A) (_root_.Equiv.symm_apply_apply _ _)).symm.trans hcol
  cases j using Fin.cases with
  | zero => exact hpt.symm
  | succ j => exact (hA hcol).elim

/-- It carries the other ones to the other points, in the opposite order. -/
theorem apply_letterMark (k : Fin n) (V : C) :
    g (letterMark k V).pt = standardPoint (n + 1) k.rev.succ := by
  classical
  obtain ⟨A, hA⟩ := hC
  obtain ⟨K, hK⟩ := hg fun i => if i = k then A else 𝟙_ C
  have hm : letterMark k A ∈ (faceSphere (RibbonDiagramB.boundary
      (wordRow (rowWord fun i : Fin n => if i = k then A else 𝟙_ C)))).marks := by
    rw [rowWord, marks_faceSphere]
    exact ⟨k.castSucc, by simp [rowColour, Fin.rev_castSucc]⟩
  obtain ⟨_, ⟨y, -, rfl⟩, hpt, -, hcol, -⟩ :=
    (sameRays_of_isMappingCylinder hK).1 _ (mem_image_of_mem _ hm)
  obtain ⟨j, rfl⟩ := (standardNumbering (n + 1)).surjective y
  have hcol : rowColour (fun i : Fin n => if i = k then A else 𝟙_ C) j = A :=
    (congrArg (rowColour fun i : Fin n => if i = k then A else 𝟙_ C)
      (_root_.Equiv.symm_apply_apply _ _)).symm.trans hcol
  cases j using Fin.cases with
  | zero => exact (hA hcol.symm).elim
  | succ j =>
    have hj : k.rev = j := by
      by_contra h
      refine hA (hcol.symm.trans (if_neg fun e => h ?_))
      rw [← e, Fin.rev_rev]
    rw [hj]
    exact hpt.symm

/-- Such a map has mapping cylinders without the first point too. -/
theorem exists_ballCylinder (X : Fin n → C) :
    ∃ K : DecoratedCobordism (faceSphere (RibbonDiagramB.boundary (wordRow (List.ofFn X))))
      (openSphere δ X), K.IsMappingCylinder g := by
  have hlast := apply_letterMark_last hC hg (𝟙_ C)
  obtain ⟨K, hK⟩ := hg X
  obtain ⟨ψ, hψ, -⟩ := id hK
  have h := sameRays_of_isMappingCylinder hK
  have hm := marks_faceSphere fun k : Fin (n + 1) => rowColour X k.rev
  have hX (k : Fin n) : rowColour X k.castSucc.rev = X k := by
    rw [Fin.rev_castSucc, rowColour, Fin.cons_succ, Fin.rev_rev]
  refine exists_cylinder_of_preserves
    (S := faceSphere (RibbonDiagramB.boundary (wordRow (List.ofFn X)))) (T := openSphere δ X) g
    hψ.preserves ⟨?_, ?_⟩
  · rintro _ ⟨p, hp, rfl⟩
    rw [marks_faceSphere] at hp
    obtain ⟨k, rfl⟩ := hp
    have hk : letterMark k (X k) ∈ (faceSphere (RibbonDiagramB.boundary
        (wordRow (rowWord X)))).marks := by
      rw [rowWord, hm]
      exact ⟨k.castSucc, by simp only [hX, Fin.val_castSucc]⟩
    obtain ⟨_, ⟨y, -, rfl⟩, hpt, hq⟩ := h.1 _ (mem_image_of_mem _ hk)
    refine ⟨_, mem_image_of_mem _ fun hy => ?_, hpt, hq⟩
    have e : g (letterMark k (X k)).pt = g (letterMark n (𝟙_ C)).pt :=
      hpt.symm.trans ((congrArg Subtype.val hy).trans hlast.symm)
    exact k.isLt.ne (letterMark_pt_injective (g.injective e))
  · rintro _ ⟨y, hy, rfl⟩
    obtain ⟨_, ⟨p, hp, rfl⟩, hpt, hq⟩ := h.2 _ (mem_image_of_mem _ (mem_univ y))
    rw [rowWord, hm] at hp
    obtain ⟨k, rfl⟩ := hp
    refine ⟨_, mem_image_of_mem _ ?_, hpt, hq⟩
    rw [marks_faceSphere]
    cases k using Fin.lastCases with
    | last => exact (hy (Subtype.ext (hpt.symm.trans hlast))).elim
    | cast k => exact ⟨k, by simp only [hX, Fin.val_castSucc]⟩

end Parametrisation

end RefinedNotions.InvariantStates
