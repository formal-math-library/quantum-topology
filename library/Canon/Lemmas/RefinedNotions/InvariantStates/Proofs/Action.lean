/-
The action of the symmetries of marked spheres on coupons follows braids.
-/
import Canon.Lemmas.TopologicalTheories.ConformalBlocks.Skein.Proofs.HandleTransport
import Canon.Lemmas.RefinedNotions.InvariantStates.FramedBraid
import Canon.Lemmas.RefinedNotions.InvariantStates.LetterMaps
import Canon.Lemmas.RefinedNotions.InvariantStates.Letters
import Canon.Lemmas.RefinedNotions.InvariantStates.Proofs.Readings

/-!
# Symmetries of marked spheres act by framed braids

Let the first point of a standard sphere be transparent and the others have any colours.  Every
diffeomorphism that fixes the first point acts on the vectors of morphisms by a morphism that
follows its framed braid.

## Main definitions and results

* `RefinedNotions.InvariantStates.Acts`: a diffeomorphism acts like a framed braid.
* `RefinedNotions.InvariantStates.exists_acts`: every diffeomorphism that fixes the first point acts
  like its framed braid.
-/

open BordismB BordismB.MarkedSurface CategoryTheory MonoidalCategory DGGPR Set Function
open DefectTQFT.MappingCylinder BraidRep
open Braid.BraidGroup (toPerm)
open DefectTQFT.RTDefect (colourUpper orderedTensor)
open TensorCat (tensorWord braidAt twistAt)
open FarTopology.ConformalBlocks (SurfaceDecoration)
open FarTopology.ConformalBlocks.Skein BordismPresentation.ModularFunctor
open scoped Manifold ContDiff Topology

noncomputable section

namespace RefinedNotions.InvariantStates

variable {C : Type 1} [Category.{0} C] [Preadditive C] [Linear ℂ C] [MonoidalCategory C]
  [BraidedCategory C] [RightRigidCategory C] {θ : 𝟭 C ≅ 𝟭 C} {r : ℂ}
  (Z : DefectTQFT.RTTheory ℂ θ r) {n : ℕ} (δ : SurfaceDecoration (standardSphere (n + 1)))

section Cylinders

variable {Z δ}

omit [Preadditive C] [Linear ℂ C] [BraidedCategory C] in
/-- A diffeomorphism that carries colours to equal ones carries the marked points to such. -/
theorem sameRays_coloured
    (φ : Morphism.MarkedDiffeo (standardSphere (n + 1)) (standardSphere (n + 1)))
    {c c' : Fin (n + 1) → C} {p : Fin (n + 1) → Fin (n + 1)}
    (hp : ∀ k, φ.1 (standardPoint (n + 1) k) = standardPoint (n + 1) (p k))
    (hc : ∀ k, c' (p k) = c k) :
    SameRays (MarkedPoint.map φ.1 '' (colouredSphere δ c).marks) (colouredSphere δ c').marks := by
  refine FarTopology.ConformalBlocks.sameRays_decorate φ (fun x => ?_) fun x => by simp
  obtain ⟨k, rfl⟩ := (standardNumbering (n + 1)).surjective x
  have e : (⟨φ.1 (standardNumbering (n + 1) k).1, (φ.2.apply_mem_points_iff _).2
      (standardNumbering (n + 1) k).2⟩ : (standardSphere (n + 1)).points) =
        standardNumbering (n + 1) (p k) := Subtype.ext (hp k)
  refine (congrArg (fun y => c' ((standardNumbering (n + 1)).symm y)) e).trans ?_
  refine (congrArg c' (_root_.Equiv.symm_apply_apply _ _)).trans ((hc k).trans ?_)
  exact (congrArg c (_root_.Equiv.symm_apply_apply _ _)).symm

omit [Preadditive C] [Linear ℂ C] [BraidedCategory C] in
/-- A diffeomorphism that carries colours to equal ones has a mapping cylinder. -/
theorem exists_colouredCylinder
    (φ : Morphism.MarkedDiffeo (standardSphere (n + 1)) (standardSphere (n + 1)))
    {c c' : Fin (n + 1) → C} {p : Fin (n + 1) → Fin (n + 1)}
    (hp : ∀ k, φ.1 (standardPoint (n + 1) k) = standardPoint (n + 1) (p k))
    (hc : ∀ k, c' (p k) = c k) :
    ∃ M : DecoratedCobordism (colouredSphere δ c) (colouredSphere δ c'),
      M.IsMappingCylinder φ.1 :=
  exists_cylinder_of_preserves _ φ.2.1 (sameRays_coloured φ hp hc)

/-- Mapping cylinders compose. -/
theorem map_cylinder_trans
    {φ ψ : Morphism.MarkedDiffeo (standardSphere (n + 1)) (standardSphere (n + 1))}
    {c c' c'' : Fin (n + 1) → C} {p : Fin (n + 1) → Fin (n + 1)}
    (hp : ∀ k, ψ.1 (standardPoint (n + 1) k) = standardPoint (n + 1) (p k))
    (hc : ∀ k, c'' (p k) = c' k)
    {M : DecoratedCobordism (colouredSphere δ c) (colouredSphere δ c'')}
    (hM : M.IsMappingCylinder (φ.trans ψ).1)
    {A : DecoratedCobordism (colouredSphere δ c) (colouredSphere δ c')}
    (hA : A.IsMappingCylinder φ.1)
    {B : DecoratedCobordism (colouredSphere δ c') (colouredSphere δ c'')}
    (hB : B.IsMappingCylinder ψ.1) : Z.map M = Z.map A ≫ Z.map B := by
  have hS : Subsingleton (AlgebraicTopology.singularCohomologyB ℝ
      (standardSphere (n + 1)).surface.carrier ℝ 1) :=
    AlgebraicTopology.subsingleton_singularCohomology_one_sphere ℝ ℝ le_rfl
  obtain ⟨X, hX, e⟩ := comp_of_sameRays (R := colouredSphere δ c) (S := colouredSphere δ c')
    (T := colouredSphere δ c'') ψ.2.1 (Submodule.ext fun x => by
      obtain rfl : x = 0 := hS.elim _ _
      simp only [Submodule.zero_mem]) (sameRays_coloured ψ hp hc)
    Z.isGraphTQFT.1 ⟨A, hA, rfl⟩ ⟨B, hB, rfl⟩
  rw [← e]
  exact map_eq_of_isMappingCylinder Z.isGraphTQFT.1 hM hX

end Cylinders

variable (V : ∀ X : Fin n → C, (𝟙_ C ⟶ orderedTensor X) → Z.obj (colouredSphere δ (rowColour X)))

/-- The diffeomorphism fixes the first point, moves the others like the braid `β` and acts on
coupons by morphisms that follow `β`, whose strand `i` makes `t i` full turns. -/
structure Acts (φ : Morphism.MarkedDiffeo (standardSphere (n + 1)) (standardSphere (n + 1)))
    (β : Braid.BraidGroup n) (t : Fin n → ℤ) : Prop where
  first : φ.1 (standardPoint (n + 1) 0) = standardPoint (n + 1) 0
  strand (i : Fin n) : φ.1 (standardPoint (n + 1) i.rev.succ) =
    standardPoint (n + 1) (toPerm n β i).rev.succ
  map (X Y : Fin n → C) (h : ∀ i, X i = Y (toPerm n β i)) :
    ∃ W : orderedTensor X ⟶ orderedTensor Y, IsIso W ∧ Follows θ β t X Y W ∧
      ∀ M : DecoratedCobordism (colouredSphere δ (rowColour X)) (colouredSphere δ (rowColour Y)),
        M.IsMappingCylinder φ.1 → ∀ u, (Z.map M).hom (V X u) = V Y (u ≫ W)

variable {Z δ V} {φ ψ : Morphism.MarkedDiffeo (standardSphere (n + 1)) (standardSphere (n + 1))}
  {β γ : Braid.BraidGroup n} {t t' : Fin n → ℤ}

/-- The permutation of the points of the sphere. -/
def pointPerm (β : Braid.BraidGroup n) (k : Fin (n + 1)) : Fin (n + 1) :=
  Fin.cases 0 (fun j => (toPerm n β j.rev).rev.succ) k

/-- A diffeomorphism that fixes the first point and moves the others like a braid, on all points. -/
theorem apply_standardPoint (h₀ : φ.1 (standardPoint (n + 1) 0) = standardPoint (n + 1) 0)
    (h : ∀ i : Fin n, φ.1 (standardPoint (n + 1) i.rev.succ) =
      standardPoint (n + 1) (toPerm n β i).rev.succ) (k : Fin (n + 1)) :
    φ.1 (standardPoint (n + 1) k) = standardPoint (n + 1) (pointPerm β k) := by
  cases k using Fin.cases with
  | zero => exact h₀
  | succ j =>
    have := h j.rev
    rwa [Fin.rev_rev] at this

/-- The points move like the braid. -/
theorem Acts.apply (h : Acts Z δ V φ β t) (k : Fin (n + 1)) :
    φ.1 (standardPoint (n + 1) k) = standardPoint (n + 1) (pointPerm β k) :=
  apply_standardPoint h.first h.strand k

omit [Preadditive C] [Linear ℂ C] [BraidedCategory C] [RightRigidCategory C] in
/-- A braid that carries rows to each other carries the colours of the points to each other. -/
theorem rowColour_pointPerm {X Y : Fin n → C} (h : ∀ i, X i = Y (toPerm n β i))
    (k : Fin (n + 1)) : rowColour Y (pointPerm β k) = rowColour X k := by
  cases k using Fin.cases with
  | zero => rfl
  | succ j =>
    simp only [pointPerm, Fin.cases_succ, rowColour, Fin.cons_succ, Fin.rev_rev, h]

/-- Isotopic diffeomorphisms act alike. -/
theorem Acts.isotopic (hi : Morphism.Isotopic φ ψ) (h : Acts Z δ V φ β t) :
    Acts Z δ V ψ β t where
  first := (hi.apply_eq (standardNumbering (n + 1) _).2).symm.trans h.first
  strand i := (hi.apply_eq (standardNumbering (n + 1) _).2).symm.trans (h.strand i)
  map X Y hX := by
    obtain ⟨W, hW, hf, hM⟩ := h.map X Y hX
    exact ⟨W, hW, hf, fun M hM' => hM M (isMappingCylinder_of_isotopic hi.symm hM')⟩

/-- The identity acts like the trivial braid. -/
theorem Acts.refl :
    Acts Z δ V ⟨Diffeomorph.refl _ _ _, Morphism.isMarkedDiffeo_refl _⟩ 1 0 where
  first := rfl
  strand i := by
    rw [map_one]
    rfl
  map X Y hX := by
    obtain rfl : X = Y := funext fun i => by simpa using hX i
    refine ⟨𝟙 _, inferInstance, follows_id θ X, fun M hM u => ?_⟩
    rw [Category.comp_id]
    exact congrArg (fun f => f.hom (V X u)) (Z.isGraphTQFT.1.map_id _ M hM)

/-- One diffeomorphism after another acts like the product. -/
theorem Acts.trans (h : Acts Z δ V φ β t) (h' : Acts Z δ V ψ γ t') :
    Acts Z δ V (φ.trans ψ) (γ * β) fun i => t i + t' (toPerm n β i) where
  first := (congrArg ψ.1 h.first).trans h'.first
  strand i := (congrArg ψ.1 (h.strand i)).trans ((h'.strand _).trans (by rw [map_mul]; rfl))
  map X Y hX := by
    have h₁ (i) : X i = Y (toPerm n γ (toPerm n β i)) := by
      simpa using hX i
    obtain ⟨W, hW, hf, hA⟩ := h.map X (fun i => Y (toPerm n γ i)) h₁
    obtain ⟨W', hW', hf', hB⟩ := h'.map (fun i => Y (toPerm n γ i)) Y fun i => rfl
    obtain ⟨A, hA'⟩ := exists_colouredCylinder (δ := δ) φ h.apply
      (rowColour_pointPerm (Y := fun i => Y (toPerm n γ i)) h₁)
    obtain ⟨B, hB'⟩ := exists_colouredCylinder (δ := δ) ψ h'.apply
      (rowColour_pointPerm (X := fun i => Y (toPerm n γ i)) (Y := Y) fun i => rfl)
    refine ⟨W ≫ W', inferInstance, hf.comp hf', fun M hM u => ?_⟩
    rw [map_cylinder_trans h'.apply (rowColour_pointPerm fun i => rfl) hM hA' hB']
    refine (congrArg (Z.map B).hom (hA A hA' u)).trans ((hB B hB' _).trans ?_)
    rw [Category.assoc]

/-- The inverse acts like the inverse. -/
theorem Acts.symm (h : Acts Z δ V φ β t) :
    Acts Z δ V ⟨φ.1.symm, φ.2.symm⟩ β⁻¹ fun i => -t (toPerm n β⁻¹ i) := by
  have first : φ.1.symm (standardPoint (n + 1) 0) = standardPoint (n + 1) 0 :=
    (congrArg φ.1.symm h.first.symm).trans (φ.1.symm_apply_apply _)
  have strand (i : Fin n) : φ.1.symm (standardPoint (n + 1) i.rev.succ) =
      standardPoint (n + 1) (toPerm n β⁻¹ i).rev.succ := by
    have e := h.strand ((toPerm n β).symm i)
    rw [_root_.Equiv.apply_symm_apply] at e
    rw [map_inv]
    exact (congrArg φ.1.symm e.symm).trans (φ.1.symm_apply_apply _)
  refine ⟨first, strand, fun X Y hX => ?_⟩
  have hY (i) : Y i = X (toPerm n β i) := by
    have e := hX (toPerm n β i)
    rw [map_inv] at e
    exact (e.trans (congrArg Y ((toPerm n β).symm_apply_apply i))).symm
  obtain ⟨W, hW, hf, hM⟩ := h.map Y X hY
  obtain ⟨A, hA⟩ := exists_colouredCylinder (δ := δ) φ h.apply (rowColour_pointPerm hY)
  refine ⟨inv W, inferInstance, hf.inv, fun M hM' u => ?_⟩
  obtain ⟨I, -, hI⟩ := DecoratedCobordism.exists_isMappingCylinder
    (DGGPR.SurfaceIso.refl (colouredSphere δ (rowColour Y)))
  have hI' : I.IsMappingCylinder (φ.trans ⟨φ.1.symm, φ.2.symm⟩).1 := by
    have e : (φ.trans ⟨φ.1.symm, φ.2.symm⟩).1 = Diffeomorph.refl _ _ _ :=
      Diffeomorph.ext fun x => φ.1.symm_apply_apply x
    rw [e]
    exact hI
  have e := (Z.isGraphTQFT.1.map_id _ I hI).symm.trans (map_cylinder_trans (φ := φ)
    (ψ := ⟨φ.1.symm, φ.2.symm⟩) (apply_standardPoint first strand)
    (rowColour_pointPerm hX) hI' hA hM')
  have e' : u = (u ≫ inv W) ≫ W := by simp
  conv_lhs => rw [e', ← hM A hA]
  exact (congrArg (fun f => f.hom (V Y (u ≫ inv W))) e).symm

/-- A half twist of neighbours moves the points like a generator. -/
theorem pointPerm_σ (i : Fin (n - 1)) (k : Fin (n + 1)) :
    pointPerm (Braid.BraidGroup.σ i.rev) k =
      Equiv.swap (leftMark i).succ ((leftMark i).succ + 1) k := by
  have hi : (i : ℕ) + 1 < n := by have := i.isLt; omega
  have h₁ : (leftMark i).succ = (⟨i.rev + 1, by rw [Fin.val_rev]; omega⟩ : Fin n).rev.succ :=
    Fin.ext (by simp [leftMark, Fin.val_rev]; omega)
  have h₂ : (leftMark i).succ + 1 = (⟨i.rev, by rw [Fin.val_rev]; omega⟩ : Fin n).rev.succ :=
    Fin.ext (by
      rw [Fin.val_add_one_of_lt (Fin.lt_def.2 (by simp [leftMark]; omega))]
      simp [leftMark, Fin.val_rev]
      omega)
  cases k using Fin.cases with
  | zero =>
    rw [h₂, h₁]
    exact (Equiv.swap_apply_of_ne_of_ne (Fin.succ_ne_zero _).symm (Fin.succ_ne_zero _).symm).symm
  | succ j =>
    rw [h₂, h₁, Equiv.swap_comm]
    have e := ((Fin.succ_injective n).comp Fin.rev_injective).map_swap
      (⟨i.rev, by rw [Fin.val_rev]; omega⟩ : Fin n) ⟨i.rev + 1, by rw [Fin.val_rev]; omega⟩ j.rev
    simp only [Function.comp_apply, Fin.rev_rev] at e
    exact e

variable (Z δ)

/-- **Symmetries act by framed braids.**  The vector of a morphism into a row is that of the solid
ball with this morphism on a coupon.  Every diffeomorphism with a framed braid acts on these vectors
like this braid. -/
theorem exists_acts (M₀ : CGP.UnitBall.Model) :
    ∃ V : ∀ X : Fin n → C, (𝟙_ C ⟶ orderedTensor X) → Z.obj (colouredSphere δ (rowColour X)),
      (∀ X, Injective (V X)) ∧
      (∃ g : (ClosedOrientedManifold.sphere 2).carrier ≃ₘ^∞⟮𝓡 2, 𝓡 2⟯
          (standardSphere (n + 1)).surface.carrier, ∀ X : Fin n → C,
        (∃ K : DecoratedCobordism (faceSphere (RibbonDiagramB.boundary (wordRow (rowWord X))))
            (colouredSphere δ (rowColour X)), K.IsMappingCylinder g) ∧
        ∀ K : DecoratedCobordism (faceSphere (RibbonDiagramB.boundary (wordRow (rowWord X))))
            (colouredSphere δ (rowColour X)), K.IsMappingCylinder g →
          ∀ u, V X u = (Z.map K).hom (ballState Z M₀ (u ≫ (rowIso X).hom))) ∧
      ∀ φ β t, HasBraid φ β t → Acts Z δ V φ β t := by
  obtain ⟨R, ⟨g, hg⟩, hturn, hhalf⟩ := exists_reading Z M₀ δ
  let V (X : Fin n → C) (u : 𝟙_ C ⟶ orderedTensor X) := R (rowColour X) (u ≫ (rowIso X).hom)
  have turn (l : Fin n) :
      Acts Z δ V (pointTurn (n + 1) l.rev.succ 1) 1 fun i => if i = l then 1 else 0 := by
    refine ⟨pointTurn_apply _ _ _ _, fun i => (pointTurn_apply _ _ _ _).trans (by
      rw [map_one]
      rfl), fun X Y hX => ?_⟩
    obtain rfl : X = Y := funext fun i => by simpa using hX i
    obtain ⟨A, D, hA, hl⟩ := exists_rowWord_eq X l
    have := isIso_twistAt θ A (X l) D
    refine ⟨_, inferInstance, follows_twistAt θ X l A _ D hl hA, fun M hM u => ?_⟩
    refine (hturn _ l.rev A _ D hA (by rw [hl, Fin.val_rev]; omega) M hM _).trans
      (congrArg (R (rowColour X)) ?_)
    simp only [Category.assoc, Iso.inv_hom_id, Category.comp_id]
  have half (hn : 2 ≤ n + 1) (i : Fin (n - 1)) :
      Acts Z δ V (halfTurn (n + 1) hn (leftMark i).succ) (Braid.BraidGroup.σ i.rev) 0 := by
    have key (k) := (halfTurn_apply (n + 1) hn (leftMark i).succ k).trans
      (congrArg (standardPoint (n + 1)) (pointPerm_σ i k).symm)
    refine ⟨key 0, fun k => (key _).trans (by
      simp only [pointPerm, Fin.cases_succ, Fin.rev_rev]
      rfl), fun X Y hX => ?_⟩
    have hX' (k) : X k = Y (Braid.BraidGroup.adjSwap n i.rev k) := by
      rw [hX, Braid.BraidGroup.toPerm_σ]
    obtain ⟨A, U, W, D, h₁, h₂, hl⟩ := exists_rowWord_swap i.rev fun k => (hX' k).symm
    have := isIso_braidAt A U W D
    refine ⟨_, inferInstance, follows_braidAt θ X Y i.rev A U W D hl h₁ hX' h₂, fun M hM u => ?_⟩
    refine (hhalf hn _ _ i A U W D (fun a => ?_) h₁ h₂ (by rw [hl, Fin.val_rev]; omega) M hM
      _).trans (congrArg (R (rowColour Y)) ?_)
    · rw [← pointPerm_σ]
      exact rowColour_pointPerm hX a
    · simp only [Category.assoc, Iso.inv_hom_id, Category.comp_id]
  refine ⟨V, fun s u u' h => (cancel_mono _).1 ((R _).injective h), ⟨g, fun s =>
    ⟨(hg _).1, fun K hK u => (hg _).2 K hK _⟩⟩, fun φ β t h => ?_⟩
  induction h with
  | refl => exact .refl
  | turn l => exact turn l
  | half hn i => exact half hn i
  | trans _ _ h h' => exact h.trans h'
  | symm _ h => exact h.symm
  | isotopic hi _ h => exact h.isotopic hi

end RefinedNotions.InvariantStates
