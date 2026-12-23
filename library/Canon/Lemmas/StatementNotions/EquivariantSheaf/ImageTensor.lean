/-
Pullbacks tensored with the functions on preimages.
-/
import Canon.Lemmas.AlgebraicGeometry.EquivariantSheaf.ComorphismPairing
import Canon.Lemmas.AlgebraicGeometry.EquivariantSheaf.PullTensorSections

/-!
# Pullbacks tensored with the functions on preimages

Let `ρ` be an affine morphism `A ⟶ W` and `p : W ⟶ A` a morphism with `ρ` as a section.  The
pullback of a module along `p`, tensored with the functions on the preimages of opens under `ρ`,
maps to the direct image along `ρ`, by restricting sections and multiplying them with functions.

## Main definitions and results

* `StatementNotions.EquivariantSheaf.imageTensor`
* `StatementNotions.EquivariantSheaf.imageTensorMap`
-/

open CategoryTheory CategoryTheory.Linear CategoryTheory.Linear.RightModule LaurentCoaction
open AlgebraicGeometry AlgebraicGeometry.GradedRingDiagram DirectSum TensorProduct

noncomputable section

namespace StatementNotions.EquivariantSheaf

variable {P Q : Type} [Preorder P] [Preorder Q] {W : GradedRingDiagram P}
  {A : GradedRingDiagram Q} {ρ : Comorphism W A} {p : Map W A}

/-- The functions on the preimages of opens. -/
abbrev imageFunctions (ρ : Comorphism W A) : W.Modules :=
  ρ.directImage.obj (unitSheaf A)

/-- The pullback tensored with the functions on preimages. -/
abbrev imageTensor (ρ : Comorphism W A) (p : Map W A) : A.Modules ⥤ W.Modules :=
  p.pullTensor (imageFunctions ρ)

variable (hρ : ρ.IsSectionOf p)

/-- The function of a section of the bimodule. -/
def sectionValue (A' : A.Site) (B : W.Site) :
    p.tensorSections (imageFunctions ρ) A' B →ₗ[ℂ] A.ring (ρ.base B.pos) :=
  unitValue (⟨ρ.base B.pos, B.wt - A'.wt⟩ : A.Site) ∘ₗ
    (p.tensorSections (imageFunctions ρ) A' B).subtype

theorem sectionValue_mem (A' : A.Site) (B : W.Site)
    (q : p.tensorSections (imageFunctions ρ) A' B) :
    sectionValue A' B q ∈ A.piece (ρ.base B.pos) (B.wt - A'.wt) :=
  unitValue_mem (⟨ρ.base B.pos, B.wt - A'.wt⟩ : A.Site) q.1

/-- A section of the bimodule as a morphism of opens and weights. -/
def sectionHom (A' : A.Site) (B : W.Site) :
    p.tensorSections (imageFunctions ρ) A' B →ₗ[ℂ] (A' ⟶ ρ.siteFunctor.obj B) where
  toFun q := ⟨sectionValue A' B q, sectionValue_mem A' B q, fun h => by
    rw [show q = 0 from Subtype.ext (q.2 fun h' => h (h'.trans (hρ.base_le B.pos)))]
    exact map_zero (sectionValue A' B)⟩
  map_add' q q' := Subtype.ext (map_add (sectionValue A' B) q q')
  map_smul' c q := Subtype.ext (map_smul (sectionValue A' B) c q)

theorem sectionValue_map (A' : A.Site) {B B' : W.Site} (g : B ⟶ B') (h : B.pos ≤ B'.pos)
    (q : p.tensorSections (imageFunctions ρ) A' B) :
    sectionValue A' B' ((p.tensorBimoduleObj (imageFunctions ρ) A').obj.map g q) =
      A.res (ρ.base_monotone h) (sectionValue A' B q) * ρ.app B'.pos g.1 :=
  (unitValue_map (X := A) (ρ.siteFunctor.map ((Site.shiftWeight A'.wt).map g))
    (ρ.base_monotone h) q.1).trans
    (congrArg (fun f => _ * ρ.app B'.pos f) (Site.shiftWeight_map_val A'.wt g))

theorem sectionHom_map (A' : A.Site) {B B' : W.Site} (g : B ⟶ B')
    (q : p.tensorSections (imageFunctions ρ) A' B) :
    sectionHom hρ A' B' ((p.tensorBimoduleObj (imageFunctions ρ) A').obj.map g q) =
      sectionHom hρ A' B q ≫ ρ.siteFunctor.map g := by
  by_cases h : B.pos ≤ B'.pos
  · refine Subtype.ext ((sectionValue_map A' g h q).trans ?_)
    exact (Site.compVal_eq (X := A) (A := A') (B := ⟨ρ.base B.pos, B.wt⟩)
      (D := ⟨ρ.base B'.pos, B'.wt⟩) (sectionHom hρ A' B q).2.2 (ρ.app B'.pos g.1)
      (ρ.base_monotone h)).symm
  · obtain rfl : g = 0 := Subtype.ext (g.2.2 h)
    rw [Functor.map_zero, Functor.map_zero, Limits.comp_zero]
    exact map_zero _

theorem sectionHom_pull {A'' A' : A.Site} (f : A'' ⟶ A') (B : W.Site)
    (q : p.tensorSections (imageFunctions ρ) A' B) :
    sectionHom hρ A'' B (((p.tensorBimodule (imageFunctions ρ)).map f.op).hom.app B q) =
      f ≫ sectionHom hρ A' B q := by
  by_cases h : A'.pos ≤ p.base B.pos
  · have hf : ρ.app B.pos (p.pullFun f B.pos) = A.res (h.trans (hρ.base_le B.pos)) f.1 := by
      rw [p.pullFun_of_le f h, hρ.app_app, A.res_trans]
    refine Subtype.ext ((unitValue_map (X := A) (ρ.siteFunctor.map (p.pullArrow f B))
      (le_refl (ρ.base B.pos)) q.1).trans ?_)
    refine (congrArg₂ (· * ·) (A.res_self _ (sectionValue A' B q)) hf).trans ?_
    refine (mul_comm _ _).trans ?_
    exact (Site.compVal_eq (X := A) (A := A'') (D := ⟨ρ.base B.pos, B.wt⟩) f.2.2
      (sectionValue A' B q) (h.trans (hρ.base_le B.pos))).symm
  · obtain rfl : q = 0 := Subtype.ext (q.2 h)
    refine Eq.trans ?_ ((congrArg (f ≫ ·) (map_zero (sectionHom hρ A' B))).trans
      Limits.comp_zero).symm
    exact (congrArg (sectionHom hρ A'' B) (map_zero _)).trans (map_zero _)

/-- A section and a function of the bimodule, as a section of the direct image. -/
def imageTensorValue (M : A.Modules) (A' : A.Site) (B : W.Site) :
    M.obj.obj A' →ₗ[ℂ] p.tensorSections (imageFunctions ρ) A' B →ₗ[ℂ]
      (ρ.directImage.obj M).obj.obj B :=
  LinearMap.mk₂ ℂ (fun x q => M.obj.map (sectionHom hρ A' B q) x)
    (fun _ _ _ => map_add _ _ _) (fun c _ _ => map_smul _ c _)
    (fun x q q' => by
      rw [map_add, show sectionHom hρ A' B q + sectionHom hρ A' B q' =
        (1 : ℂ) • sectionHom hρ A' B q + sectionHom hρ A' B q' by rw [one_smul], M.property]
      simp
      rfl)
    fun c x q => by
      rw [map_smul, show c • sectionHom hρ A' B q = c • sectionHom hρ A' B q + 0 from
        (add_zero _).symm, M.property, M.obj.map_zero]
      simp
      rfl

/-- The pairing giving the map to the direct image. -/
def imageTensorPairing (M : A.Modules) :
    Pairing (p.tensorBimodule (imageFunctions ρ)) M (ρ.directImage.obj M) where
  app := imageTensorValue hρ M
  naturality A' {B B'} g x q := by
    change p.tensorSections (imageFunctions ρ) A' B at q
    show M.obj.map (sectionHom hρ A' B' ((p.tensorBimoduleObj (imageFunctions ρ) A').obj.map g q))
        x = M.obj.map (ρ.siteFunctor.map g) (M.obj.map (sectionHom hρ A' B q) x)
    rw [sectionHom_map, M.obj.map_comp]
    rfl
  balanced {A'' A'} f B x q := by
    change p.tensorSections (imageFunctions ρ) A' B at q
    show M.obj.map (sectionHom hρ A' B q) (M.obj.map f x) = M.obj.map (sectionHom hρ A'' B
      (((p.tensorBimodule (imageFunctions ρ)).map f.op).hom.app B q)) x
    rw [sectionHom_pull, M.obj.map_comp]
    rfl

/-- **The map from the pullback tensored with the functions on preimages to the direct image.** -/
def imageTensorMap : imageTensor ρ p ⟶ ρ.directImage where
  app M := (imageTensorPairing hρ M).descTensor
  naturality M N χ := (imageTensorPairing hρ M).map_comp_descTensor (imageTensorPairing hρ N) χ
    (ρ.directImage.map χ) fun A' B x q => (app_map χ (sectionHom hρ A' B q) x).symm

theorem imageTensorMap_tensorMk (M : A.Modules) (A' : A.Site) (B : W.Site) (x : M.obj.obj A')
    (q : p.tensorSections (imageFunctions ρ) A' B) :
    ((imageTensorMap hρ).app M).hom.app B
        (tensorMk (p.tensorBimodule (imageFunctions ρ)) M A' B (x ⊗ₜ q)) =
      M.obj.map (sectionHom hρ A' B q) x :=
  congr($((imageTensorPairing hρ M).tensorProj_descTensor).hom.app B
    (incl (fun A => (p.tensorBimodule (imageFunctions ρ)).obj (Opposite.op A)) M A' B
      (x ⊗ₜ q))).trans ((imageTensorPairing hρ M).descAt_incl A' B x q)

theorem sectionValue_castSection (U : P) (e j : ℤ)
    (q : (imageFunctions ρ).obj.obj (⟨U, j⟩ : W.Site)) :
    sectionValue (⟨p.base U, e⟩ : A.Site) (⟨U, e + j⟩ : W.Site)
        (p.castSection (imageFunctions ρ) U e j q) =
      Comorphism.IsSectionOf.imageUnitValue (ρ := ρ) U (totOf (imageFunctions ρ) U j q) := by
  have h := congrArg (Comorphism.IsSectionOf.imageUnitValue (ρ := ρ) U)
    (p.totOf_castSection (imageFunctions ρ) U e j q)
  exact (totUnitValue_totOf (ρ.base U) _ _).symm.trans h

/-- **On an open the map multiplies restricted sections with functions.** -/
theorem totMap_imageTensorMap (M : A.Modules) (U : P) (z : Tot M (p.base U))
    (w : Tot (imageFunctions ρ) U) :
    ρ.totEquiv M U (totMap U ((imageTensorMap hρ).app M) (p.pairTot (imageFunctions ρ) U M z w)) =
      Comorphism.IsSectionOf.imageUnitValue U w • totRes M (hρ.base_le U) z := by
  induction z using DirectSum.induction_on with
  | zero => simp only [map_zero, LinearMap.zero_apply, smul_zero]
  | add z z' hz hz' => simp only [map_add, LinearMap.add_apply, smul_add, hz, hz']
  | of e x =>
    induction w using DirectSum.induction_on with
    | zero => simp only [map_zero, zero_smul]
    | add w w' hw hw' => simp only [map_add, add_smul, hw, hw']
    | of j q =>
      show ρ.totEquiv M U (totMapLin U ((imageTensorMap hρ).app M)
          (p.pairTot (imageFunctions ρ) U M (totOf M _ e x) (totOf _ U j q))) =
        Comorphism.IsSectionOf.imageUnitValue U (totOf _ U j q) •
          totRes M (hρ.base_le U) (totOf M _ e x)
      rw [p.pairTot_totOf, totMapLin_totOf, imageTensorMap_tensorMk, ← sectionValue_castSection]
      exact (smul_totRes_totOf (hρ.base_le U) (sectionHom hρ (⟨p.base U, e⟩ : A.Site)
        (⟨U, e + j⟩ : W.Site) (p.castSection (imageFunctions ρ) U e j q)) x).symm

end StatementNotions.EquivariantSheaf

end
