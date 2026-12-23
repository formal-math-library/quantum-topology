import Canon.Lemmas.Links3.Proofs.ThreeDIndex.QuadrupleTriangulation
import Canon.Lemmas.Links3.ThreeDIndex.CellTriangulation
import Canon.ThreeDIndex.Invariance.Proofs.Cells.Steps
import Canon.ThreeDIndex.Invariance.Proofs.Transport.Cells

/-!
# Choices of quadruples for all canonical cells

The proof of the invariance of the 3D index chooses quadruples of cusps for every cell of the
canonical decomposition, a cell being given by a vertex `x` of the dual polyhedron in Minkowski
space.  Such a choice describes a triangulation of every polyhedron that moves with the deck
transformations, and every one of these is described by a choice of quadruples.

## Main results

* `Published3.Links.QuadrupleTriangulation.isQuadrupleChoice_iff`: what a choice describes.
* `Published3.Links.QuadrupleTriangulation.exists_isQuadrupleChoice`: every choice of triangulations
  is described.
-/

open Set Function Hyperbolic Hyperbolic.SiteCells Hyperbolic.CompleteStructure
open SpineCalculus SpineCalculus.EpsteinPenner
open scoped MatrixGroups OnePoint Pointwise

namespace Published3.Links.QuadrupleTriangulation

variable {X : Type*} [TopologicalSpace X] {S : CompleteStructure X} {k : ℕ}
  {g : Fin k → SL(2, ℂ)} {hΓ : S.Γ ≤ orientationPreserving} {m l : Fin k → S.Γ}
  {a b : Fin k → ℂ} {h : S.IsCuspCoordinates m l g a b} {hk : 0 < k}

/-- The sets of vertices of the tetrahedra that a family of quadruples of cusps describes. -/
def tetrahedra (R : Finset (Fin 4 → CuspSite hΓ g)) : Set (Set (OnePoint ℂ)) :=
  (fun t : Fin 4 → CuspSite hΓ g => cuspPoint hΓ g '' range t) '' R

/-- The group moves the cusps by the extensions of its isometries to the sphere at infinity. -/
theorem cuspPoint_smul (γ : S.Γ) (v : CuspSite hΓ g) :
    cuspPoint hΓ g (γ • v) = sphereMap γ.1 (cuspPoint hΓ g v) := by
  obtain ⟨A, hA⟩ := MonoidHom.mem_range.1 (hΓ γ.2)
  rw [EpsteinPenner.cuspPoint_smul hA, ← hA, sphereMap_moebius]

/-- The group moves the cells. -/
theorem cellPoints_rep (γ : S.Γ) (x : Space) :
    cellPoints (hΓ := hΓ) h hk ((cuspSiteAction (hΓ := hΓ) hk h).rep γ x) =
      sphereMap γ.1 '' cellPoints (hΓ := hΓ) h hk x := by
  rw [cellPoints, cellPoints, contact_rep, ← Set.image_smul, image_image, image_image]
  exact image_congr fun v _ => cuspPoint_smul γ v

open Classical in
/-- The group moves the tetrahedra. -/
theorem tetrahedra_smul (γ : S.Γ) (R : Finset (Fin 4 → CuspSite hΓ g)) :
    tetrahedra (R.image fun t => γ • t) = Set.image (sphereMap γ.1) '' tetrahedra R := by
  rw [tetrahedra, tetrahedra, Finset.coe_image, image_image, image_image]
  refine image_congr fun t _ => ?_
  rw [← range_comp, ← range_comp, ← range_comp]
  exact congrArg range (funext fun i => cuspPoint_smul γ (t i))

variable (h hk) in
/-- The quadruples of cusps `R x` for the cells `x` describe the triangulations `τ P` of the
polyhedra of the canonical decomposition. -/
def Describes (R : Space → Finset (Fin 4 → CuspSite hΓ g))
    (τ : Set (OnePoint ℂ) → Set (Set (OnePoint ℂ))) : Prop :=
  ∀ x, IsVertex (cuspSites (hΓ := hΓ) hk h) x →
    τ (cellPoints (hΓ := hΓ) h hk x) = tetrahedra (R x)

variable {R R' : Space → Finset (Fin 4 → CuspSite hΓ g)}
  {τ τ' : Set (OnePoint ℂ) → Set (Set (OnePoint ℂ))}

open Classical in
/-- **Choices of quadruples** for all cells are regular ideal triangulations of all polyhedra of the
canonical decomposition that move with the deck transformations, with positive orders of the
vertices of the tetrahedra that move with them as well. -/
theorem isQuadrupleChoice_iff (hg : S.IsEqualVolumeSystem g) (hτ : Describes h hk R τ) :
    IsQuadrupleChoice h hk R ↔ IsCellTriangulation S g τ ∧
      (∀ x, IsVertex (cuspSites (hΓ := hΓ) hk h) x →
        (∀ t ∈ R x, IsPositiveTetrahedron fun i => cuspPoint hΓ g (t i)) ∧
          InjOn (fun t : Fin 4 → CuspSite hΓ g => cuspPoint hΓ g '' range t) (R x)) ∧
      ∀ (γ : S.Γ) x, IsVertex (cuspSites (hΓ := hΓ) hk h) x →
        R ((cuspSiteAction (hΓ := hΓ) hk h).rep γ x) = (R x).image fun t => γ • t := by
  have hcell := isCanonicalCell_iff_exists_isVertex (hΓ := hΓ) h hk hg
  constructor
  · intro H
    refine ⟨fun P hP => ?_, fun x hx =>
      ((isQuadrupleTriangulation_iff h hk x _).1 (H.isTriangulation x hx)).2, H.smul⟩
    obtain ⟨x, hx, rfl⟩ := (hcell P).1 hP
    rw [hτ x hx]
    refine ⟨((isQuadrupleTriangulation_iff h hk x _).1 (H.isTriangulation x hx)).1, fun f hf => ?_⟩
    obtain ⟨γ, hγ, rfl⟩ := (mem_deckMapsAtInfinity_iff S).1 hf
    rw [← cellPoints_rep ⟨γ, hγ⟩, hτ _ (isVertex_rep _ _ hx), H.smul _ x hx, tetrahedra_smul]
  · rintro ⟨H, hpos, hsmul⟩
    refine ⟨fun x hx => (isQuadrupleTriangulation_iff h hk x _).2 ⟨?_, hpos x hx⟩, hsmul⟩
    have := (H _ ((hcell _).2 ⟨x, hx, rfl⟩)).1
    rwa [hτ x hx] at this

/-- Different cells have different sets of ideal vertices. -/
theorem eq_of_cellPoints_eq {x y : Space} (hx : IsVertex (cuspSites (hΓ := hΓ) hk h) x)
    (he : cellPoints (hΓ := hΓ) h hk x = cellPoints (hΓ := hΓ) h hk y) : x = y :=
  hx.eq_of_contact_subset ((image_subset_image_iff (cuspPoint_injective h)).1 he.subset)

variable (h hk) in
/-- Every choice of quadruples describes triangulations of the polyhedra. -/
theorem exists_describes (R : Space → Finset (Fin 4 → CuspSite hΓ g)) :
    ∃ τ, Describes h hk R τ := by
  refine ⟨fun P => {F | ∃ x, IsVertex (cuspSites (hΓ := hΓ) hk h) x ∧
    cellPoints (hΓ := hΓ) h hk x = P ∧ F ∈ tetrahedra (R x)}, fun x hx => ?_⟩
  ext F
  constructor
  · rintro ⟨y, hy, he, hF⟩
    rwa [← eq_of_cellPoints_eq hy he]
  · exact fun hF => ⟨x, hx, rfl, hF⟩

/-- Every regular ideal triangulation of a cell is described by quadruples of cusps. -/
theorem exists_isQuadrupleTriangulation {x : Space} (hx : IsVertex (cuspSites (hΓ := hΓ) hk h) x)
    {T : Set (Set (OnePoint ℂ))}
    (hT : IsRegularIdealTriangulation (cellPoints (hΓ := hΓ) h hk x) T) :
    ∃ R : Finset (Fin 4 → CuspSite hΓ g), IsQuadrupleTriangulation h hk x R ∧ T = tetrahedra R := by
  rw [IsRegularIdealTriangulation, ← coe_cellConfiguration h hk hx] at hT
  obtain ⟨ω, hω, e⟩ := Regular.exists_isSimplicial_of_isRegularTriangulation hT
  obtain ⟨R, hpos, hinj, hf, ha, hreg⟩ := exists_quadruples h hk hx hω
  refine ⟨R, ⟨fun t ht => (hpos t ht).1, fun t ht => (hpos t ht).2.1, hinj, hreg⟩,
    kleinPoint_injective.image_injective.image_injective ?_⟩
  have hrange (t : Fin 4 → CuspSite hΓ g) :
      kleinPoint '' (cuspPoint hΓ g '' range t) = range fun i => sitePoint (t i) := by
    rw [← range_comp, ← range_comp]
    rfl
  rw [e, tetrahedra, image_image]
  ext F
  constructor
  · rintro ⟨G, hG, rfl⟩
    obtain ⟨t, ht, hGt⟩ := ha G hG
    exact ⟨t, ht, (hrange t).trans hGt.symm⟩
  · rintro ⟨t, ht, rfl⟩
    obtain ⟨G, hG, hGt⟩ := hf t ht
    exact ⟨G, hG, hGt.trans (hrange t).symm⟩

variable (h hk) in
/-- **Every choice of triangulations of the polyhedra is described by a choice of quadruples.** -/
theorem exists_isQuadrupleChoice (hg : S.IsEqualVolumeSystem g) (hτ : IsCellTriangulation S g τ) :
    ∃ R : Space → Finset (Fin 4 → CuspSite hΓ g),
      IsQuadrupleChoice h hk R ∧ Describes h hk R τ := by
  classical
  have hcell := isCanonicalCell_iff_exists_isVertex (hΓ := hΓ) h hk hg
  set ρ := cuspSiteAction (hΓ := hΓ) hk h
  let _ : MulAction S.Γ Space :=
    { smul := fun γ x => ρ.rep γ x
      one_smul := fun x => show ρ.rep 1 x = x by rw [map_one]; rfl
      mul_smul := fun γ δ x => show ρ.rep (γ * δ) x = ρ.rep γ (ρ.rep δ x) by rw [map_mul]; rfl }
  obtain ⟨R, h₁, h₂⟩ := Filling.exists_equivariant_choice
    (D := {x | IsVertex (cuspSites (hΓ := hΓ) hk h) x})
    (fun γ x hx => isVertex_rep ρ γ hx) (fun γ x hx e => ρ.free γ x hx.1.mem_future e)
    (fun γ R => R.image fun t => γ • t)
    (fun γ δ R => by simp [Finset.image_image, Function.comp_def, mul_smul])
    (fun x R => IsVertex (cuspSites (hΓ := hΓ) hk h) x →
      IsQuadrupleTriangulation h hk x R ∧ τ (cellPoints (hΓ := hΓ) h hk x) = tetrahedra R)
    (fun γ x hx R hR _ => ⟨(hR hx).1.smul hx γ, by
      have h₁ := (hτ _ ((hcell _).2 ⟨x, hx, rfl⟩)).2 _
        ((mem_deckMapsAtInfinity_iff S).2 ⟨γ.1, γ.2, rfl⟩)
      rw [← cellPoints_rep γ, (hR hx).2, ← tetrahedra_smul] at h₁
      exact h₁⟩)
    (fun x hx => (exists_isQuadrupleTriangulation hx
      (hτ _ ((hcell _).2 ⟨x, hx, rfl⟩)).1).imp fun R hR _ => hR)
  exact ⟨R, ⟨fun x hx => (h₂ x hx hx).1, h₁⟩, fun x hx => (h₂ x hx hx).2⟩

end Published3.Links.QuadrupleTriangulation
