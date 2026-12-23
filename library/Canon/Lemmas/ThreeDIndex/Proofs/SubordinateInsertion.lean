/-
Subordinate triangulations are those constructed by insertions.
-/
import Canon.Lemmas.ThreeDIndex.Proofs.InsertionChoices
import Canon.ThreeDIndex.Invariance.Proofs
import Canon.ThreeDIndex.Invariance.Proofs.Classification.ReadLayout

/-!
# Subordinate triangulations by construction

The class of triangulations subordinate to the canonical decomposition is constructed by inserting
a regular triangulation into each cell and layered tetrahedra into the pillow at each face.  This
is what `TuraevViro.GluedTetrahedra.IsSubordinate` describes: the lifts of a triangulation fill the
cells exactly when the triangulation is made of inserted tetrahedra.

## Main results

* `SpineCalculus.exists_isReading_of_isReading`: triangulations laid out by one layout are read
  along it together.
* `SpineCalculus.isSubordinate_iff_exists_isInsertion`
-/

noncomputable section

open Set Function Hyperbolic Hyperbolic.SiteCells Hyperbolic.CompleteStructure TuraevViro
  TuraevViro.GluedTetrahedra
open SpineCalculus.EpsteinPenner SpineCalculus.Filling SpineCalculus.Realisation
open scoped Manifold MatrixGroups OnePoint Classical

namespace SpineCalculus

variable {M : Type*} [TopologicalSpace M] [T2Space M] [CompactSpace M]
  [ChartedSpace (EuclideanHalfSpace 3) M] {S : CompleteStructure ↥((𝓡∂ 3).interior M)}
  {k : ℕ} {g : Fin k → SL(2, ℂ)}

section

variable {hS : S.IsOriented} {m l : Fin k → S.Γ} {a b : Fin k → ℂ}
  {h : S.IsCuspCoordinates m l g a b} {hk : 0 < k} {L : Layout (CuspSite hS g)}
  {R : Space → Finset (Fin 4 → CuspSite hS g)} {T T₁ : GluedTetrahedra M}
  {v : T.Lift S → Fin 4 → OnePoint ℂ} {v₁ : T₁.Lift S → Fin 4 → OnePoint ℂ}

/-- Two triangulations laid out by one layout are read along it together. -/
theorem exists_isReading_of_isReading (hg : S.IsEqualVolumeSystem g) (hL : IsChoiceLayout h hk R L)
    (hT : IsLaidOut h hk R L T v) (hT₁ : IsLaidOut h hk R L T₁ v₁)
    {node₁ : T₁.Lift S → Node (CuspSite hS g)} (N : IsReading h hk L v₁ node₁)
    (hmove : ∀ (γ : S.Γ) x, node₁ (Lift.smul γ x) = moveNode γ (node₁ x)) :
    ∃ node : T.Lift S → Node (CuspSite hS g), IsReading h hk L v node ∧
      ∀ (γ : S.Γ) x, node (Lift.smul γ x) = moveNode γ (node x) := by
  let _ := cuspAction hS
  obtain ⟨Φ, hiso, hequiv, heven⟩ := exists_isLiftIso_of_isLaidOut hg hL hT hT₁
  let e : S.Γ × T.Tet ≃ T.Lift S := Lift.pairEquiv
  let e₁ : S.Γ × T₁.Tet ≃ T₁.Lift S := Lift.pairEquiv
  have hv : ∀ p c, (hT.isRealised.development.liftVert p c).1 = v (e p) c :=
    Lift.liftVert_cuspDevelopment hS v _ _
  have hv₁ : ∀ p c, (hT₁.isRealised.development.liftVert p c).1 = v₁ (e₁ p) c :=
    Lift.liftVert_cuspDevelopment hS v₁ _ _
  let F : T.Lift S ≃ T₁.Lift S := (e.symm.trans Φ).trans e₁
  have hF : ∀ p, F (e p) = e₁ (Φ p) := fun p => congrArg (fun q => e₁ (Φ q)) (e.symm_apply_apply p)
  have hσ : ∀ x, ∃ σ : Equiv.Perm (Fin 4), Equiv.Perm.sign σ = 1 ∧ v₁ (F x) ∘ σ = v x ∧
      ∀ c, F (nextSide (x, c)).1 = (nextSide (F x, σ c)).1 := fun x => by
    obtain ⟨p, rfl⟩ := e.surjective x
    obtain ⟨σ, hσ⟩ := hiso.exists_perm p
    refine ⟨σ, heven p σ hσ, funext fun c => ?_, fun c => ?_⟩
    · rw [comp_apply, hF, ← hv₁, hσ, hv]
    · have h1 : e _ = neighbourLift (e p) c := Lift.pairEquiv_liftNb_eq hS v
        hT.isRealised.hasIdealVertices hT.isRealised.isParabolicFixedPoint
        (isGlued_neighbourLift (e p) c)
      have h2 : e₁ _ = neighbourLift (e₁ (Φ p)) (σ c) := Lift.pairEquiv_liftNb_eq hS v₁
        hT₁.isRealised.hasIdealVertices hT₁.isRealised.isParabolicFixedPoint
        (isGlued_neighbourLift (e₁ (Φ p)) (σ c))
      show F (neighbourLift (e p) c) = neighbourLift (F (e p)) (σ c)
      rw [hF, ← h1, ← h2, hF]
      exact congrArg e₁ (hiso.map_nb hσ c)
  refine ⟨node₁ ∘ F, ⟨hT.isRealised.hasIdealVertices, N.bijOn.comp (bijOn_univ.2 F.bijective),
    fun x => ?_, fun x A s hx => ?_, fun ⟨x, c⟩ t ht => ?_⟩, fun γ x => ?_⟩
  · obtain ⟨σ, -, hvx, -⟩ := hσ x
    rw [← hvx, σ.surjective.range_comp]
    exact N.range_v (F x)
  · obtain ⟨σ, hs, hvx, -⟩ := hσ x
    have := N.isPositive (F x) A s hx
    rw [isPositiveTetrahedron_iff_pointsDet_pos] at this ⊢
    rwa [← hvx, pointsDet_comp, hs, Units.val_one, Int.cast_one, one_mul]
  · obtain ⟨σ, -, hvx, hnb⟩ := hσ x
    rw [comp_apply, comp_apply, hnb]
    refine N.mate (F x, σ c) t (ht.trans ?_)
    rw [sideVertices, sideVertices, ← hvx, image_comp]
    exact congrArg _ ((image_compl_eq (s := {c}) σ.bijective).trans (by rw [image_singleton]; rfl))
  · obtain ⟨p, rfl⟩ := e.surjective x
    rw [comp_apply, comp_apply, ← hmove, ← Lift.pairEquiv_mul, hF, hF, hequiv, Lift.pairEquiv_mul]

end

open CellInsertion in
/-- **Subordinate triangulations are those constructed by insertions**: of a regular triangulation
into each canonical cell and of layered tetrahedra into the pillow between the cells at each
face. -/
theorem isSubordinate_iff_exists_isInsertion {r : ℕ} (hM : Nonempty (Manifold3.BoundaryTori M r))
    (hS : S.IsCuspedManifold) (hg : S.IsEqualVolumeSystem g) (T : GluedTetrahedra M) :
    T.IsSubordinate S ↔ T.IsOrientedIdeal ∧ ∃ (I : CellInsertion)
      (v : T.Lift S → Fin 4 → OnePoint ℂ) (piece : T.Lift S → Piece),
        I.IsInsertion S g ∧ I.IsMadeOf g v piece := by
  obtain ⟨hΓ, -, hX⟩ := hS
  obtain ⟨⟨c, -⟩, -⟩ := id hg
  have hk := pos_of_cuspBasis c hX
  obtain ⟨m, l, a, b, h⟩ := exists_isCuspCoordinates hg
  constructor
  · intro hT
    obtain ⟨v, hv, hfill⟩ := exists_isFilled_canonicalCell hΓ hg hT
    have hR := isQuadrupleChoice_solidQuadruples (hΓ := hΓ) h hk hv hg hfill
    obtain ⟨L₀, hL₀⟩ := hR.exists_isChoiceLayout
    obtain ⟨L, hL, -, -, -, hTL⟩ := exists_isLaidOut_of_isRealised hg
      ⟨hT.1, hv, hfill, fun _ _ => rfl⟩ hL₀
    obtain ⟨Q⟩ := hL.isEquivariant.nonempty_orbitData hL.isLayout
    obtain ⟨T₁, e, v₁, hT₁, H⟩ := exists_unfolding hM hL Q
    obtain ⟨node, N, hmove⟩ := exists_isReading_of_isReading hg hL hTL
      (H.isLaidOut hL hg hR hT₁) (H.isReading hL.isLayout hL.isEquivariant) fun γ x => by
        rw [IsUnfolding.node, H.address_smul, moveNode_mul]
        rfl
    obtain ⟨I, hI, hIL⟩ := exists_insertion hg hL.isLayout hL.isEquivariant fun A hA =>
      hL.isRegularTriangulation hR hA
    exact ⟨hT.1, I, v, _, hI, hIL.isMadeOf hL.isLayout hg N hmove⟩
  · rintro ⟨hT, I, v, piece, hI, P⟩
    obtain ⟨L, hL, hIL⟩ := hI.exists_layout (hS := hΓ) (h := h) (hk := hk) hg
    obtain ⟨node, N⟩ := hIL.exists_isReading hL hg P
    refine ⟨hT, k, g, v, hg, P.hasIdealVertices, N.isFilled hL hg fun A hA => ?_⟩
    have := hI.regular _ ((isCanonicalCell_iff (hS := hΓ) h hk hg _).2 ⟨A, hA, rfl⟩)
    rw [hIL.simplices A hA] at this
    simpa only [points, Finset.coe_image, Finset.mem_image, exists_exists_and_eq_and] using this

end SpineCalculus

end
