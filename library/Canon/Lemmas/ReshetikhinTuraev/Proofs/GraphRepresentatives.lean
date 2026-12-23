/-
The graph invariant of a modular category, on any representatives of the simple objects.
-/
import Canon.Lemmas.ReshetikhinTuraev.Proofs.KirbyObject
import Canon.Lemmas.TensorCat.RibbonScalarDim

/-!
# The graph invariant on any representatives of the simple objects

The invariant of a closed 3-manifold with a ribbon graph is a sum over the colourings of a surgery
link by simple objects, one from each isomorphism class.  It does not depend on the choice of these
objects.

## Main results

* `ReshetikhinTuraev.eval_eq_of_isRecolouring`: isomorphic colours of annuli give one value.
* `ReshetikhinTuraev.isGraphInvariant_iff_of_complete`.
-/

open CategoryTheory MonoidalCategory Set RibbonGraphB RibbonGraphB.Diagram Metric TensorCat
open DefectTQFT.RT
open scoped Manifold ContDiff

noncomputable section

universe v u

namespace ReshetikhinTuraev

variable {k : Type v} [Field k] {C : Type u} [Category.{v} C] [Preadditive C] [Linear k C]
  [MonoidalCategory C] [BraidedCategory C] [RigidCategory C] {θ : 𝟭 C ≅ 𝟭 C} {m : ℕ}

/-- The value of a diagram in a modular category depends only on the isomorphism classes of the
colours of its annuli. -/
theorem eval_eq_of_isRecolouring (hθ : IsModular k θ)
    {Λ Λ₁ Λ₂ : Diagram (Boundary.empty : Boundary C) Boundary.empty}
    {κ : Fin m → Fin Λ.graph.ribbons} (hκ : Function.Injective κ)
    (hann : ∀ j, Λ.graph.annular (κ j) = true) (hdir : ∀ j, Λ.graph.dir (κ j) = true)
    {X Y : Fin m → C} (e : ∀ j, X j ≅ Y j) (h₁ : Λ.IsRecolouring κ X Λ₁)
    (h₂ : Λ.IsRecolouring κ Y Λ₂) {G₁ G₂ : RibbonDiagramB C .unit .unit}
    (hG₁ : Λ₁.IsPresentedBy G₁) (hG₂ : Λ₂.IsPresentedBy G₂) :
    RibbonDiagramB.eval θ G₁ = RibbonDiagramB.eval θ G₂ := by
  have := hθ.1.1
  have := hθ.1.1.monoidalPreadditiveB
  have := IsLocallyFinite.hasFiniteBiproducts k C
  let Λ₀ := Λ.recolourAnnuli hann fun _ => ⨁ X
  let κ₀ : Fin m → Fin Λ₀.graph.ribbons := κ
  obtain ⟨s, x, h, hs⟩ := Λ₀.exists_hasChords (κ := κ₀) hκ hdir
  have hcol (j : Fin m) : Λ₀.colouring.ribbon (κ₀ j) = ⨁ X :=
    Λ.annuliColours_apply hκ (fun _ => ⨁ X) j
  simp only [hcol] at h
  have hΛ {Z : Fin m → C} {Λ' : Diagram (Boundary.empty : Boundary C) Boundary.empty}
      (h' : Λ.IsRecolouring κ Z Λ') : Λ₀.IsRecolouring κ₀ Z Λ' :=
    isRecolouring_of_isRecolouring (Λ.figure_recolourAnnuli hκ hann _) (fun _ => rfl) h'
  let r (j : Fin m) : Retract (X j) (⨁ X) :=
    ⟨Limits.biproduct.ι X j, Limits.biproduct.π X j, by simp⟩
  let r' (j : Fin m) : Retract (Y j) (⨁ X) :=
    ⟨(e j).inv ≫ Limits.biproduct.ι X j, Limits.biproduct.π X j ≫ (e j).hom, by simp⟩
  obtain ⟨W, hW⟩ := h.exists_figure_eq (fun j => (r j).r ≫ (r j).i) finite_univ
  have hval := (presentedVal_eq_of_retract (κ := κ₀) hθ r hκ hann h hs hW (hΛ h₁)).symm.trans
    (presentedVal_eq_of_retract (κ := κ₀) hθ r' hκ hann h hs (hW.trans (by simp [r, r'])) (hΛ h₂))
  rw [presentedVal_of_isPresentedBy hθ.1.2 hG₁, presentedVal_of_isPresentedBy hθ.1.2 hG₂] at hval
  exact (cancel_mono _).1 ((cancel_epi _).1 hval)

variable {J : Type*} [Fintype J] (V : J → C) [∀ j, Simple (V j)]
  (hinj : ∀ i j, Nonempty (V i ≅ V j) → i = j)
  (hsurj : ∀ X : C, Simple X → ∃ j, Nonempty (X ≅ V j))
  {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  [IsManifold I ∞ M] {o : Manifold.Orientation I M} {D : k}

include hinj hsurj

/-- **`ReshetikhinTuraev.IsGraphInvariant` is independent of the representatives**: the link may be
coloured by the members of any finite family of simple objects with exactly one member in each
isomorphism class. -/
theorem isGraphInvariant_iff_of_complete {T : InManifold C o} {n : ℤ} {z : k} :
    IsGraphInvariant k θ D T n z ↔
      (IsModular k θ ∧ ∀ X : C, Simple X → IsSimpleObject k X) ∧ D ^ 2 = premodularDim k θ ∧
        ∃ (m : ℕ) (L : Knot.Link (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) m)
          (Tb : Knot.Tube L) (φ : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1 → M)
          (Λ : Diagram (Boundary.empty : Boundary C) Boundary.empty)
          (κ : Fin m → Fin Λ.graph.ribbons) (F : (Fin m → J) → k),
          CGP.IsSurgeryPresentation Tb φ Λ κ T ∧
          (∀ col : Fin m → J, ∃ Λ' G, Λ.IsRecolouring κ (fun j => V (col j)) Λ' ∧
            Λ'.IsPresentedBy G ∧ RibbonDiagramB.eval θ G = F col • 𝟙 (𝟙_ C)) ∧
          z = anomalyFactor k θ D n * (surgeryFactor k θ D ((L.linkingMatrix fun j =>
              (Tb.corePair j).sphereLinkingNumber 0 1).map (Int.cast : ℤ → ℝ)).signature m *
            ∑ col, (∏ j, ribbonScalarDim k θ (V (col j))) * F col) := by
  let σ : J ≃ TensorCat.SimpleClass C := SimpleClass.equivOfComplete V hinj hsurj
  have e (j : J) : V j ≅ (σ j).out := (SimpleClass.nonempty_out_mk_iso (V j)).some.symm
  refine and_congr_right fun hθ => and_congr_right fun _ => ?_
  have hΛ {m : ℕ} {L : Knot.Link (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) m}
      {Tb : Knot.Tube L} {φ : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1 → M}
      {Λ : Diagram (Boundary.empty : Boundary C) Boundary.empty} {κ : Fin m → Fin Λ.graph.ribbons}
      (h : CGP.IsSurgeryPresentation Tb φ Λ κ T) {X Y : Fin m → C} (i : ∀ j, X j ≅ Y j) {c : k}
      (hc : ∃ Λ' G, Λ.IsRecolouring κ X Λ' ∧ Λ'.IsPresentedBy G ∧
        RibbonDiagramB.eval θ G = c • 𝟙 (𝟙_ C)) :
      ∃ Λ' G, Λ.IsRecolouring κ Y Λ' ∧ Λ'.IsPresentedBy G ∧
        RibbonDiagramB.eval θ G = c • 𝟙 (𝟙_ C) := by
    have hann := fun j => (h.2.2.1 j).1
    obtain ⟨Λ₁, G₁, h₁, hG₁, he⟩ := hc
    obtain ⟨Λ₂, h₂⟩ := Λ.exists_isRecolouring_of_annular κ h.2.1 hann Y
    obtain ⟨G₂, hG₂⟩ := Λ₂.exists_isPresentedBy_expression
    exact ⟨Λ₂, G₂, h₂, hG₂, (eval_eq_of_isRecolouring hθ.1 h.2.1 hann
      (fun j => (h.2.2.1 j).2.1) i h₁ h₂ hG₁ hG₂).symm.trans he⟩
  have hsum [Fintype (TensorCat.SimpleClass C)] {m : ℕ}
      (F : (Fin m → TensorCat.SimpleClass C) → k) :
      ∑ col, (∏ j, ribbonScalarDim k θ (V (col j))) * F (σ ∘ col) =
        ∑ col, (∏ j, ribbonScalarDim k θ (col j).out) * F col :=
    Fintype.sum_equiv ((Equiv.refl _).arrowCongr σ) _ _ fun col =>
      congrArg (· * _) (Finset.prod_congr rfl fun c _ => ribbonScalarDim_eq_of_iso k θ (e (col c)))
  constructor
  · rintro ⟨_, m, L, Tb, φ, Λ, κ, F, h, hF, hz⟩
    exact ⟨m, L, Tb, φ, Λ, κ, fun col => F (σ ∘ col), h, fun col =>
      hΛ h (fun j => (e (col j)).symm) (hF (σ ∘ col)), by rw [hz, hsum]⟩
  · rintro ⟨m, L, Tb, φ, Λ, κ, F, h, hF, hz⟩
    have := Fintype.ofEquiv J σ
    obtain ⟨F, rfl⟩ : ∃ F' : (Fin m → TensorCat.SimpleClass C) → k, F = fun col => F' (σ ∘ col) :=
      ⟨fun col => F (σ.symm ∘ col), funext fun col => by simp [← Function.comp_assoc]⟩
    refine ⟨inferInstance, m, L, Tb, φ, Λ, κ, F, h, fun col => ?_, by rw [hz, hsum]⟩
    obtain ⟨col, rfl⟩ := σ.surjective.comp_left col
    exact hΛ h (fun j => e (col j)) (hF col)

end ReshetikhinTuraev

end
