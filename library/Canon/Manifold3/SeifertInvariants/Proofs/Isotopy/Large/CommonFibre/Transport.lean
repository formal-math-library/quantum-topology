/-
Regular fibres and vertical tori under homeomorphisms, and fibres common to moved fibrations.
-/
import Canon.Lemmas.FundamentalGroup.FreeLoopValue
import Canon.Manifold3.SeifertInvariants.Proofs.Isotopy.Large.Bounded
import Canon.Manifold3.SeifertInvariants.Proofs.Isotopy.Large.CommonCircle
import Canon.Manifold3.SeifertInvariants.Proofs.Isotopy.Large.VerticalTori

/-!
# Moved fibrations and their vertical tori

A homeomorphism carries regular fibres and vertical tori of a fibration to those of the moved
fibration. When it is isotopic to the identity, the moved torus is commensurable to the first
and the class of its second circles is still the fibre class of the first fibration. A regular
fibre common to two moved fibrations gives one common to the first fibration and a fibration
isotopic to the second.

## Main results

* `Manifold3.SeifertIsotopy.IsVerticalTorus.map`
* `Manifold3.SeifertIsotopy.areCommensurable_of_homotopic`
* `Manifold3.SeifertIsotopy.IsVerticalTorus.isFibreClass_of_homotopic`
* `Manifold3.SeifertIsotopy.HasCommonRegularFibre.exists_of_isotopicTo`
-/

open Set Function Topology FundamentalGroup NormalSurfaces.SeifertClass
open scoped Manifold

noncomputable section

namespace Manifold3.SeifertIsotopy

variable {M : Type} [TopologicalSpace M]

/-- The fibrations have a regular fibre in common. -/
def HasCommonRegularFibre (S S' : SeifertFibration M) : Prop :=
  ∃ x : M, S.fibreMk x ∈ S.regularPart ∧ S'.fibreMk x ∈ S'.regularPart ∧
    ∀ y, S.fibres x y ↔ S'.fibres x y

/-- A fibre-preserving homeomorphism carries regular points to regular points. -/
theorem fibreMk_mem_regularPart_of_iff {S S' : SeifertFibration M} (h : M ≃ₜ M)
    (hfib : ∀ x y, S.fibres x y ↔ S'.fibres (h x) (h y)) {x : M}
    (hx : S.fibreMk x ∈ S.regularPart) : S'.fibreMk (h x) ∈ S'.regularPart := by
  obtain ⟨φ, hφ, _, ⟨a, rfl⟩, ha⟩ := hx
  refine ⟨h ∘ φ, ⟨h.isOpenEmbedding.comp hφ.isOpenEmbedding, hφ.isCoprime, hφ.ne_zero,
    fun b y => ?_⟩, (h ∘ φ) a, mem_range_self a, ?_⟩
  · show S'.fibres (h (φ b)) y ↔ _
    conv_lhs => rw [← h.apply_symm_apply y, ← hfib]
    refine (hφ.rel_iff b _).trans (exists_congr fun θ => ?_)
    rw [comp_apply, h.symm_apply_eq]
  · exact S'.fibreMk_eq_iff.2 ((hfib _ _).1 (S.fibreMk_eq_iff.1 ha))

/-- The moved fibration, seen at moved points. -/
theorem fibres_map_iff (S : SeifertFibration M) (h : M ≃ₜ M) (x y : M) :
    S.fibres x y ↔ (S.map h).fibres (h x) (h y) := by
  show _ ↔ S.fibres (h.symm (h x)) (h.symm (h y))
  rw [h.symm_apply_apply, h.symm_apply_apply]

/-- The moved fibration is isotopic to the first when the motion is isotopic to the identity. -/
theorem isotopicTo_map {S : SeifertFibration M} {A : Set M} {h : M ≃ₜ M}
    (hh : Canon.IsIsotopicToIdRel A h) : (S.map h).IsotopicTo S :=
  SeifertFibration.IsotopicTo.symm (SeifertFibration.isotopicTo_of_isotopicThrough
    (isotopicThrough_of_isIsotopicToIdRel hh) (fibres_map_iff S h))

/-- The images of the fibres are the fibres of the moved fibration. -/
theorem image_mem_classes_map {S : SeifertFibration M} (h : M ≃ₜ M) {L : Set M}
    (hL : L ∈ S.fibres.classes) : h '' L ∈ (S.map h).fibres.classes := by
  obtain ⟨a, rfl⟩ := hL
  refine ⟨h a, Set.ext fun y => ?_⟩
  rw [h.image_eq_preimage_symm, mem_preimage]
  show S.fibres (h.symm y) a ↔ S.fibres (h.symm y) (h.symm (h a))
  rw [h.symm_apply_apply]

/-- Moved vertical tori are vertical. -/
theorem IsVerticalTorus.map {S : SeifertFibration M} {τ : C(Circle × Circle, M)}
    (hτ : IsVerticalTorus S τ) (h : M ≃ₜ M) :
    IsVerticalTorus (S.map h) ((h : C(M, M)).comp τ) := by
  refine ⟨?_, fun p => ?_, fun u => ?_, fun p => ?_⟩
  · obtain ⟨c, hc, hcτ⟩ := hτ.exists_collar
    exact ⟨h ∘ c, h.isOpenEmbedding.comp hc, fun p => congrArg h (hcτ p)⟩
  · intro u v huv
    rw [Canon.fundamentalGroup_map_comp_apply, Canon.fundamentalGroup_map_comp_apply] at huv
    exact hτ.injective_map p
      ((Canon.fundamentalGroup_map_bijective_of_homeomorph h (τ p)).injective huv)
  · have hu := image_mem_classes_map h (hτ.fibre u)
    rw [← range_comp] at hu
    exact hu
  · exact fibreMk_mem_regularPart_of_iff h (fibres_map_iff S h) (hτ.regular p)

/-- Homotopic tori are commensurable. -/
theorem areCommensurable_of_homotopic {τ σ : C(Circle × Circle, M)} (h : τ.Homotopic σ) :
    AreCommensurable τ σ := by
  obtain ⟨H⟩ := h
  refine ⟨(1, 1), (1, 1), H.evalAt (1, 1), ?_⟩
  have e : (FundamentalGroup.map τ (1, 1)).range.map
      (fundamentalGroupMulEquivOfPath (H.evalAt (1, 1))).toMonoidHom =
      (FundamentalGroup.map σ (1, 1)).range := by
    ext y
    constructor
    · rintro ⟨_, ⟨g, rfl⟩, rfl⟩
      exact ⟨g, map_eq_mulEquivOfPath_evalAt H (1, 1) g⟩
    · rintro ⟨g, rfl⟩
      exact ⟨_, ⟨g, rfl⟩, (map_eq_mulEquivOfPath_evalAt H (1, 1) g).symm⟩
  rw [e]

/-- A moved map is homotopic to the map when the motion is isotopic to the identity. -/
theorem homotopic_comp_of_isIsotopicToIdRel {X : Type*} [TopologicalSpace X] {A : Set M}
    {h : M ≃ₜ M} (hh : Canon.IsIsotopicToIdRel A h) (f : C(X, M)) :
    f.Homotopic ((h : C(M, M)).comp f) := by
  obtain ⟨H, hfst, h0, h1, -⟩ := hh
  exact ⟨{
    toFun := fun q => (H (q.1, f q.2)).2
    continuous_toFun := by fun_prop
    map_zero_left := fun x => by simp [h0]
    map_one_left := fun x => by simp [h1] }⟩

/-- **Classes on a homotopic torus.** The class of the second circles of a map of the torus that
is homotopic to a vertical torus is a fibre class at every point. -/
theorem IsVerticalTorus.isFibreClass_of_homotopic (hM : TopManifold.boundary 3 M = ∅)
    {S : SeifertFibration M} {τ σ : C(Circle × Circle, M)} (hτ : IsVerticalTorus S τ)
    (h : τ.Homotopic σ) (p : Circle × Circle) {x : M} (hx : σ p = x) :
    IsFibreClass S (mapOfEq σ hx (torusClass p 0 1)) := by
  subst hx
  obtain ⟨H⟩ := h
  rw [mapOfEq_rfl, map_eq_mulEquivOfPath_evalAt H]
  exact (hτ.isFibreClass p).mulEquivOfPath hM _

/-- **Back to the fibrations.** A regular fibre common to fibrations isotopic to `S` and `S'`
gives one common to `S` and a fibration isotopic to `S'`. -/
theorem HasCommonRegularFibre.exists_of_isotopicTo {R R' S S' : SeifertFibration M}
    (h : HasCommonRegularFibre R R') (hR : R.IsotopicTo S) (hR' : R'.IsotopicTo S') :
    ∃ (S'' : SeifertFibration M) (x : M), S''.IsotopicTo S' ∧
      S.fibreMk x ∈ S.regularPart ∧ S''.fibreMk x ∈ S''.regularPart ∧
      ∀ y, S.fibres x y ↔ S''.fibres x y := by
  obtain ⟨x, hx, hx', hrel⟩ := h
  obtain ⟨f, hf, hfib⟩ := hR
  refine ⟨R'.map (f : M ≃ₜ M), (f : M ≃ₜ M) x,
    ((SeifertFibration.isotopicTo_of_isotopicThrough (Homeomorph.mem_isotopicToOne.1 hf)
      (fibres_map_iff R' _)).symm).trans hR',
    fibreMk_mem_regularPart_of_iff _ hfib hx,
    fibreMk_mem_regularPart_of_iff _ (fibres_map_iff R' _) hx', fun y => ?_⟩
  rw [← (f : M ≃ₜ M).apply_symm_apply y, ← hfib, ← fibres_map_iff, hrel]

end Manifold3.SeifertIsotopy

end
