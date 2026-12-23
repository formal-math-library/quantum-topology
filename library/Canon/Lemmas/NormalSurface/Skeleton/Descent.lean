/-
Families of maps and sets in the tetrahedra that agree on glued faces, in the glued space.
-/
import Canon.Lemmas.NormalSurface.PermPoint
import Canon.NormalSurface.Gluing
import Mathlib.Topology.CompactOpen
import Mathlib.Topology.Homeomorph.Lemmas

/-!
# From the tetrahedra to the glued space

Face-preserving isotopies of the tetrahedra which commute with the identifications of glued faces
make a normal isotopy of the glued space, and sets in the tetrahedra which correspond under these
identifications are the parts of one set of that space.

## Main results

* `TetrahedralGluing.isNormallyIsotopic_of_compatible`: the isotopy.
* `TetrahedralGluing.exists_tetrahedronPart_eq`: the set.
-/

open Set NormalSurface

namespace TetrahedralGluing

variable {τ : Type*} (g : TetrahedralGluing τ)

/-- Glued points differ by the relabelling of their face. -/
theorem glued_iff (p q : Σ _ : τ, stdSimplex ℝ (Fin 4)) :
    g.Glued p q ↔ ∃ a, (p.2 : Fin 4 → ℝ) a = 0 ∧ (g.partner (p.1, a)).1 = q.1 ∧
      q.2 = permPoint (g.vertexMap (p.1, a)) p.2 := by
  refine exists_congr fun a => and_congr_right fun _ => and_congr_right fun _ => ⟨fun h => ?_, ?_⟩
  · refine DFunLike.ext _ _ fun i => ?_
    obtain ⟨c, rfl⟩ := (g.vertexMap (p.1, a)).surjective i
    rw [permPoint_apply]
    exact h c
  · intro h c
    rw [h, permPoint_apply]

/-- **Sets that correspond on glued faces are the parts of one set.** -/
theorem exists_tetrahedronPart_eq (Z : τ → Set (stdSimplex ℝ (Fin 4)))
    (hZ : ∀ t a (x : stdSimplex ℝ (Fin 4)), (x : Fin 4 → ℝ) a = 0 →
      (permPoint (g.vertexMap (t, a)) x ∈ Z (g.partner (t, a)).1 ↔ x ∈ Z t)) :
    ∃ S, ∀ t, g.tetrahedronPart t S = Z t := by
  refine ⟨{z | Quot.lift (fun p : Σ _ : τ, stdSimplex ℝ (Fin 4) => p.2 ∈ Z p.1) ?_ z},
    fun t => rfl⟩
  rintro ⟨t, x⟩ ⟨u, y⟩ h
  obtain ⟨a, ha, rfl, rfl⟩ := (g.glued_iff _ _).1 h
  exact propext (hZ t a x ha).symm

/-- A face-preserving map carries each face of every dimension onto itself. -/
theorem image_setOf_zero_off {φ : stdSimplex ℝ (Fin 4) ≃ₜ stdSimplex ℝ (Fin 4)}
    (h : IsFacePreserving φ) (F : Finset (Fin 4)) :
    φ '' {x : stdSimplex ℝ (Fin 4) | ∀ i ∉ F, (x : Fin 4 → ℝ) i = 0} =
      {x : stdSimplex ℝ (Fin 4) | ∀ i ∉ F, (x : Fin 4 → ℝ) i = 0} := by
  ext y
  constructor
  · rintro ⟨x, hx, rfl⟩ i hi
    exact (h x i).2 (hx i hi)
  · intro hy
    exact ⟨φ.symm y, fun i hi => (h _ i).1 (by rw [φ.apply_symm_apply]; exact hy i hi),
      φ.apply_symm_apply y⟩

/-- **Isotopies of the tetrahedra that agree on glued faces make a normal isotopy.** -/
theorem isNormallyIsotopic_of_compatible {S S' : Set g.space}
    (H : τ → unitInterval → stdSimplex ℝ (Fin 4) ≃ₜ stdSimplex ℝ (Fin 4))
    (hc : ∀ t, Continuous fun p : unitInterval × stdSimplex ℝ (Fin 4) => H t p.1 p.2)
    (h0 : ∀ t x, H t 0 x = x) (hf : ∀ t s, IsFacePreserving (H t s))
    (hglue : ∀ t a s (x : stdSimplex ℝ (Fin 4)), (x : Fin 4 → ℝ) a = 0 →
      H (g.partner (t, a)).1 s (permPoint (g.vertexMap (t, a)) x) =
        permPoint (g.vertexMap (t, a)) (H t s x))
    (hS : ∀ t, H t 1 '' g.tetrahedronPart t S = g.tetrahedronPart t S') :
    g.IsNormallyIsotopic S S' := by
  let fwd (s : unitInterval) : g.space → g.space :=
    Quot.map (fun p => ⟨p.1, H p.1 s p.2⟩) fun ⟨t, x⟩ ⟨u, y⟩ h => by
      obtain ⟨a, ha, rfl, rfl⟩ := (g.glued_iff _ _).1 h
      exact (g.glued_iff _ _).2 ⟨a, (hf t s x a).2 ha, rfl, hglue t a s x ha⟩
  let bwd (s : unitInterval) : g.space → g.space :=
    Quot.map (fun p => ⟨p.1, (H p.1 s).symm p.2⟩) fun ⟨t, x⟩ ⟨u, y⟩ h => by
      obtain ⟨a, ha, rfl, rfl⟩ := (g.glued_iff _ _).1 h
      have ha' : ((H t s).symm x : Fin 4 → ℝ) a = 0 :=
        (hf t s _ a).1 (by rw [Homeomorph.apply_symm_apply]; exact ha)
      refine (g.glued_iff _ _).2 ⟨a, ha', rfl, (Homeomorph.symm_apply_eq _).2 ?_⟩
      rw [hglue t a s _ ha', Homeomorph.apply_symm_apply]
  have hcont : ∀ {f : τ → stdSimplex ℝ (Fin 4) → stdSimplex ℝ (Fin 4)}, (∀ t, Continuous (f t)) →
      Continuous fun p : Σ _ : τ, stdSimplex ℝ (Fin 4) => Quot.mk g.Glued ⟨p.1, f p.1 p.2⟩ :=
    fun hfc => continuous_quot_mk.comp
      (continuous_sigma fun t => continuous_sigmaMk.comp (hfc t))
  let h (s : unitInterval) : g.space ≃ₜ g.space :=
    { toFun := fwd s
      invFun := bwd s
      left_inv := by
        rintro ⟨t, x⟩
        show Quot.mk g.Glued ⟨t, (H t s).symm (H t s x)⟩ = _
        rw [Homeomorph.symm_apply_apply]
      right_inv := by
        rintro ⟨t, x⟩
        show Quot.mk g.Glued ⟨t, H t s ((H t s).symm x)⟩ = _
        rw [Homeomorph.apply_symm_apply]
      continuous_toFun := continuous_quot_lift _ (hcont fun t => (H t s).continuous)
      continuous_invFun := continuous_quot_lift _ (hcont fun t => (H t s).symm.continuous) }
  refine ⟨h, ?_, ?_, ?_, fun s t F => ?_⟩
  · refine (isQuotientMap_quot_mk (r := g.Glued)).continuous_lift_prod_right
      (g := fun p : unitInterval × g.space => h p.1 p.2) ?_
    show Continuous fun p : unitInterval × (Σ _ : τ, stdSimplex ℝ (Fin 4)) =>
      Quot.mk g.Glued ⟨p.2.1, H p.2.1 p.1 p.2.2⟩
    rw [← (Homeomorph.sigmaProdDistrib.symm.trans (Homeomorph.prodComm _ _)).comp_continuous_iff']
    exact continuous_sigma fun t => continuous_quot_mk.comp
      (continuous_sigmaMk.comp ((hc t).comp (continuous_snd.prodMk continuous_fst)))
  · rintro ⟨t, x⟩
    show Quot.mk g.Glued ⟨t, H t 0 x⟩ = _
    rw [h0]
  · refine subset_antisymm ?_ fun z hz => ?_
    · rintro _ ⟨⟨t, x⟩, hx, rfl⟩
      exact ((hS t).subset ⟨x, hx, rfl⟩ :)
    · induction z using Quot.ind with
      | _ p =>
        obtain ⟨t, y⟩ := p
        obtain ⟨x, hx, rfl⟩ := (hS t).superset (show y ∈ g.tetrahedronPart t S' from hz)
        exact ⟨Quot.mk _ ⟨t, x⟩, hx, rfl⟩
  · show fwd s '' g.simplexSet t F = g.simplexSet t F
    rw [simplexSet, image_image]
    conv_rhs => rw [← image_setOf_zero_off (hf t s) F, image_image]
    rfl

end TetrahedralGluing
