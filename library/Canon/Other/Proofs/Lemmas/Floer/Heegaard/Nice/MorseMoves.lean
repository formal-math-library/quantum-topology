import Canon.Other.Proofs.Lemmas.Manifold.MorseFlow.Knot.Middle
import Canon.Other.Proofs.Lemmas.Manifold.Surface.Twists.CompactIsotopy

/-!
# Curves read off from a flow which carries a knot

Two families of circles with two points on a surface are read off from a flow which carries a
knot when an orientation preserving identification with a middle surface takes them to the cores
of the saddles and to the feet of the two arcs of the knot. An isotopy of the surface which keeps
the two points can be applied to the second family.

## Main definitions

* `Canon.Floer.Heegaard.IsReadFromKnotFlow`: the relation.

## Main results

* `Canon.Floer.Heegaard.IsReadFromKnotFlow.image_beta`: closure under isotopies of the second
  family.
-/

noncomputable section

open Set Filter Function
open scoped Manifold ContDiff

namespace Canon.Floer.Heegaard

variable {S : Type*} [TopologicalSpace S] [ChartedSpace (EuclideanSpace ℝ (Fin 2)) S]
  [IsManifold (𝓡 2) ∞ S] {n : ℕ}

/-- The circles `a`, `b` and the points `w`, `z` are read off from a flow which carries `K`: they
are the lower and the upper cores and the upper and the lower foot on a middle surface identified
with the surface, in some numbering of the saddles. -/
def IsReadFromKnotFlow (o : ManifoldOrientation (𝓡 2) S) (M : ClosedOrientedManifold 3)
    (K : Circle → M.carrier) (a b : Fin n → Set S) (w z : S) : Prop :=
  ∃ (H : HeegaardFlow M) (m : H.MiddleSurface) (e : m.surface.carrier ≃ₘ⟮𝓡 2, 𝓡 2⟯ S)
    (p : Fin n ≃ H.zeros 1) (q : Fin n ≃ H.zeros 2),
    H.toLinearZeroFlow.CarriesKnot K ∧ IsOrientationPreserving m.surface.orientation o e ∧
      (∀ i, a i = e '' m.comingFrom (p i).1) ∧ (∀ i, b i = e '' m.reverse.comingFrom (q i).1) ∧
      w = e (m.upperFoot K) ∧ z = e (m.lowerFoot K)

variable {o : ManifoldOrientation (𝓡 2) S} {M : ClosedOrientedManifold 3}
  {K : Circle → M.carrier} {a b : Fin n → Set S} {w z : S}

/-- An isotopy of the surface supported off the two points is realised by a change of the flow:
it moves the second family by its end. -/
theorem IsReadFromKnotFlow.image_beta (h : IsReadFromKnotFlow o M K a b w z) {U : Set S}
    {f : S → S} (hf : IsIsotopicToIdIn (𝓡 2) U f) (hw : w ∉ U) (hz : z ∉ U) :
    IsReadFromKnotFlow o M K a (fun i => f '' b i) w z := by
  obtain ⟨H, m, e, p, q, hK, ho, ha, hb, hwe, hze⟩ := h
  obtain ⟨Φ, hΦ, hΦ', h0, rfl, C, -, hCU, hfix⟩ := hf
  let Ψ : ℝ → (m.surface.carrier ≃ₘ⟮𝓡 2, 𝓡 2⟯ m.surface.carrier) :=
    fun t => (e.trans (Φ t)).trans e.symm
  have hΨ : ContMDiff (𝓘(ℝ).prod (𝓡 2)) (𝓡 2) ∞ fun x : ℝ × m.surface.carrier => Ψ x.1 x.2 :=
    e.symm.contMDiff.comp (hΦ.comp (contMDiff_fst.prodMk (e.contMDiff.comp contMDiff_snd)))
  have hΨ' : ContMDiff (𝓘(ℝ).prod (𝓡 2)) (𝓡 2) ∞
      fun x : ℝ × m.surface.carrier => (Ψ x.1).symm x.2 :=
    e.symm.contMDiff.comp (hΦ'.comp (contMDiff_fst.prodMk (e.contMDiff.comp contMDiff_snd)))
  have hΨ0 : ∀ y, Ψ 0 y = y := fun y =>
    show e.symm (Φ 0 (e y)) = y by rw [h0, e.symm_apply_apply]
  have hfix' : ∀ y, e y ∉ U → ∀ t, Ψ t y = y := fun y hy t =>
    show e.symm (Φ t (e y)) = y by rw [hfix t _ (mt (@hCU _) hy), e.symm_apply_apply]
  have hu := hfix' _ (hwe ▸ hw)
  have hl := hfix' _ (hze ▸ hz)
  obtain ⟨hfu, hfl⟩ := m.upperFoot_lowerFoot_isotopySurface hK hΨ hΨ' hΨ0 hu hl
  refine ⟨_, m.isotopySurface hΨ hΨ' hΨ0, e,
    p.trans (Equiv.subtypeEquivRight fun x => by rw [m.isotopyFlow_zeros]),
    q.trans (Equiv.subtypeEquivRight fun x => by rw [m.isotopyFlow_zeros]),
    m.carriesKnot_isotopyFlow hK hΨ hΨ' hΨ0 hu hl, ho, fun i => ?_, fun i => ?_,
    hwe.trans (congrArg e hfu.symm), hze.trans (congrArg e hfl.symm)⟩
  · rw [ha i]
    exact congrArg (image e) (m.comingFrom_isotopySurface hΨ hΨ' hΨ0 (p i).1).symm
  · show Φ 1 '' b i = _
    rw [hb i]
    erw [m.comingFrom_reverse_isotopySurface hΨ hΨ' hΨ0]
    refine (image_image (Φ 1) e _).trans ((image_image e (Ψ 1) _).trans ?_).symm
    exact image_congr fun y _ => e.apply_symm_apply _

end Canon.Floer.Heegaard

end
