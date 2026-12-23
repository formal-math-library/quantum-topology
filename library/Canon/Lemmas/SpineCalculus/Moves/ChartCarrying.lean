/-
Linked triangulations that differ only inside one chart.
-/
import Canon.Lemmas.SpineCalculus.Moves.CarrierEdges
import Canon.Lemmas.SpineCalculus.Moves.ChartRigidity

/-!
# Rigidity of linked triangulations inside a chart

Two linked triangulations with the same gluing pattern and the same link, whose tetrahedra differ
only inside a chart of the space that the changed tetrahedra cover and where they agree on the
boundary sphere, are isotopic by an isotopy supported inside the chart.

## Main results

* `SpineCalculus.LinkedTriangulation.exists_carrying_of_chart`: the isotopy and the carrying.
-/

noncomputable section

open Set Metric TuraevViro
open scoped unitInterval

namespace SpineCalculus.LinkedTriangulation

variable {M S E : Type*} [TopologicalSpace M] [T2Space M] [TopologicalSpace S]
  [NormedAddCommGroup E] [NormedSpace ℝ E] [ProperSpace E]

/-- Two linked triangulations with one pattern, one link and the same tetrahedra outside a chart,
agreeing on the sphere of the chart, are carried one to the other by an isotopy supported in
it. -/
theorem exists_carrying_of_chart (Θ : S ≃ₜ closedBall (0 : E) 1) {φ : S → M} (hφ : Continuous φ)
    (hinj : ∀ x y, ‖(Θ x : E)‖ < 1 → φ y = φ x → y = x)
    (hopen : IsOpen (φ '' {x | ‖(Θ x : E)‖ < 1})) {X Y : LinkedTriangulation M}
    (e : X.tri.Tet ≃ Y.tri.Tet) (π : X.tri.Tet → Equiv.Perm (Fin 4))
    (hpattern : ∀ t u x y, tetMap X.quasiRegular t x = tetMap X.quasiRegular u y ↔
      tetMap Y.quasiRegular (e t) (renamePoint (π t) x) =
        tetMap Y.quasiRegular (e u) (renamePoint (π u) y))
    (D : Set X.tri.Tet)
    (hout : ∀ t ∉ D, ∀ x,
      tetMap Y.quasiRegular (e t) (renamePoint (π t) x) = tetMap X.quasiRegular t x)
    {g g' : (Σ _ : D, stdSimplex ℝ (Fin 4)) → S} (hg : Continuous g) (hg' : Continuous g')
    (hgs : Function.Surjective g) (hgX : ∀ p, φ (g p) = tetMap X.quasiRegular p.1.1 p.2)
    (hgY : ∀ p, φ (g' p) = tetMap Y.quasiRegular (e p.1.1) (renamePoint (π p.1.1) p.2))
    (hbd : ∀ p, ‖(Θ (g p) : E)‖ = 1 → g' p = g p) (hlink : Y.carrier = X.carrier)
    (hfix : Disjoint X.carrier (φ '' {x | ‖(Θ x : E)‖ < 1})) :
    ∃ h : I → M ≃ₜ M, Continuous (fun p : I × M => h p.1 p.2) ∧ h 0 = Homeomorph.refl M ∧
      (∃ C : Carrying (h 1) X Y, C.tet = e) ∧
      ∀ s p, p ∉ φ '' {x | ‖(Θ x : E)‖ < 1} → h s p = p := by
  have hball : ∀ x : S, ‖(Θ x : E)‖ ≤ 1 := fun x => mem_closedBall_zero_iff.1 (Θ x).2
  have hY : ∀ {p q}, φ (g p) = φ (g q) → φ (g' p) = φ (g' q) := fun {p q} h => by
    rw [hgY, hgY]
    exact (hpattern _ _ _ _).1 (by rwa [hgX, hgX] at h)
  have hX : ∀ {p q}, φ (g' p) = φ (g' q) → φ (g p) = φ (g q) := fun {p q} h => by
    rw [hgX, hgX]
    exact (hpattern _ _ _ _).2 (by rwa [hgY, hgY] at h)
  have hin : ∀ p, ‖(Θ (g p) : E)‖ < 1 → ‖(Θ (g' p) : E)‖ < 1 := fun p hp => by
    refine (hball _).lt_of_ne fun h => ?_
    obtain ⟨q, hq⟩ := hgs (g' p)
    have hq1 : ‖(Θ (g q) : E)‖ = 1 := hq ▸ h
    have he := hinj _ _ hp (hX (p := q) (q := p) (by rw [hbd q hq1, hq]))
    rw [he] at hq1
    exact hp.ne hq1
  have hiff : ∀ p q, g p = g q ↔ g' p = g' q := fun p q => by
    constructor <;> intro h
    · rcases (hball (g p)).eq_or_lt with hp | hp
      · rw [hbd p hp, hbd q (h ▸ hp), h]
      · exact (hinj _ _ (hin p hp) (hY (congrArg φ h)).symm).symm
    · rcases (hball (g p)).eq_or_lt with hp | hp
      · have hq : ‖(Θ (g q) : E)‖ = 1 := (hball _).eq_or_lt.resolve_right fun hq =>
          (hin q hq).ne (by rw [← h, hbd p hp, hp])
        rw [← hbd p hp, h, hbd q hq]
      · exact (hinj _ _ hp (hX (congrArg φ h)).symm).symm
  have hgs' : Function.Surjective g' := fun x => by
    obtain ⟨w, rfl⟩ := hgs x
    rcases (hball (g w)).eq_or_lt with hw | hw
    · exact ⟨w, hbd w hw⟩
    obtain ⟨u, y, hu⟩ := exists_tetMap_eq Y.quasiRegular (φ (g w))
    obtain ⟨t, rfl⟩ := e.surjective u
    obtain ⟨z, rfl⟩ : ∃ z, renamePoint (π t) z = y :=
      ⟨renamePoint (π t)⁻¹ y, by rw [renamePoint_renamePoint, mul_inv_cancel, renamePoint_one]⟩
    by_cases ht : t ∈ D
    · exact ⟨⟨⟨t, ht⟩, z⟩, hinj _ _ hw ((hgY _).trans hu)⟩
    · refine ⟨w, hinj _ _ hw ?_⟩
      rw [hout t ht] at hu
      rw [hgY, ← hu]
      exact ((hpattern _ _ _ _).1 ((hgX w).symm.trans hu.symm)).trans (hout t ht z)
  obtain ⟨h, hc, h0, h1, hfix'⟩ :=
    exists_isotopy_of_subdivisions Θ hφ hinj hopen hg hg' hgs hgs' hiff hbd
  have hmap : ∀ t x, h 1 (tetMap X.quasiRegular t x) =
      tetMap Y.quasiRegular (e t) (renamePoint (π t) x) := fun t x => by
    by_cases hU : tetMap X.quasiRegular t x ∈ φ '' {x | ‖(Θ x : E)‖ < 1}
    · obtain ⟨z, -, hz⟩ := hU
      obtain ⟨w, rfl⟩ := hgs z
      rw [← hz, h1 w, hgY]
      exact (hpattern _ _ _ _).1 ((hgX w).symm.trans hz)
    · rw [hfix' 1 _ hU]
      by_cases ht : t ∈ D
      · have hw := hgX ⟨⟨t, ht⟩, x⟩
        have hbw := hbd ⟨⟨t, ht⟩, x⟩ ((hball _).eq_or_lt.resolve_right fun hlt =>
          hU (hw ▸ mem_image_of_mem φ hlt))
        exact hw.symm.trans ((congrArg φ hbw).symm.trans (hgY ⟨⟨t, ht⟩, x⟩))
      · exact (hout t ht x).symm
  have himg : h 1 '' X.carrier = Y.carrier := by
    rw [hlink, Set.image_congr fun p hp => hfix' 1 p (Set.disjoint_left.1 hfix hp), Set.image_id']
  exact ⟨h, hc, h0, ⟨Carrying.ofImageCarrier e π hmap himg, rfl⟩, hfix'⟩

end SpineCalculus.LinkedTriangulation

end
