import Canon.Other.Proofs.Lemmas.Analysis.ZeroDegree.Basic
import Canon.Other.Proofs.Lemmas.Manifold.Casson.Heegaard.WordDegree.Ambient

/-!
# The degree at zero of the radial extension of a map of unit tuples

In real coordinates the radial extension `Canon.CassonHeegaard.coneMap` of a map of tuples of
quaternions with unit values has as zeros the unit solutions, so `Canon.zeroDegree` counts these
with the signs of the extension and is invariant under homotopies with compact set of solutions.

## Main definitions

* `Canon.CassonHeegaard.realCoords`, `Canon.CassonHeegaard.coneInCoords`

## Main results

* `Canon.CassonHeegaard.zeroDegree_coneInCoords_eq_finsum`
* `Canon.CassonHeegaard.zeroDegree_coneInCoords_eq_of_homotopy`
-/

noncomputable section

open Set Quaternion
open scoped ContDiff Quaternion

namespace Canon.CassonHeegaard

variable {ι : Type*} [Fintype ι]

/-- The number of real coordinates of tuples of quaternions. -/
abbrev RealCoordsSpace (ι : Type*) [Fintype ι] : Type :=
  Fin (Module.finrank ℝ (ι → ℍ[ℝ])) → ℝ

/-- Tuples of quaternions in real coordinates. -/
def realCoords : (ι → ℍ[ℝ]) ≃L[ℝ] RealCoordsSpace ι :=
  (Module.finBasis ℝ (ι → ℍ[ℝ])).equivFunL

/-- The sign of the Jacobian is kept by a linear change of coordinates on both sides. -/
theorem det_fderiv_conj {κ : Type*} [Fintype κ] (e : (ι → ℍ[ℝ]) ≃L[ℝ] (κ → ℝ))
    {G : (ι → ℍ[ℝ]) → ι → ℍ[ℝ]} {x : ι → ℍ[ℝ]} (hG : DifferentiableAt ℝ G x) :
    (fderiv ℝ (fun z => e (G (e.symm z))) (e x)).det = (fderiv ℝ G x).det := by
  have hG' : HasFDerivAt G (fderiv ℝ G x) (e.symm (e x)) := by
    simpa using hG.hasFDerivAt
  have h := e.hasFDerivAt.comp (e x) (hG'.comp (e x) e.symm.hasFDerivAt)
  rw [show (fderiv ℝ (fun z => e (G (e.symm z))) (e x)) = _ from h.fderiv]
  exact LinearMap.det_conj (fderiv ℝ G x).toLinearMap e.toLinearEquiv

/-- The radial extension of `f`, shifted by `c`, in real coordinates. -/
def coneInCoords (f : (ι → ℍ[ℝ]) → ι → ℍ[ℝ]) (c : ι → ℍ[ℝ]) (z : RealCoordsSpace ι) :
    RealCoordsSpace ι :=
  realCoords (coneMap f c (realCoords.symm z))

variable {f : (ι → ℍ[ℝ]) → ι → ℍ[ℝ]} {c : ι → ℍ[ℝ]} {D : Set (ι → ℍ[ℝ])}

theorem isOpen_realCoords_preimage (hD : IsOpen D) :
    IsOpen ((realCoords (ι := ι)).symm ⁻¹' D) :=
  hD.preimage realCoords.symm.continuous

theorem contDiffOn_coneInCoords {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {G : E → (ι → ℍ[ℝ]) → ι → ℍ[ℝ]} {γ : E → ι → ℍ[ℝ]} {P : Set (E × (ι → ℍ[ℝ]))}
    (hne : ∀ p ∈ P, ∀ j, p.2 j ≠ 0)
    (hG : ∀ p ∈ P, ContDiffAt ℝ ∞ (fun q : E × (ι → ℍ[ℝ]) => G q.1 q.2) p)
    (hγ : ContDiff ℝ ∞ γ) :
    ContDiffOn ℝ 2 (fun p : E × RealCoordsSpace ι => coneInCoords (G p.1) (γ p.1) p.2)
      ((fun p : E × RealCoordsSpace ι => (p.1, realCoords.symm p.2)) ⁻¹' P) := by
  intro p hp
  have h1 : ContDiffAt ℝ ∞ (fun q : E × (ι → ℍ[ℝ]) => coneMap (G q.1) (γ q.1) q.2)
      (p.1, realCoords.symm p.2) := contDiffAt_coneMap (hne _ hp) (hG _ hp) hγ
  have h2 : ContDiffAt ℝ ∞ (fun p : E × RealCoordsSpace ι => coneInCoords (G p.1) (γ p.1) p.2) p :=
    (realCoords (ι := ι)).contDiff.contDiffAt.comp p (h1.comp p
      (contDiffAt_fst.prodMk ((realCoords (ι := ι)).symm.contDiff.contDiffAt.comp p contDiffAt_snd)))
  exact (h2.of_le (by exact WithTop.coe_le_coe.2 le_top)).contDiffWithinAt

theorem contDiffOn_coneInCoords_const (hne : ∀ x ∈ D, ∀ j, x j ≠ 0)
    (hf : ∀ x ∈ D, ContDiffAt ℝ ∞ f x) :
    ContDiffOn ℝ 2 (coneInCoords f c) (realCoords.symm ⁻¹' D) := by
  have h := contDiffOn_coneInCoords (E := ℝ) (G := fun _ => f) (γ := fun _ => c)
    (P := {p : ℝ × (ι → ℍ[ℝ]) | p.2 ∈ D}) (fun p hp => hne _ hp)
    (fun p hp => (hf _ hp).comp p contDiffAt_snd) contDiff_const
  exact h.comp (f := fun z : RealCoordsSpace ι => ((0 : ℝ), z))
    (contDiffOn_const.prodMk contDiffOn_id) fun z hz => hz

theorem inter_coneInCoords_preimage (hfn : ∀ x ∈ D, ∀ i, ‖f x i‖ = 1) (hc : ∀ i, ‖c i‖ = 1) :
    realCoords.symm ⁻¹' D ∩ coneInCoords f c ⁻¹' {0} =
      realCoords '' {x | x ∈ D ∧ (∀ j, ‖x j‖ = 1) ∧ f x = c} := by
  ext z
  constructor
  · rintro ⟨hz, h⟩
    refine ⟨realCoords.symm z, ⟨hz, (coneMap_eq_zero_iff (hfn _ hz) hc).1 ?_⟩,
      realCoords.apply_symm_apply z⟩
    simpa [coneInCoords] using h
  · rintro ⟨x, ⟨hxD, hx⟩, rfl⟩
    exact ⟨by simpa using hxD, by
      simp [coneInCoords, (coneMap_eq_zero_iff (hfn _ hxD) hc).2 hx]⟩

theorem isCompact_inter_coneInCoords (hfn : ∀ x ∈ D, ∀ i, ‖f x i‖ = 1) (hc : ∀ i, ‖c i‖ = 1)
    (h : IsCompact {x | x ∈ D ∧ (∀ j, ‖x j‖ = 1) ∧ f x = c}) :
    IsCompact (realCoords.symm ⁻¹' D ∩ coneInCoords f c ⁻¹' {0}) := by
  rw [inter_coneInCoords_preimage hfn hc]
  exact h.image realCoords.continuous

/-- When the unit solutions are regular they are finitely many and the degree is the sum of their
signs. -/
theorem zeroDegree_coneInCoords_eq_finsum (hD : IsOpen D) (hne : ∀ x ∈ D, ∀ j, x j ≠ 0)
    (hf : ∀ x ∈ D, ContDiffAt ℝ ∞ f x) (hfn : ∀ x ∈ D, ∀ i, ‖f x i‖ = 1)
    (hc : ∀ i, ‖c i‖ = 1) (h : IsCompact {x | x ∈ D ∧ (∀ j, ‖x j‖ = 1) ∧ f x = c})
    (hreg : ∀ x ∈ D, (∀ j, ‖x j‖ = 1) → f x = c → (fderiv ℝ (coneMap f c) x).det ≠ 0) :
    {x | x ∈ D ∧ (∀ j, ‖x j‖ = 1) ∧ f x = c}.Finite ∧
      zeroDegree (coneInCoords f c) (realCoords.symm ⁻¹' D) =
        ∑ᶠ x ∈ {x | x ∈ D ∧ (∀ j, ‖x j‖ = 1) ∧ f x = c},
          (SignType.sign (fderiv ℝ (coneMap f c) x).det : ℤ) := by
  have hU := isOpen_realCoords_preimage hD
  have hF := contDiffOn_coneInCoords_const (c := c) hne hf
  have hK := isCompact_inter_coneInCoords hfn hc h
  have hdet : ∀ x ∈ D, (fderiv ℝ (coneInCoords f c) (realCoords x)).det =
      (fderiv ℝ (coneMap f c) x).det := fun x hx => by
    have hd : ContDiffAt ℝ ∞ (fun q : ℝ × (ι → ℍ[ℝ]) => coneMap f c q.2) (0, x) :=
      contDiffAt_coneMap (f := fun _ : ℝ => f) (c := fun _ => c) (hne x hx)
        ((hf x hx).comp ((0 : ℝ), x) contDiffAt_snd) contDiff_const
    exact det_fderiv_conj realCoords
      ((hd.comp x (contDiffAt_const.prodMk contDiffAt_id)).differentiableAt (by simp))
  have hZ := inter_coneInCoords_preimage hfn hc
  have hreg' : ∀ z ∈ realCoords.symm ⁻¹' D, coneInCoords f c z = 0 →
      (fderiv ℝ (coneInCoords f c) z).det ≠ 0 := fun z hz h0 => by
    obtain ⟨x, ⟨hxD, hx, hfx⟩, rfl⟩ : z ∈ realCoords '' {x | x ∈ D ∧ (∀ j, ‖x j‖ = 1) ∧ f x = c} :=
      hZ ▸ ⟨hz, h0⟩
    rw [hdet x hxD]
    exact hreg x hxD hx hfx
  refine ⟨Finite.of_finite_image ?_ realCoords.injective.injOn, ?_⟩
  · rw [← hZ]
    exact (finite_inter_preimage_of_regular hU hF hK inter_subset_left (y := 0)
      fun z hz => hreg' z hz.1).subset fun z hz => ⟨hz, hz.2⟩
  · rw [zeroDegree_eq_finsum hU hF hK hreg', hZ, finsum_mem_image realCoords.injective.injOn]
    exact finsum_mem_congr rfl fun x hx => by rw [hdet x hx.1]

/-- The degree is unchanged in a homotopy whose unit solutions form a compact set. -/
theorem zeroDegree_coneInCoords_eq_of_homotopy {G : ℝ → (ι → ℍ[ℝ]) → ι → ℍ[ℝ]}
    {γ : ℝ → ι → ℍ[ℝ]} {P : Set (ℝ × (ι → ℍ[ℝ]))} (hP : IsOpen P)
    (hne : ∀ p ∈ P, ∀ j, p.2 j ≠ 0)
    (hG : ∀ p ∈ P, ContDiffAt ℝ ∞ (fun q : ℝ × (ι → ℍ[ℝ]) => G q.1 q.2) p)
    (hGn : ∀ p ∈ P, ∀ i, ‖G p.1 p.2 i‖ = 1) (hγ : ContDiff ℝ ∞ γ) (hγn : ∀ t i, ‖γ t i‖ = 1)
    (h : IsCompact {p | p ∈ P ∧ p.1 ∈ Icc (0 : ℝ) 1 ∧ (∀ j, ‖p.2 j‖ = 1) ∧ G p.1 p.2 = γ p.1}) :
    zeroDegree (coneInCoords (G 0) (γ 0)) (realCoords.symm ⁻¹' (Prod.mk (0 : ℝ) ⁻¹' P)) =
      zeroDegree (coneInCoords (G 1) (γ 1)) (realCoords.symm ⁻¹' (Prod.mk (1 : ℝ) ⁻¹' P)) := by
  refine zeroDegree_eq_of_homotopy (H := fun t => coneInCoords (G t) (γ t))
    (𝒰 := (fun p : ℝ × RealCoordsSpace ι => (p.1, realCoords.symm p.2)) ⁻¹' P)
    (hP.preimage (continuous_fst.prodMk (realCoords.symm.continuous.comp continuous_snd)))
    (contDiffOn_coneInCoords hne hG hγ) ?_
  convert h.image (continuous_fst.prodMk ((realCoords (ι := ι)).continuous.comp continuous_snd))
    using 1
  ext ⟨t, z⟩
  constructor
  · rintro ⟨hp, ht, h0⟩
    refine ⟨(t, realCoords.symm z), ⟨hp, ht, (coneMap_eq_zero_iff (hGn _ hp) (hγn t)).1 ?_⟩,
      Prod.ext rfl (realCoords.apply_symm_apply z)⟩
    simpa [coneInCoords] using h0
  · rintro ⟨⟨t', x⟩, ⟨hp, ht, hx⟩, e⟩
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj e
    exact ⟨by simpa using hp, ht, by
      simp [coneInCoords, (coneMap_eq_zero_iff (hGn _ hp) (hγn t')).2 hx]⟩

end Canon.CassonHeegaard

end
