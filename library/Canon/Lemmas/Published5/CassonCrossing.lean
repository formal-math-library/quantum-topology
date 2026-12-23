/-
Crossings of the representation spaces of a Heegaard splitting.
-/
import Canon.Lemmas.Casson.AllMarkings
import Canon.Lemmas.Casson.BallSplitting
import Canon.Lemmas.Casson.ChartOfForms
import Canon.Lemmas.Casson.MarkingOfChart
import Canon.Lemmas.TopologicalTheories.SkeinFloer.Splitting.RepresentationLocus
import Canon.Lemmas.HomologySphere.ThreeSphere
import Canon.Lemmas.Manifold3.HexagonSplitting
import Canon.Lemmas.Published5.PrescribedCrossing
import Canon.Lemmas.SU2Rep.FiniteGroup
import Canon.Lemmas.SU2Rep.LocusMap

/-!
# Crossings of the representation spaces of a Heegaard splitting

The irreducible loci of the representation spaces of the two pieces of a Heegaard splitting lie in
that of the surface.  By the theorem of van Kampen they meet in the locus of the whole space.
Restriction is an immersion, because the group of the surface maps onto those of the pieces, so a
permutation of the locus of the surface moves that of the first piece to cross that of the second
one with a prescribed sign.

## Main results

* `SU2Rep.injective_mfderiv_of_isRestriction`: restriction is an immersion.
* `Manifold3.IsHeegaardSplitting.mem_range_restriction_iff`: the common points of the two loci.
* `Casson.IsCassonOrientation.exists_perm_intersectionSign_eq`: crossings with a prescribed sign.
* `Casson.exists_crossing_genus_two`: an example in the 3-sphere.
-/

open Matrix FarTopology.SkeinFloer.Splitting
open scoped Manifold ContDiff

namespace SU2Rep

variable {Γ Γ' : Type*} [Group Γ] [Group Γ'] {n m : ℕ} [HasTraceCharts Γ n] [HasTraceCharts Γ' m]
  {φ : Γ' →* Γ} {r : irreducibleLocus Γ → irreducibleLocus Γ'}

/-- Restriction of representations along a surjective homomorphism is an immersion. -/
theorem injective_mfderiv_of_isRestriction (hΓ : HasTangentCharts Γ n)
    (hΓ' : HasTangentCharts Γ' m) (hφ : Function.Surjective φ)
    (hr : ∀ x, RepSpace.IsRestriction φ x.1 (r x).1) (x : irreducibleLocus Γ) :
    Function.Injective (mfderiv (𝓡 n) (𝓡 m) r x) := by
  obtain ⟨x, hx⟩ := x
  obtain ⟨ρ, rfl, hirr⟩ := id hx
  have hρ' : RepSpace.mk (ρ.comp φ) ∈ irreducibleLocus Γ' :=
    ⟨_, rfl, isIrreducible_comp_of_surjective hirr hφ⟩
  refine (injective_iff_map_eq_zero _).2 fun v hv => ?_
  obtain ⟨f, hf, rfl⟩ := hΓ.exists_tangentOfCocycle_eq hx v
  rw [hΓ.mfderiv_of_isRestriction hΓ' hr hx hρ' hf] at hv
  obtain ⟨X, hX, e⟩ :=
    (hΓ'.tangentOfCocycle_eq_zero_iff hρ' (comp_mem_cocycles_restrict hf φ)).1 hv
  refine (hΓ.tangentOfCocycle_eq_zero_iff hx hf).2 ⟨X, hX, funext fun δ => ?_⟩
  obtain ⟨γ, rfl⟩ := hφ δ
  exact congrFun e γ

end SU2Rep

namespace Manifold3.IsHeegaardSplitting

variable {M : Type*} [TopologicalSpace M] [T2Space M] {g : ℕ} {H₁ H₂ : Set M} {x₀ : M}
  {hx₀ : x₀ ∈ H₁ ∩ H₂}
  {r₁ : SU2Rep.irreducibleLocus (FundamentalGroup ↥H₁ ⟨x₀, hx₀.1⟩) →
    SU2Rep.irreducibleLocus (FundamentalGroup ↥(H₁ ∩ H₂) ⟨x₀, hx₀⟩)}
  {r₂ : SU2Rep.irreducibleLocus (FundamentalGroup ↥H₂ ⟨x₀, hx₀.2⟩) →
    SU2Rep.irreducibleLocus (FundamentalGroup ↥(H₁ ∩ H₂) ⟨x₀, hx₀⟩)}

/-- The loci of the two pieces of a Heegaard splitting meet, in that of the surface, in the
restrictions of the irreducible representations of the group of the space. -/
theorem mem_range_restriction_iff (hs : IsHeegaardSplitting g H₁ H₂)
    (h₁ : ∀ c, SU2Rep.RepSpace.IsRestriction (surfaceToFst H₁ H₂ ⟨x₀, hx₀⟩) c.1 (r₁ c).1)
    (h₂ : ∀ c, SU2Rep.RepSpace.IsRestriction (surfaceToSnd H₁ H₂ ⟨x₀, hx₀⟩) c.1 (r₂ c).1)
    (q : SU2Rep.irreducibleLocus (FundamentalGroup ↥(H₁ ∩ H₂) ⟨x₀, hx₀⟩)) :
    q ∈ Set.range r₁ ∩ Set.range r₂ ↔ ∃ c ∈ SU2Rep.irreducibleLocus (FundamentalGroup M x₀),
      SU2Rep.RepSpace.IsRestriction (surfaceToSpace H₁ H₂ ⟨x₀, hx₀⟩) c q.1 := by
  let j₁ : FundamentalGroup ↥H₁ ⟨x₀, hx₀.1⟩ →* FundamentalGroup M x₀ :=
    FundamentalGroup.map ⟨Subtype.val, continuous_subtype_val⟩ ⟨x₀, hx₀.1⟩
  let j₂ : FundamentalGroup ↥H₂ ⟨x₀, hx₀.2⟩ →* FundamentalGroup M x₀ :=
    FundamentalGroup.map ⟨Subtype.val, continuous_subtype_val⟩ ⟨x₀, hx₀.2⟩
  have e₁ : j₁.comp (surfaceToFst H₁ H₂ ⟨x₀, hx₀⟩) = surfaceToSpace H₁ H₂ ⟨x₀, hx₀⟩ :=
    MonoidHom.ext (map_surfaceToFst ⟨x₀, hx₀⟩)
  have e₂ : j₂.comp (surfaceToSnd H₁ H₂ ⟨x₀, hx₀⟩) = surfaceToSpace H₁ H₂ ⟨x₀, hx₀⟩ :=
    MonoidHom.ext (map_surfaceToSnd ⟨x₀, hx₀⟩)
  constructor
  · rintro ⟨⟨c₁, rfl⟩, c₂, hc⟩
    obtain ⟨ρ₁, -, h₁'⟩ := h₁ c₁
    obtain ⟨ρ₂, -, h₂'⟩ := h₂ c₂
    rw [hc] at h₂'
    obtain ⟨u, hu⟩ : ∃ u, SU2Rep.conj u (ρ₂.comp (surfaceToSnd H₁ H₂ ⟨x₀, hx₀⟩)) =
      ρ₁.comp (surfaceToFst H₁ H₂ ⟨x₀, hx₀⟩) := Quotient.exact (h₂'.trans h₁'.symm)
    obtain ⟨ρ, hρ, -⟩ :=
      FloerAnalysis.BDC.exists_monoidHom_of_agree hs hx₀ ρ₁ (SU2Rep.conj u ρ₂) hu.symm
    have hq : SU2Rep.RepSpace.mk (ρ.comp (surfaceToSpace H₁ H₂ ⟨x₀, hx₀⟩)) = (r₁ c₁).1 := by
      rw [← h₁', ← hρ, ← e₁]
      rfl
    have hirr := SU2Rep.mk_mem_irreducibleLocus_iff.1 (hq ▸ (r₁ c₁).2)
    exact ⟨_, ⟨ρ, rfl, fun W hW => hirr W fun γ => hW _⟩, ρ, rfl, hq⟩
  · rintro ⟨-, -, ρ, -, hq⟩
    have hirr := SU2Rep.mk_mem_irreducibleLocus_iff.1 (hq ▸ q.2)
    have k₁ : SU2Rep.RepSpace.mk (ρ.comp j₁) ∈ SU2Rep.irreducibleLocus _ :=
      ⟨_, rfl, fun W hW => hirr W fun γ => e₁ ▸ hW (surfaceToFst H₁ H₂ ⟨x₀, hx₀⟩ γ)⟩
    have k₂ : SU2Rep.RepSpace.mk (ρ.comp j₂) ∈ SU2Rep.irreducibleLocus _ :=
      ⟨_, rfl, fun W hW => hirr W fun γ => e₂ ▸ hW (surfaceToSnd H₁ H₂ ⟨x₀, hx₀⟩ γ)⟩
    refine ⟨⟨⟨_, k₁⟩, Subtype.ext ((SU2Rep.eq_mk_of_isRestriction (h₁ ⟨_, k₁⟩)).trans ?_)⟩,
      ⟨⟨_, k₂⟩, Subtype.ext ((SU2Rep.eq_mk_of_isRestriction (h₂ ⟨_, k₂⟩)).trans ?_)⟩⟩
    · rw [MonoidHom.comp_assoc, e₁]
      exact hq
    · rw [MonoidHom.comp_assoc, e₂]
      exact hq

end Manifold3.IsHeegaardSplitting

namespace Casson.IsCassonOrientation

variable {M : Type*} [TopologicalSpace M] [T2Space M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  [IsManifold (𝓡 3) ∞ M] {g : ℕ} {o : Manifold.Orientation (𝓡 3) M} {H₁ H₂ : Set M} {x₀ : M}
  {hx₀ : x₀ ∈ H₁ ∩ H₂} {hs : Manifold3.IsHeegaardSplitting g H₁ H₂}
  [t₁ : SU2Rep.HasTraceCharts (FundamentalGroup ↥H₁ ⟨x₀, hx₀.1⟩) (3 * g - 3)]
  [t₂ : SU2Rep.HasTraceCharts (FundamentalGroup ↥H₂ ⟨x₀, hx₀.2⟩) (3 * g - 3)]
  [tS : SU2Rep.HasTraceCharts (FundamentalGroup ↥(H₁ ∩ H₂) ⟨x₀, hx₀⟩) (6 * g - 6)]
  {o₁ : Manifold.Orientation (𝓡 (3 * g - 3))
    (SU2Rep.irreducibleLocus (FundamentalGroup ↥H₁ ⟨x₀, hx₀.1⟩))}
  {o₂ : Manifold.Orientation (𝓡 (3 * g - 3))
    (SU2Rep.irreducibleLocus (FundamentalGroup ↥H₂ ⟨x₀, hx₀.2⟩))}
  {oS : Manifold.Orientation (𝓡 (6 * g - 6))
    (SU2Rep.irreducibleLocus (FundamentalGroup ↥(H₁ ∩ H₂) ⟨x₀, hx₀⟩))}
  {r₁ : SU2Rep.irreducibleLocus (FundamentalGroup ↥H₁ ⟨x₀, hx₀.1⟩) →
    SU2Rep.irreducibleLocus (FundamentalGroup ↥(H₁ ∩ H₂) ⟨x₀, hx₀⟩)}
  {r₂ : SU2Rep.irreducibleLocus (FundamentalGroup ↥H₂ ⟨x₀, hx₀.2⟩) →
    SU2Rep.irreducibleLocus (FundamentalGroup ↥(H₁ ∩ H₂) ⟨x₀, hx₀⟩)}

/-- Under Casson's conventions in genus at least two a permutation of the locus of the surface
moves the locus of the first piece to cross that of the second one with a prescribed sign. -/
theorem exists_perm_intersectionSign_eq (h : IsCassonOrientation g o H₁ H₂ x₀ hx₀ hs o₁ o₂ oS)
    (hg : 2 ≤ g)
    (h₁ : ∀ c, SU2Rep.RepSpace.IsRestriction (FundamentalGroup.map
      (ContinuousMap.inclusion Set.inter_subset_left) ⟨x₀, hx₀⟩) c.1 (r₁ c).1)
    (h₂ : ∀ c, SU2Rep.RepSpace.IsRestriction (FundamentalGroup.map
      (ContinuousMap.inclusion Set.inter_subset_right) ⟨x₀, hx₀⟩) c.1 (r₂ c).1)
    {c₁ : SU2Rep.irreducibleLocus (FundamentalGroup ↥H₁ ⟨x₀, hx₀.1⟩)}
    {c₂ : SU2Rep.irreducibleLocus (FundamentalGroup ↥H₂ ⟨x₀, hx₀.2⟩)} (hc : r₁ c₁ ≠ r₂ c₂)
    {ε : ℤ} (hε : ε = 1 ∨ ε = -1) :
    ∃ φ : Equiv.Perm (SU2Rep.irreducibleLocus (FundamentalGroup ↥(H₁ ∩ H₂) ⟨x₀, hx₀⟩)),
      φ (r₁ c₁) = r₂ c₂ ∧ Manifold.intersectionSign o₁ o₂ oS (φ ∘ r₁) r₂ c₁ c₂ = ε := by
  obtain ⟨-, ⟨ψ, hψ, ℓ, c, x₁, x₂, hm⟩, hall⟩ := h
  obtain ⟨-, hab, -⟩ := hall ψ hψ ℓ c x₁ x₂ hm
  have u₁ := SU2Rep.hasTangentCharts_of_freeGroupBasis x₁
  have u₂ := SU2Rep.hasTangentCharts_of_freeGroupBasis x₂
  have uS := hab.hasTangentCharts
  have := SU2Rep.t2Space_repSpace (Γ := FundamentalGroup ↥(H₁ ∩ H₂) ⟨x₀, hx₀⟩)
  have : NeZero (3 * g - 3) := ⟨by omega⟩
  refine Manifold.exists_perm_intersectionSign_eq o₁ o₂ oS (by simp; omega) hc
    ((SU2Rep.contMDiff_of_isRestriction h₁).mdifferentiableAt (by simp))
    (SU2Rep.injective_mfderiv_of_isRestriction u₁ uS
      (surjective_map_surface_fst hs ⟨x₀, hx₀⟩) h₁ c₁)
    (SU2Rep.injective_mfderiv_of_isRestriction u₂ uS
      (surjective_map_surface_snd hs ⟨x₀, hx₀⟩) h₂ c₂) hε

end Casson.IsCassonOrientation

namespace Casson

open IsCassonOrientation

/-- A group with a free basis of two elements has an irreducible representation: the two elements
go to two of the quaternion units. -/
theorem nonempty_irreducibleLocus {Γ : Type*} [Group Γ] (x : FreeGroupBasis (Fin 2) Γ) :
    Nonempty (SU2Rep.irreducibleLocus Γ) := by
  refine ⟨⟨_, x.lift ![SU2Rep.diagI, SU2Rep.rotJ], rfl,
    (SU2Rep.forall_invariant_iff_exists_not_commute _).2 ⟨x 0, x 1, ?_⟩⟩⟩
  have h : ∀ i, x.lift ![SU2Rep.diagI, SU2Rep.rotJ] (x i) = ![SU2Rep.diagI, SU2Rep.rotJ] i :=
    fun i => by simp [FreeGroupBasis.lift]
  rw [h, h]
  exact SU2Rep.diagI_mul_rotJ_ne_rotJ_mul_diagI

/-- The 3-sphere has a Heegaard splitting of genus two with orientations that follow Casson's
conventions, in which restrictions of representations of the two pieces are moved to a crossing of
either sign by permutations of the locus of the surface. -/
theorem exists_crossing_genus_two :
    ∃ (H₁ H₂ : Set (Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1))
      (x₀ : Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) (hx₀ : x₀ ∈ H₁ ∩ H₂)
      (hs : Manifold3.IsHeegaardSplitting 2 H₁ H₂)
      (_ : SU2Rep.HasTraceCharts (FundamentalGroup ↥H₁ ⟨x₀, hx₀.1⟩) (3 * 2 - 3))
      (_ : SU2Rep.HasTraceCharts (FundamentalGroup ↥H₂ ⟨x₀, hx₀.2⟩) (3 * 2 - 3))
      (_ : SU2Rep.HasTraceCharts (FundamentalGroup ↥(H₁ ∩ H₂) ⟨x₀, hx₀⟩) (6 * 2 - 6))
      (o₁ : Manifold.Orientation (𝓡 (3 * 2 - 3))
        (SU2Rep.irreducibleLocus (FundamentalGroup ↥H₁ ⟨x₀, hx₀.1⟩)))
      (o₂ : Manifold.Orientation (𝓡 (3 * 2 - 3))
        (SU2Rep.irreducibleLocus (FundamentalGroup ↥H₂ ⟨x₀, hx₀.2⟩)))
      (oS : Manifold.Orientation (𝓡 (6 * 2 - 6))
        (SU2Rep.irreducibleLocus (FundamentalGroup ↥(H₁ ∩ H₂) ⟨x₀, hx₀⟩)))
      (r₁ : SU2Rep.irreducibleLocus (FundamentalGroup ↥H₁ ⟨x₀, hx₀.1⟩) →
        SU2Rep.irreducibleLocus (FundamentalGroup ↥(H₁ ∩ H₂) ⟨x₀, hx₀⟩))
      (r₂ : SU2Rep.irreducibleLocus (FundamentalGroup ↥H₂ ⟨x₀, hx₀.2⟩) →
        SU2Rep.irreducibleLocus (FundamentalGroup ↥(H₁ ∩ H₂) ⟨x₀, hx₀⟩))
      (c₁ : SU2Rep.irreducibleLocus (FundamentalGroup ↥H₁ ⟨x₀, hx₀.1⟩))
      (c₂ : SU2Rep.irreducibleLocus (FundamentalGroup ↥H₂ ⟨x₀, hx₀.2⟩)),
      IsCassonOrientation 2 (Manifold.sphereOrientation 3) H₁ H₂ x₀ hx₀ hs o₁ o₂ oS ∧
        (∀ c, SU2Rep.RepSpace.IsRestriction (surfaceToFst H₁ H₂ ⟨x₀, hx₀⟩) c.1 (r₁ c).1) ∧
          (∀ c, SU2Rep.RepSpace.IsRestriction (surfaceToSnd H₁ H₂ ⟨x₀, hx₀⟩) c.1 (r₂ c).1) ∧
            ∀ ε : ℤ, ε = 1 ∨ ε = -1 →
              ∃ φ : Equiv.Perm (SU2Rep.irreducibleLocus (FundamentalGroup ↥(H₁ ∩ H₂) ⟨x₀, hx₀⟩)),
                φ (r₁ c₁) = r₂ c₂ ∧
                  Manifold.intersectionSign o₁ o₂ oS (φ ∘ r₁) r₂ c₁ c₂ = ε := by
  have : SimplyConnectedSpace (Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) :=
    EuclideanSpace.simplyConnectedSpace_sphere (n := 3) (by norm_num)
  obtain ⟨H₁, H₂, hH, hforms⟩ := Manifold3.exists_isHeegaardSplitting_two_forms
  have hcov : ∀ y ∈ H₁ ∩ H₂, ∃ χ, IsDiscChart (Manifold.sphereOrientation 3) H₁ H₂ χ ∧
      y ∈ Set.range χ := fun y hy => by
    obtain ⟨W, hW, q₁, q₂, p₁, p₂, e, h11, h21, h12, h22, hy', hW'⟩ := hforms y hy
    exact exists_isDiscChart_of_forms hW q₁ q₂ p₁ p₂ e h11 h21 h12 h22 hy' hW'
  obtain ⟨y, hy⟩ := hH.isConnected_inter.nonempty
  obtain ⟨ψ, hψ, -⟩ := hcov y hy
  have hv : ψ !₂[2, 0, 0] ∈ H₁ ∩ H₂ := ⟨(hψ.2.1 _).2 (by simp), (hψ.2.2.1 _).2 (by simp)⟩
  have hP : ψ !₂[2, 0, 0] ∈ puncturedSurface H₁ H₂ ψ := by
    refine ⟨hv, ?_⟩
    rintro ⟨w, hw, hwv⟩
    rw [hψ.1.injective hwv] at hw
    have := PiLp.norm_apply_le (!₂[2, 0, 0] : EuclideanSpace ℝ (Fin 3)) 0
    simp at this
    linarith [hw.2]
  obtain ⟨ℓ, c, x₁, x₂, hm, hstd⟩ := exists_isMarking_of_isDiscChart hH (by norm_num) hψ hv hP
  have t₁ := hH.hasTraceCharts_fst hv.1
  have t₂ := hH.hasTraceCharts_snd hv.2
  have tS := hH.hasTraceCharts_inter hv
  obtain ⟨o₁, o₂, oS, h⟩ := exists_isCassonOrientation_of_marking
    HomologySphere.isIntegralHomologySphere_unitSphere hH hcov hm hstd
  obtain ⟨r₁, h₁⟩ := SU2Rep.exists_isRestriction_of_surjective
    (surjective_map_surface_fst hH ⟨_, hv⟩)
  obtain ⟨r₂, h₂⟩ := SU2Rep.exists_isRestriction_of_surjective
    (surjective_map_surface_snd hH ⟨_, hv⟩)
  have c₁ := (nonempty_irreducibleLocus x₁).some
  have c₂ := (nonempty_irreducibleLocus x₂).some
  refine ⟨H₁, H₂, _, hv, hH, t₁, t₂, tS, o₁, o₂, oS, r₁, r₂, c₁, c₂, h, h₁, h₂, fun ε hε =>
    h.exists_perm_intersectionSign_eq le_rfl h₁ h₂ (fun hc => ?_) hε⟩
  obtain ⟨c, hc, -⟩ := (hH.mem_range_restriction_iff h₁ h₂ _).1 ⟨⟨c₁, hc⟩, c₂, rfl⟩
  exact (SU2Rep.isEmpty_irreducibleLocus_of_subsingleton _).false ⟨c, hc⟩

end Casson
