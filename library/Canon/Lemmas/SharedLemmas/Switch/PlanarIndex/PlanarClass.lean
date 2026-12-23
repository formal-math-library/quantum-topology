/-
The class in third cohomology of a symmetric prepared state.
-/
import Canon.Lemmas.Analysis.CStarAlgebra.Implementers
import Canon.Lemmas.Analysis.CStarAlgebra.RestrictedRepresentation
import Canon.Lemmas.SharedLemmas.Switch.PlanarIndex.ConeDataExistence
import Canon.Lemmas.GroupCohomology.CircleThree

/-!
# The class of a prepared state

A state is prepared when it is a pure product state composed with a cuttable automorphism.  If it
is invariant under an on-site symmetry, the cocycles of all cone data in all its GNS
representations have one class, and a cuttable automorphism that commutes, cut by cut, with the
symmetry keeps this class.

## Main results

* `SharedLemmas.Quantum.Lattice.IsPreparedState.existsUnique_hasPlanarClass`: the class.
* `SharedLemmas.Quantum.Lattice.HasPlanarClass.comp_cuttable`: stability.
-/

open SharedLemmas Quantum.Lattice SharedLemmas.Quantum.Lattice.IsQuasiLocalAlgebra
open TwistedConjugation
open scoped InnerProductSpace ComplexOrder

universe u

namespace SharedLemmas.Quantum.Lattice

variable {n : ℕ} {A : Type u} [CStarAlgebra A]
  {ι : ∀ X : Finset (Fin 2 → ℤ), VolumeOp (fun _ => n) X →⋆ₐ[ℂ] A}
  {hι : IsQuasiLocalAlgebra (fun _ => n) ι}

/-- A pure product state composed with a cuttable automorphism. -/
def IsPreparedState (hι : IsQuasiLocalAlgebra (fun _ => n) ι) (ω : A →ₗ[ℂ] ℂ) : Prop :=
  ∃ (ω₀ : A →ₗ[ℂ] ℂ) (α : A ≃⋆ₐ[ℂ] A), CStarAlgebra.IsPureState ω₀ ∧
    (∀ Γ : Set (Fin 2 → ℤ), ∀ a ∈ hι.regionAlgebra Γ, ∀ b ∈ hι.regionAlgebra Γᶜ,
      ω₀ (a * b) = ω₀ a * ω₀ b) ∧
    IsCuttable hι α ∧ ω = ω₀.comp α.toAlgEquiv.toLinearMap

variable {H : Type u} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
  {π : A →⋆ₐ[ℂ] (H →L[ℂ] H)} {Ω : H} {ω ω' : A →ₗ[ℂ] ℂ}

/-- A GNS representation of a prepared state comes from a product vector by the automorphism. -/
theorem IsPreparedState.exists_preparation (hω : IsPreparedState hι ω)
    (hπ : π.IsGNSTriple ω Ω) :
    ∃ (π₀ : A →⋆ₐ[ℂ] (H →L[ℂ] H)) (α : A ≃⋆ₐ[ℂ] A), IsCuttable hι α ∧ π₀.IsIrreducibleRep ∧
      ‖Ω‖ = 1 ∧ (∀ Γ : Set (Fin 2 → ℤ), ∀ a ∈ hι.regionAlgebra Γ, ∀ b ∈ hι.regionAlgebra Γᶜ,
        ⟪Ω, π₀ (a * b) Ω⟫_ℂ = ⟪Ω, π₀ a Ω⟫_ℂ * ⟪Ω, π₀ b Ω⟫_ℂ) ∧
      π = π₀.comp (α : A →⋆ₐ[ℂ] A) := by
  obtain ⟨ω₀, α, hpure, hprod, hα, rfl⟩ := hω
  have h₀ : (π.comp (α.symm : A →⋆ₐ[ℂ] A)).IsGNSTriple ω₀ Ω := by
    have h := hπ.comp_starAlgEquiv α.symm
    convert h using 1
    exact LinearMap.ext fun a => congrArg ω₀ (α.apply_symm_apply a).symm
  refine ⟨_, α, hα, hpure.isIrreducibleRep h₀, ?_, fun Γ a ha b hb => ?_,
    StarAlgHom.ext fun a => congrArg π (α.symm_apply_apply a).symm⟩
  · have h := h₀.inner_apply 1
    rw [map_one, hpure.1.apply_one, one_apply_eq_self, inner_self_eq_norm_sq_to_K] at h
    have h' : ((‖Ω‖ ^ 2 : ℝ) : ℂ) = 1 := (Complex.ofReal_pow _ _).trans h
    rw [Complex.ofReal_eq_one] at h'
    nlinarith [norm_nonneg Ω]
  · simp only [h₀.inner_apply]
    exact hprod Γ a ha b hb

/-- Every cone is a frame in a GNS representation of a prepared state. -/
theorem IsPreparedState.isConeFrame (hω : IsPreparedState hι ω) (hπ : π.IsGNSTriple ω Ω)
    {θ : ℝ} (hθ : 0 < θ) :
    IsConeFrame hι π (slopeCone θ ∩ leftHalf) (slopeCone θ ∩ rightHalf) := by
  obtain ⟨π₀, α, hα, hirr, hΩ, hprod, rfl⟩ := hω.exists_preparation hπ
  exact hα.isConeFrame hirr hΩ hprod hθ

/-- A prepared state is a state. -/
theorem IsPreparedState.isState (hω : IsPreparedState hι ω) : CStarAlgebra.IsState ω := by
  obtain ⟨ω₀, α, hpure, -, -, rfl⟩ := hω
  refine ⟨fun a => ?_, ?_⟩
  · show 0 ≤ ω₀ (α (star a * a))
    rw [map_mul, map_star]
    exact hpure.1.apply_star_mul_self_nonneg _
  · show ω₀ (α 1) = 1
    rw [map_one, hpure.1.apply_one]

variable {G : Type} [Group G] {U : G →* Matrix.unitaryGroup (Fin n) ℂ} {β βU : G → A ≃⋆ₐ[ℂ] A}

/-- With one level at each site every on-site action is trivial. -/
theorem IsQuasiLocalAlgebra.IsOnSiteAction.eq_one_of_eq_one
    {Γ : Set (Fin 2 → ℤ)} (hβ : hι.IsOnSiteAction U Γ β) (hn : n = 1) (g : G) : β g = 1 := by
  subst hn
  refine StarAlgEquiv.ext fun a => DFunLike.congr_fun (hι.eq_of_eqOn_regionAlgebra
    (f := (β g : A →⋆ₐ[ℂ] A)) (g := StarAlgHom.id ℂ A) (Γ := Set.univ) (fun b hb => ?_)
    (fun b hb => hβ.apply_eq_self (Set.compl_univ ▸ Set.disjoint_empty _) g hb)) a
  classical
  refine hι.regionAlgebra_le
    (C := StarAlgHom.equalizer (β g : A →⋆ₐ[ℂ] A) (StarAlgHom.id ℂ A))
    (isClosed_eq (AddMonoidHomClass.continuous_of_bound (β g : A →⋆ₐ[ℂ] A) 1 fun a => by
      simpa using NonUnitalStarAlgHom.norm_apply_le (β g : A →⋆ₐ[ℂ] A) a) continuous_id)
    (fun X hX c => ?_) hb
  show β g (ι X c) = ι X c
  obtain ⟨z, rfl⟩ : ∃ z : ℂ, c = z • 1 := ⟨opMatrix c default default, opMatrix_injective (by
    ext p q
    simp [opMatrix, Subsingleton.elim p default, Subsingleton.elim q default])⟩
  rw [map_smul, map_smul, map_one, map_one]

/-- **Cone data of an invariant prepared state exist.** -/
theorem IsPreparedState.exists_coneData (hω : IsPreparedState hι ω) (hn : 1 ≤ n)
    (hπ : π.IsGNSTriple ω Ω) (hβ : hι.IsOnSiteAction U Set.univ β)
    (hU : hι.IsOnSiteAction U upperHalf βU) (hinv : ∀ g a, ω (β g a) = ω a) {θ : ℝ}
    (hθ : 0 < θ) :
    ∃ ηL ηR W, IsConeData hι π (slopeCone θ ∩ leftHalf) (slopeCone θ ∩ rightHalf)
      hU.toMonoidHom ηL ηR W := by
  rcases hn.eq_or_lt with h | h
  · refine ⟨fun _ => 1, fun _ => 1, fun _ => 1, fun _ => one_mem _, fun _ => one_mem _,
      hU.mem_regionPreserving, implements_univ_iff.2 fun g a => ?_⟩
    rw [show hU.toMonoidHom g = 1 from hU.eq_one_of_eq_one h.symm g]
    simp
  · choose w hw _ using fun g => hπ.existsUnique_implementer (β g) (hinv g)
    have hw' : hι.Implements Set.univ β (π.comp (hι.regionAlgebra Set.univ).subtype) w :=
      implements_univ_iff.2 fun g a => (hπ.conj_apply (hw g) a).symm
    obtain ⟨π₀, α, hα, hirr, hΩ, hprod, rfl⟩ := hω.exists_preparation hπ
    exact hα.exists_coneData h hirr hΩ hprod hβ hU hw' hθ

/-- The class `x` is that of the cocycle of all cone data of `ω`. -/
def HasPlanarClass (hι : IsQuasiLocalAlgebra (fun _ => n) ι) (βU : G →* (A ≃⋆ₐ[ℂ] A))
    (ω : A →ₗ[ℂ] ℂ) (x : groupCohomology (Rep.trivial ℤ G (Additive Circle)) 3) : Prop :=
  ∀ (H : Type u) [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    (π : A →⋆ₐ[ℂ] (H →L[ℂ] H)) (Ω : H), π.IsGNSTriple ω Ω → ∀ θ : ℝ, 0 < θ →
    ∀ (ηL ηR : G → A ≃⋆ₐ[ℂ] A) (W : G → unitary (H →L[ℂ] H))
      (u : G → G → unitary (H →L[ℂ] H)) (c : G → G → G → Circle),
      IsConeData hι π (slopeCone θ ∩ leftHalf) (slopeCone θ ∩ rightHalf) βU ηL ηR W →
      (∀ g, hι.Implements Set.univ (coneTwist βU ηR g)
        (π.comp (hι.regionAlgebra Set.univ).subtype) (u g)) →
      IsObstruction (Unitary.scalarHom H) W u c →
      ∃ hc, groupCohomology.π (Rep.trivial ℤ G (Additive Circle)) 3
        (groupCohomology.cocyclesMk
          (fun x : Fin 3 → G => Additive.ofMul (c (x 0) (x 1) (x 2))) hc) = x

/-- **An invariant prepared state has exactly one class.** -/
theorem IsPreparedState.existsUnique_hasPlanarClass (hω : IsPreparedState hι ω) (hn : 1 ≤ n)
    (hβ : hι.IsOnSiteAction U Set.univ β) (hU : hι.IsOnSiteAction U upperHalf βU)
    (hinv : ∀ g a, ω (β g a) = ω a) :
    ∃! x, HasPlanarClass hι hU.toMonoidHom ω x := by
  obtain ⟨L, _, _, _, ρ', Θ', -, hΘ'⟩ := hω.isState.exists_gns
  obtain ⟨K, _, _, _, ρ, Θ, hρ⟩ :=
    StarAlgHom.exists_isGNSTriple_of_vector ρ' Θ' ω fun a => (hΘ' a).symm
  obtain ⟨ηL, ηR, W, hD⟩ := hω.exists_coneData hn hρ hβ hU hinv one_pos
  have hF := hω.isConeFrame hρ one_pos
  obtain ⟨u, hu⟩ := hD.exists_implements_twist hF
  obtain ⟨⟨c, hc, -⟩, hcoc⟩ := hD.existsUnique_obstruction hF hu
  have hd := groupCohomology.d_circleThree_eq_zero (hcoc c hc)
  refine ⟨groupCohomology.π _ 3 (groupCohomology.cocyclesMk _ hd), ?_, ?_⟩
  · intro H _ _ _ π Ω hπ θ hθ ηL' ηR' W' u' c' hD' hu' hc'
    have hd' := groupCohomology.d_circleThree_eq_zero
      ((hD'.existsUnique_obstruction (hω.isConeFrame hπ hθ) hu').2 c' hc')
    obtain ⟨e, -, he⟩ := hπ.exists_unitary hρ
    have he' : ∀ a, e.conjStarAlgEquiv (π a) = ρ a := fun a => ContinuousLinearMap.ext fun y => by
      rw [LinearIsometryEquiv.conjStarAlgEquiv_apply_apply, he, e.apply_symm_apply]
    obtain ⟨π₀, α, hα, hirr, hΩ, hprod, rfl⟩ := hω.exists_preparation hρ
    obtain ⟨a, ha⟩ := hα.exists_coboundary hirr hΩ hprod one_pos hD (hD'.map he') hu
      (fun g => (implements_map_iff he').2 (hu' g)) hc (hc'.map e)
    exact ⟨hd', groupCohomology.π_circleThree_eq a ha hd hd'⟩
  · intro x hx
    obtain ⟨_, h⟩ := hx K ρ Θ hρ 1 one_pos ηL ηR W u c hD hu hc
    exact h.symm

/-- **Stability of the class.** -/
theorem HasPlanarClass.comp_cuttable {x x' : groupCohomology (Rep.trivial ℤ G (Additive Circle)) 3}
    {hβ : hι.IsOnSiteAction U Set.univ β} {hU : hι.IsOnSiteAction U upperHalf βU}
    (hx : HasPlanarClass hι hU.toMonoidHom ω x) (hx' : HasPlanarClass hι hU.toMonoidHom ω' x')
    (hn : 1 ≤ n) (hω : IsPreparedState hι ω) (hinv : ∀ g a, ω (β g a) = ω a)
    {γ : A ≃⋆ₐ[ℂ] A} (hγ : IsCuttableWith hι (Set.range β) γ)
    (hω' : ω' = ω.comp γ.toAlgEquiv.toLinearMap) : x' = x := by
  obtain ⟨L, _, _, _, ρ', Θ', -, hΘ'⟩ := hω.isState.exists_gns
  obtain ⟨K, _, _, _, ρ, Θ, hρ⟩ :=
    StarAlgHom.exists_isGNSTriple_of_vector ρ' Θ' ω fun a => (hΘ' a).symm
  obtain ⟨ηL, ηR, W, hD⟩ := hω.exists_coneData hn hρ hβ hU hinv one_pos
  have hF := hω.isConeFrame hρ one_pos
  obtain ⟨u, hu⟩ := hD.exists_implements_twist hF
  obtain ⟨⟨c, hc, -⟩, -⟩ := hD.existsUnique_obstruction hF hu
  obtain ⟨θ', hθ', _, _, _, _, hD', hu', hc'⟩ := hγ.exists_moved_data hβ.mem_regionPreserving
    (fun g a ha => hU.apply_eq_of_inter hβ (by rw [Set.inter_self, Set.univ_inter]) g ha)
    (fun g a ha => hU.apply_eq_self (Set.disjoint_left.2 fun p hp hp' =>
      not_lt_of_ge (show 0 ≤ p 1 from hp) hp') g ha) one_pos hD hu hc
  obtain ⟨_, h1⟩ := hx K ρ Θ hρ 1 one_pos ηL ηR W u c hD hu hc
  obtain ⟨_, h2⟩ := hx' K _ Θ (hω' ▸ hρ.comp_starAlgEquiv γ) θ' hθ' _ _ _ _ c hD' hu' hc'
  rw [← h1, ← h2]

end SharedLemmas.Quantum.Lattice
