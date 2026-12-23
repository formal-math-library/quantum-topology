import Canon.Lemmas.SmallIndexSubfactors.Foundations.IsoInvariance
import Canon.Subfactor.StandardInvariantClass
import Canon.Lemmas.Subfactor.ADE.ArmCount
import Canon.Lemmas.Subfactor.Gap.Dual
import Canon.Lemmas.Subfactor.TowerCentre

/-!
# The two graphs of a Jones tower and the standard invariant

A Jones tower has two graphs of new projections: that of the relative commutants
`(T 0)' ∩ T k` with the Jones projections, its principal graph, and that of
`(T 1)' ∩ T (k + 1)` with the Jones projections one step up. Both depend only on the standard
invariant of the inclusion: they are the principal graphs of a tracial λ-lattice of the inclusion
and of its dual lattice.

## Main results

* `SmallIndexSubfactors.projectionGraph_isomorphic`: injective maps give isomorphic graphs.
* `SmallIndexSubfactors.principalGraph_isomorphic_tower`,
  `SmallIndexSubfactors.dual_principalGraph_isomorphic_tower`: the lattice and its dual.
-/

open LambdaLattice (IsMinimalProjection)

universe u v

namespace SmallIndexSubfactors

open Subfactor

variable {B : Type u} [Ring B] [StarRing B] [Algebra ℂ B] [StarModule ℂ B]

/-- If the first algebra of a sequence consists of the scalars and the first projection is zero,
the unit is a new minimal projection of the first algebra. -/
theorem isMinimalProjection_one_of_scalars [Nontrivial B] {A : ℕ → StarSubalgebra ℂ B}
    {e : ℕ → B} (hA : ∀ x ∈ A 0, ∃ c : ℂ, x = c • (1 : B)) (he : e 0 = 0) :
    IsMinimalProjection (A 0) 1 ∧ (1 : B) ∉ projectionIdeal A e 0 := by
  refine ⟨⟨one_mem _, IsStarProjection.one B, one_ne_zero, fun x hx => ?_⟩, ?_⟩
  · obtain ⟨c, rfl⟩ := hA x hx
    exact ⟨c, by simp⟩
  · have h0 : projectionIdeal A e 0 = ⊥ := by
      rw [projectionIdeal, Submodule.span_eq_bot]
      rintro a ⟨x, -, y, -, rfl⟩
      simp [he]
    rw [h0, Submodule.mem_bot]
    exact one_ne_zero

/-- An injective map of star-algebras that carries each `A k` onto `A' k` and each `e k` to
`e' k` gives an isomorphism of the pointed graphs of new projections. -/
theorem projectionGraph_isomorphic {C : Type v} [Ring C] [StarRing C] [Algebra ℂ C]
    [StarModule ℂ C] (φ : B →⋆ₐ[ℂ] C) (hφ : Function.Injective φ)
    {A : ℕ → StarSubalgebra ℂ B} {A' : ℕ → StarSubalgebra ℂ C} {e : ℕ → B} {e' : ℕ → C}
    (hA : ∀ k, (A k).map φ = A' k) (he : ∀ k, φ (e k) = e' k) (hmono : Monotone A')
    (h : IsMinimalProjection (A 0) 1 ∧ (1 : B) ∉ projectionIdeal A e 0)
    (h' : IsMinimalProjection (A' 0) 1 ∧ (1 : C) ∉ projectionIdeal A' e' 0) :
    (projectionGraph A e h).Isomorphic (projectionGraph A' e' h') := by
  obtain ⟨σ, hbase, hσ⟩ := exists_projectionVertex_equiv φ hφ hA he hmono h h'
  exact ⟨σ, hbase, fun v => (hσ v).2.2⟩

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
  {K : Type*} [NormedAddCommGroup K] [InnerProductSpace ℂ K] [CompleteSpace K]
  {N M : VonNeumannAlgebra H} {P Q : VonNeumannAlgebra K}
  {T : ℕ → StarSubalgebra ℂ B} {e : ℕ → B} {tr : B →ₗ[ℂ] ℂ}

/-- The relative commutants `(T i)' ∩ T (k + i)` of a Jones tower increase with `k`. -/
theorem monotone_relativeCommutant_add (hT : IsJonesTower N M T e tr) (i : ℕ) :
    Monotone fun k => relativeCommutant (T i) (T (k + i)) :=
  monotone_nat_of_le_succ fun k _ hx => by
    have hle : T (k + i) ≤ T (k + 1 + i) := hT.isAlgebraic.mono_le (by omega)
    exact Tower.mem_relativeCommutant_of_le le_rfl hle hx

/-- In a Jones tower the unit is a new minimal projection of `(T 1)' ∩ T 1`, for the Jones
projections one step up. -/
theorem isMinimalProjection_one_dual (hT : IsJonesTower N M T e tr) :
    IsMinimalProjection (relativeCommutant (T 1) (T 1)) (1 : B) ∧
      (1 : B) ∉ projectionIdeal (fun k => relativeCommutant (T 1) (T (k + 1)))
        (fun k => if k = 0 then 0 else e (k + 1)) 0 := by
  have : Nontrivial B := nontrivial_of_ne _ _ hT.isAlgebraic.one_ne_zero
  exact isMinimalProjection_one_of_scalars
    (A := fun k => relativeCommutant (T 1) (T (k + 1)))
    (fun x hx => Tower.exists_eq_smul_one_of_mem_relativeCommutant_one hT x hx) rfl

variable {𝔄 : Type*} [Ring 𝔄] [StarRing 𝔄] [Algebra ℂ 𝔄] [StarModule ℂ 𝔄]

/-- A standard invariant of `N ⊆ M` maps into every Jones tower of `N ⊆ M`, its algebras onto
the relative commutants and its Jones projections to those of the tower. -/
theorem exists_starAlgHom_of_standardInvariant {G : CommutingSquareLattice 𝔄}
    (h : IsStandardInvariant N M G) (hT : IsJonesTower N M T e tr) :
    ∃ ψ : 𝔄 →⋆ₐ[ℂ] B, Function.Injective ψ ∧
      (∀ i j, (G.alg i j).map ψ = relativeCommutant (T i) (T j)) ∧ ∀ j, ψ (G.e j) = e j := by
  obtain ⟨-, B₁, _, _, _, _, T₁, e₁, tr₁, hT₁, φ, hφ, hφe, -, -⟩ := h
  obtain ⟨Ψ, hΨ, hΨe, -, -, -⟩ := hT₁.exists_starAlgEquiv_iSup_relativeCommutant hT
  let V : StarSubalgebra ℂ B := ⨆ j, relativeCommutant (T 0) (T j)
  refine ⟨V.subtype.comp (φ.trans Ψ).toStarAlgHom,
    Subtype.val_injective.comp (φ.trans Ψ).injective, fun i j => SetLike.ext fun c => ?_,
    fun j => hΨe j _ (hφe j)⟩
  refine ⟨fun hc => ?_, fun hc => ?_⟩
  · obtain ⟨x, hx, rfl⟩ := StarSubalgebra.mem_map.1 hc
    exact (hΨ i j _).2 ((hφ i j x).1 hx)
  · have hcV : c ∈ V := mem_iSup_relativeCommutant_zero
      (Tower.mem_relativeCommutant_of_le (hT.isAlgebraic.mono_le (Nat.zero_le i)) le_rfl hc)
    refine StarSubalgebra.mem_map.2 ⟨(φ.trans Ψ).symm ⟨c, hcV⟩, ?_, ?_⟩
    · rw [hφ i j, ← hΨ i j]
      change ((φ.trans Ψ) ((φ.trans Ψ).symm ⟨c, hcV⟩) : B) ∈ _
      rw [StarAlgEquiv.apply_symm_apply]
      exact hc
    · exact congrArg Subtype.val ((φ.trans Ψ).apply_symm_apply ⟨c, hcV⟩)

/-- The principal graph of a tracial λ-lattice of `N ⊆ M` is the principal graph read in any
Jones tower of `N ⊆ M`. -/
theorem principalGraph_isomorphic_tower {L : LambdaLattice 𝔄}
    (h : IsStandardInvariant N M L.toCommutingSquareLattice) (hT : IsJonesTower N M T e tr) :
    L.principalGraph.Isomorphic (principalGraphOfTower hT) := by
  obtain ⟨ψ, hψ, halg, he⟩ := exists_starAlgHom_of_standardInvariant h hT
  exact projectionGraph_isomorphic ψ hψ (A := fun k => L.alg 0 k) (halg 0) he
    (monotone_relativeCommutant_add hT 0) L.isMinimalProjection_one
    (isMinimalProjection_one_of_isJonesTower hT)

/-- The principal graph of the dual of a tracial λ-lattice of `N ⊆ M` is the graph of new
projections of the relative commutants `(T 1)' ∩ T (k + 1)` in any Jones tower of `N ⊆ M`. -/
theorem dual_principalGraph_isomorphic_tower {L : LambdaLattice 𝔄}
    (h : IsStandardInvariant N M L.toCommutingSquareLattice) (hT : IsJonesTower N M T e tr) :
    L.dual.principalGraph.Isomorphic
      (projectionGraph (fun k => relativeCommutant (T 1) (T (k + 1)))
        (fun k => if k = 0 then 0 else e (k + 1)) (isMinimalProjection_one_dual hT)) := by
  obtain ⟨ψ, hψ, halg, he⟩ := exists_starAlgHom_of_standardInvariant h hT
  refine projectionGraph_isomorphic (ψ.comp L.dualCarrier.subtype)
    (hψ.comp Subtype.val_injective) (A := fun k => L.dual.alg 0 k) (fun k => ?_) (fun k => ?_)
    (monotone_relativeCommutant_add hT 1) L.dual.isMinimalProjection_one _
  · rw [← halg 1 (k + 1)]
    refine SetLike.ext fun c => ⟨fun hc => ?_, fun hc => ?_⟩
    · obtain ⟨x, hx, rfl⟩ := StarSubalgebra.mem_map.1 hc
      exact StarSubalgebra.mem_map.2 ⟨x.1, hx, rfl⟩
    · obtain ⟨x, hx, rfl⟩ := StarSubalgebra.mem_map.1 hc
      exact StarSubalgebra.mem_map.2 ⟨⟨x, L.alg_succ_le_dualCarrier 0 k hx⟩, hx, rfl⟩
  · rcases Nat.eq_zero_or_pos k with rfl | hk
    · rw [L.dual.e_zero, if_pos rfl, map_zero]
    · rw [if_neg hk.ne']
      change ψ ((L.dual.e k : L.dualCarrier) : 𝔄) = e (k + 1)
      rw [L.dual_e hk]
      exact he (k + 1)

variable {C : Type v} [Ring C] [StarRing C] [Algebra ℂ C] [StarModule ℂ C]
  {T' : ℕ → StarSubalgebra ℂ C} {e' : ℕ → C} {tr' : C →ₗ[ℂ] ℂ}

end SmallIndexSubfactors
