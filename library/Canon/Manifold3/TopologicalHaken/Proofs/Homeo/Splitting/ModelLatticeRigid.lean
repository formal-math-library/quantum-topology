/-
Groups represented onto lattices of the upper half-space are rigid.
-/
import Canon.Lemmas.LowDimensionalTopology.HyperbolicPieces.Rigid.LimitSet
import Canon.Manifold3.TopologicalHaken.Proofs.Homeo.Splitting.Rigid
import Canon.Bridge.Proofs.JSJ.TreeAction

/-!
# Lattices of the upper half-space are rigid

In an acylindrical action of a lattice on a tree exactly one of the two sides of an edge has
countably many limits, as the stabiliser of the edge commutes and so has finitely many.  The edges
so oriented lead to a fixed vertex or to a commutative normal subgroup that holds the commutators,
and there is none.

## Main results

* `LowDimensionalTopology.Splitting.isRigid_of_lattice`, `LowDimensionalTopology.Splitting.isRigid_of_map_lattice`.
-/

open Hyperbolic Hyperbolic.HalfSpaceModel Canon.TreeSplitting

noncomputable section

namespace LowDimensionalTopology.Splitting

universe u

variable {G : Type u} [Group G] {n : ℕ} {ρ : G →* (HalfSpaceModel n ≃ᵢ HalfSpaceModel n)}

/-- A commutative normal subgroup of a group represented onto a lattice is trivial. -/
theorem eq_bot_of_lattice (hn : 2 ≤ n) (hρ : Function.Injective ρ)
    (hΓ : IsTorsionFreeLattice ρ.range) (K : Subgroup G)
    (hnorm : ∀ k ∈ K, ∀ g, g * k * g⁻¹ ∈ K) (hcomm : ∀ k ∈ K, ∀ l ∈ K, Commute k l) : K = ⊥ := by
  refine (Subgroup.eq_bot_iff_forall K).2 fun k hk => (injective_iff_map_eq_one ρ).1 hρ k ?_
  refine eq_one_of_commute_normal hn hΓ (A := ρ '' K) ?_ ?_ ?_ ⟨k, hk, rfl⟩
  · exact fun _ ⟨g, _, hg⟩ => ⟨g, hg⟩
  · rintro _ ⟨h, rfl⟩ _ ⟨g, hg, rfl⟩
    exact ⟨h * g * h⁻¹, hnorm g hg h, by simp⟩
  · rintro _ ⟨g, hg, rfl⟩ _ ⟨h, hh, rfl⟩
    exact (hcomm g hg h hh).map ρ

/-- A group represented onto a lattice has two squares that do not commute. -/
theorem exists_squares_not_commute (hn : 2 ≤ n) (hρ : Function.Injective ρ)
    (hΓ : IsTorsionFreeLattice ρ.range) : ∃ a b : G, ¬ Commute (a * a) (b * b) := by
  by_contra! hsq
  let K : Subgroup G := Subgroup.closure (Set.range fun g : G => g * g)
  have hK : K = ⊥ := eq_bot_of_lattice hn hρ hΓ K
    (fun k hk δ => by
      have hle : K ≤ K.comap (MulAut.conj δ).toMonoidHom := (Subgroup.closure_le _).2 <| by
        rintro _ ⟨g, rfl⟩
        exact Subgroup.subset_closure ⟨δ * g * δ⁻¹, by simp [mul_assoc]⟩
      exact hle hk)
    fun x hx y hy => by
      have hle : K ≤ Subgroup.centralizer (K : Set G) := by
        refine (Subgroup.closure_le_centralizer_centralizer _).trans
          (Subgroup.centralizer_le ?_)
        refine SetLike.coe_subset_coe.2 ((Subgroup.closure_le _).2 ?_)
        rintro _ ⟨g, rfl⟩
        refine Subgroup.mem_centralizer_iff.2 ?_
        rintro _ ⟨k, rfl⟩
        exact (hsq k g).eq
      exact (Subgroup.mem_centralizer_iff.1 (hle hx) y hy).symm
  obtain ⟨k, a, R, hc⟩ := hΓ.exists_cuspSystem (by omega) (mk' 0 1 one_pos)
  obtain ⟨_, ⟨g, rfl⟩, hg⟩ := hc.exists_boundaryMap_ne hn hΓ OnePoint.infty
  have h1 : g * g = 1 :=
    (Subgroup.eq_bot_iff_forall K).1 hK _ (Subgroup.subset_closure ⟨g, rfl⟩)
  refine pow_ne_one hΓ.free ⟨g, rfl⟩ (fun h => hg (by rw [h, boundaryMap_one])) two_ne_zero ?_
  rw [← map_pow, sq, h1, map_one]

/-- **A group represented onto a torsion-free lattice is rigid.** -/
theorem isRigid_of_lattice (hn : 2 ≤ n) (hρ : Function.Injective ρ)
    (hΓ : IsTorsionFreeLattice ρ.range) : IsRigid G := by
  classical
  refine ⟨exists_squares_not_commute hn hρ hΓ, fun V _ T h => ?_⟩
  have hT := h.isTree
  have hadj := h.preservesAdj
  set p₀ : HalfSpaceModel n := mk' 0 1 one_pos
  obtain ⟨k, c, R, hc⟩ := hΓ.exists_cuspSystem (by omega) p₀
  obtain ⟨v₀⟩ := hT.1.nonempty
  let side : V → V → Set (HalfSpaceModel n ≃ᵢ HalfSpaceModel n) := fun a b =>
    ρ '' {g | g • v₀ ∈ half T a b}
  let S : V → V → Prop := fun a b => (orbitLimits p₀ (side a b)).Countable
  have hsub : ∀ (A : Set G), ρ '' A ⊆ (ρ.range : Set _) := fun A _ ⟨g, _, hg⟩ => ⟨g, hg⟩
  have hcover : ∀ {A B : Set (HalfSpaceModel n ≃ᵢ HalfSpaceModel n)},
      (ρ.range : Set _) ⊆ A ∪ B → orbitLimits p₀ A ∪ orbitLimits p₀ B = Set.univ := fun hAB => by
    refine Set.eq_univ_of_univ_subset ?_
    rw [← orbitLimits_eq_univ (by omega) hΓ hc, ← orbitLimits_union]
    exact orbitLimits_mono hAB
  have hside : ∀ a b, (ρ.range : Set _) ⊆ side a b ∪ side b a := by
    rintro a b _ ⟨g, rfl⟩
    exact (Manifold3.JSJBridge.mem_half_or hT _).imp (fun h => ⟨g, h, rfl⟩) fun h => ⟨g, h, rfl⟩
  have hone : ∀ a b, T.Adj a b → S a b ∨ S b a := fun a b hab => by
    refine countable_or_countable hn (hcover (hside a b)) ?_
    let E : Set (HalfSpaceModel n ≃ᵢ HalfSpaceModel n) := ρ '' {g | g • a = a ∧ g • b = b}
    have hE : (orbitLimits p₀ E).Finite := finite_orbitLimits_of_commute hΓ (hsub _) <| by
      rintro _ ⟨g, hg, rfl⟩ _ ⟨l, hl, rfl⟩
      exact (h.commute hab g l hg.1 hg.2 hl.1 hl.2).map ρ
    refine ((countable_cuspFeet hΓ.finite_le c).union hE.countable).mono fun z hz => ?_
    by_cases hzc : z ∈ cuspFeet ρ.range c
    · exact .inl hzc
    refine .inr (mem_orbitLimits_of_crossing hΓ hc (hsub _) (hsub _) (hside a b) hzc hz.1 hz.2 ?_)
    rintro _ ⟨φ, rfl⟩
    obtain ⟨p⟩ := hT.1.preconnected v₀ (φ • v₀)
    let κ : T.Dart → G := fun d =>
      if he : ∃ t : G, t • d.fst = a ∧ t • d.snd = b then he.choose else 1
    refine ⟨ρ '' (κ '' {d | d ∈ p.darts}), ((List.finite_toSet _).image κ).image ρ, ?_⟩
    rintro _ ⟨g, hg, rfl⟩ ⟨g', hg', hgg⟩
    rw [← map_mul] at hgg
    rw [hρ hgg, Set.mem_ofPred_eq, mul_smul] at hg'
    obtain ⟨d, hd, h1, h2⟩ := Manifold3.JSJBridge.exists_dart hT hadj hab g p hg hg'
    have hex : ∃ t : G, t • d.fst = a ∧ t • d.snd = b := ⟨g, h1, h2⟩
    refine ⟨_, ⟨κ d, ⟨d, hd, rfl⟩, rfl⟩, g * (κ d)⁻¹, ?_, by rw [map_mul, map_inv]⟩
    simp only [κ, dif_pos hex]
    obtain ⟨ht1, ht2⟩ := hex.choose_spec
    exact ⟨by rw [mul_smul, inv_smul_eq_iff.2 ht1.symm, h1],
      by rw [mul_smul, inv_smul_eq_iff.2 ht2.symm, h2]⟩
  have hout : ∀ w a b, T.Adj w a → T.Adj w b → S w a → S w b → a = b := by
    intro w a b ha hb hSa hSb
    by_contra hne
    have hcov : (ρ.range : Set _) ⊆ side w a ∪ side w b := by
      rintro _ ⟨g, rfl⟩
      exact (Manifold3.JSJBridge.mem_half_or hT _).imp (fun h => ⟨g, h, rfl⟩)
        fun h => ⟨g, Manifold3.JSJBridge.half_subset hT ha.symm hb hne h, rfl⟩
    have hcount := hSa.union hSb
    rw [hcover hcov] at hcount
    have : Nonempty (Fin n) := ⟨⟨0, by omega⟩⟩
    simpa using (hcount.dense_compl ℝ).nonempty
  have hsmul : ∀ (g : G) a b, T.Adj a b → S a b → S (g • a) (g • b) := fun g a b _ hS =>
    (countable_orbitLimits_mul_left (ρ g) hS).mono <| orbitLimits_mono <| by
      rintro _ ⟨γ, hγ, rfl⟩
      refine ⟨ρ (g⁻¹ * γ), ⟨g⁻¹ * γ, ?_, rfl⟩, by simp⟩
      rw [Set.mem_ofPred_eq, mul_smul]
      simpa using smul_mem_half hadj g⁻¹ hγ
  refine (Manifold3.JSJBridge.exists_fixed_or_subgroup hT hadj S hone hout hsmul).resolve_right ?_
  rintro ⟨K, hK, hKe⟩
  have hbot : K = ⊥ := eq_bot_of_lattice hn hρ hΓ K
    (fun k hk δ => by
      have h' := K.mul_mem (hK δ⁻¹ k⁻¹) hk
      rwa [show δ⁻¹⁻¹ * k⁻¹⁻¹ * δ⁻¹ * k⁻¹ * k = δ * k * δ⁻¹ by group] at h')
    fun x hx y hy => by
      obtain ⟨a, b, hab, ⟨h1, h2⟩, h3, h4⟩ := hKe x hx y hy
      exact h.commute hab x y h1 h2 h3 h4
  obtain ⟨x, y, hxy⟩ := exists_squares_not_commute hn hρ hΓ
  refine hxy ?_
  have h1 := (Subgroup.eq_bot_iff_forall K).1 hbot _ (hK (x * x) (y * y))
  calc x * x * (y * y) = y * y * (x * x) * ((x * x)⁻¹ * (y * y)⁻¹ * (x * x) * (y * y)) := by group
    _ = y * y * (x * x) := by rw [h1, mul_one]

/-- A subgroup represented onto a torsion-free lattice is rigid. -/
theorem isRigid_of_map_lattice (hn : 2 ≤ n) (hρ : Function.Injective ρ) (K : Subgroup G)
    (hΓ : IsTorsionFreeLattice (K.map ρ)) : IsRigid K :=
  isRigid_of_lattice hn (ρ := ρ.comp K.subtype) (hρ.comp Subtype.val_injective)
    (by rwa [MonoidHom.range_comp, Subgroup.range_subtype])

end LowDimensionalTopology.Splitting
