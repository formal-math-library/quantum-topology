/-
Any two lattices have exact certificates that list their isomorphisms.
-/
import Canon.Lemmas.LowDimensionalTopology.HyperbolicPieces.Complete.CertificateOfLattice
import Canon.Lemmas.LowDimensionalTopology.HyperbolicPieces.Complete.ExactNear
import Canon.Lemmas.LowDimensionalTopology.HyperbolicPieces.IsoList
import Mathlib.Topology.Baire.CompleteMetrizable
import Mathlib.Topology.Baire.Lemmas

/-!
# Exact certificates of a pair of lattices

A generic point is moved by every element other than the identity.  Conjugated so that it is the
base point, a lattice has certificates there with horoballs so small that, together with a second
lattice, the hypotheses of the finite list of isomorphisms hold strictly.  Then they hold for
exact certificates nearby.

## Main results

* `LowDimensionalTopology.exists_forall_apply_ne`: a generic point.
* `LowDimensionalTopology.exists_conj_at_base`: a lattice conjugated to have the base point generic.
* `LowDimensionalTopology.exists_exact_pair`: the four exact certificates of a pair.
-/

open Filter Topology Set Metric Real Hyperbolic Hyperbolic.HalfSpaceModel
open Hyperbolic.HyperboloidCoord NormalSurfaces.Conjugacy LowDimensionalTopology.Exact

noncomputable section

namespace LowDimensionalTopology

variable {G : Type*} [Group G]

/-- The fixed points of a countable family of nontrivial isometries miss some point. -/
theorem exists_forall_apply_ne [Countable G] {ρ : G →* (HalfSpaceModel 2 ≃ᵢ HalfSpaceModel 2)}
    (hρ : Function.Injective ρ) : ∃ x, ∀ g, g ≠ 1 → ρ g x ≠ x := by
  have hd : ∀ g : {g : G // g ≠ 1}, Dense {x : (HalfSpaceModel 2) | ρ g x ≠ x} := fun g => by
    rw [dense_iff_inter_open]
    intro U hU hne
    by_contra hemp
    rw [not_nonempty_iff_eq_empty] at hemp
    refine g.2 (hρ ((map_one ρ).symm ▸ eq_of_eqOn_of_isOpen (ρ g) 1 hU hne fun x hx => ?_))
    by_contra hne'
    exact (eq_empty_iff_forall_notMem.1 hemp x) ⟨hx, hne'⟩
  obtain ⟨x, hx⟩ := (dense_iInter_of_isOpen
    (fun g : {g : G // g ≠ 1} => isOpen_ne_fun (ρ g).continuous continuous_id) hd).nonempty
  exact ⟨x, fun g hg => mem_iInter.1 hx ⟨g, hg⟩⟩

/-- **A lattice may be conjugated** so that every element other than the identity moves the base
point. -/
theorem exists_conj_at_base [Countable G] {ρ : G →* (HalfSpaceModel 2 ≃ᵢ HalfSpaceModel 2)}
    (hρ : Function.Injective ρ) (K : Subgroup G) (hΓ : IsTorsionFreeLattice (K.map ρ))
    (htrans : ∀ (a : HalfSpaceModel 2 ≃ᵢ HalfSpaceModel 2), ∀ g ∈ cuspStab (K.map ρ) a,
      (∀ x, (a (g x)).height = (a x).height) →
        ∃ v, ∀ x, a (g x) = similarity 1 one_pos (.refl ℝ _) v (a x)) :
    ∃ σ : G →* (HalfSpaceModel 2 ≃ᵢ HalfSpaceModel 2), Function.Injective σ ∧
      IsTorsionFreeLattice (K.map σ) ∧
      (∀ (a : HalfSpaceModel 2 ≃ᵢ HalfSpaceModel 2), ∀ g ∈ cuspStab (K.map σ) a,
        (∀ x, (a (g x)).height = (a x).height) →
          ∃ v, ∀ x, a (g x) = similarity 1 one_pos (.refl ℝ _) v (a x)) ∧
      ∀ g, g ≠ 1 → σ g (mk' (0 : EuclideanSpace ℝ (Fin 2)) 1 one_pos) ≠
          (mk' (0 : EuclideanSpace ℝ (Fin 2)) 1 one_pos) := by
  obtain ⟨y, hy⟩ := exists_forall_apply_ne hρ
  obtain ⟨c, hc⟩ := exists_isometry_apply_eq_base y
  set σ := (MulAut.conj c).toMonoidHom.comp ρ with hσdef
  have hσ : ∀ g x, σ g (c x) = c (ρ g x) := fun g x => by
    simp [hσdef, IsometryEquiv.mul_apply]
  have hmem : ∀ {q}, q ∈ K.map σ → ∃ g ∈ K, σ g = q := fun h => h
  refine ⟨σ, (MulAut.conj c).injective.comp hρ, ⟨?_, ?_, ?_⟩, ?_, fun g hg h => hy g hg ?_⟩
  · rintro _ ⟨g, hg, rfl⟩ x hx
    obtain ⟨x, rfl⟩ := c.surjective x
    rw [hσ, c.injective.eq_iff] at hx
    show MulAut.conj c (ρ g) = 1
    rw [hΓ.free _ (Subgroup.mem_map_of_mem ρ hg) x hx, map_one]
  · intro x M
    refine ((hΓ.finite_le (c.symm x) M).image (MulAut.conj c)).subset ?_
    rintro _ ⟨⟨g, hg, rfl⟩, hd⟩
    refine ⟨ρ g, ⟨Subgroup.mem_map_of_mem ρ hg, ?_⟩, rfl⟩
    rwa [← c.dist_eq, ← hσ, c.apply_symm_apply]
  · intro δ hδ
    obtain ⟨N, hN⟩ := hΓ.exists_card_le δ hδ
    refine ⟨N, fun s h1 h2 => ?_⟩
    classical
    rw [← Finset.card_image_of_injective s c.symm.injective]
    refine hN _ (fun x hx q hq hq1 => ?_) fun x hx x' hx' hne q hq => ?_
    · obtain ⟨y, hy, rfl⟩ := Finset.mem_image.1 hx
      obtain ⟨g, hg, rfl⟩ := hq
      have := h1 y hy (σ g) (Subgroup.mem_map_of_mem σ hg)
        fun h => hq1 ((MulAut.conj c).injective (h.trans (map_one _).symm))
      rwa [← c.dist_eq, ← hσ, c.apply_symm_apply]
    · obtain ⟨y, hy, rfl⟩ := Finset.mem_image.1 hx
      obtain ⟨y', hy', rfl⟩ := Finset.mem_image.1 hx'
      obtain ⟨g, hg, rfl⟩ := hq
      have := h2 y hy y' hy' (fun h => hne (h ▸ rfl)) (σ g) (Subgroup.mem_map_of_mem σ hg)
      rwa [← c.dist_eq, ← hσ, c.apply_symm_apply, c.apply_symm_apply]
  · intro a q hq hh
    obtain ⟨⟨g, hg, rfl⟩, hfix⟩ := mem_cuspStab.1 hq
    have hh' : ∀ x, ((a * c) (ρ g x)).height = ((a * c) x).height := fun x => by
      simpa [IsometryEquiv.mul_apply, ← hσ] using hh (c x)
    have hcp : ρ g ∈ cuspStab (K.map ρ) (a * c) := by
      refine mem_cuspStab.2 ⟨Subgroup.mem_map_of_mem ρ hg, ?_⟩
      have hpt : cuspPoint (a * c) = boundaryMap c⁻¹ (cuspPoint a) := by
        show boundaryMap (a * c)⁻¹ _ = boundaryMap c⁻¹ (boundaryMap a⁻¹ _)
        rw [← boundaryMap_mul, mul_inv_rev]
      rw [hpt, ← boundaryMap_mul,
        show ρ g * c⁻¹ = c⁻¹ * σ g by simp [hσdef, mul_assoc], boundaryMap_mul, hfix]
    obtain ⟨v, hv⟩ := htrans (a * c) (ρ g) hcp hh'
    refine ⟨v, fun x => ?_⟩
    obtain ⟨x, rfl⟩ := c.surjective x
    simpa [IsometryEquiv.mul_apply, ← hσ] using hv x
  · refine c.injective ?_
    rw [← hσ, hc]
    exact h

/-- The group of a listed presentation is generated by its used generators. -/
theorem closure_range_listedGen (P : Presentation) :
    Subgroup.closure (range fun l : Fin P.1 => listedVal P [(l.1, true)]) = ⊤ := by
  refine top_le_iff.1 (le_trans (PresentedGroup.closure_range_of (relations P)).ge
    ((Subgroup.closure_le _).2 ?_))
  rintro _ ⟨k, rfl⟩
  by_cases hk : k < P.1
  · exact Subgroup.subset_closure ⟨⟨k, hk⟩, rfl⟩
  · rw [show PresentedGroup.of (rels := relations P) k = 1 from listedVal_of_le (Nat.not_lt.1 hk)]
    exact one_mem _

/-- **Two groups with lattices of finite index have exact certificates that list their
isomorphisms**: certificates `D`, `D'` with small horoballs of the second for the first, and
`L`, `L'` whose radii exceed the bounds of given elements. -/
theorem exists_exact_pair {P P' : Presentation}
    {ρ : listedGroup P →* (HalfSpaceModel 2 ≃ᵢ HalfSpaceModel 2)}
    {ρ' : listedGroup P' →* (HalfSpaceModel 2 ≃ᵢ HalfSpaceModel 2)} (hρ : Function.Injective ρ)
    (hρ' : Function.Injective ρ')
    (K : Subgroup (listedGroup P)) (K' : Subgroup (listedGroup P')) [K.Normal] [K.FiniteIndex]
    [K'.Normal] [K'.FiniteIndex] (hΓ : IsTorsionFreeLattice (K.map ρ))
    (hΓ' : IsTorsionFreeLattice (K'.map ρ'))
    (htrans : ∀ (a : HalfSpaceModel 2 ≃ᵢ HalfSpaceModel 2), ∀ g ∈ cuspStab (K.map ρ) a,
      (∀ x, (a (g x)).height = (a x).height) →
        ∃ v, ∀ x, a (g x) = similarity 1 one_pos (.refl ℝ _) v (a x))
    (htrans' : ∀ (a : HalfSpaceModel 2 ≃ᵢ HalfSpaceModel 2), ∀ g ∈ cuspStab (K'.map ρ') a,
      (∀ x, (a (g x)).height = (a x).height) →
        ∃ v, ∀ x, a (g x) = similarity 1 one_pos (.refl ℝ _) v (a x))
    (S : Finset (listedGroup P)) (S' : Finset (listedGroup P')) :
    ∃ (θ θ' : ℝ), IsAlgebraic ℚ θ ∧ IsAlgebraic ℚ θ' ∧
      ∃ (Ms Ms' : List Mat), Ms.length = P.1 ∧ Ms'.length = P'.1 ∧
      ∃ σ σ', Realizes θ P Ms σ ∧ Realizes θ' P' Ms' σ' ∧
      ∃ (D L D' L' : LatticeCode),
        (D.data θ P).IsStrictCertificate σ K D.gridSide D.gridSize ∧
        (L.data θ P).IsStrictCertificate σ K L.gridSide L.gridSize ∧
        (D'.data θ' P').IsStrictCertificate σ' K' D'.gridSide D'.gridSize ∧
        (L'.data θ' P').IsStrictCertificate σ' K' L'.gridSide L'.gridSize ∧
        (∀ j, 1 + -lorentzProd ((D'.data θ' P').fstVec j) ((D'.data θ' P').fstVec j) / 2 <
          (D.data θ P).twiceCosh) ∧
        (∀ j, ∀ u ∈ (D.data θ P).nearList, u ≠ 1 →
          1 + -lorentzProd ((D'.data θ' P').fstVec j) ((D'.data θ' P').fstVec j) / 2 <
            cosh (dist (σ u (mk' (0 : EuclideanSpace ℝ (Fin 2)) 1 one_pos))
                (mk' (0 : EuclideanSpace ℝ (Fin 2)) 1 one_pos))) ∧
        (∀ s ∈ S, (D'.data θ' P').bigRadius ^ 2 * cosh
        (dist (σ s (mk' (0 : EuclideanSpace ℝ (Fin 2)) 1 one_pos))
        (mk' (0 : EuclideanSpace ℝ (Fin 2)) 1 one_pos)) <
          (L'.data θ' P').twiceCosh) ∧
        ∀ s ∈ S', (D'.data θ' P').bigRadius ^ 2 * cosh
            (dist (σ' s (mk' (0 : EuclideanSpace ℝ (Fin 2)) 1 one_pos))
            (mk' (0 : EuclideanSpace ℝ (Fin 2)) 1 one_pos)) <
          (L.data θ P).twiceCosh := by
  classical
  have hC : ∀ (Q : Presentation), Countable (listedGroup Q) := fun Q =>
    Function.Surjective.countable (f := listedVal Q) exists_listedVal_eq
  obtain ⟨r, hr, hrΓ, hrt, hrne⟩ := exists_conj_at_base hρ K hΓ htrans
  obtain ⟨r', hr', hrΓ', hrt', -⟩ := exists_conj_at_base hρ' K' hΓ' htrans'
  have hS₀ : (range fun l : Fin P.1 => listedVal P [(l.1, true)]).Finite := finite_range _
  have hS₀' : (range fun l : Fin P'.1 => listedVal P' [(l.1, true)]).Finite := finite_range _
  obtain ⟨kD, D, hDc, -, ⟨mD, ND, hD⟩, -⟩ := exists_strictCertificate hr K hrΓ hrt
      (mk' (0 : EuclideanSpace ℝ (Fin 2)) 1 one_pos) hS₀
    (closure_range_listedGen P) 1 one_pos
  -- the margin of the displacements
  have htwice : ∀ {H J : Type} {E : LatticeData H J}, 1 < E.bigRadius → E.bigRadius / 2 ≤
      E.twiceCosh ∧ 1 < E.twiceCosh := fun {H J E} hQ => by
    rw [LatticeData.twiceCosh]
    have hi : 0 < (E.bigRadius ^ 2)⁻¹ := by positivity
    refine ⟨by nlinarith, ?_⟩
    have h2 : 1 < E.bigRadius ^ 2 := one_lt_pow₀ hQ two_ne_zero
    nlinarith [mul_inv_cancel₀ (zero_lt_one.trans h2).ne', mul_pos hi (sub_pos.2 h2)]
  set M : Finset ℝ := insert (D.twiceCosh - 1)
    ((D.nearList.erase 1).image fun u => cosh
    (dist (r u (mk' (0 : EuclideanSpace ℝ (Fin 2)) 1 one_pos))
    (mk' (0 : EuclideanSpace ℝ (Fin 2)) 1 one_pos)) - 1) with hMdef
  have hM0 : ∀ x ∈ M, 0 < x := fun x hx => by
    rcases Finset.mem_insert.1 hx with rfl | hx
    · exact sub_pos.2 (htwice hD.one_lt_bigRadius).2
    · obtain ⟨u, hu, rfl⟩ := Finset.mem_image.1 hx
      exact sub_pos.2 (one_lt_cosh.2 (dist_ne_zero.2 (hrne u (Finset.mem_erase.1 hu).1)))
  set e := M.min' (Finset.insert_nonempty _ _)
  have he : 0 < e := hM0 _ (M.min'_mem _)
  obtain ⟨kD', D', hDc', -, ⟨mD', ND', hD'⟩, hsmall⟩ := exists_strictCertificate hr' K' hrΓ' hrt'
    (mk' (0 : EuclideanSpace ℝ (Fin 2)) 1 one_pos) hS₀' (closure_range_listedGen P') 1 he
  set Q := (D'.bigRadius + 1) ^ 2
  have hQ : 0 ≤ Q := sq_nonneg _
  obtain ⟨kL, L, hLc, hLB, ⟨mL, NL, hL⟩, -⟩ := exists_strictCertificate hr K hrΓ hrt
      (mk' (0 : EuclideanSpace ℝ (Fin 2)) 1 one_pos) hS₀
    (closure_range_listedGen P)
    (2 * (∑ s ∈ S', Q * (cosh (dist (r' s (mk' (0 : EuclideanSpace ℝ (Fin 2)) 1 one_pos)) (mk' (0 :
    EuclideanSpace ℝ (Fin 2)) 1 one_pos)) + 1) + 1)) one_pos
  obtain ⟨kL', L', hLc', hLB', ⟨mL', NL', hL'⟩, -⟩ := exists_strictCertificate hr' K' hrΓ' hrt'
    (mk' (0 : EuclideanSpace ℝ (Fin 2)) 1 one_pos) hS₀' (closure_range_listedGen P')
    (2 * (∑ s ∈ S, Q * (cosh (dist (r s (mk' (0 : EuclideanSpace ℝ (Fin 2)) 1 one_pos)) (mk' (0 :
    EuclideanSpace ℝ (Fin 2)) 1 one_pos)) + 1) + 1)) one_pos
  set δ := min 1 (e / 3)
  have hδ : 0 < δ := lt_min one_pos (by linarith)
  obtain ⟨θ, hθ, Ms, hMs, σ, hσ, hT, hcert⟩ := exists_exact_near r ![kD, kL]
    (Fin.cons D (Fin.cons L finZeroElim)) (Fin.forall_fin_two.2 ⟨hDc, hLc⟩) ![mD, mL] ![ND, NL]
    (Fin.forall_fin_two.2 ⟨hD, hL⟩) (S ∪ D.nearList) hδ
  obtain ⟨θ', hθ', Ms', hMs', σ', hσ', hT', hcert'⟩ := exists_exact_near r' ![kD', kL']
    (Fin.cons D' (Fin.cons L' finZeroElim)) (Fin.forall_fin_two.2 ⟨hDc', hLc'⟩) ![mD', mL']
    ![ND', NL'] (Fin.forall_fin_two.2 ⟨hD', hL'⟩) S' hδ
  obtain ⟨CD, eD, hCD, hnear, -, hDtw, -⟩ := hcert 0
  obtain ⟨CL, eL, hCL, -, -, hLtw, -⟩ := hcert 1
  obtain ⟨CD', eD', hCD', -, hDQ', -, hfst'⟩ := hcert' 0
  obtain ⟨CL', eL', hCL', -, -, hLtw', -⟩ := hcert' 1
  replace hDtw : |(CD.data θ P).twiceCosh - D.twiceCosh| < δ := hDtw
  replace hLtw : |(CL.data θ P).twiceCosh - L.twiceCosh| < δ := hLtw
  replace hLtw' : |(CL'.data θ' P').twiceCosh - L'.twiceCosh| < δ := hLtw'
  replace hDQ' : |(CD'.data θ' P').bigRadius - D'.bigRadius| < δ := hDQ'
  replace hfst' : ∀ j, |lorentzProd ((CD'.data θ' P').fstVec j) ((CD'.data θ' P').fstVec j) -
      lorentzProd (D'.fstVec (eD' j)) (D'.fstVec (eD' j))| < δ := hfst'
  replace hnear : (CD.data θ P).nearList = D.nearList := hnear
  refine ⟨θ, θ', hθ, hθ', Ms, Ms', hMs, hMs', σ, σ', hσ, hσ', CD, CL, CD', CL', hCD, hCL, hCD',
    hCL', fun j => ?_, fun j u hu hu1 => ?_, fun s hs => ?_, fun s hs => ?_⟩
  · have h1 := abs_lt.1 (hfst' j)
    have h2 := hsmall (eD' j)
    have h3 := M.min'_le _ (Finset.mem_insert_self _ _)
    have h4 := abs_lt.1 hDtw
    linarith [min_le_right 1 (e / 3)]
  · have h1 := abs_lt.1 (hfst' j)
    have h2 := hsmall (eD' j)
    have hu' : u ∈ D.nearList := hnear ▸ hu
    have h3 := M.min'_le _ (Finset.mem_insert_of_mem
      (Finset.mem_image_of_mem _ (Finset.mem_erase.2 ⟨hu1, hu'⟩)))
    have h4 := abs_lt.1 (hT u (Finset.mem_union_right _ hu'))
    linarith [min_le_right 1 (e / 3)]
  all_goals
    have hQb : (CD'.data θ' P').bigRadius ^ 2 ≤ Q := by
      have h1 := abs_lt.1 hDQ'
      exact pow_le_pow_left₀ (zero_le_one.trans hCD'.one_lt_bigRadius.le)
        (by linarith [min_le_left 1 (e / 3)]) 2
  · have h1 := abs_lt.1 (hT s (Finset.mem_union_left _ hs))
    have h2 := abs_lt.1 hLtw'
    have h3 := (htwice hL'.one_lt_bigRadius).1
    have h4 := Finset.single_le_sum (fun t _ => mul_nonneg hQ
      (add_nonneg (cosh_pos (dist (r t (mk' (0 : EuclideanSpace ℝ (Fin 2)) 1 one_pos)) (mk' (0 :
      EuclideanSpace ℝ (Fin 2)) 1 one_pos))).le zero_le_one)) hs
    refine (mul_le_mul hQb (le_of_lt (show cosh (dist (σ s (mk' (0 : EuclideanSpace ℝ (Fin 2)) 1
        one_pos)) (mk' (0 : EuclideanSpace ℝ (Fin 2)) 1 one_pos)) <
      cosh (dist (r s (mk' (0 : EuclideanSpace ℝ (Fin 2)) 1 one_pos))
          (mk' (0 : EuclideanSpace ℝ (Fin 2)) 1 one_pos)) + 1 by linarith [min_le_left 1 (e / 3)]))
      (cosh_pos _).le hQ).trans_lt ?_
    linarith [min_le_left 1 (e / 3)]
  · have h1 := abs_lt.1 (hT' s hs)
    have h2 := abs_lt.1 hLtw
    have h3 := (htwice hL.one_lt_bigRadius).1
    have h4 := Finset.single_le_sum (fun t _ => mul_nonneg hQ
      (add_nonneg (cosh_pos (dist (r' t (mk' (0 : EuclideanSpace ℝ (Fin 2)) 1 one_pos)) (mk' (0 :
      EuclideanSpace ℝ (Fin 2)) 1 one_pos))).le zero_le_one)) hs
    refine (mul_le_mul hQb (le_of_lt (show cosh (dist (σ' s (mk' (0 : EuclideanSpace ℝ (Fin 2)) 1
        one_pos)) (mk' (0 : EuclideanSpace ℝ (Fin 2)) 1 one_pos)) <
      cosh (dist (r' s (mk' (0 : EuclideanSpace ℝ (Fin 2)) 1 one_pos))
          (mk' (0 : EuclideanSpace ℝ (Fin 2)) 1 one_pos)) + 1 by linarith [min_le_left 1 (e / 3)]))
      (cosh_pos _).le hQ).trans_lt ?_
    linarith [min_le_left 1 (e / 3)]

end LowDimensionalTopology
