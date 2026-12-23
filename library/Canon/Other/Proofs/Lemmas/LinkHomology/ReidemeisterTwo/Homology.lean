import Canon.Other.Proofs.Lemmas.Knot.Reidemeister
import Canon.Other.Proofs.Lemmas.LinkHomology.KhovanovChains
import Canon.Other.Proofs.Lemmas.LinkHomology.ReidemeisterTwo.Square

/-!
# Homology at a second Reidemeister move

Composing the identification of the bracket of `D` with the part `01` and the map onto the
surviving summand gives a map that anticommutes with the differentials, is injective and has that
summand as its image, so it induces isomorphisms of Khovanov homology.
-/

namespace Canon.LinkHomology.ReidemeisterTwoData

open KhovanovGenerator

variable {R : Type*} [CommRing R] {D D' : LinkDiagram} (M : ReidemeisterTwoData D D')

theorem part_resolved (i : Bool × Bool) :
    M.part R (M.resolved i) = LinearMap.range (M.project R i) := by
  rw [project, range_supportProjection]
  ext v
  exact forall_congr' fun g => imp_congr_left (not_congr (M.inter_eq_resolved_iff g i))

theorem differentialComponent_eq (i j : Bool × Bool) :
    differentialComponent R D'.toUnorientedDiagram {M.crossingA, M.crossingB} (M.resolved i)
        (M.resolved j) =
      M.project R j ∘ₗ bracketDifferential R D'.toUnorientedDiagram 0 0 ∘ₗ M.project R i := by
  have h : ∀ i, supportProjection R D'.toUnorientedDiagram
      (fun g => g.state ∩ {M.crossingA, M.crossingB} = M.resolved i) = M.project R i := fun i =>
    LinearMap.ext fun v => funext fun g => by
      rw [supportProjection_apply, project_apply, if_congr (M.inter_eq_resolved_iff g i) rfl rfl]
  rw [differentialComponent, h, h]

theorem project_transfer (v : KhovanovGenerator D.toUnorientedDiagram → R) :
    M.project R (false, true) (M.transfer R v) = M.transfer R v :=
  supportProjection_of_mem (M.range_transfer.le (LinearMap.mem_range_self _ v))

variable (R) in
/-- The bracket of `D` mapped onto the surviving summand. -/
def survivorMap :
    (KhovanovGenerator D.toUnorientedDiagram → R) →ₗ[R]
      (KhovanovGenerator D'.toUnorientedDiagram → R) :=
  IsCancellableSquare.survivor (bracketDifferential R D'.toUnorientedDiagram 0 0)
    (M.onSmallCircle R .one) (M.project R) ∘ₗ M.transfer R

include M in
theorem numCrossings_signs :
    D'.numPositive = D.numPositive + 1 ∧ D'.numNegative = D.numNegative + 1 := by
  classical
  have hne := M.crossingA_ne_crossingB
  have huniv : (Finset.univ : Finset (Fin D'.numCrossings)) =
      insert M.crossingA (insert M.crossingB (Finset.univ.image M.old)) := by
    ext c
    simp only [Finset.mem_univ, Finset.mem_insert, Finset.mem_image, true_and, true_iff]
    by_cases ha : c = M.crossingA
    · exact Or.inl ha
    by_cases hb : c = M.crossingB
    · exact Or.inr (Or.inl hb)
    exact Or.inr (Or.inr ((M.exists_old_of_ne ha hb).imp fun _ h => h))
  have hab : D'.isPositive M.crossingB = !D'.isPositive M.crossingA :=
    D'.isPositive_of_isBigon M.isBigon
  have key : ∀ p : Bool, (Finset.univ.filter fun c => D'.isPositive c = p).card =
      (Finset.univ.filter fun c => D.isPositive c = p).card + 1 := by
    intro p
    have hold : (Finset.univ.image M.old).filter (fun c => D'.isPositive c = p) =
        (Finset.univ.filter fun c => D.isPositive c = p).image M.old := by
      rw [Finset.filter_image]
      exact congrArg _ (Finset.filter_congr fun c _ => by rw [M.isPositive_eq c]; rfl)
    rw [huniv, Finset.filter_insert, Finset.filter_insert, hold]
    have ha' : M.crossingA ∉
        (Finset.univ.filter fun c => D.isPositive c = p).image M.old := by
      simp [M.old_ne_crossingA]
    have hb' : M.crossingB ∉
        (Finset.univ.filter fun c => D.isPositive c = p).image M.old := by
      simp [M.old_ne_crossingB]
    cases hA : D'.isPositive M.crossingA <;> cases p <;>
      simp [hab, hA, ha', hb', Finset.card_image_of_injective _ M.old_injective]
  exact ⟨key true, key false⟩

variable (hD' : D'.IsPlanar)
include hD'

theorem survivorMap_injective : Function.Injective (M.survivorMap R) := fun v w h => by
  have h' := congrArg (M.project R (false, true)) h
  simp only [survivorMap, LinearMap.comp_apply, (M.isCancellableSquare hD').pr₀₁_survivor,
    project_transfer] at h'
  exact M.transfer_injective h'

theorem range_survivorMap :
    LinearMap.range (M.survivorMap R) =
      IsCancellableSquare.summand₁ (bracketDifferential R D'.toUnorientedDiagram 0 0)
        (M.onSmallCircle R .one) (M.project R) := by
  refine le_antisymm (LinearMap.range_comp_le_range _ _) ?_
  rintro _ ⟨v, rfl⟩
  obtain ⟨w, hw⟩ := M.range_transfer.ge (supportProjection_mem (P := fun g =>
    M.resolution g = (false, true)) v)
  refine ⟨w, ?_⟩
  rw [survivorMap, LinearMap.comp_apply, hw]
  exact (M.isCancellableSquare hD').survivor_pr₀₁ v

theorem differential_survivorMap (v : KhovanovGenerator D.toUnorientedDiagram → R) :
    bracketDifferential R D'.toUnorientedDiagram 0 0 (M.survivorMap R v) =
      -M.survivorMap R (bracketDifferential R D.toUnorientedDiagram 0 0 v) := by
  rw [survivorMap, LinearMap.comp_apply, (M.isCancellableSquare hD').d_survivor,
    project_transfer, LinearMap.comp_apply]
  rw [show M.project R (false, true)
      (bracketDifferential R D'.toUnorientedDiagram 0 0 (M.transfer R v)) =
        -M.transfer R (bracketDifferential R D.toUnorientedDiagram 0 0 v)
    from M.differential_transfer v, map_neg]

theorem raisesBidegree_survivor :
    RaisesBidegree R (IsCancellableSquare.survivor
      (bracketDifferential R D'.toUnorientedDiagram 0 0)
      (M.onSmallCircle R .one) (M.project R)) 0 := by
  rw [IsCancellableSquare.survivor, sub_eq_add_neg]
  refine (raisesBidegree_supportProjection _).add (RaisesBidegree.neg ?_)
  have h := (((raisesBidegree_supportProjection (R := R) (D := D'.toUnorientedDiagram)
    (fun g => M.resolution g = (false, true))).comp (raisesBidegree_bracketDifferential hD')).comp
      (raisesBidegree_supportProjection (fun g => M.resolution g = (true, true)))).comp
      (M.raisesBidegree_onSmallCircle_one hD')
  simpa [project, LinearMap.comp_assoc, Prod.mk_zero_zero] using h

theorem raisesBidegree_survivorMap : RaisesBidegree R (M.survivorMap R) (1, 1) := by
  simpa [survivorMap] using (M.raisesBidegree_transfer).comp (M.raisesBidegree_survivor hD')

theorem raisesBidegree_retraction : RaisesBidegree R (M.retraction R) (-1, 0) := fun k g hg => by
  classical
  rw [M.retraction_single_apply, if_neg]
  rintro ⟨h00, hk⟩
  obtain ⟨h₁, h₂⟩ := degree_of_differentialCoeff_ne_zero (R := ℤ) hD' (g := g) (g' := k) (by
    rw [M.differentialCoeff_lift_x hD' h00 h00 hk, if_pos rfl]
    exact one_ne_zero)
  exact hg ⟨by simp [h₁], by simp [h₂]⟩

theorem survivorMap_mem_chains {i j : ℤ} {v : KhovanovGenerator D.toUnorientedDiagram → R}
    (hv : v ∈ khovanovChains R D i j) : M.survivorMap R v ∈ khovanovChains R D' i j := by
  rw [khovanovChains_eq_bracketChains] at hv ⊢
  convert (M.raisesBidegree_survivorMap hD').map_mem hv using 2
  obtain ⟨h₁, h₂⟩ := M.numCrossings_signs
  ext <;> simp [h₁, h₂] <;> ring

/-- A signed copy of the surviving summand induces an isomorphism in every bidegree. -/
theorem exists_linearEquiv (hD : D.IsPlanar) (i j : ℤ) {ε : R} (hε : ε * ε = 1) :
    ∃ e : khovanovHomology R D i j ≃ₗ[R] khovanovHomology R D' i j,
      ∀ z : khovanovCycles R D i j, ∃ z' : khovanovCycles R D' i j,
        (z' : KhovanovGenerator D'.toUnorientedDiagram → R) = ε • M.survivorMap R z.1 ∧
        e (Submodule.Quotient.mk z) = Submodule.Quotient.mk z' := by
  have hsq := M.isCancellableSquare (R := R) (η := 0) (τ := 0) hD'
  set dD := bracketDifferential R D.toUnorientedDiagram 0 0
  set d := bracketDifferential R D'.toUnorientedDiagram 0 0
  set p : ℤ × ℤ := (i + D.numNegative, j - D.numPositive + 2 * D.numNegative)
  obtain ⟨hpos, hneg⟩ := M.numCrossings_signs
  have hp' : (i + (D'.numNegative : ℤ), j - D'.numPositive + 2 * D'.numNegative) = p + (1, 1) := by
    ext <;> simp [p, hpos, hneg] <;> ring
  have hcyc : ∀ z : khovanovCycles R D i j,
      ε • M.survivorMap R z.1 ∈ khovanovCycles R D' i j := fun z => by
    refine ⟨Submodule.smul_mem _ _ (M.survivorMap_mem_chains hD' z.2.1), ?_⟩
    show d (ε • M.survivorMap R z.1) = 0
    rw [map_smul, M.differential_survivorMap hD', show dD z.1 = 0 from z.2.2]
    simp
  let f : khovanovCycles R D i j →ₗ[R] khovanovCycles R D' i j :=
    ((ε • M.survivorMap R).comp (khovanovCycles R D i j).subtype).codRestrict _ hcyc
  have hbd : (khovanovBoundaries R D i j).comap (khovanovCycles R D i j).subtype ≤
      ((khovanovBoundaries R D' i j).comap (khovanovCycles R D' i j).subtype).comap f := by
    rintro z ⟨w, hw, hwz⟩
    refine ⟨-(ε • M.survivorMap R w),
      Submodule.neg_mem _ (Submodule.smul_mem _ _ (M.survivorMap_mem_chains hD' hw)), ?_⟩
    show d (-(ε • M.survivorMap R w)) = ε • M.survivorMap R z.1
    rw [map_neg, map_smul, M.differential_survivorMap hD', smul_neg, neg_neg]
    exact congrArg (fun x => ε • M.survivorMap R x) hwz
  let F := Submodule.mapQ _ _ f hbd
  have hinternal := hsq.isInternal
  set X := ![IsCancellableSquare.summand₁ d (M.onSmallCircle R .one) (M.project R),
      IsCancellableSquare.summand₂ d (M.project R),
      IsCancellableSquare.summand₃ (M.onSmallCircle R .one) (M.project R)]
  have hclosed : ∀ k, (X k).map d ≤ X k := by
    intro k
    fin_cases k
    exacts [hsq.map_d_summand₁, hsq.map_d_summand₂, hsq.map_d_summand₃]
  have hdeg : ∀ (v : KhovanovGenerator D'.toUnorientedDiagram → R),
      bidegreePart (p + (1, 1)) (d v) = d (bidegreePart (p + (1, 1) - (1, 0)) v) := fun v => by
    have := (raisesBidegree_bracketDifferential (R := R) hD').bidegreePart_apply
      (p + (1, 1) - (1, 0)) v
    rwa [sub_add_cancel] at this
  have hbij : Function.Bijective F := by
    constructor
    · rw [injective_iff_map_eq_zero]
      intro x hx
      obtain ⟨z, rfl⟩ := Submodule.Quotient.mk_surjective _ x
      rw [Submodule.Quotient.mk_eq_zero]
      obtain ⟨y, -, hy⟩ := (Submodule.Quotient.mk_eq_zero _).1 hx
      change d y = ε • M.survivorMap R z.1 at hy
      obtain ⟨y', hy', hyd⟩ := exists_mem_of_eq_boundary hinternal hclosed 0
        (show M.survivorMap R z.1 ∈ _ from (M.range_survivorMap hD').le ⟨_, rfl⟩)
        (show d (ε • y) = M.survivorMap R z.1 by rw [map_smul, hy, smul_smul, hε, one_smul])
      obtain ⟨w, rfl⟩ := (M.range_survivorMap hD').ge hy'
      rw [M.differential_survivorMap hD', ← map_neg] at hyd
      have hzw : dD (-w) = z.1 := by
        rw [map_neg]
        exact M.survivorMap_injective hD' hyd
      have hz : z.1 ∈ bracketChains R D.toUnorientedDiagram p := by
        rw [← khovanovChains_eq_bracketChains]; exact z.2.1
      refine ⟨bidegreePart (p - (1, 0)) (-w), ?_, ?_⟩
      · rw [khovanovChains_eq_bracketChains]
        have hp₁ : (i - 1 + (D.numNegative : ℤ), j - D.numPositive + 2 * D.numNegative) =
            p - (1, 0) := by
          ext <;> simp [p]; ring
        rw [hp₁]
        exact bidegreePart_mem _ _
      · show dD _ = z.1
        rw [← (raisesBidegree_bracketDifferential hD).bidegreePart_apply, sub_add_cancel, hzw,
          bidegreePart_of_mem hz]
    · intro x
      obtain ⟨z', rfl⟩ := Submodule.Quotient.mk_surjective _ x
      obtain ⟨k, hk, hkd, y, hy⟩ := exists_cycle_add_boundary hinternal hclosed 0
        (fun k hk => by
          fin_cases k
          · exact absurd rfl hk
          · exact hsq.acyclic_summand₂
          · exact hsq.acyclic_summand₃)
        (show d z'.1 = 0 from z'.2.2)
      obtain ⟨z₀, rfl⟩ := (M.range_survivorMap hD').ge hk
      rw [M.differential_survivorMap hD', neg_eq_zero] at hkd
      have hz₀ : dD z₀ = 0 := M.survivorMap_injective hD' (hkd.trans (map_zero _).symm)
      have hz' : z'.1 ∈ bracketChains R D'.toUnorientedDiagram (p + (1, 1)) := by
        rw [← hp', ← khovanovChains_eq_bracketChains]; exact z'.2.1
      have hzp : dD (bidegreePart p z₀) = 0 := by
        rw [← (raisesBidegree_bracketDifferential hD).bidegreePart_apply, hz₀, map_zero]
      have hmem : bidegreePart p z₀ ∈ khovanovCycles R D i j :=
        ⟨by rw [khovanovChains_eq_bracketChains]; exact bidegreePart_mem p z₀, hzp⟩
      refine ⟨Submodule.Quotient.mk (ε • ⟨_, hmem⟩), ?_⟩
      show Submodule.Quotient.mk (f (ε • ⟨_, hmem⟩)) = _
      rw [Submodule.Quotient.eq]
      refine ⟨-bidegreePart (p + (1, 1) - (1, 0)) y, Submodule.neg_mem _ ?_, ?_⟩
      · rw [khovanovChains_eq_bracketChains]
        have hp₁ : (i - 1 + (D'.numNegative : ℤ), j - D'.numPositive + 2 * D'.numNegative) =
            p + (1, 1) - (1, 0) := by
          rw [← hp']
          ext <;> simp; ring
        rw [hp₁]
        exact bidegreePart_mem _ _
      · show d (-bidegreePart (p + (1, 1) - (1, 0)) y) =
          ε • M.survivorMap R (ε • bidegreePart p z₀) - z'.1
        rw [map_neg, ← hdeg, map_smul, smul_smul, hε, one_smul,
          ← (M.raisesBidegree_survivorMap hD').bidegreePart_apply]
        conv_rhs => rw [← bidegreePart_of_mem hz', hy, map_add]
        abel
  exact ⟨LinearEquiv.ofBijective F hbij, fun z => ⟨f z, rfl, rfl⟩⟩

end Canon.LinkHomology.ReidemeisterTwoData
