/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.FundamentalGroup.BasePoint
import Canon.Lemmas.Surface.SphereSimplyConnected
import Canon.Lemmas.Surface.StandardGenerators.BoundaryCircles
import Canon.Lemmas.Surface.StandardGenerators.DiscSign
import Canon.Lemmas.Surface.StandardGenerators.Presentation
import Canon.Lemmas.Surface.StandardGroup

/-!
# Generators of a surface group around positively oriented boundary circles

A compact oriented surface of genus `g` with `r` boundary circles has, at every base point,
elements `aᵢ`, `bᵢ`, `cⱼ` that present its fundamental group with the relation
`∏ ⁅aᵢ, bᵢ⁆ ∏ cⱼ = 1`, each `cⱼ` going to a boundary circle, once round it in the direction of
the boundary orientation and back.

On the model of the surface all the signs of the boundary loops are read on one embedded disc,
so they are equal; if they are negative, the inverse of the relation is again of the standard
form, with the orders of the handles and of the circles reversed.

## Main statements

* `Surface.IsPresentedBySurfaceRelation.reverse`: the reversed presentation.
* `Surface.CompactOriented.exists_simpleGenerators`: generators from simple curves that meet only at
  their ends.
* `Surface.CompactOriented.exists_presentedBySurfaceRelation_boundary`: the generators.
-/

open Set Function Metric MulOpposite Topology
open scoped Manifold ContDiff commutatorElement

noncomputable section

namespace Surface

/-- An isomorphism with the group presented by the relator of a surface with boundary gives
generators with the surface relation. -/
theorem isPresentedBySurfaceRelation_of_mulEquiv {π : Type*} [Group π] {g n : ℕ}
    (e : π ≃* PresentedGroup {boundedRelator g n}) :
    IsPresentedBySurfaceRelation (fun i => e.symm (PresentedGroup.of (Sum.inl (Sum.inl i))))
      (fun i => e.symm (PresentedGroup.of (Sum.inl (Sum.inr i))))
      (fun j => e.symm (PresentedGroup.of (Sum.inr j))) := by
  set F := FreeGroup.lift (Sum.elim (Sum.elim
    (fun i => e.symm (PresentedGroup.of (rels := {boundedRelator g n}) (Sum.inl (Sum.inl i))))
    fun i => e.symm (PresentedGroup.of (Sum.inl (Sum.inr i))))
    fun j => e.symm (PresentedGroup.of (Sum.inr j))) with hF
  have hFe : F = e.symm.toMonoidHom.comp (PresentedGroup.mk {boundedRelator g n}) :=
    FreeGroup.ext_hom _ _ fun y => by rcases y with (i | i) | j <;> simp [hF, PresentedGroup.of]
  have hR : boundedRelator g n =
      (List.ofFn fun i : Fin g =>
        ⁅(FreeGroup.of (Sum.inl (Sum.inl i)) : FreeGroup ((Fin g ⊕ Fin g) ⊕ Fin n)),
          FreeGroup.of (Sum.inl (Sum.inr i))⁆).prod *
        (List.ofFn fun j : Fin n => FreeGroup.of (Sum.inr j)).prod := by
    simp [boundedRelator, surfaceRelator, map_list_prod, List.map_ofFn, commutatorElement_def,
      comp_def]
  refine ⟨?_, ?_⟩
  · show Surjective F
    rw [hFe]
    exact e.symm.surjective.comp (PresentedGroup.mk_surjective _)
  · show F.ker = _
    rw [hFe, ← hR]
    ext w
    rw [MonoidHom.mem_ker]
    exact (map_eq_one_iff e.symm.toMonoidHom e.symm.injective).trans PresentedGroup.mk_eq_one_iff

/-- The product of the inverses in the reversed order. -/
theorem prod_ofFn_rev_inv {G : Type*} [Group G] {n : ℕ} (f : Fin n → G) :
    (List.ofFn fun i : Fin n => (f i.rev)⁻¹).prod = (List.ofFn f).prod⁻¹ := by
  rw [List.prod_inv_reverse, List.ofFn_eq_map, List.ofFn_eq_map, List.map_map, ← List.map_reverse,
    List.finRange_reverse, List.map_map]
  rfl

/-- **The reversed presentation.**  The inverse of the relation `∏ ⁅aᵢ, bᵢ⁆ ∏ cⱼ` is, up to
conjugation, the relation of `b (g - 1 - i)`, `a (g - 1 - i)`, `(c (r - 1 - j))⁻¹`. -/
theorem IsPresentedBySurfaceRelation.reverse {π : Type*} [Group π] {g r : ℕ} {a b : Fin g → π}
    {c : Fin r → π} (h : IsPresentedBySurfaceRelation a b c) :
    IsPresentedBySurfaceRelation (fun i => b i.rev) (fun i => a i.rev)
      (fun j => (c j.rev)⁻¹) := by
  obtain ⟨hsur, hker⟩ := h
  set F := FreeGroup.lift (Sum.elim (Sum.elim a b) c) with hF
  let T : FreeGroup ((Fin g ⊕ Fin g) ⊕ Fin r) →* FreeGroup ((Fin g ⊕ Fin g) ⊕ Fin r) :=
    FreeGroup.lift (Sum.elim (Sum.elim (fun i => FreeGroup.of (Sum.inl (Sum.inr i.rev)))
      fun i => FreeGroup.of (Sum.inl (Sum.inl i.rev)))
      fun j => (FreeGroup.of (Sum.inr j.rev))⁻¹)
  have hTT : ∀ w, T (T w) = w := DFunLike.congr_fun (show T.comp T = MonoidHom.id _ from
    FreeGroup.ext_hom _ _ fun y => by rcases y with (i | i) | j <;> simp [T])
  have hnew : FreeGroup.lift (Sum.elim (Sum.elim (fun i => b i.rev) fun i => a i.rev)
      fun j => (c j.rev)⁻¹) = F.comp T :=
    FreeGroup.ext_hom _ _ fun y => by rcases y with (i | i) | j <;> simp [T, hF]
  refine ⟨?_, ?_⟩
  · rw [hnew]
    exact hsur.comp fun w => ⟨T w, hTT w⟩
  rw [hnew, ← MonoidHom.comap_ker, hker]
  set A := (List.ofFn fun i : Fin g =>
    ⁅(FreeGroup.of (Sum.inl (Sum.inl i)) : FreeGroup ((Fin g ⊕ Fin g) ⊕ Fin r)),
      (FreeGroup.of (Sum.inl (Sum.inr i)) : FreeGroup ((Fin g ⊕ Fin g) ⊕ Fin r))⁆).prod with hA
  set C := (List.ofFn fun j : Fin r =>
    (FreeGroup.of (Sum.inr j) : FreeGroup ((Fin g ⊕ Fin g) ⊕ Fin r))).prod with hC
  set N := Subgroup.normalClosure ({A * C} : Set (FreeGroup ((Fin g ⊕ Fin g) ⊕ Fin r)))
  have hTA : T A = A⁻¹ := by
    rw [hA, map_list_prod, List.map_ofFn, ← prod_ofFn_rev_inv]
    simp [T, comp_def, commutatorElement_inv, map_commutatorElement]
  have hTC : T C = C⁻¹ := by
    rw [hC, map_list_prod, List.map_ofFn, ← prod_ofFn_rev_inv]
    simp [T, comp_def]
  have hT : T (A * C) ∈ N := by
    rw [map_mul, hTA, hTC, show A⁻¹ * C⁻¹ = A⁻¹ * (A * C)⁻¹ * A⁻¹⁻¹ by group]
    have h1 : (A * C)⁻¹ ∈ N := N.inv_mem (Subgroup.subset_normalClosure (mem_singleton (A * C)))
    exact (inferInstance : N.Normal).conj_mem _ h1 A⁻¹
  have hle : N ≤ N.comap T := Subgroup.normalClosure_le_normal (singleton_subset_iff.2 hT)
  refine le_antisymm (fun w hw => ?_) hle
  rw [← hTT w]
  exact hle hw

/-- The inverse of a loop along a path, around a loop and back. -/
theorem inv_concatMk_trans_symm {X : Type*} [TopologicalSpace X] {x z : X} (p : Path x z)
    (l : Path z z) : (FundamentalGroup.Concat.mk (p.trans (l.trans p.symm)))⁻¹ =
      .mk (p.trans (l.symm.trans p.symm)) :=
  congrArg op (map_inv (FundamentalGroup.fundamentalGroupMulEquivOfPath p).symm
    (FundamentalGroup.fromPath (.mk l))).symm

variable {S : Type} [TopologicalSpace S] [ChartedSpace (EuclideanHalfSpace 2) S]
  [IsManifold (𝓡∂ 2) ∞ S]

/-- **Simple standard generators.**  The fundamental group of a compact oriented surface of genus
`g` with `r` boundary circles is presented by elements `aᵢ`, `bᵢ`, `cⱼ` with the relation
`∏ ⁅aᵢ, bᵢ⁆ ∏ cⱼ = 1` which come, along a path `q` from the base point to a point `y`, from simple
loops `αᵢ`, `βᵢ` at `y` and simple arcs `pⱼ` from `y` to the boundary circles, no two of which have
more than their ends in common: `cⱼ` goes along `pⱼ` to the `j`-th circle, once round it in the
direction of the boundary orientation, and back. -/
theorem CompactOriented.exists_simpleGenerators {g r : ℕ} (σ : CompactOriented S g r) (x : S) :
    ∃ (a b : Fin g → FundamentalGroup.Concat S x) (c : Fin r → FundamentalGroup.Concat S x),
      IsPresentedBySurfaceRelation a b c ∧
      ∃ γ : Fin r → ℝ → S, (∀ j, IsPositiveBoundaryCircle σ.orientation (γ j)) ∧
        (Pairwise fun i j => Disjoint (Set.range (γ i)) (Set.range (γ j))) ∧
        (⋃ j, Set.range (γ j)) = (𝓡∂ 2).boundary S ∧
        ∃ (y : S) (q : Path x y) (α β : Fin g → Path y y) (p : ∀ j, Path y (γ j 0)),
          (let τ : (Fin g ⊕ Fin g) ⊕ Fin r → unitInterval → S :=
            Sum.elim (Sum.elim (fun i => α i) fun i => β i) fun j => p j
          (∀ k l s t, τ k s = τ l t → k = l ∧ s = t ∨ (s = 0 ∨ s = 1) ∧ (t = 0 ∨ t = 1)) ∧
            ∀ k s, τ k s ∈ (𝓡∂ 2).boundary S → k.isRight ∧ s = 1) ∧
          (∀ i, a i = .mk (q.trans ((α i).trans q.symm)) ∧
            b i = .mk (q.trans ((β i).trans q.symm))) ∧
          ∀ j, ∃ l : Path (γ j 0) (γ j 0), (∀ t : unitInterval, l t = γ j t) ∧
            c j = .mk ((q.trans (p j)).trans (l.trans (q.trans (p j)).symm)) := by
  obtain ⟨C, hCi, hCb, hCd, hCu, hCpos⟩ := σ.exists_positive_boundaryCircles
  have hsurj : Surjective fun t : ℝ => Circle.exp (2 * Real.pi * t) := fun z => by
    obtain ⟨s, hs⟩ := Circle.exp_surjective z
    exact ⟨s / (2 * Real.pi), by
      show Circle.exp _ = z
      rw [mul_div_cancel₀ _ (by positivity), hs]⟩
  have hrange : ∀ j, range (fun t : ℝ => C j (Circle.exp (2 * Real.pi * t))) = range (C j) :=
    fun j => hsurj.range_comp (C j)
  rcases Nat.eq_zero_or_pos (g + r) with h0 | hG
  · obtain ⟨rfl, rfl⟩ := Nat.add_eq_zero_iff.1 h0
    have := σ.isOfType.subsingleton_fundamentalGroup_zero x
    have : Subsingleton (FundamentalGroup.Concat S x) := MulOpposite.unop_injective.subsingleton
    refine ⟨Fin.elim0, Fin.elim0, Fin.elim0, ⟨fun w => ⟨1, Subsingleton.elim _ _⟩, ?_⟩,
      fun j => j.elim0, fun j => j.elim0, fun i => i.elim0, ?_, x, .refl x, fun i => i.elim0,
      fun i => i.elim0, fun j => j.elim0, ⟨fun k => ?_, fun k => ?_⟩, fun i => i.elim0,
      fun j => j.elim0⟩
    · have : Subsingleton (FreeGroup ((Fin 0 ⊕ Fin 0) ⊕ Fin 0)) :=
        FreeGroup.toWord_injective.subsingleton
      exact Subgroup.ext fun w => by simp [Subsingleton.elim w 1]
    · rw [← hCu]
      simp
    · exact isEmptyElim k
    · exact isEmptyElim k
  obtain ⟨e, ε, jd, y, q, α, p, hα, hc, hτ, hjc, hji, harc⟩ :=
    σ.isOfType.exists_standardCurves hG hCi hCb hCd x
  obtain ⟨hτ₁, hτ₂⟩ := hτ _ rfl
  have heq : ∀ k l, ε k = ε l := fun k l => by
    obtain ⟨θ, c, ρ, hc, hρ, hk⟩ := harc k
    obtain ⟨θ', c', ρ', hc', hρ', hl⟩ := harc l
    have := mul_pos_of_disc_boundaryArcs hjc hji (hCpos k) (hCpos l)
      (a := -(((ε k : ℤˣ) : ℤ) : ℝ) * c) (a' := -(((ε l : ℤˣ) : ℤ) : ℝ) * c')
      (mul_ne_zero (neg_ne_zero.2 (Int.cast_ne_zero.2 (ε k).ne_zero)) hc.ne') hρ hk
      (mul_ne_zero (neg_ne_zero.2 (Int.cast_ne_zero.2 (ε l).ne_zero)) hc'.ne') hρ' hl
    rcases Int.units_eq_one_or (ε k) with h1 | h1 <;>
      rcases Int.units_eq_one_or (ε l) with h2 | h2 <;>
      simp [h1, h2] at this ⊢ <;> nlinarith [mul_pos hc hc']
  have hpres := isPresentedBySurfaceRelation_of_mulEquiv e
  have hα' : ∀ i, e.symm (PresentedGroup.of (Sum.inl i)) = .mk (q.trans ((α i).trans q.symm)) :=
    fun i => by rw [← hα, MulEquiv.symm_apply_apply]
  -- the ends of the arcs, as values of the boundary circles
  have h1 : ∀ j, C j (Circle.exp (2 * Real.pi * 0)) = C j 1 := fun j => by simp
  have hends : ∀ j z (hz : z = C j 1), ∃ l : Path z z,
      (∀ t : unitInterval, l t = C j (Circle.exp (2 * Real.pi * t) ^ ((ε j : ℤˣ) : ℤ))) ∧
        e.symm (PresentedGroup.of (Sum.inr j)) = .mk ((q.trans ((p j).cast rfl hz)).trans
          (l.trans (q.trans ((p j).cast rfl hz)).symm)) := by
    rintro j _ rfl
    obtain ⟨l, hl, hle⟩ := hc j
    exact ⟨l, hl, by rw [← hle, MulEquiv.symm_apply_apply]; rfl⟩
  have hbd : ∀ a s, Sum.elim (fun i s => α i s) (fun k s => p k s) a s ∈ (𝓡∂ 2).boundary S →
      a.isRight ∧ s = 1 := fun a s h => by
    rw [← hCu] at h
    obtain ⟨k, hk⟩ := mem_iUnion.1 h
    exact hτ₂ a s k hk
  by_cases hall : ∀ k, ε k = 1
  · refine ⟨_, _, _, hpres, fun j t => C j (Circle.exp (2 * Real.pi * t)), hCpos,
      fun i j hij => by simp only [hrange]; exact hCd hij, by simp only [hrange]; exact hCu,
      y, q, fun i => α (Sum.inl i), fun i => α (Sum.inr i), fun j => (p j).cast rfl (h1 j),
      ⟨fun k l s t h => hτ₁ k l s t ?_, fun k s h => hbd k s ?_⟩, fun i => ⟨hα' _, hα' _⟩,
      fun j => ?_⟩
    · rcases k with (k | k) | k <;> rcases l with (l | l) | l <;> exact h
    · rcases k with (k | k) | k <;> exact h
    · obtain ⟨l, hl, hle⟩ := hends j _ (h1 j)
      exact ⟨l, fun t => by rw [hl, hall j]; simp, hle⟩
  · push Not at hall
    obtain ⟨k₀, hk₀⟩ := hall
    have hneg : ∀ k, ε k = -1 := fun k => by
      rw [heq k k₀]
      exact (Int.units_eq_one_or _).resolve_left hk₀
    let π : (Fin g ⊕ Fin g) ⊕ Fin r → (Fin g ⊕ Fin g) ⊕ Fin r :=
      Sum.map (fun i => (i.map Fin.rev Fin.rev).swap) Fin.rev
    have hπ : Injective π := (Sum.swap_leftInverse.injective.comp
      (Fin.rev_injective.sumMap Fin.rev_injective)).sumMap Fin.rev_injective
    refine ⟨_, _, _, hpres.reverse, fun j t => C j.rev (Circle.exp (2 * Real.pi * t)),
      fun j => hCpos j.rev,
      fun i j hij => by simp only [hrange]; exact hCd fun h => hij (Fin.rev_inj.1 h), ?_,
      y, q, fun i => α (Sum.inr i.rev), fun i => α (Sum.inl i.rev),
      fun j => (p j.rev).cast rfl (h1 j.rev),
      ⟨fun k l s t h => (hτ₁ (π k) (π l) s t ?_).imp_left (And.imp_left fun h => hπ h),
        fun k s h => ?_⟩, fun i => ⟨hα' _, hα' _⟩, fun j => ?_⟩
    · simp only [hrange]
      rw [← hCu]
      exact Fin.rev_surjective.iUnion_comp fun j => range (C j)
    · rcases k with (k | k) | k <;> rcases l with (l | l) | l <;> exact h
    · have h2 := hbd (π k) s (by rcases k with (k | k) | k <;> exact h)
      rcases k with k | k
      exacts [absurd h2.1 (by simp [π]), ⟨rfl, h2.2⟩]
    · obtain ⟨l, hl, hle⟩ := hends j.rev _ (h1 j.rev)
      refine ⟨l.symm, fun t => ?_, by rw [hle, inv_concatMk_trans_symm]⟩
      show l (unitInterval.symm t) = _
      rw [hl, hneg, unitInterval.coe_symm_eq, mul_sub, mul_one, sub_eq_neg_add,
        Circle.exp_add_two_pi, Circle.exp_neg]
      simp

/-- **Generators around positively oriented boundary circles.**  The fundamental group of a
compact oriented surface of genus `g` with `r` boundary circles is presented by elements `aᵢ`,
`bᵢ`, `cⱼ` with the relation `∏ ⁅aᵢ, bᵢ⁆ ∏ cⱼ = 1` such that `cⱼ` goes to the `j`-th boundary
circle, once round it in the direction of the boundary orientation, and back. -/
theorem CompactOriented.exists_presentedBySurfaceRelation_boundary {g r : ℕ}
    (σ : CompactOriented S g r) (x : S) :
    ∃ (a b : Fin g → FundamentalGroup.Concat S x) (c : Fin r → FundamentalGroup.Concat S x),
      IsPresentedBySurfaceRelation a b c ∧
      ∃ γ : Fin r → ℝ → S, (∀ j, IsPositiveBoundaryCircle σ.orientation (γ j)) ∧
        (Pairwise fun i j => Disjoint (Set.range (γ i)) (Set.range (γ j))) ∧
        (⋃ j, Set.range (γ j)) = (𝓡∂ 2).boundary S ∧
        ∀ j, ∃ (p : Path x (γ j 0)) (l : Path (γ j 0) (γ j 0)),
          (∀ t : unitInterval, l t = γ j t) ∧
            c j = FundamentalGroup.Concat.mk (p.trans (l.trans p.symm)) := by
  obtain ⟨a, b, c, h, γ, h₁, h₂, h₃, y, q, α, β, p, -, -, hc⟩ := σ.exists_simpleGenerators x
  exact ⟨a, b, c, h, γ, h₁, h₂, h₃, fun j => ⟨q.trans (p j), hc j⟩⟩

end Surface
