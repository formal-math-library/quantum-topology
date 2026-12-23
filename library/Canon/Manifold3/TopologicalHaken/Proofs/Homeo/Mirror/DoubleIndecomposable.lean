/-
Doubles of indecomposable spaces are indecomposable.
-/
import Canon.Lemmas.LowDimensionalTopology.FreeSplitting.Vertices
import Canon.Manifold3.TopologicalHaken.Proofs.Homeo.Mirror.FlipIso

/-!
# The group of a double is indecomposable

Let the group of a space fix a vertex in trees with free edges and let the groups of the seam be
nontrivial in it.  In such a tree of the double the copy of the group fixes a vertex `v` and the
flipped copy a vertex `v'`.  An element of the seam commutes with its reflection, so the crossing
carries `v'` to `v`.  As the copy and the reflections generate the group extended by the flip, its
even elements, which form the group of the double, fix `v`.

## Main results

* `LowDimensionalTopology.Doubling.IsFlipCut.fixesVertexInTrees`.
-/

noncomputable section

open Set Function Topology

namespace LowDimensionalTopology.Doubling

variable {X M : Type} [TopologicalSpace X] [TopologicalSpace M] {D : Doubling X M} {a₀ : D.seam}

/-- A copy is injective on fundamental groups, as the fold retracts it. -/
theorem injective_map_copy (D : Doubling X M) (b : Bool) (x : X) :
    Injective (FundamentalGroup.map (D.copy b) x) := fun g g' h => by
  obtain ⟨p, rfl⟩ := Path.Homotopic.Quotient.mk_surjective g
  obtain ⟨q, rfl⟩ := Path.Homotopic.Quotient.mk_surjective g'
  obtain ⟨F⟩ := Path.Homotopic.Quotient.exact
    (h : Path.Homotopic.Quotient.mk (p.map (D.copy b).continuous) = .mk (q.map _))
  refine Path.Homotopic.Quotient.eq.2 ⟨
    { toFun := fun st => D.fold (F st)
      continuous_toFun := by fun_prop
      map_zero_left := fun t => by simp [D.fold_copy]
      map_one_left := fun t => by simp [D.fold_copy]
      prop' := fun t s hs => ?_ }⟩
  rcases hs with rfl | rfl <;> simp [D.fold_copy]

variable [T2Space M] [PathConnectedSpace X] {C : Canon.TwoSidedCut M}

/-- **The group of a double of an indecomposable space is indecomposable**, if the seam has
nontrivial groups in it. -/
theorem IsFlipCut.fixesVertexInTrees (hC : D.IsFlipCut a₀ C)
    (hX : FixesVertexInTrees (FundamentalGroup X (a₀ : X)))
    (hne : ∀ (s : D.seam) (γ : Path (s : X) (a₀ : X)),
      FundamentalGroup.peripheralSubgroupB D.seam s γ ≠ ⊥) :
    FixesVertexInTrees (FundamentalGroup M (D.base a₀)) := by
  intro V _ T hT
  let a : ZerothHomotopy D.seam → D.seam := Quotient.out
  let γ : ∀ j, Path (a j : X) (a₀ : X) := fun j => PathConnectedSpace.somePath _ _
  have ha : ∀ s : D.seam, ∃! j, Joined (a j) s := fun s =>
    ⟨Quotient.mk (pathSetoid _) s,
      Quotient.exact (s := pathSetoid _) (Quotient.out_eq (Quotient.mk (pathSetoid _) s)),
      fun j hj => by
      rw [← Quotient.out_eq j]
      exact Quotient.sound hj⟩
  obtain ⟨Φ, hΦi, hΦm, -⟩ := hC.exists_mulEquiv_flipGroup a γ ha
  set i := FundamentalGroup.map (D.copy false) (a₀ : X)
  have hinj : Injective i := D.injective_map_copy false a₀
  have hinj' : Injective ((D.flipHom a₀).comp i) :=
    (LeftInverse.injective (D.flipHom_flipHom a₀)).comp hinj
  obtain ⟨v, hv⟩ := (hX.of_mulEquiv (MonoidHom.ofInjective hinj)).exists_le_stabilizer hT
  obtain ⟨v', hv'⟩ := (hX.of_mulEquiv (MonoidHom.ofInjective hinj')).exists_le_stabilizer hT
  replace hv : ∀ g, i g • v = v := fun g => hv ⟨g, rfl⟩
  replace hv' : ∀ g, D.flipHom a₀ (i g) • v' = v' := fun g => hv' ⟨g, rfl⟩
  -- a crossing carries the second vertex to the first
  let c := fun j => D.crossing a₀ (a := a j)
    ((Path.Homotopic.Quotient.mk (γ j)).symm.map (D.copy false))
  have hcv : ∀ j, c j • v' = v := fun j => by
    obtain ⟨h, hh, h1⟩ := (D.seamGroups a γ j).bot_or_exists_ne_one.resolve_left (hne (a j) (γ j))
    have hcomm := congrArg SemidirectProduct.left (D.commute_reflectionElem a γ j hh).eq
    rw [reflectionElem, mul_assoc (SemidirectProduct.inl _) (D.flipElem a₀),
      D.flipElem_mul_inl] at hcomm
    simp only [flipElem, SemidirectProduct.mul_left, SemidirectProduct.left_inl,
      SemidirectProduct.right_inl, SemidirectProduct.left_inr, map_one, MulAut.one_apply,
      mul_one] at hcomm
    refine hT.eq_of_smul_eq (fun e => h1 (hinj (e.trans (map_one i).symm))) ?_ (hv h)
    rw [smul_smul, hcomm, ← smul_smul, hv']
  -- the two cases of the parity
  let P : D.FlipGroup a₀ → Prop := fun y =>
    (y.right = 1 → y.left • v = v) ∧ (y.right ≠ 1 → y.left • v' = v)
  have hcases : ∀ s : Multiplicative (ZMod 2), s = 1 ∨ s = Multiplicative.ofAdd 1 := by decide
  have ht : Multiplicative.ofAdd (1 : ZMod 2) ≠ 1 := by decide
  have htt : Multiplicative.ofAdd (1 : ZMod 2) * Multiplicative.ofAdd 1 = 1 := by decide
  have hflipc : ∀ g, D.flipAction a₀ (Multiplicative.ofAdd 1) g = D.flipHom a₀ g := fun g => by
    simp [flipAction, flipAut]
  have hincl : ∀ g y, P y → P (y * SemidirectProduct.inl (i g)) := fun g y hy => by
    simp only [P, SemidirectProduct.mul_left, SemidirectProduct.mul_right,
      SemidirectProduct.left_inl, SemidirectProduct.right_inl, mul_one, mul_smul]
    rcases hcases y.right with h | h
    · simp only [h, map_one, MulAut.one_apply, ne_eq, not_true, false_imp_iff, true_imp_iff]
      exact ⟨by rw [hv]; exact hy.1 h, trivial⟩
    · simp only [h, hflipc, ht, ne_eq, not_false_iff, false_imp_iff, true_imp_iff]
      exact ⟨trivial, by rw [hv']; exact hy.2 (h ▸ ht)⟩
  have hmirror : ∀ j y, P y → P (y * D.reflectionElem a γ j) := fun j y hy => by
    simp only [P, reflectionElem, flipElem, SemidirectProduct.mul_left, SemidirectProduct.mul_right,
      SemidirectProduct.left_inl, SemidirectProduct.right_inl, SemidirectProduct.left_inr,
      SemidirectProduct.right_inr, one_mul, map_one, mul_one, mul_smul]
    rcases hcases y.right with h | h
    · simp only [h, map_one, MulAut.one_apply, one_mul, ht, ne_eq, not_false_iff, false_imp_iff,
        true_imp_iff]
      exact ⟨trivial, by rw [hcv]; exact hy.1 h⟩
    · have hinv : D.flipHom a₀ (c j) = (c j)⁻¹ :=
        eq_inv_of_mul_eq_one_right (D.crossing_mul_flipHom a₀ _)
      have hback : (c j)⁻¹ • v = v' := inv_smul_eq_iff.2 (hcv j).symm
      simp only [h, hflipc, htt, ne_eq, not_true, false_imp_iff, true_imp_iff]
      exact ⟨by rw [hinv, hback]; exact hy.2 (h ▸ ht), trivial⟩
  have hall : ∀ x, P (Φ x) := fun x => by
    have hx : x ∈ Subgroup.closure (range (MirrorGroup.incl (D.seamGroups a γ)) ∪
        range (MirrorGroup.mirror (D.seamGroups a γ))) :=
      (MirrorGroup.closure_range_union (D.seamGroups a γ)).symm ▸ Subgroup.mem_top x
    induction hx using Subgroup.closure_induction_right with
    | one =>
      rw [map_one]
      exact ⟨fun _ => one_smul _ v, fun h => absurd rfl h⟩
    | mul_right x _ s hs ih =>
      rcases hs with ⟨g, rfl⟩ | ⟨j, rfl⟩
      · rw [map_mul, hΦi]; exact hincl g _ ih
      · rw [map_mul, hΦm]; exact hmirror j _ ih
    | mul_inv_cancel x _ s hs ih =>
      rcases hs with ⟨g, rfl⟩ | ⟨j, rfl⟩
      · rw [← map_inv, map_mul, hΦi]; exact hincl g⁻¹ _ ih
      · rw [MirrorGroup.inv_mirror, map_mul, hΦm]; exact hmirror j _ ih
  refine ⟨v, fun g => ?_⟩
  have h := (hall (Φ.symm (SemidirectProduct.inl g))).1
  rw [Φ.apply_symm_apply, SemidirectProduct.left_inl, SemidirectProduct.right_inl] at h
  exact h rfl

end LowDimensionalTopology.Doubling

end
