import Canon.Lemmas.MainEquivalence.Covectors.FrameForms
import Canon.Lemmas.MainEquivalence.Higgs.Frames
import Canon.Lemmas.MainEquivalence.Regular.Levels

/-!
# Commutators of vertical derivations in a frame

A vertical derivation of a torsor acts on the sections of the associated bundles. In a frame it acts
by the matrix of its value. So the value turns commutators into commutators of the opposite sign.

## Main results

* `HopfAlgebra.AffineTorsor.tangentMat_verticalValue_lie`: values of commutators.
* `HopfAlgebra.AffineTorsor.verticalValue_lie_eq`: commutators with an element of the torus.
-/

noncomputable section

universe u

open HopfAlgebra RightComodule

namespace HopfAlgebra.AffineTorsor

variable {k H B L : Type u} [Field k] [CommRing H] [HopfAlgebra k H] [Algebra.FiniteType k H]
  [CommRing B] [Algebra k B] [CommRing L] [Algebra k L] {P : AffineTorsor k H B} {s : P →ₐ[k] L}
  {X : Type*} [AddCommGroup X] {T : H →ₐc[k] AddMonoidAlgebra k X} {n : ℕ} (V : WeightRep T n)

/-- Vertical derivations act on the sections of associated bundles, in a frame by the matrix of the
value. -/
theorem exists_rows_eq (κ : P.vertical) (r : P.rows V.c) : ∃ r' : P.rows V.c,
    (∀ j, (r' : Fin n → P) j = κ.1 ((r : Fin n → P) j)) ∧ ∀ {L : Type u} [CommRing L] [Algebra k L]
      (s : P →ₐ[k] L), s ∘ (r' : Fin n → P) =
        (V.tangentMat (verticalValue s κ)).transpose.mulVec (s ∘ (r : Fin n → P)) := by
  let e := Module.finBasis k (adjointComodule k H)
  obtain ⟨v, rfl⟩ := (rowsEquivVertical e P).surjective κ
  refine ⟨P.adjointAction e V.isComatrix v r, fun j ↦ ?_, fun s ↦ ?_⟩
  · rw [adjointAction_apply, rowsEquivVertical_apply,
      (IsAlgebraCoaction.mem_equivariantRows _ _).1 r.2 j, map_sum]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    have h := congrArg ((r : Fin n → P) i * ·) (formOfRow_apply e (v : _ → P) (V.c i j))
    refine Eq.trans ?_ (h.symm.trans ?_)
    · simp only [Finset.mul_sum, mul_smul_comm, mul_comm]
      rfl
    · simp
  · have h : verticalValue s (rowsEquivVertical e P v) = rowTangent e (s ∘ (v : _ → P)) :=
      (congrArg (adjointValue e s) ((rowsEquivVertical e P).symm_apply_apply v)).trans
        (Subtype.ext (comp_formOfRow e s _))
    rw [h]
    exact comp_adjointAction (V := V) e s v r

/-- **Values of commutators** in a frame are commutators of values, with the opposite sign. -/
theorem tangentMat_verticalValue_lie (κ κ' : P.vertical) :
    V.tangentMat (verticalValue s ⁅κ, κ'⁆) =
      V.tangentMat (verticalValue s κ') * V.tangentMat (verticalValue s κ) -
        V.tangentMat (verticalValue s κ) * V.tangentMat (verticalValue s κ') := by
  refine Matrix.transpose_injective (Matrix.toLin'.injective (LinearMap.ext fun w ↦ ?_))
  have hw : w ∈ Submodule.span L (Set.range fun r : P.rows V.c ↦ s ∘ (r : Fin n → P)) :=
    P.span_range_comp V.isComatrix s.toRingHom ▸ Submodule.mem_top
  induction hw using Submodule.span_induction with
  | mem w hw =>
    obtain ⟨r, rfl⟩ := hw
    obtain ⟨r₁, h₁, h₁'⟩ := exists_rows_eq V κ r
    obtain ⟨r₂, h₂, h₂'⟩ := exists_rows_eq V κ' r
    obtain ⟨r₃, h₃, h₃'⟩ := exists_rows_eq V κ r₂
    obtain ⟨r₄, h₄, h₄'⟩ := exists_rows_eq V κ' r₁
    obtain ⟨r₅, h₅, h₅'⟩ := exists_rows_eq V ⁅κ, κ'⁆ r
    have h : r₅ = r₃ - r₄ := Subtype.ext (funext fun j ↦ by
      rw [h₅, Submodule.coe_sub, Pi.sub_apply, h₃, h₄, h₁, h₂]
      rfl)
    have h' : s ∘ ((r₃ - r₄ : P.rows V.c) : Fin n → P) =
        s ∘ (r₃ : Fin n → P) - s ∘ (r₄ : Fin n → P) := funext fun j ↦ map_sub s _ _
    simp only [Matrix.toLin'_apply, Matrix.transpose_sub, Matrix.transpose_mul, Matrix.sub_mulVec,
      ← Matrix.mulVec_mulVec, ← h₅', ← h₁', ← h₂', ← h₃', ← h₄', h, h']
  | zero => simp
  | add x y _ _ hx hy => rw [map_add, map_add, hx, hy]
  | smul c x _ hx => rw [map_smul, map_smul, hx]

/-- **Commutators with an element of the torus** in a frame. -/
theorem verticalValue_lie_eq [NeZero (2 : k)] {ι Y : Type*} [Fintype ι] [AddCommGroup Y]
    {D : CellDatum k H ι X Y} (V : WeightRep D.torus n) {κ κ' : P.vertical} {c c' : X →+ L}
    {a : ι → L} (h : verticalValue s κ = torusTangent D.torus c)
    (h' : verticalValue s κ' = bigCellTangent D.isRootHom (c', a)) :
    verticalValue s ⁅κ, κ'⁆ =
      bigCellTangent D.isRootHom ((0 : X →+ L), fun i ↦ -c (D.P.root i) * a i) := by
  refine V.tangentMat_injective (Matrix.ext fun i j ↦ ?_)
  rw [tangentMat_verticalValue_lie, h, h', V.tangentMat_torusTangent, V.tangentMat_bigCellTangent,
    V.tangentMat_bigCellTangent, Matrix.sub_apply, Matrix.mul_diagonal, Matrix.diagonal_mul]
  have h₀ : Matrix.diagonal (fun i ↦ c' (V.χ i)) i j * (c (V.χ j) - c (V.χ i)) = 0 := by
    rcases eq_or_ne i j with rfl | hij
    · rw [sub_self, mul_zero]
    · rw [Matrix.diagonal_apply_ne _ hij, zero_mul]
  have h₁ (p : ι) : a p * algebraMap k L (V.rootMat p i j) * (c (V.χ j) - c (V.χ i)) =
      -c (D.P.root p) * a p * algebraMap k L (V.rootMat p i j) := by
    by_cases hp : V.rootMat p i j = 0
    · simp [hp]
    · rw [← V.sub_eq_root_of_rootMat_ne_zero hp, map_sub]
      ring
  simp only [Matrix.add_apply, Matrix.sum_apply, Matrix.smul_apply, Matrix.map_apply, smul_eq_mul,
    ← h₁, ← Finset.sum_mul]
  simp only [AddMonoidHom.zero_apply, Matrix.diagonal_zero, Matrix.zero_apply]
  linear_combination h₀

end HopfAlgebra.AffineTorsor

end
