/-
Twisted cochains that are cocycles on small simplices.
-/
import Canon.Lemmas.TopologicalFour.InfiniteRank.Blanchfield.Linking
import Canon.Lemmas.TopologicalFour.LTwoSignature.Twisted.SmallSimplices

/-!
# Twisted cochains on small simplices

For a family of sets whose interiors cover the space, a twisted cochain which is a cocycle on the
small simplices is the restriction to them of a cocycle, and a cocycle which is a coboundary on
them is a coboundary.  So cochains may be glued from pieces and cut off into pieces.

## Main results

* `TopologicalFour.InfiniteRank.exists_cocycle_eq_on_small`: extension from small simplices.
* `TopologicalFour.InfiniteRank.exists_eq_coboundary_of_small`: primitives from small simplices.
-/

open CategoryTheory Simplicial Opposite AlgebraicTopology GroupRing
open TopManifold TopManifold.IsEquivariantL2Signature SingularSimplex SingularSubdivision Finsupp

noncomputable section

namespace TopologicalFour.InfiniteRank

variable {X : Type} [TopologicalSpace X] {Γ : Type} [Group Γ] {a : singularCochain X Γ 1} {n : ℕ}

/-- A group element acts on the values of twisted cochains by multiplication from the left. -/
def groupAlgebraAct (Γ : Type) [Group Γ] : Γ →* AddMonoid.End (MonoidAlgebra ℂ Γ) where
  toFun g := AddMonoidHom.mulLeft (MonoidAlgebra.single g 1)
  map_one' := AddMonoidHom.ext fun r => by
    show MonoidAlgebra.single 1 1 * r = r
    rw [← MonoidAlgebra.one_def, one_mul]
  map_mul' g h := AddMonoidHom.ext fun r => by
    show MonoidAlgebra.single (g * h) 1 * r =
      MonoidAlgebra.single g 1 * (MonoidAlgebra.single h 1 * r)
    rw [← mul_assoc, MonoidAlgebra.single_mul_single, one_mul]

/-- The action is multiplication. -/
@[simp] theorem groupAlgebraAct_apply (g : Γ) (r : MonoidAlgebra ℂ Γ) :
    groupAlgebraAct Γ g r = MonoidAlgebra.single g 1 * r := rfl

omit [Group Γ] in
/-- The straight edge between two vertices of a simplex has the edge value. -/
theorem label_toMap_vertex (σ : (TopCat.toSSet.obj (TopCat.of X)) _⦋n⦌) (i j : Fin (n + 1))
    (h : i ≤ j) :
    Twisted.label (.stdSimplex n) a (toMap σ) (stdSimplex.vertex i) (stdSimplex.vertex j) =
      edgeValue a i j h σ := by
  refine congrArg a (SingularSimplex.ext_toMap fun t => ?_)
  rw [Twisted.toMap_image, toMap_map_op_apply, ContinuousMap.comp_apply]
  refine congrArg (toMap σ) ?_
  rw [SingularSubdivision.map_eq_affine]
  show affine ![vertices n i, vertices n j] t = _
  refine congrArg (fun v => affine v t) (funext fun k => ?_)
  fin_cases k <;> rfl

/-- The cocycle condition of the twisted chains. -/
theorem isCocycle_of_isGroupCocycle (ha : IsGroupCocycle a) : Twisted.IsCocycle a := by
  intro τ
  have h := ha τ
  simp only [edgeValue] at h
  have e : ∀ (i j : Fin 3) (hij : i ≤ j) (k : Fin 3), (∀ x, k.succAbove x = ![i, j] x) →
      (TopCat.toSSet.obj (TopCat.of X)).δ k τ =
        (TopCat.toSSet.obj (TopCat.of X)).map (SimplexCategory.mkOfLe i j hij).op τ :=
    fun i j hij k hk => by
      rw [SimplicialObject.δ_def]
      refine congrArg (fun g : ⦋1⦌ ⟶ ⦋2⦌ => (TopCat.toSSet.obj (TopCat.of X)).map g.op τ)
        (simplexHom_ext_val _ _ fun x => ?_)
      rw [SimplexCategory.δ]
      fin_cases x <;> simp [hk, SimplexCategory.mkOfLe, SimplexCategory.mkHom] <;> rfl
  rw [e 0 1 (by decide) 2 (by decide), e 1 2 (by decide) 0 (by decide),
    e 0 2 (by decide) 1 (by decide)]
  exact h

/-- The equivariant coboundary is the twisted one. -/
theorem equivariantCoboundary_eq_cobdry (ha : IsGroupCocycle a)
    (φ : singularCochain X (MonoidAlgebra ℂ Γ) n) :
    equivariantCoboundary a φ = Twisted.cobdry (groupAlgebraAct Γ) a φ := by
  funext σ
  rw [Twisted.cobdry, Twisted.bdryOne, map_sum, Fin.sum_univ_succ]
  simp only [map_zsmul, Twisted.ev_single, groupAlgebraAct_apply, equivariantCoboundary]
  congr 1
  · rw [Fin.val_zero, pow_zero, one_smul, label_toMap_vertex σ 0 ((0 : Fin (n + 2)).succAbove 0)
      (Fin.zero_le _), Fin.succAbove_zero, Fin.succ_zero_eq_one]
  · refine Finset.sum_congr rfl fun i _ => ?_
    rw [label_toMap_vertex σ 0 (i.succ.succAbove 0) (Fin.zero_le _), Fin.succ_succAbove_zero,
      edgeValue_self ha, ← MonoidAlgebra.one_def, one_mul]

variable {𝒰 : Set (Set X)}

/-- A twisted cochain that vanishes on the small simplices has value zero on small chains. -/
theorem ev_eq_zero_of_smallSupp {φ : singularCochain X (MonoidAlgebra ℂ Γ) n}
    (hφ : ∀ σ, IsSmall 𝒰 (toMap σ) → φ σ = 0) {c : Twisted.Chain X Γ n}
    (hc : Twisted.SmallSupp 𝒰 c) : Twisted.ev (groupAlgebraAct Γ) φ c = 0 := by
  rw [Twisted.ev, linearCombination_apply]
  exact Finset.sum_eq_zero fun p hp => by simp [hφ p.1 (hc p hp)]

/-- A cocycle that vanishes on the small simplices is the coboundary of a cochain that vanishes
there. -/
theorem exists_primitive_of_vanish_on_small (h𝒰 : ⋃ U ∈ 𝒰, interior U = Set.univ)
    (ha : IsGroupCocycle a) {ψ : singularCochain X (MonoidAlgebra ℂ Γ) (n + 1)}
    (hψ : equivariantCoboundary a ψ = 0) (hψ0 : ∀ σ, IsSmall 𝒰 (toMap σ) → ψ σ = 0) :
    ∃ η : singularCochain X (MonoidAlgebra ℂ Γ) n, equivariantCoboundary a η = ψ ∧
      ∀ σ, IsSmall 𝒰 (toMap σ) → η σ = 0 := by
  have ha' := isCocycle_of_isGroupCocycle ha
  refine ⟨fun σ => Twisted.ev (groupAlgebraAct Γ) ψ (Twisted.hop 𝒰 a n (single (σ, (1 : Γ)) 1)),
    ?_, fun σ hσ => by simp only [Twisted.hop_of_isSmall (1 : Γ) hσ, map_zero]⟩
  funext σ
  have hev : ∀ c, Twisted.ev (groupAlgebraAct Γ)
      (fun σ => Twisted.ev (groupAlgebraAct Γ) ψ (Twisted.hop 𝒰 a n (single (σ, (1 : Γ)) 1))) c =
      Twisted.ev (groupAlgebraAct Γ) ψ (Twisted.hop 𝒰 a n c) := fun c => by
    induction c using Finsupp.induction_linear with
    | zero => simp
    | add x y hx hy => simp only [map_add, hx, hy]
    | single q k =>
      rw [show (single q k : Twisted.Chain X Γ n) = k • single q 1 by simp]
      simp only [map_zsmul, Twisted.ev_single]
      rw [← Twisted.ev_translate, ← Twisted.hop_translate, Twisted.translate_single, mul_one]
  rw [equivariantCoboundary_eq_cobdry ha, Twisted.cobdry, hev]
  have hsmall := ev_eq_zero_of_smallSupp hψ0 (Twisted.smallSupp_hop h𝒰 ha' σ)
  rw [map_sub, map_sub, ← Twisted.ev_cobdry (groupAlgebraAct Γ) ψ,
    ← equivariantCoboundary_eq_cobdry ha, hψ] at hsmall
  rw [Twisted.bdry, Twisted.extend_single, Twisted.translate_one, Twisted.ev_single, map_one]
    at hsmall
  simp only [AddMonoid.End.coe_one, id_eq] at hsmall
  rw [show Twisted.ev (groupAlgebraAct Γ) (0 : singularCochain X (MonoidAlgebra ℂ Γ) (n + 2)) =
    0 from LinearMap.ext fun c => by simp [Twisted.ev, linearCombination_apply]] at hsmall
  simp only [LinearMap.zero_apply, sub_zero] at hsmall
  exact (sub_eq_zero.1 hsmall).symm

/-- **A cocycle on the small simplices extends to a cocycle.** -/
theorem exists_cocycle_eq_on_small (h𝒰 : ⋃ U ∈ 𝒰, interior U = Set.univ) (ha : IsGroupCocycle a)
    (φ : singularCochain X (MonoidAlgebra ℂ Γ) n)
    (hφ : ∀ σ, IsSmall 𝒰 (toMap σ) → equivariantCoboundary a φ σ = 0) :
    ∃ ψ : singularCochain X (MonoidAlgebra ℂ Γ) n, equivariantCoboundary a ψ = 0 ∧
      ∀ σ, IsSmall 𝒰 (toMap σ) → ψ σ = φ σ := by
  obtain ⟨η, hη, hη0⟩ := exists_primitive_of_vanish_on_small h𝒰 ha
    (twistedCoboundary_twistedCoboundary ha φ) hφ
  refine ⟨φ - η, ?_, fun σ hσ => by simp [hη0 σ hσ]⟩
  rw [← twistedCoboundary_apply, map_sub, twistedCoboundary_apply, twistedCoboundary_apply, hη,
    sub_self]

/-- **A cocycle which is a coboundary on the small simplices is a coboundary**, of a primitive
with the same values there. -/
theorem exists_eq_coboundary_of_small (h𝒰 : ⋃ U ∈ 𝒰, interior U = Set.univ)
    (ha : IsGroupCocycle a) {φ : singularCochain X (MonoidAlgebra ℂ Γ) (n + 1)}
    (hφ : equivariantCoboundary a φ = 0) (w : singularCochain X (MonoidAlgebra ℂ Γ) n)
    (hw : ∀ σ, IsSmall 𝒰 (toMap σ) → equivariantCoboundary a w σ = φ σ) :
    ∃ w' : singularCochain X (MonoidAlgebra ℂ Γ) n, equivariantCoboundary a w' = φ ∧
      ∀ σ, IsSmall 𝒰 (toMap σ) → w' σ = w σ := by
  have hδ : equivariantCoboundary a (φ - equivariantCoboundary a w) = 0 := by
    rw [← twistedCoboundary_apply, map_sub, twistedCoboundary_apply, twistedCoboundary_apply, hφ,
      twistedCoboundary_twistedCoboundary ha, sub_zero]
  obtain ⟨η, hη, hη0⟩ := exists_primitive_of_vanish_on_small h𝒰 ha hδ
    fun σ hσ => by simp [hw σ hσ]
  refine ⟨w + η, ?_, fun σ hσ => by simp [hη0 σ hσ]⟩
  rw [← twistedCoboundary_apply, map_add, twistedCoboundary_apply, twistedCoboundary_apply, hη,
    add_sub_cancel]

end TopologicalFour.InfiniteRank

end
