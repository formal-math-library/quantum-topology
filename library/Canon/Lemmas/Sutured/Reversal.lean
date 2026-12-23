/-
A sutured manifold with its two parts of the boundary exchanged.
-/
import Canon.Sutured.Diagram

/-!
# Reversal of sutured manifolds

Exchanging `R₊` and `R₋`, turning the collars over and reversing the orientation of `M` gives a
sutured manifold again, and the relation so defined is symmetric.  A negated field that satisfies
the boundary condition of one satisfies that of the other.

## Main definitions

* `Sutured.SuturedManifold.reversed`: the reversed sutured manifold.
* `Sutured.SuturedManifold.IsReversal`: the relation between the two.

## Main results

* `Sutured.SuturedManifold.isReversal_reversed`, `Sutured.SuturedManifold.IsReversal.symm`.
* `Sutured.SuturedManifold.IsReversal.isBoundaryVector_neg`.
-/

open scoped Manifold ContDiff Topology
open Module Set Function

noncomputable section

namespace Sutured

variable {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanHalfSpace 3) M]
  [IsManifold (𝓡∂ 3) ∞ M] {o o' : Manifold.Orientation (𝓡∂ 3) M}

/-- Negating one vector of a positive basis gives a positive basis of the opposite orientation. -/
theorem IsPositiveFrame.neg_entry {p : M} {v v' : Fin 3 → TangentSpace (𝓡∂ 3) p}
    (h : IsPositiveFrame o p v) (ho : o'.toFun p = -o.toFun p) (i : Fin 3) (hi : v' i = -v i)
    (hne : ∀ l, l ≠ i → v' l = v l) : IsPositiveFrame o' p v' := by
  obtain ⟨b, hb, hor⟩ := h
  set j : Fin (finrank ℝ (EuclideanSpace ℝ (Fin 3))) := Fin.cast finrank_euclideanSpace_fin.symm i
  refine ⟨b.unitsSMul (update 1 j (-1)), fun l => ?_, by rw [Basis.orientation_neg_single, hor, ho]⟩
  rw [Basis.unitsSMul_apply]
  rcases eq_or_ne l j with rfl | hl
  · rw [update_self, Units.smul_def, Units.val_neg, Units.val_one, neg_one_smul, hb]
    exact hi.symm
  · rw [update_of_ne hl, Pi.one_apply, one_smul, hb, hne]
    exact fun h => hl (Fin.cast_injective finrank_euclideanSpace_fin (h.trans (Fin.ext rfl)))

omit [IsManifold (𝓡∂ 3) ∞ M] in
/-- The velocity of a curve run backwards. -/
theorem mfderiv_comp_neg {g : ℝ → M} {t : ℝ} (hg : MDifferentiableAt 𝓘(ℝ, ℝ) (𝓡∂ 3) g (-t)) :
    (show EuclideanSpace ℝ (Fin 3) from
      mfderiv 𝓘(ℝ, ℝ) (𝓡∂ 3) (fun s => g (-s)) t (1 : ℝ)) =
      -(show EuclideanSpace ℝ (Fin 3) from mfderiv 𝓘(ℝ, ℝ) (𝓡∂ 3) g (-t) (1 : ℝ)) := by
  have h := (hg.hasMFDerivAt.comp t
    (f := fun s : ℝ => -s) ((hasFDerivAt_id t).neg.hasMFDerivAt)).mfderiv
  rw [show (fun s => g (-s)) = g ∘ fun s : ℝ => -s from rfl, h]
  exact map_neg (mfderiv 𝓘(ℝ, ℝ) (𝓡∂ 3) g (-t)) (1 : ℝ)

variable [CompactSpace M] [T2Space M]

namespace SuturedManifold

/-- The sutured manifold `γ'` is the *reversal* of `γ`: opposite orientation, the two parts of
the boundary exchanged and the collars turned over. -/
structure IsReversal (γ : SuturedManifold o) (γ' : SuturedManifold o') : Prop where
  orientation_eq : ∀ p, o'.toFun p = -o.toFun p
  tori_eq : γ'.tori = γ.tori
  rPlus_eq : γ'.rPlus = γ.rMinus
  rMinus_eq : γ'.rMinus = γ.rPlus
  exists_collar : ∀ i', ∃ i, ∀ z t, γ'.collar i' (z, t) = γ.collar i (z, -t)
  exists_collar' : ∀ i, ∃ i', ∀ z t, γ'.collar i' (z, t) = γ.collar i (z, -t)

/-- Turning over the annulus. -/
def flipAnnulus : C^∞⟮(𝓡 1).prod 𝓘(ℝ, ℝ), Circle × ℝ; (𝓡 1).prod 𝓘(ℝ, ℝ), Circle × ℝ⟯ :=
  ⟨fun p => (p.1, -p.2), contMDiff_fst.prodMk (contDiff_neg.contMDiff.comp contMDiff_snd)⟩

/-- A collar turned over has its image in that of the collar. -/
theorem range_comp_flipAnnulus_subset (γ : SuturedManifold o) (i : Fin γ.numAnnuli) :
    range ((γ.collar i).comp flipAnnulus) ⊆ range (γ.collar i) := by
  rintro _ ⟨p, rfl⟩
  exact ⟨flipAnnulus p, rfl⟩

/-- The reversed sutured manifold. -/
def reversed (γ : SuturedManifold o) : SuturedManifold (-o) where
  numAnnuli := γ.numAnnuli
  collar i := (γ.collar i).comp flipAnnulus
  collar_isEmbedding i :=
    (γ.collar_isEmbedding i).comp
      ((Homeomorph.refl Circle).prodCongr (Homeomorph.neg ℝ)).isEmbedding
  collar_subset i := (γ.range_comp_flipAnnulus_subset i).trans (γ.collar_subset i)
  collar_disjoint i j hij := (γ.collar_disjoint hij).mono (γ.range_comp_flipAnnulus_subset i)
    (γ.range_comp_flipAnnulus_subset j)
  tori := γ.tori
  rPlus := γ.rMinus
  rMinus := γ.rPlus
  isClosed_tori := γ.isClosed_tori
  isClosed_rPlus := γ.isClosed_rMinus
  isClosed_rMinus := γ.isClosed_rPlus
  disjoint_rPlus_rMinus := γ.disjoint_rPlus_rMinus.symm
  disjoint_tori := union_comm γ.rPlus γ.rMinus ▸ γ.disjoint_tori
  disjoint_tori_collar i := (γ.disjoint_tori_collar i).mono_right
    (γ.range_comp_flipAnnulus_subset i)
  tori_torus := γ.tori_torus
  boundary_eq := by
    rw [γ.boundary_eq, union_comm γ.rMinus γ.rPlus]
    refine congrArg _ (iUnion_congr fun i => ?_)
    ext x
    constructor
    · rintro ⟨⟨z, t⟩, ht, rfl⟩
      exact ⟨(z, -t), ⟨by linarith [ht.2], by linarith [ht.1]⟩,
        show γ.collar i (z, - -t) = _ by rw [neg_neg]⟩
    · rintro ⟨⟨z, t⟩, ht, rfl⟩
      exact ⟨(z, -t), ⟨by linarith [ht.2], by linarith [ht.1]⟩, rfl⟩
  mem_rPlus_iff i p := (γ.mem_rMinus_iff i (p.1, -p.2)).trans neg_le_neg_iff
  mem_rMinus_iff i p := (γ.mem_rPlus_iff i (p.1, -p.2)).trans le_neg
  positive i z t ν hν := by
    refine (γ.positive i z (-t) ν hν).neg_entry rfl 2 ?_ fun l hl => ?_
    · exact mfderiv_comp_neg (g := fun s : ℝ => γ.collar i (z, s))
        (((γ.collar i).contMDiff.comp (contMDiff_const.prodMk contMDiff_id)).mdifferentiableAt
          (by simp))
    · fin_cases l
      · rfl
      · rfl
      · exact absurd rfl hl

/-- The reversed sutured manifold is the reversal. -/
theorem isReversal_reversed (γ : SuturedManifold o) : γ.IsReversal γ.reversed :=
  ⟨fun _ => rfl, rfl, rfl, rfl, fun i => ⟨i, fun _ _ => rfl⟩, fun i => ⟨i, fun _ _ => rfl⟩⟩

variable {γ : SuturedManifold o} {γ' : SuturedManifold o'}

/-- The reversal relation is symmetric. -/
theorem IsReversal.symm (h : γ.IsReversal γ') : γ'.IsReversal γ :=
  ⟨fun p => by rw [h.orientation_eq p]; exact (neg_neg (o.toFun p)).symm, h.tori_eq.symm,
    h.rMinus_eq.symm, h.rPlus_eq.symm,
    fun i => (h.exists_collar' i).imp fun _ hi z t => by rw [hi, neg_neg],
    fun i' => (h.exists_collar i').imp fun _ hi z t => by rw [hi, neg_neg]⟩

/-- The annuli of the reversal are the annuli. -/
theorem IsReversal.annuli_eq (h : γ.IsReversal γ') : γ'.annuli = γ.annuli := by
  refine subset_antisymm (iUnion_subset fun i' => ?_) (iUnion_subset fun i => ?_)
  · obtain ⟨i, hi⟩ := h.exists_collar i'
    rintro _ ⟨⟨z, t⟩, ht, rfl⟩
    exact mem_iUnion.2 ⟨i, (z, -t), ⟨by linarith [ht.2], by linarith [ht.1]⟩, (hi z t).symm⟩
  · obtain ⟨i', hi'⟩ := h.exists_collar' i
    rintro _ ⟨⟨z, t⟩, ht, rfl⟩
    exact mem_iUnion.2
      ⟨i', (z, -t), ⟨by linarith [ht.2], by linarith [ht.1]⟩, by rw [hi', neg_neg]⟩

/-- A vector that satisfies the boundary condition satisfies the reversed one when negated. -/
theorem IsReversal.isBoundaryVector_neg (h : γ.IsReversal γ') {x : M}
    {v : TangentSpace (𝓡∂ 3) x} (hv : γ.IsBoundaryVector x v) : γ'.IsBoundaryVector x (-v) := by
  obtain ⟨hp, hm, hA⟩ := hv
  refine ⟨fun hx => hm (by rwa [← h.rPlus_eq, ← h.annuli_eq]), fun hx => ?_,
    fun i' z t ht hxt => ?_⟩
  · rw [neg_neg]
    exact hp (by rwa [← h.rMinus_eq, ← h.annuli_eq])
  · obtain ⟨i, hi⟩ := h.exists_collar i'
    obtain ⟨c, hc, he⟩ := hA i z (-t) ⟨by linarith [ht.2], by linarith [ht.1]⟩ (by rw [← hi, hxt])
    refine ⟨c, hc, ?_⟩
    have hd := mfderiv_comp_neg (g := fun s : ℝ => γ.collar i (z, s)) (t := t)
      (((γ.collar i).contMDiff.comp (contMDiff_const.prodMk contMDiff_id)).mdifferentiableAt
        (by simp))
    rw [show (fun s : ℝ => γ'.collar i' (z, s)) = fun s => γ.collar i (z, -s) from
      funext fun s => hi z s]
    exact ((congrArg Neg.neg he).trans (smul_neg c _).symm).trans
      (congrArg (fun y : EuclideanSpace ℝ (Fin 3) => c • y) hd.symm)

end SuturedManifold

end Sutured

end
