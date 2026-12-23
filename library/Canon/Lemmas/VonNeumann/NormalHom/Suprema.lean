import Canon.Lemmas.VonNeumann.DirectedSup
import Canon.Lemmas.VonNeumann.NormalHom.CompletelyAdditive
import Canon.Lemmas.VonNeumann.RadonNikodym

/-!
# Normal homomorphisms preserve suprema

A unital `*`-homomorphism between von Neumann algebras is normal exactly if it takes the supremum of
each directed set of operators to the supremum of the image.

## Main results

* `VonNeumannAlgebra.isLUB_coe_iff`: the supremum of a directed set in a von Neumann algebra is its
  supremum among all bounded operators.
* `VonNeumannAlgebra.isNormalMap_iff_isLUB`: the normal homomorphisms are those that preserve the
  suprema of directed sets.
-/

open Filter Topology
open scoped ComplexOrder InnerProductSpace

namespace VonNeumannAlgebra

universe u

variable {H K : Type u} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
  [NormedAddCommGroup K] [InnerProductSpace ℂ K] [CompleteSpace K]
  {M : VonNeumannAlgebra H} {N : VonNeumannAlgebra K}

/-- The supremum of a directed set in a von Neumann algebra is its supremum among all bounded
operators. -/
theorem isLUB_coe_iff {s : Set M.toStarSubalgebra} (hne : s.Nonempty) (hdir : DirectedOn (· ≤ ·) s)
    {a : M.toStarSubalgebra} : IsLUB (Subtype.val '' s) (a : H →L[ℂ] H) ↔ IsLUB s a := by
  refine ⟨fun h => ⟨fun x hx => h.1 ⟨x, hx, rfl⟩, fun b hb => h.2 ?_⟩, fun h => ?_⟩
  · rintro _ ⟨x, hx, rfl⟩
    exact hb hx
  · have hup : (a : H →L[ℂ] H) ∈ upperBounds (Subtype.val '' s) := by
      rintro _ ⟨x, hx, rfl⟩
      exact h.1 hx
    have hdir' : DirectedOn (· ≤ ·) (Subtype.val '' s) := directedOn_image.2 hdir
    obtain ⟨T, hT, -⟩ := exists_isLUB_and_tendsto_apply (hne.image _) hdir' ⟨_, hup⟩
    have hTM : T ∈ M := mem_of_isLUB M (by rintro _ ⟨x, -, rfl⟩; exact x.2) (hne.image _) hdir' hT
    have haT : a ≤ ⟨T, hTM⟩ := h.2 fun x hx => hT.1 ⟨x, hx, rfl⟩
    rwa [le_antisymm (show (a : H →L[ℂ] H) ≤ T from haT) (hT.2 hup)]

/-- A homomorphism of von Neumann algebras is monotone. -/
theorem map_le_map (f : M.toStarSubalgebra →⋆ₐ[ℂ] N.toStarSubalgebra) {a b : M.toStarSubalgebra}
    (h : a ≤ b) : f a ≤ f b := by
  let c : M.toStarSubalgebra := ⟨CFC.sqrt ((b - a : M.toStarSubalgebra) : H →L[ℂ] H),
    sqrt_mem M (b - a).2⟩
  have hc : star c * c = b - a := Subtype.ext <|
    (congrArg (· * CFC.sqrt ((b - a : M.toStarSubalgebra) : H →L[ℂ] H))
      (CFC.sqrt_nonneg _).isSelfAdjoint.star_eq).trans
      (CFC.sqrt_mul_sqrt_self _ (sub_nonneg.2 (show (a : H →L[ℂ] H) ≤ b from h)))
  have h1 : (0 : K →L[ℂ] K) ≤ (f b - f a : N.toStarSubalgebra) := by
    rw [← map_sub, ← hc, map_mul, map_star]
    exact star_mul_self_nonneg (f c : K →L[ℂ] K)
  exact sub_nonneg.1 h1

/-- A normal homomorphism takes the supremum of a directed set to the supremum of the image. -/
theorem isLUB_image_of_isNormalMap {f : M.toStarSubalgebra →⋆ₐ[ℂ] N.toStarSubalgebra}
    (hf : IsNormalMap fun x => (f x : K →L[ℂ] K)) {s : Set M.toStarSubalgebra}
    {a : M.toStarSubalgebra} (hne : s.Nonempty) (hdir : DirectedOn (· ≤ ·) s) (ha : IsLUB s a) :
    IsLUB (f '' s) (f a) := by
  refine ⟨?_, fun b hb => ?_⟩
  · rintro _ ⟨x, hx, rfl⟩
    exact map_le_map f (ha.1 hx)
  have : Nonempty s := hne.to_subtype
  have : IsDirectedOrder s := hdir.isDirectedOrder
  obtain ⟨x₀, hx₀⟩ := hne
  have hlim (v : H) : Tendsto (fun x : s => ((x : M.toStarSubalgebra) : H →L[ℂ] H) v) atTop
      (𝓝 ((a : H →L[ℂ] H) v)) :=
    (tendsto_apply_of_isLUB (s := Subtype.val '' s) ⟨x₀, x₀, hx₀, rfl⟩ (directedOn_image.2 hdir)
      ((isLUB_coe_iff ⟨x₀, hx₀⟩ hdir).2 ha) v).comp (tendsto_atTop_atTop_of_monotone
        (f := fun x : s => (⟨x.1, x.1, x.2, rfl⟩ : Subtype.val '' s)) (fun _ _ h => h)
        fun ⟨_, x, hx, h⟩ => ⟨⟨x, hx⟩, h.ge⟩)
  have hr : ∀ᶠ x : s in atTop, ‖((x : M.toStarSubalgebra) : H →L[ℂ] H)‖ ≤
      ‖(a : H →L[ℂ] H)‖ + ‖(a : H →L[ℂ] H) - x₀‖ := by
    filter_upwards [eventually_ge_atTop ⟨x₀, hx₀⟩] with x hx
    refine (norm_le_norm_add_norm_sub' _ (a : H →L[ℂ] H)).trans (add_le_add_right ?_ _)
    rw [norm_sub_rev]
    exact CStarAlgebra.norm_le_norm_of_nonneg_of_le (sub_nonneg.2 (ha.1 x.2))
      (sub_le_sub_left (show (x₀ : H →L[ℂ] H) ≤ (x : M.toStarSubalgebra) from hx) _)
  have hw := IsNormalMap.tendsto (N.toStarSubalgebra.subtype.comp f) hf hr
    (g₀ := a) (ContinuousLinearMapWOT.tendsto_iff_forall_inner_apply_tendsto.2 fun v w =>
      tendsto_const_nhds.inner (hlim v))
  have h0 : (0 : K →L[ℂ] K) ≤ b - f a := by
    rw [ContinuousLinearMap.nonneg_iff_isPositive, ContinuousLinearMap.isPositive_iff_complex]
    intro v
    have h1 : 0 ≤ ⟪((b : K →L[ℂ] K) - f a) v, v⟫_ℂ := by
      rw [← inner_conj_symm, sub_apply, inner_sub_right]
      refine star_nonneg_iff.2 (ge_of_tendsto (tendsto_const_nhds.sub (hw v v))
        (Eventually.of_forall fun x => ?_))
      have h2 := ((ContinuousLinearMap.nonneg_iff_isPositive _).1 (sub_nonneg.2
        (show (f x : K →L[ℂ] K) ≤ b from hb ⟨x, x.2, rfl⟩))).inner_nonneg_right v
      rwa [sub_apply, inner_sub_right] at h2
    obtain ⟨hre, him⟩ := Complex.nonneg_iff.1 h1
    exact ⟨Complex.ext (by simp) (by simpa using him), hre⟩
  exact sub_nonneg.1 h0

/-- The supremum projection of an orthogonal family of projections is the supremum of the finite
partial sums. -/
theorem isLUB_sums_of_isSupProjection {P : Set M.toStarSubalgebra} {e : M.toStarSubalgebra}
    (hP : ∀ p ∈ P, IsStarProjection p) (horth : ∀ p ∈ P, ∀ q ∈ P, p ≠ q → p * q = 0)
    (he : IsSupProjection (Subtype.val '' P) (e : H →L[ℂ] H)) :
    DirectedOn (· ≤ ·) {x | ∃ F : Finset M.toStarSubalgebra, ↑F ⊆ P ∧ ∑ p ∈ F, p = x} ∧
      IsLUB {x | ∃ F : Finset M.toStarSubalgebra, ↑F ⊆ P ∧ ∑ p ∈ F, p = x} e := by
  classical
  have hP' (p) (hp : p ∈ P) : IsStarProjection (p : H →L[ℂ] H) :=
    (hP p hp).map M.toStarSubalgebra.subtype
  set s := {x | ∃ F : Finset M.toStarSubalgebra, ↑F ⊆ P ∧ ∑ p ∈ F, p = x}
  have hdir : DirectedOn (· ≤ ·) s := by
    rintro _ ⟨F, hF, rfl⟩ _ ⟨G, hG, rfl⟩
    have hFG : ↑(F ∪ G) ⊆ P := by simpa using ⟨hF, hG⟩
    exact ⟨_, ⟨F ∪ G, hFG, rfl⟩, Finset.sum_le_sum_of_subset_of_nonneg Finset.subset_union_left
      fun p hp _ => (hP' p (hFG hp)).nonneg, Finset.sum_le_sum_of_subset_of_nonneg
        Finset.subset_union_right fun p hp _ => (hP' p (hFG hp)).nonneg⟩
  have hup : (e : H →L[ℂ] H) ∈ upperBounds (Subtype.val '' s) := by
    rintro _ ⟨_, ⟨F, hF, rfl⟩, rfl⟩
    have h := (he.isStarProjection_sub_sum (F := F.image Subtype.val) ?_ ?_ ?_).nonneg
    · rw [Finset.sum_image Subtype.val_injective.injOn, ← AddSubmonoidClass.coe_finsetSum] at h
      exact sub_nonneg.1 h
    · rintro _ ⟨p, hp, rfl⟩
      exact hP' p hp
    · rintro _ ⟨p, hp, rfl⟩ _ ⟨q, hq, rfl⟩ hne
      exact congrArg Subtype.val (horth p hp q hq fun h => hne (congrArg _ h))
    · rw [Finset.coe_image]
      exact Set.image_mono hF
  have hne : s.Nonempty := ⟨_, ∅, by simp, rfl⟩
  refine ⟨hdir, (isLUB_coe_iff hne hdir).1 ?_⟩
  obtain ⟨T, hT, -⟩ := exists_isLUB_and_tendsto_apply (hne.image _) (directedOn_image.2 hdir)
    ⟨e, hup⟩
  have hT0 : 0 ≤ T := hT.1 ⟨0, ⟨∅, by simp, rfl⟩, rfl⟩
  have hfix : T * e = e := he.mul_eq_of_forall <| by
    rintro _ ⟨p, hp, rfl⟩
    have hpp : (e - p : H →L[ℂ] H) * p = 0 := by
      rw [sub_mul, he.mul_eq _ ⟨p, hp, rfl⟩, (hP' p hp).isIdempotentElem.eq, sub_self]
    have h0 : (e - T) * (p : H →L[ℂ] H) = 0 := ContinuousLinearMap.ext fun u => by
      have h1 := norm_apply_sq_le_of_nonneg (sub_nonneg.2 (hT.2 hup)) ((p : H →L[ℂ] H) u)
      have h2 := ((ContinuousLinearMap.nonneg_iff_isPositive _).1 (sub_nonneg.2 (sub_le_sub_left
        (hT.1 ⟨p, ⟨{p}, by simpa using hp, by simp⟩, rfl⟩) (e : H →L[ℂ] H)))).re_inner_nonneg_right
          ((p : H →L[ℂ] H) u)
      rw [sub_apply, inner_sub_right, map_sub, ← mul_apply_eq_comp, hpp, zero_apply,
        inner_zero_right, map_zero, zero_sub, neg_nonneg] at h2
      exact norm_eq_zero.1 ((pow_eq_zero_iff two_ne_zero).1 (le_antisymm
        (h1.trans (mul_nonpos_of_nonneg_of_nonpos (norm_nonneg _) h2)) (sq_nonneg _)))
    rw [sub_mul, he.mul_eq _ ⟨p, hp, rfl⟩, sub_eq_zero] at h0
    exact h0.symm
  have hfix' : (e : H →L[ℂ] H) * T = e := by
    have h := congrArg star hfix
    rwa [star_mul, he.isStarProjection.isSelfAdjoint.star_eq,
      (IsSelfAdjoint.of_nonneg hT0).star_eq] at h
  have h := he.isStarProjection.one_sub.isSelfAdjoint.conjugate_nonneg hT0
  rw [sub_mul, one_mul, hfix', mul_sub, mul_one, sub_mul, hfix,
    he.isStarProjection.isIdempotentElem.eq, sub_self, sub_zero, sub_nonneg] at h
  rwa [le_antisymm h (hT.2 hup)]

/-- **The normal homomorphisms of von Neumann algebras are those that preserve suprema**: they take
the supremum of each directed set of operators to the supremum of the image. -/
theorem isNormalMap_iff_isLUB (f : M.toStarSubalgebra →⋆ₐ[ℂ] N.toStarSubalgebra) :
    IsNormalMap (fun x => (f x : K →L[ℂ] K)) ↔
      ∀ (s : Set M.toStarSubalgebra) (a : M.toStarSubalgebra), s.Nonempty →
        DirectedOn (· ≤ ·) s → IsLUB s a → IsLUB (f '' s) (f a) := by
  refine ⟨fun hf s a hne hdir ha => isLUB_image_of_isNormalMap hf hne hdir ha, fun hf =>
    isNormalMap_of_isCompletelyAdditive (N.toStarSubalgebra.subtype.comp f)
      fun P e hP horth he η ε hε => ?_⟩
  obtain ⟨hdir, hlub⟩ := isLUB_sums_of_isSupProjection hP horth he
  set s := {x | ∃ F : Finset M.toStarSubalgebra, ↑F ⊆ P ∧ ∑ p ∈ F, p = x}
  have hne : s.Nonempty := ⟨_, ∅, by simp, rfl⟩
  have hdir' : DirectedOn (· ≤ ·) (f '' s) :=
    directedOn_image.2 (hdir.mono fun _ _ => map_le_map f)
  have h := tendsto_apply_of_isLUB ((hne.image _).image _) (directedOn_image.2 hdir')
    ((isLUB_coe_iff (hne.image _) hdir').2 (hf s e hne hdir hlub)) η
  have : Nonempty (Subtype.val '' (f '' s)) := ((hne.image _).image _).to_subtype
  have : IsDirectedOrder (Subtype.val '' (f '' s)) :=
    DirectedOn.isDirectedOrder (directedOn_image.2 hdir')
  obtain ⟨⟨_, _, ⟨_, ⟨F, hF, rfl⟩, rfl⟩, rfl⟩, hx⟩ := (Metric.tendsto_nhds.1 h ε hε).exists
  refine ⟨F, hF, ?_⟩
  have h1 : (f (∑ p ∈ F, p) : K →L[ℂ] K) η = ∑ p ∈ F, (f p : K →L[ℂ] K) η := by
    rw [map_sum, AddSubmonoidClass.coe_finsetSum, sum_apply]
  rw [dist_comm, dist_eq_norm] at hx
  exact (congrArg (fun v => ‖(f e : K →L[ℂ] K) η - v‖) h1).symm.trans_lt hx

end VonNeumannAlgebra
