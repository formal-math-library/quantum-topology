/-
The block criterion: a diffeomorphism of a surface which extends over a neighbourhood of the
thickened surface in three-space and acts there on finitely many framed links by a matrix of
infinite order acts with infinite order on the skeins of the thickened surface.
-/
import Canon.Lemmas.QuantumRep.InfiniteImage.Criterion
import Canon.Lemmas.QuantumRep.Induced
import Canon.Lemmas.QuantumRep.Radical
import Canon.Lemmas.Skein.Bracket.Functional

/-!
# The block criterion

Let `S` be an oriented surface whose thickening `S × ℝ` has a smooth injective
orientation-preserving map `j` into an open subset `U` of `ℝ³`, let `f` be a diffeomorphism of
`S` and `F` an orientation-preserving diffeomorphism of `U` which carries the copy `j (S × 0)` of
the surface to itself by `f`.  Suppose that `F` acts on the classes in the skein module of `U` of
finitely many framed links `N i` lying on `j (S × 0)` by a matrix `M`, and that the Kauffman
brackets of the links `N i ∪ L' k`, for as many framed links `L' k` of `ℝ³` outside `U`, form an
invertible matrix.  If no positive power of `M` is the identity, then no positive power of `f`
acts trivially on the skeins of the thickened surface modulo the radical.

Indeed, if the `m`-th power of `f` acted trivially, then for every `i` the framed links `N i` and
`F ^ m (N i)`, which are the images under `j` of a framed link and of its image under
`f ^ m × id`, would have the same bracket together with every `L' k`; by linearity the brackets
of `F ^ m (N i) ∪ L' k` are the entries of the product of the matrix of brackets and `M ^ m`.

## Main results

* `Skein.pow_apply_eq_sum_pow_smul`: the powers of an endomorphism which acts on a finite
  family of vectors by a matrix act on it by the powers of the matrix.
* `QuantumRep.actsWithInfiniteOrder_of_block`: the block criterion.
-/

open scoped Manifold ContDiff

open Set Function

namespace Skein

/-- If a linear endomorphism `T` sends every vector `x i` of a finite family to the combination
of the family with coefficients the `i`-th column of a matrix `M`, then `T ^ m` sends `x i` to
the combination with coefficients the `i`-th column of `M ^ m`. -/
theorem pow_apply_eq_sum_pow_smul {R V : Type*} [CommRing R] [AddCommGroup V] [Module R V]
    {n : ℕ} (T : V →ₗ[R] V) (x : Fin n → V) (M : Matrix (Fin n) (Fin n) R)
    (h : ∀ i, T (x i) = ∑ k, M k i • x k) (m : ℕ) (i : Fin n) :
    (T ^ m) (x i) = ∑ k, (M ^ m) k i • x k := by
  induction m generalizing i with
  | zero =>
    rw [pow_zero, pow_zero, Module.End.one_apply]
    simp [Matrix.one_apply, Finset.sum_ite_eq']
  | succ m ih =>
    rw [pow_succ, Module.End.mul_apply, h i, map_sum, pow_succ]
    simp_rw [map_smul, ih, Finset.smul_sum, smul_smul, Matrix.mul_apply, Finset.sum_smul]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun l _ => Finset.sum_congr rfl fun k _ => ?_
    rw [mul_comm]

end Skein

namespace QuantumRep

variable {S : Type*} [TopologicalSpace S] [ChartedSpace (EuclideanSpace ℝ (Fin 2)) S]
  [IsManifold (𝓡 2) ∞ S]
  [T2Space S]

omit [ChartedSpace (EuclideanSpace ℝ (Fin 2)) S] [IsManifold (𝓡 2) ∞ S] in
/-- A power of a homeomorphism, applied to a point, is the iterate of the homeomorphism. -/
theorem homeomorph_pow_apply (f : S ≃ₜ S) (m : ℕ) (p : S) : (f ^ m) p = f^[m] p := by
  induction m with
  | zero => rfl
  | succ m ih => rw [pow_succ', Homeomorph.mul_apply, ih, iterate_succ_apply']

/-- **The block criterion.**  Let `j` be a smooth injective orientation-preserving map of the
thickened surface `S × ℝ` into an open subset `U` of `ℝ³`, let `F` be an orientation-preserving
diffeomorphism of `U` and `f` a diffeomorphism of `S` with `F (j (p, 0)) = j (f p, 0)`.  Let
`N i` be framed links of `U` which are the images under `j` of framed links `K i` of the
thickened surface lying in `S × 0`, on whose classes `F` acts by the matrix `M`, and let `L' k`
be as many framed links of `ℝ³` outside `U` such that the brackets of `N i ∪ L' k` form an
invertible matrix.  If no positive power of `M` is the identity matrix, then no positive power
of `f` acts trivially on the skeins of the thickened surface modulo the radical. -/
theorem actsWithInfiniteOrder_of_block
    {o : Manifold.Orientation (𝓡 2) S} {A : ℂˣ}
    {j : S × ℝ → EuclideanSpace ℝ (Fin 3)} (hj : ContMDiff ((𝓡 2).prod 𝓘(ℝ, ℝ)) (𝓡 3) ∞ j)
    (hinj : Function.Injective j)
    (ho : (o.prod Manifold3.realLine).Preserves (Manifold.Orientation.euclidean 3) j)
    (U : TopologicalSpace.Opens (EuclideanSpace ℝ (Fin 3))) (hU : Set.range j ⊆ (U : Set _))
    (F : U ≃ₘ^∞⟮𝓡 3, 𝓡 3⟯ U)
    (hFo : ((Manifold.Orientation.euclidean 3).restrictOpens U).Preserves
      ((Manifold.Orientation.euclidean 3).restrictOpens U) F)
    (f : Surface.diffeoGroup o (∅ : Set S))
    (hFf : ∀ (p : S) (q : U), (q : EuclideanSpace ℝ (Fin 3)) = j (p, 0) →
      ((F q : U) : EuclideanSpace ℝ (Fin 3)) = j ((f : S ≃ₜ S) p, 0))
    {n : ℕ} (K : Fin n → Skein.FramedLink ((𝓡 2).prod 𝓘(ℝ, ℝ)) (punctured (∅ : Set S) × ℝ))
    (hK : ∀ i, shadow (K i) ⊆ Set.univ ×ˢ {0})
    (N : Fin n → Skein.FramedLink (𝓡 3) U)
    (hN : ∀ i, Subtype.val '' (N i : Set U) = j '' shadow (K i))
    (M : Matrix (Fin n) (Fin n) ℂ)
    (hM : ∀ i, Skein.SkeinModule.map ((Manifold.Orientation.euclidean 3).restrictOpens U)
        ((Manifold.Orientation.euclidean 3).restrictOpens U) ℂ A F
        (Skein.SkeinModule.mk ((Manifold.Orientation.euclidean 3).restrictOpens U) ℂ A (N i)) =
      ∑ k, M k i • Skein.SkeinModule.mk ((Manifold.Orientation.euclidean 3).restrictOpens U) ℂ A
        (N k))
    (L' : Fin n → Skein.FramedLink (𝓡 3) (EuclideanSpace ℝ (Fin 3)))
    (hL' : ∀ k, Disjoint (U : Set (EuclideanSpace ℝ (Fin 3)))
      (L' k : Set (EuclideanSpace ℝ (Fin 3))))
    (hdet : (Matrix.of fun k i => Skein.SkeinModule.bracket A
      (Skein.SkeinModule.unionRight ((Manifold.Orientation.euclidean 3).restrictOpens U)
        (Manifold.Orientation.euclidean 3) ℂ A Subtype.val (L' k)
        (Skein.SkeinModule.mk ((Manifold.Orientation.euclidean 3).restrictOpens U) ℂ A
          (N i)))).det ≠ 0)
    (hpow : ∀ m : ℕ, 0 < m → M ^ m ≠ 1) :
    ActsWithInfiniteOrder o A f := by
  classical
  intro m hm
  by_contra hcon
  push Not at hcon
  -- notation
  set oU := (Manifold.Orientation.euclidean 3).restrictOpens U with hoU
  set o₃ := Skein.thickenedOrientation (o.restrictOpens (punctured (∅ : Set S))) with ho₃
  set T := Skein.SkeinModule.map oU oU ℂ A F with hT
  -- the inclusion of `U`
  have hv : ContMDiff (𝓡 3) (𝓡 3) ∞ (Subtype.val : U → EuclideanSpace ℝ (Fin 3)) :=
    contMDiff_subtype_val
  have hvinj : Injective (Subtype.val : U → EuclideanSpace ℝ (Fin 3)) := Subtype.val_injective
  have hvo : oU.Preserves (Manifold.Orientation.euclidean 3)
      (Subtype.val : U → EuclideanSpace ℝ (Fin 3)) :=
    (Manifold.Orientation.euclidean 3).restrictOpens_preserves U
  have hvdisj : ∀ k, Disjoint (range (Subtype.val : U → EuclideanSpace ℝ (Fin 3)))
      (L' k : Set (EuclideanSpace ℝ (Fin 3))) := fun k => by
    rw [Subtype.range_coe]
    exact hL' k
  -- the thickened punctured surface in three-space
  have hι : ContMDiff ((𝓡 2).prod 𝓘(ℝ, ℝ)) ((𝓡 2).prod 𝓘(ℝ, ℝ)) ∞
      (Prod.map (Subtype.val : punctured (∅ : Set S) → S) (id : ℝ → ℝ)) :=
    contMDiff_subtype_val.prodMap contMDiff_id
  have hιo : o₃.Preserves (o.prod Manifold3.realLine)
      (Prod.map (Subtype.val : punctured (∅ : Set S) → S) (id : ℝ → ℝ)) :=
    Manifold.Orientation.Preserves.prodMap (o.restrictOpens_preserves (punctured (∅ : Set S)))
      (Manifold.Orientation.Preserves.id Manifold3.realLine)
      ((contMDiff_subtype_val (n := 1)).mdifferentiable one_ne_zero) mdifferentiable_id
  set j' : punctured (∅ : Set S) × ℝ → EuclideanSpace ℝ (Fin 3) :=
    j ∘ Prod.map (Subtype.val : punctured (∅ : Set S) → S) (id : ℝ → ℝ) with hj'def
  have hj' : ContMDiff ((𝓡 2).prod 𝓘(ℝ, ℝ)) (𝓡 3) ∞ j' := hj.comp hι
  have hinj' : Injective j' := hinj.comp (Subtype.val_injective.prodMap injective_id)
  have ho' : o₃.Preserves (Manifold.Orientation.euclidean 3) j' := fun q =>
    (ho _).comp (hιo q) ((hj _).mdifferentiableAt (by simp)) ((hι q).mdifferentiableAt (by simp))
  have hj'img : ∀ L : Skein.FramedLink ((𝓡 2).prod 𝓘(ℝ, ℝ)) (punctured (∅ : Set S) × ℝ),
      j' '' (L : Set (punctured (∅ : Set S) × ℝ)) = j '' shadow L := fun L => by
    rw [hj'def, image_comp]
    rfl
  have hdisj' : ∀ k, Disjoint (range j') (L' k : Set (EuclideanSpace ℝ (Fin 3))) := fun k =>
    (hL' k).mono_left ((range_comp_subset_range _ j).trans hU)
  -- the images of the links `K i` under the power of `f`
  have hfm : ((f ^ m : Surface.diffeoGroup o (∅ : Set S)) : S ≃ₜ S) ∈
      Surface.diffeoGroup o (∅ : Set S) := (f ^ m).2
  choose K' hK' using fun i => exists_shadow_eq_image hfm (K i)
  have hrad : ∀ i, Skein.SkeinModule.mk o₃ ℂ A (K i) - Skein.SkeinModule.mk o₃ ℂ A (K' i) ∈
      radical o₃ A := fun i => hcon (K i) (K' i) (hK' i)
  -- the powers of `F` on the links `N i`
  have hF : ContMDiff (𝓡 3) (𝓡 3) ∞ F := F.contMDiff
  have hFinj : Injective F := F.injective
  have key : ∀ (i : Fin n) (l : ℕ), ∃ X : Skein.FramedLink (𝓡 3) U,
      (X : Set U) = F^[l] '' (N i : Set U) ∧
        (T ^ l) (Skein.SkeinModule.mk oU ℂ A (N i)) = Skein.SkeinModule.mk oU ℂ A X := by
    intro i l
    induction l with
    | zero => exact ⟨N i, by simp, by simp⟩
    | succ l ih =>
      obtain ⟨X, hX, hTX⟩ := ih
      refine ⟨X.map F, ?_, ?_⟩
      · rw [Skein.FramedLink.coe_map hF hFinj hFo, hX, ← image_comp, iterate_succ']
      · rw [pow_succ', Module.End.mul_apply, hTX, hT, Skein.SkeinModule.map_mk hF hFinj hFo]
  have hiter : ∀ (l : ℕ) (p : S) (q : U), (q : EuclideanSpace ℝ (Fin 3)) = j (p, 0) →
      ((F^[l] q : U) : EuclideanSpace ℝ (Fin 3)) = j ((f : S ≃ₜ S)^[l] p, 0) := by
    intro l
    induction l with
    | zero => intro p q h; simpa using h
    | succ l ih =>
      intro p q h
      rw [iterate_succ_apply', iterate_succ_apply']
      exact hFf _ _ (ih p q h)
  have himg : ∀ i, Subtype.val '' (F^[m] '' (N i : Set U)) = j '' shadow (K' i) := by
    intro i
    rw [hK' i, Subgroup.coe_pow]
    ext x
    constructor
    · rintro ⟨_, ⟨q, hq, rfl⟩, rfl⟩
      obtain ⟨⟨p, t⟩, hpt, hqp⟩ : (q : EuclideanSpace ℝ (Fin 3)) ∈ j '' shadow (K i) :=
        hN i ▸ mem_image_of_mem _ hq
      have ht : t = 0 := (hK i hpt).2
      subst ht
      refine ⟨(((f : S ≃ₜ S) ^ m) p, 0), ⟨(p, 0), hpt, rfl⟩, ?_⟩
      rw [homeomorph_pow_apply]
      exact (hiter m p q hqp.symm).symm
    · rintro ⟨_, ⟨⟨p, t⟩, hpt, rfl⟩, rfl⟩
      have ht : t = 0 := (hK i hpt).2
      subst ht
      obtain ⟨q, hq, hqp⟩ : j (p, 0) ∈ Subtype.val '' (N i : Set U) :=
        hN i ▸ mem_image_of_mem _ hpt
      refine ⟨F^[m] q, mem_image_of_mem _ hq, ?_⟩
      rw [hiter m p q hqp, Prod.map_apply, id_eq, homeomorph_pow_apply]
  -- the functionals `x ↦ ⟨x ∪ L' k⟩`
  set ℓ : Fin n → Skein.SkeinModule oU ℂ A →ₗ[ℂ] ℂ := fun k =>
    (Skein.SkeinModule.bracket A).comp
      (Skein.SkeinModule.unionRight oU (Manifold.Orientation.euclidean 3) ℂ A Subtype.val (L' k))
    with hℓ
  have hfix : ∀ k i, ℓ k ((T ^ m) (Skein.SkeinModule.mk oU ℂ A (N i))) =
      ℓ k (Skein.SkeinModule.mk oU ℂ A (N i)) := by
    intro k i
    obtain ⟨X, hX, hTX⟩ := key i m
    rw [hTX]
    have h1 : Skein.SkeinModule.unionRight oU (Manifold.Orientation.euclidean 3) ℂ A Subtype.val
        (L' k) (Skein.SkeinModule.mk oU ℂ A X) =
        Skein.SkeinModule.mk (Manifold.Orientation.euclidean 3) ℂ A
          (((K' i).map j').union (L' k)) :=
      Skein.SkeinModule.unionRight_mk_of_coe_eq hv hvinj hvo (hvdisj k)
        (by rw [Skein.FramedLink.coe_map_union hj' hinj' ho' (K' i) (hdisj' k), hX, himg i,
          hj'img])
    have h2 : Skein.SkeinModule.unionRight oU (Manifold.Orientation.euclidean 3) ℂ A Subtype.val
        (L' k) (Skein.SkeinModule.mk oU ℂ A (N i)) =
        Skein.SkeinModule.mk (Manifold.Orientation.euclidean 3) ℂ A
          (((K i).map j').union (L' k)) :=
      Skein.SkeinModule.unionRight_mk_of_coe_eq hv hvinj hvo (hvdisj k)
        (by rw [Skein.FramedLink.coe_map_union hj' hinj' ho' (K i) (hdisj' k), hN i, hj'img])
    have h3 := (mem_radical_iff.1 (hrad i)) j' (L' k) hj' hinj' ho' (hdisj' k)
    rw [map_sub, sub_eq_zero, Skein.SkeinModule.unionRight_mk hj' hinj' ho' (hdisj' k),
      Skein.SkeinModule.unionRight_mk hj' hinj' ho' (hdisj' k)] at h3
    show Skein.SkeinModule.bracket A _ = Skein.SkeinModule.bracket A _
    rw [h1, h2, h3]
  have hlin : ∀ k i, ℓ k ((T ^ m) (Skein.SkeinModule.mk oU ℂ A (N i))) =
      ∑ l, (M ^ m) l i * ℓ k (Skein.SkeinModule.mk oU ℂ A (N l)) := by
    intro k i
    rw [Skein.pow_apply_eq_sum_pow_smul T (fun i => Skein.SkeinModule.mk oU ℂ A (N i)) M hM m i,
      map_sum]
    exact Finset.sum_congr rfl fun l _ => by rw [map_smul, smul_eq_mul]
  -- the matrix of brackets is fixed by `M ^ m`
  set P : Matrix (Fin n) (Fin n) ℂ :=
    Matrix.of fun k i => ℓ k (Skein.SkeinModule.mk oU ℂ A (N i)) with hPdef
  have hP : P * M ^ m = P * 1 := by
    rw [mul_one]
    ext k i
    rw [Matrix.mul_apply]
    simp only [hPdef, Matrix.of_apply]
    rw [← hfix k i, hlin k i]
    exact Finset.sum_congr rfl fun l _ => mul_comm _ _
  have hPu : IsUnit P := (Matrix.isUnit_iff_isUnit_det P).2 (isUnit_iff_ne_zero.2 hdet)
  exact hpow m hm (hPu.mul_left_cancel hP)

end QuantumRep
