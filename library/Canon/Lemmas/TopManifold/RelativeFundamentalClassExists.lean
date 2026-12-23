/-
Existence of the relative fundamental class of a compact oriented manifold with boundary.
-/
import Canon.TopManifold.RelativeFundamentalClass
import Canon.Lemmas.SingularHomology.ClassAlongCompact
import Canon.Lemmas.SingularHomology.Detection
import Canon.Lemmas.SingularHomology.ChartBall
import Canon.Lemmas.TopManifold.BoundaryCollar
import Canon.Lemmas.TopManifold.RelativeFundamentalClass

/-!
# Existence of relative fundamental classes

An `R`-orientation of the interior of a compact manifold `M` gives a class along every compact
subset `K` of the interior.  When `K` is the complement of the points of height less than `a` in
a collar, the collar retracts the complement of `K` to `∂M`, so `H_n(M, ∂M) → H_n(M | K)` is an
isomorphism and the class along `K` comes from a class of `H_n(M, ∂M; R)`.  By detection at
points this class is the same for all heights `a`, and every interior point lies in one of these
compact sets, so it is a relative fundamental class.

Route: Hatcher, Lemma 3.27 and the proof of Theorem 3.43, on an open collar.

## Main results

* `TopManifold.exists_isRelativeFundamentalClass`: existence of the class.
-/

open AlgebraicTopology CategoryTheory Set Topology
open scoped unitInterval

universe u v

namespace TopManifold

variable {R : Type v} [CommRing R] {M : Type u} [TopologicalSpace M]

/-- An orientation of an open subset of a regular space gives, near each of its points, a class
along a closed neighbourhood which restricts to the images of its values. -/
theorem exists_closed_nhds_class_of_rOrientation [RegularSpace M] {B : Set M} (hB : IsClosed B)
    {n : ℕ} (μ : ROrientation R n ↥Bᶜ) {x : M} (hx : x ∉ B) :
    ∃ N ∈ 𝓝 x, IsClosed N ∧ ∃ z : homologyAlong R N n, ∀ y (hy : y ∈ N) (hyB : y ∉ B),
      (homologyAlong.restrict R (singleton_subset_iff.2 hy) n).hom z =
        (relativeHomology.map R (⟨Subtype.val, continuous_subtype_val⟩ : C(↥Bᶜ, M))
          (subset_univ ({⟨y, hyB⟩}ᶜ : Set ↥Bᶜ)) (subset_univ ({y}ᶜ : Set M)) (mapsTo_univ _ _)
          (mapsTo_val_compl_singleton ⟨y, hyB⟩) n).hom (μ.toFun ⟨y, hyB⟩).val := by
  obtain ⟨U, hU, hxU, w, -, hw⟩ := μ.locally_consistent ⟨x, hx⟩
  set ι : C(↥Bᶜ, M) := ⟨Subtype.val, continuous_subtype_val⟩ with hι
  have hιo : IsOpenEmbedding ι := hB.isOpen_compl.isOpenEmbedding_subtypeVal
  obtain ⟨A, hAn, hAc, hAU⟩ := exists_mem_nhds_isClosed_subset
    ((hιo.isOpenMap _ hU).mem_nhds ⟨⟨x, hx⟩, hxU, rfl⟩)
  have hsub : ι ⁻¹' A ⊆ U := fun v hv => by
    obtain ⟨v', hv', he⟩ := hAU hv
    exact hιo.injective he ▸ hv'
  have hm : MapsTo ι (ι ⁻¹' A)ᶜ Aᶜ := fun _ hv => hv
  refine ⟨A, hAn, hAc, (relativeHomology.map R ι (subset_univ (ι ⁻¹' A)ᶜ) (subset_univ Aᶜ)
    (mapsTo_univ _ _) hm n).hom ((homologyAlong.restrict R hsub n).hom w), fun y hy hyB => ?_⟩
  have hy' : (⟨y, hyB⟩ : ↥Bᶜ) ∈ ι ⁻¹' A := hy
  have e := congrArg (fun φ => φ.hom ((homologyAlong.restrict R hsub n).hom w))
    (homologyAlong.restrict_comp_map R ι (singleton_subset_iff.2 hy')
      (singleton_subset_iff.2 hy) hm (mapsTo_val_compl_singleton ⟨y, hyB⟩) n)
  refine e.symm.trans ?_
  show (relativeHomology.map R ι _ _ _ _ n).hom
    ((homologyAlong.restrict R (singleton_subset_iff.2 hy') n).hom
      ((homologyAlong.restrict R hsub n).hom w)) = _
  rw [homologyAlong.restrict_restrict, hw _ (hsub hy')]

/-- The points of a closed collar of height less than `a`, with `0 < a`, have the homology of the
collared set. -/
theorem quasiIso_inclusion_collar_lt {Y : Set M} {k : C(Y × I, M)} (hk : IsEmbedding k)
    (hk0 : ∀ q, k (q, 0) = q) {a : ℝ} (ha : 0 < a) {V : Set M}
    (hV : V = k '' {p | (p.2 : ℝ) < a}) (hm : MapsTo (ContinuousMap.id M) Y V) :
    QuasiIso (singularChainMap R (restrictPair (ContinuousMap.id M) hm)) := by
  subst hV
  let i : C(Y, {p : Y × I | (p.2 : ℝ) < a}) := ⟨fun q => ⟨(q, 0), ha⟩, by fun_prop⟩
  let r : C({p : Y × I | (p.2 : ℝ) < a}, Y) := ⟨fun p => p.1.1, by fun_prop⟩
  let H : ContinuousMap.Homotopy (i.comp r) (ContinuousMap.id _) :=
    { toFun := fun p => ⟨(p.2.1.1, p.1 * p.2.1.2),
        lt_of_le_of_lt (mul_le_of_le_one_left p.2.1.2.2.1 p.1.2.2) p.2.2⟩
      continuous_toFun := by fun_prop
      map_zero_left := fun p => Subtype.ext (Prod.ext rfl (zero_mul p.1.2))
      map_one_left := fun p => Subtype.ext (Prod.ext rfl (one_mul p.1.2)) }
  let e : ContinuousMap.HomotopyEquiv Y {p : Y × I | (p.2 : ℝ) < a} :=
    { toFun := i, invFun := r, left_inv := ContinuousMap.Homotopic.refl _, right_inv := ⟨H⟩ }
  exact quasiIso_singularChainMap_of_homotopyEquiv R _
    (e.trans (hk.homeomorphImage _).toHomotopyEquiv) fun q => Subtype.ext (hk0 q)

/-- **Existence of the relative fundamental class.**  A compact manifold with an `R`-orientation
of its interior has a relative fundamental class. -/
theorem exists_isRelativeFundamentalClass [CompactSpace M] {n : ℕ}
    (hM : IsTopologicalManifold (n + 1) M)
    (μ : ROrientation R (n + 1) ↥(manifoldBoundary (n + 1) M)ᶜ) :
    ∃ z : relativeHomology R (univ : Set M) (manifoldBoundary (n + 1) M) (subset_univ _) (n + 1),
      IsRelativeFundamentalClass μ z := by
  have := hM.t2Space
  let Y : Set M := manifoldBoundary (n + 1) M
  have hYc : IsClosed Y :=
    isClosed_boundary_of_forall_exists_chart fun x => hM.exists_halfSpace_chart x
  obtain ⟨k, hk, hk0, -, hop⟩ : ∃ k : C(Y × I, M), IsClosedEmbedding k ∧
      (∀ q, k (q, 0) = q) ∧ (∀ q t, k (q, t) ∈ Y → t = 0) ∧
        IsOpen (k '' {p | (p.2 : ℝ) < 1}) := exists_boundaryCollar hM
  have hdet : ∀ A : Set M, IsCompact A → IsDetectedAlong R (n + 1) A := fun A hA =>
    (vanishesAlongAbove_and_isDetectedAlong_of_isCompact_of_charts R (fun x => by
      obtain ⟨Φ, hΦ⟩ := hM.exists_halfSpace_chart x
      exact ⟨Φ.source, fun z => Φ z, Φ.open_source, hΦ, Φ.isOpenEmbedding_restrict⟩) hA).2
  -- the images of the orientation in the local homology of `M`
  let ν : ∀ x, x ∉ Y → homologyAlong R ({x} : Set M) (n + 1) := fun x hx =>
    (relativeHomology.map R (⟨Subtype.val, continuous_subtype_val⟩ : C(↥Yᶜ, M))
      (subset_univ ({⟨x, hx⟩}ᶜ : Set ↥Yᶜ)) (subset_univ ({x}ᶜ : Set M)) (mapsTo_univ _ _)
      (mapsTo_val_compl_singleton ⟨x, hx⟩) (n + 1)).hom (μ.toFun ⟨x, hx⟩).val
  -- the complements of the collar points of small height
  let V : ℝ → Set M := fun a => k '' {p | (p.2 : ℝ) < a}
  have hV : ∀ a ≤ (1 : ℝ), IsOpen (V a) := fun a ha => by
    have e : V a = V 1 \ k '' {p | a ≤ (p.2 : ℝ)} := by
      show k '' _ = k '' _ \ _
      rw [← image_sdiff hk.injective]
      congr 1
      ext p
      simp only [mem_ofPred_eq, mem_sdiff, not_le]
      exact ⟨fun h => ⟨h.trans_le ha, h⟩, fun h => h.2⟩
    rw [e]
    exact hop.sdiff (hk.isClosedMap _
      (isClosed_le continuous_const (continuous_subtype_val.comp continuous_snd)))
  have hYV : ∀ {a : ℝ}, 0 < a → MapsTo (ContinuousMap.id M) Y (V a) :=
    fun {a} ha w hw => ⟨(⟨w, hw⟩, 0), ha, hk0 _⟩
  have hKY : ∀ {a : ℝ}, 0 < a → ∀ x ∈ (V a)ᶜ, x ∉ Y := fun ha x hx h => hx (hYV ha h)
  -- a class of the pair restricting to the orientation off `V a`
  have hclass : ∀ a, 0 < a → a ≤ (1 : ℝ) → ∃ z : relativeHomology R (univ : Set M) Y
      (subset_univ _) (n + 1), ∀ x (hx : x ∈ (V a)ᶜ) (hxY : x ∉ Y),
        (relativeHomology.map R (ContinuousMap.id M) (subset_univ Y) (subset_univ ({x}ᶜ : Set M))
          (mapsTo_univ _ _) (mapsTo_id_compl_singleton_val ⟨x, hxY⟩) (n + 1)).hom z = ν x hxY := by
    intro a ha ha1
    obtain ⟨α, hα⟩ := homologyAlong.exists_restrict_eq_of_isCompact hdet
      (hV a ha1).isClosed_compl.isCompact (fun x hx => ν x (hKY ha x hx)) fun x hx => by
        obtain ⟨N, hN, hNc, z, hz⟩ :=
          exists_closed_nhds_class_of_rOrientation hYc μ (hKY ha x hx)
        exact ⟨N, hN, hNc, z, fun y hy hyK => hz y hy (hKY ha y hyK)⟩
    have hm : MapsTo (ContinuousMap.id M) Y (V a)ᶜᶜ := fun w hw h => h (hYV ha hw)
    have hiso : IsIso (relativeHomology.map R (ContinuousMap.id M) (subset_univ Y)
        (subset_univ (V a)ᶜᶜ) (mapsTo_univ _ _) hm (n + 1)) := by
      exact relativeHomology.isIso_map_of_quasiIso R _ _ _ _ _
        (quasiIso_singularChainMap_restrictPair_id_self R _)
        (quasiIso_inclusion_collar_lt hk.toIsEmbedding hk0 ha (compl_compl (V a)) _) _
    obtain ⟨z, hz⟩ := (ConcreteCategory.bijective_of_isIso (relativeHomology.map R
      (ContinuousMap.id M) (subset_univ Y) (subset_univ (V a)ᶜᶜ) (mapsTo_univ _ _) hm
        (n + 1))).2 α
    refine ⟨z, fun x hx hxY => ?_⟩
    rw [← hα x hx, ← hz]
    exact (congrArg (fun φ => φ.hom z) (relativeHomology.map_id_comp_map_id R (subset_univ Y)
      (subset_univ (V a)ᶜᶜ) (subset_univ ({x}ᶜ : Set M)) (mapsTo_univ _ _) hm (mapsTo_univ _ _)
      (fun _ hw => compl_subset_compl.2 (singleton_subset_iff.2 hx) hw) (mapsTo_univ _ _)
      (mapsTo_id_compl_singleton_val ⟨x, hxY⟩) (n + 1))).symm
  obtain ⟨z, hz⟩ := hclass 1 one_pos le_rfl
  refine ⟨z, fun x => ?_⟩
  -- a height below that of the point
  obtain ⟨a, ha, ha1, hxa⟩ : ∃ a : ℝ, 0 < a ∧ a ≤ 1 ∧ (x : M) ∈ (V a)ᶜ := by
    by_cases hx : (x : M) ∈ V 1
    · obtain ⟨⟨q, t⟩, ht, hqt⟩ := hx
      have ht0 : t ≠ 0 := fun h => x.2 (by rw [← hqt, h, hk0]; exact q.2)
      refine ⟨t, lt_of_le_of_ne t.2.1 fun h => ht0 (Subtype.ext h.symm), t.2.2, ?_⟩
      rintro ⟨p, hp, he⟩
      exact absurd hp (by rw [hk.injective (he.trans hqt.symm)]; exact lt_irrefl (t : ℝ))
    · exact ⟨1, one_pos, le_rfl, hx⟩
  obtain ⟨z', hz'⟩ := hclass a ha ha1
  have hsub : (V 1)ᶜ ⊆ (V a)ᶜ := compl_subset_compl.2 (image_mono fun p hp => hp.trans_le ha1)
  have hm1 : MapsTo (ContinuousMap.id M) Y (V 1)ᶜᶜ := fun w hw h => h (hYV one_pos hw)
  have hinj : Function.Injective (relativeHomology.map R (ContinuousMap.id M) (subset_univ Y)
      (subset_univ (V 1)ᶜᶜ) (mapsTo_univ _ _) hm1 (n + 1)).hom := by
    have := relativeHomology.isIso_map_of_quasiIso R (ContinuousMap.id M) (subset_univ Y)
      (subset_univ (V 1)ᶜᶜ) (mapsTo_univ _ _) hm1
      (quasiIso_singularChainMap_restrictPair_id_self R _)
      (quasiIso_inclusion_collar_lt hk.toIsEmbedding hk0 one_pos (compl_compl (V 1)) _) (n + 1)
    exact (ConcreteCategory.bijective_of_isIso _).1
  have hzz : z' = z := by
    refine hinj (sub_eq_zero.1 (hdet _ (hV 1 le_rfl).isClosed_compl.isCompact _ fun y hy => ?_))
    have hyY : y ∉ Y := hKY one_pos y hy
    have e := fun w : relativeHomology R (univ : Set M) Y (subset_univ _) (n + 1) =>
      congrArg (fun φ => φ.hom w) (relativeHomology.map_id_comp_map_id R (subset_univ Y)
        (subset_univ (V 1)ᶜᶜ) (subset_univ ({y}ᶜ : Set M)) (mapsTo_univ _ _) hm1
        (mapsTo_univ _ _) (fun _ hw => compl_subset_compl.2 (singleton_subset_iff.2 hy) hw)
        (mapsTo_univ _ _) (mapsTo_id_compl_singleton_val ⟨y, hyY⟩) (n + 1))
    rw [map_sub]
    exact sub_eq_zero.2 (((e z').trans (hz' y (hsub hy) hyY)).trans
      ((e z).trans (hz y hy hyY)).symm)
  exact hzz ▸ hz' x.1 hxa x.2

end TopManifold
