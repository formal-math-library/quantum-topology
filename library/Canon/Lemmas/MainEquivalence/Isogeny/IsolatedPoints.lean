import Canon.Lemmas.LanglandsStatement.Whittaker.InfinitesimalLifting
import Canon.Lemmas.MainEquivalence.Covectors.AffineDiagonal
import Canon.Lemmas.MainEquivalence.Truncation.StepCharts

/-!
# Isolated points of a quasi-compact family

A point over the ground field is isolated if it lifts along thickenings. A prestack with affine
diagonal has only finitely many isolated points up to isomorphism that come from one affine scheme
of finite type.

## Main results

* `DerivedGeometry.ClassicalPrestack.nonempty_hom_of_cospan`: points with a common inverse image.
* `DerivedGeometry.ClassicalPrestack.finite_of_hasInfinitesimalLifting`: finiteness.
-/

noncomputable section

universe u

open CategoryTheory TopologicalSpace

namespace DerivedGeometry.ClassicalPrestack

variable {k : Type u} [Field k] {V : ClassicalPrestack k}

/-- A point over the ground field receives morphisms from the points that map to its inverse
images. -/
theorem nonempty_hom_of_cospan [IsAlgClosed k] (hV : V.HasAffineDiagonal) {a b z : V.obj}
    [Algebra.FiniteType k (V.p.obj a)] (hb : Function.Bijective (algebraMap k (V.p.obj b)))
    [Nontrivial (V.p.obj z)] (f : a ⟶ z) (g : b ⟶ z) : Nonempty (a ⟶ b) := by
  have : Algebra.FiniteType k (V.p.obj b) :=
    .of_surjective (Algebra.ofId k (V.p.obj b)) hb.2
  obtain ⟨c, m, n, h, hc⟩ := hV a b
  have := hc inferInstance inferInstance
  obtain ⟨s, -⟩ := h f g
  have := (V.p.map s).hom.toRingHom.domain_nontrivial
  obtain ⟨M, hM⟩ := Ideal.exists_maximal (V.p.obj c)
  obtain ⟨σ, -⟩ := Unicity.exists_algHom_ker_eq (k := k) M
  let e := AlgEquiv.ofBijective (Algebra.ofId k (V.p.obj b)) hb
  obtain ⟨χ, -, -⟩ := V.exists_factor n (𝟙 b) (CommAlgCat.ofHom (e.toAlgHom.comp σ)) <|
    CommAlgCat.hom_ext <| AlgHom.ext fun x ↦ by
      obtain ⟨r, rfl⟩ := hb.2 x
      exact (AlgHom.commutes _ r).trans (AlgHom.commutes _ r).symm
  exact ⟨m ≫ χ⟩

/-- **Isolated points of a quasi-compact family**: only finitely many. -/
theorem finite_of_hasInfinitesimalLifting [IsAlgClosed k] (hV : V.HasAffineDiagonal) {w : V.obj}
    [Algebra.FiniteType k (V.p.obj w)] {Ξ : Type*} {b : Ξ → V.obj}
    (hb : ∀ i, Function.Bijective (algebraMap k (V.p.obj (b i))))
    (hl : ∀ i, V.HasInfinitesimalLifting (b i)) (hw : ∀ i, Nonempty (w ⟶ b i))
    (hne : ∀ i j, Nonempty (b i ⟶ b j) → i = j) : Finite Ξ := by
  have hf (i) : Algebra.FiniteType k (V.p.obj (b i)) :=
    .of_surjective (Algebra.ofId k (V.p.obj (b i))) (hb i).2
  choose c m n h hc using fun i ↦ hV (b i) w
  have hs (i) : (V.p.map (n i)).hom.toRingHom.Smooth := by
    let _ : Algebra (V.p.obj w) (V.p.obj (c i)) := (V.p.map (n i)).hom.toRingHom.toAlgebra
    have : IsScalarTower k (V.p.obj w) (V.p.obj (c i)) :=
      .of_algebraMap_eq fun r ↦ ((V.p.map (n i)).hom.commutes r).symm
    have : Algebra.FormallySmooth (V.p.obj w) (V.p.obj (c i)) :=
      formallySmooth_of_coproduct (hl i) (m i) (n i) fun _ ↦ h i
    have := Algebra.FiniteType.isNoetherianRing k (V.p.obj w)
    have := hc i (hf i) inferInstance
    have : Algebra.FiniteType (V.p.obj w) (V.p.obj (c i)) := .of_restrictScalars_finiteType k _ _
    have : Algebra.FinitePresentation (V.p.obj w) (V.p.obj (c i)) :=
      Algebra.FinitePresentation.of_finiteType.1 this
    exact RingHom.smooth_algebraMap.2 ⟨inferInstance, inferInstance⟩
  let U (i) : Opens (PrimeSpectrum (V.p.obj w)) :=
    ⟨_, (isOpenMap_comap_of_smooth (hs i)).isOpen_range⟩
  have := Algebra.FiniteType.isNoetherianRing k (V.p.obj w)
  refine WellFoundedGT.finite_of_iSupIndep (t := U) (iSupIndep_iff_pairwiseDisjoint.2
    fun i j hij ↦ ?_) fun i ↦ ?_
  · by_contra hn
    obtain ⟨q, hq, p, hp⟩ := (Opens.ne_bot_iff_nonempty _).1 fun h ↦ hn (disjoint_iff.2 h)
    obtain ⟨z, f, g, -, r, -⟩ := exists_smooth_pushout (n j) (hs i) (p := p) (hp ▸ hq)
    have := r.nontrivial
    exact hij (hne i j (nonempty_hom_of_cospan hV (hb j) (m i ≫ g) (m j ≫ f)))
  · obtain ⟨g⟩ := hw i
    obtain ⟨s, -⟩ := h i (𝟙 _) g
    have := (hb i).1.nontrivial
    have := (V.p.map s).hom.toRingHom.domain_nontrivial
    exact (Opens.ne_bot_iff_nonempty _).2 (Set.range_nonempty _)

end DerivedGeometry.ClassicalPrestack

end
