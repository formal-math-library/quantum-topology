/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.LanglandsSatake.Exact.TwistedChartGeometry
import Canon.Lemmas.LanglandsStatement.Satake.CellAttractor
import Canon.Lemmas.SatakeTheory.PinningPart2.FibreInstance.Straighten

/-!
# Twisted pairs on an embedded product

Over a rational point `p = y Λ₀` of the open of a chart, `y` of level `N`, the embedded product
carries the image of `h Λ₀` under the graft by unit rows to `(y Λ₀, y h Λ₀)`. So a closed set of
pairs whose rational points over a locally closed `C` are the twisted pairs of the lattices in a
closed `D₀` is the product of `C` with the image of `D₀`.

## Main results

* `SatakeTheory.exists_loop_chartEmbedding`
* `SatakeTheory.preimage_twistedPairs_of_values`
* `SatakeTheory.preimage_chartEmbedding_twistedPairs`
-/

noncomputable section

universe u

open CategoryTheory Limits AlgebraicGeometry LanglandsStatement LanglandsSatake
open AlgebraicGeometry (LoopGroup ArcGroup JetAlgebra)
open scoped TensorProduct

namespace SatakeTheory

attribute [local instance] zariskiTopologyPoints MatrixRealisation.smooth_latticeAmbient

variable {k : Type u} [Field k] [IsAlgClosed k] [CharZero k] {H : Type u} [CommRing H]
  [HopfAlgebra k H] [ConnectedSpace (PrimeSpectrum H)] {X : Type u} [AddCommGroup X]
  [Module.Free ℤ X] [Module.Finite ℤ X] (ρ : MatrixRealisation k H)
  (hG : HopfAlgebra.IsReductive k H) (P : HopfAlgebra.BorelTorus k H X) {M N : ℕ} {R : Type u}
  [CommRing R] [Algebra k R] (D : SliceData ρ M (M + N) R)
  (u : parameterSpace (k := k) R ⟶ ρ.latticeAmbient (M + N) k)
  (hq : D.jetPointHom.left ≫ (graphLattice ρ M (M + N)).left =
    Spec.map (CommRingCat.ofHom (algebraMap R (R ⊗[k] JetAlgebra k H (2 * M)))) ≫ u.left)
  (hlocus : loopGraphLocus ρ M N ∩ (graphLattice ρ M (M + N)).left ⁻¹' Set.range u.left =
    D.jetPointHom.left '' (Spec.map (CommRingCat.ofHom
      (algebraMap R (R ⊗[k] JetAlgebra k H (2 * M)))) ⁻¹'
        (u.left ⁻¹' closure (ρ.loopClosedPoint (M + N) '' {g | ρ.IsBounded N g}))))

include hG P hq hlocus in
/-- **The embedded product over a rational point carries `e (h Λ₀)` to `(y Λ₀, y h Λ₀)`.** -/
theorem exists_loop_chartEmbedding (p : baseOver k k ⟶ parameterSpace (k := k) R)
    (hp : (p ≫ u).left (IsLocalRing.closedPoint k) ∈
      closure (ρ.loopClosedPoint (M + N) '' {g | ρ.IsBounded N g})) :
    ∃ y : LoopGroup k H k, ρ.IsBounded N y ∧ p ≫ u = ρ.loopPoint (M + N) y ∧
      ∀ h : LoopGroup k H k, ρ.IsBounded M h →
        prod.lift p (ρ.loopPoint M h ≫ constantGraft D) ≫ chartEmbedding D u =
          prod.lift (ρ.loopPoint (M + N) y) (ρ.loopPoint (M + N) (y * h)) := by
  obtain ⟨f, hf⟩ := Spec.map_surjective (R := CommRingCat.of R) (S := CommRingCat.of k) p.left
  have hfw : f.hom.comp (algebraMap k R) = RingHom.id k := by
    have h := Over.w p
    rw [← hf] at h
    change Spec.map f ≫ Spec.map (CommRingCat.ofHom (algebraMap k R)) =
      Spec.map (CommRingCat.ofHom (algebraMap k k)) at h
    rw [← Spec.map_comp] at h
    exact congrArg CommRingCat.Hom.hom (Spec.map_injective h)
  let ψ : R →ₐ[k] k := { f.hom with commutes' := RingHom.congr_fun hfw }
  have hpψ : p.left = Spec.map (CommRingCat.ofHom ψ.toRingHom) := hf.symm
  have hψ : u.left (Spec.map (CommRingCat.ofHom ψ.toRingHom) (IsLocalRing.closedPoint k)) ∈
      closure (ρ.loopClosedPoint (M + N) '' {g | ρ.IsBounded N g}) := by
    rw [← hpψ]
    exact hp
  obtain ⟨y, hy, hyval⟩ := exists_graphPoint_eq_jetPointMap ρ hG P D u.left hlocus ψ hψ
  have hfst : p ≫ u = ρ.loopPoint (M + N) y := by
    rw [← graphPoint_graphLattice ρ (M := M) hy]
    refine Over.OverMorphism.ext ?_
    rw [Over.comp_left, Over.comp_left, ← hyval, Category.assoc, hpψ,
      show D.jetPointMap ≫ (graphLattice ρ M (M + N)).left = _ from hq, ← Category.assoc,
      ← Spec.map_comp, ← CommRingCat.ofHom_comp, lift_jetPoint_one_comp_algebraMap]
  refine ⟨y, hy, hfst, fun h hh => ?_⟩
  let : Algebra R k := ψ.toRingHom.toAlgebra
  have : IsScalarTower k R k := IsScalarTower.of_algebraMap_eq' ψ.comp_algebraMap.symm
  have hone : ∀ j, IsUnit (1 : Matrix (ρ.Slots j M) (ρ.Slots j M) k).det := fun j => by
    rw [Matrix.det_one]
    exact isUnit_one
  have hG' : (graphPoint ρ M N y hy).left = D.point (S := k) (fun _ => 1) hone :=
    hyval.symm.trans (D.map_jetPointHom_unit hone)
  let σ := ρ.familySlice M (IsScalarTower.toAlgHom k R k)
  have hσ : ρ.loopPoint M h ≫ σ ≫ familyParameter ρ R M = p := by
    refine Over.OverMorphism.ext ?_
    change (ρ.loopPoint M h).left ≫ ρ.ambientMap M (IsScalarTower.toAlgHom k R k).toRingHom _ _ ≫
      (ρ.latticeAmbient M R).hom = p.left
    rw [MatrixRealisation.ambientMap_hom, ← Category.assoc, Over.w, hpψ]
    exact (congrArg (· ≫ Spec.map (CommRingCat.ofHom ψ.toRingHom))
      (Spec.map_id (CommRingCat.of k))).trans (Category.id_comp _)
  have hl : prod.lift p (ρ.loopPoint M h) =
      (ρ.loopPoint M h ≫ σ) ≫ (productFamilyIso (k := k) (ρ := ρ) (R := R) M).hom := by
    rw [productFamilyIso_hom, prod.comp_lift, Category.assoc, Category.assoc, hσ,
      MatrixRealisation.familySlice_projection, Category.comp_id]
  have hkey : ρ.loopPoint M h ≫ σ ≫ D.graftHom ≫ ρ.ambientProjection (M + N) R =
      ρ.loopPoint (M + N) (y * h) :=
    (D.lift_graphAct_familySlice hone (graphPoint ρ M N y hy) hG' (ρ.loopPoint M h)).symm.trans
      (graphPoint_loopPoint_graphAct ρ hy hh)
  rw [show prod.lift p (ρ.loopPoint M h ≫ constantGraft D) =
      prod.lift p (ρ.loopPoint M h) ≫ prod.map (𝟙 _) (constantGraft D) by
    rw [prod.lift_map, Category.comp_id], hl]
  simp only [Category.assoc]
  rw [← lift_graftHom_eq, prod.comp_lift, prod.comp_lift, reassoc_of% hσ, hfst, hkey]

include hG P in
/-- **Twisted pairs over a part of the base are a product**, in an embedding of `U × Amb (M + N)`
over `U` that carries `e (h Λ₀)` over the point of `y Λ₀` to `(y Λ₀, y h Λ₀)`. -/
theorem preimage_twistedPairs_of_values {U : Over (Spec (CommRingCat.of k))}
    [LocallyOfFiniteType (U ⨯ ρ.latticeAmbient (M + N) k).hom]
    {u : U ⟶ ρ.latticeAmbient (M + N) k} {e : ρ.latticeAmbient M k ⟶ ρ.latticeAmbient (M + N) k}
    [IsClosedImmersion e.left]
    (j : U ⨯ ρ.latticeAmbient (M + N) k ⟶ ρ.latticeAmbient (M + N) k ⨯ ρ.latticeAmbient (M + N) k)
    [Mono j] (hfst : j ≫ prod.fst = prod.fst ≫ u)
    {C : Set (ρ.latticeAmbient (M + N) k).left} (hC : IsLocallyClosed C)
    (hCN : C ⊆ closure (ρ.loopClosedPoint (M + N) '' {g | ρ.IsBounded N g}))
    {D₀ : Set (ρ.latticeAmbient M k).left} (hD₀ : IsClosed D₀)
    (hD₀M : D₀ ⊆ closure (ρ.loopClosedPoint M '' {g | ρ.IsBounded M g}))
    {K : Set (ρ.latticeAmbient (M + N) k ⨯ ρ.latticeAmbient (M + N) k).left} (hK : IsClosed K)
    (hpts : ∀ y : LoopGroup k H k, ρ.IsBounded N y → ρ.loopClosedPoint (M + N) y ∈ C →
      ∀ x : baseOver k k ⟶ ρ.latticeAmbient (M + N) k ⨯ ρ.latticeAmbient (M + N) k,
        x ≫ prod.fst = ρ.loopPoint (M + N) y →
        (x.left (IsLocalRing.closedPoint k) ∈ K ↔
          ∃ h : LoopGroup k H k, ρ.IsBounded M h ∧ ρ.loopClosedPoint M h ∈ D₀ ∧
            x = prod.lift (ρ.loopPoint (M + N) y) (ρ.loopPoint (M + N) (y * h))))
    (hval : ∀ p : baseOver k k ⟶ U, (p ≫ u).left (IsLocalRing.closedPoint k) ∈
      closure (ρ.loopClosedPoint (M + N) '' {g | ρ.IsBounded N g}) →
      ∃ y : LoopGroup k H k, ρ.IsBounded N y ∧ p ≫ u = ρ.loopPoint (M + N) y ∧
        ∀ h : LoopGroup k H k, ρ.IsBounded M h →
          prod.lift p (ρ.loopPoint M h ≫ e) ≫ j =
            prod.lift (ρ.loopPoint (M + N) y) (ρ.loopPoint (M + N) (y * h))) :
    j.left ⁻¹'
        ((prod.fst : ρ.latticeAmbient (M + N) k ⨯ ρ.latticeAmbient (M + N) k ⟶ _).left ⁻¹' C ∩ K) =
      (prod.fst : U ⨯ ρ.latticeAmbient (M + N) k ⟶ _).left ⁻¹'
          (u.left ⁻¹' C) ∩
        (prod.snd : U ⨯ ρ.latticeAmbient (M + N) k ⟶ _).left ⁻¹'
          (e.left '' D₀) := by
  have : JacobsonSpace (U ⨯ ρ.latticeAmbient (M + N) k).left :=
    LocallyOfFiniteType.jacobsonSpace (U ⨯ ρ.latticeAmbient (M + N) k).hom
  let T := U ⨯ ρ.latticeAmbient (M + N) k
  have hL : IsLocallyClosed (j.left ⁻¹'
      ((prod.fst : ρ.latticeAmbient (M + N) k ⨯ ρ.latticeAmbient (M + N) k ⟶ _).left ⁻¹' C ∩ K)) :=
    (((hC.preimage (Scheme.Hom.continuous _)).inter hK.isLocallyClosed).preimage
      (Scheme.Hom.continuous _))
  have hR : IsLocallyClosed ((prod.fst : T ⟶ _).left ⁻¹' (u.left ⁻¹' C) ∩
      (prod.snd : T ⟶ _).left ⁻¹' (e.left '' D₀)) :=
    ((hC.preimage u.left.continuous).preimage (Scheme.Hom.continuous _)).inter
      (((e.left.isClosedEmbedding.isClosedMap _ hD₀).preimage
        (Scheme.Hom.continuous _)).isLocallyClosed)
  have key : ∀ z ∈ closedPoints T.left, (z ∈ j.left ⁻¹'
      ((prod.fst : ρ.latticeAmbient (M + N) k ⨯ ρ.latticeAmbient (M + N) k ⟶ _).left ⁻¹' C ∩ K) ↔
      z ∈ (prod.fst : T ⟶ _).left ⁻¹' (u.left ⁻¹' C) ∩
        (prod.snd : T ⟶ _).left ⁻¹' (e.left '' D₀)) := by
    intro z hz
    obtain ⟨x, rfl⟩ : ∃ x : baseOver k k ⟶ T, x.left (IsLocalRing.closedPoint k) = z :=
      ⟨Over.homMk (pointOfClosedPoint T.hom z hz) (by
        refine (pointOfClosedPoint_comp T.hom z hz).trans ?_
        simp), pointOfClosedPoint_apply T.hom z hz _⟩
    have hfst' : (prod.fst : ρ.latticeAmbient (M + N) k ⨯ ρ.latticeAmbient (M + N) k ⟶ _).left
        (j.left (x.left (IsLocalRing.closedPoint k))) =
          u.left ((prod.fst : T ⟶ _).left (x.left (IsLocalRing.closedPoint k))) :=
      congrArg (fun q : T ⟶ ρ.latticeAmbient (M + N) k =>
        q.left (x.left (IsLocalRing.closedPoint k))) hfst
    simp only [Set.mem_inter_iff, Set.mem_preimage, hfst']
    refine and_congr_right fun hxC => ?_
    obtain ⟨y, hy, hyp, hval⟩ := hval (x ≫ prod.fst) (hCN hxC)
    have hyC : ρ.loopClosedPoint (M + N) y ∈ C := by
      change (ρ.loopPoint (M + N) y).left (IsLocalRing.closedPoint k) ∈ C
      rw [← hyp]
      exact hxC
    refine (hpts y hy hyC (x ≫ j)
      (by rw [Category.assoc, hfst, ← Category.assoc, hyp])).trans ⟨?_, ?_⟩
    · rintro ⟨h, hh, hD, hx⟩
      rw [← hval h hh, cancel_mono] at hx
      refine ⟨_, hD, Eq.symm ?_⟩
      rw [hx]
      exact congrArg (fun q : baseOver k k ⟶ ρ.latticeAmbient (M + N) k =>
        q.left (IsLocalRing.closedPoint k)) (prod.lift_snd _ _)
    · rintro ⟨q, hqD, hqx⟩
      have hq' : q ∈ closedPoints (ρ.latticeAmbient M k).left := by
        have hs : IsClosed {(prod.snd : T ⟶ _).left (x.left (IsLocalRing.closedPoint k))} :=
          closedPoint_mem_closedPoints (x ≫ prod.snd)
        have := hs.preimage e.left.continuous
        rwa [← hqx, ← Set.image_singleton,
          e.left.isEmbedding.injective.preimage_image] at this
      have hmem : q ∈ closure (ρ.loopClosedPoint M '' {g | ρ.IsBounded M g}) ∩
          closedPoints (ρ.latticeAmbient M k).left := ⟨hD₀M hqD, hq'⟩
      rw [closure_boundedPoints_inter_closedPoints hG P ρ le_rfl] at hmem
      obtain ⟨h, hh, hhq⟩ := hmem
      refine ⟨h, hh, hhq ▸ hqD, ?_⟩
      have hsnd : x ≫ prod.snd = ρ.loopPoint M h ≫ e := by
        refine Over.OverMorphism.ext (ext_of_apply_closedPoint_eq
          (ρ.latticeAmbient (M + N) k).hom ((Over.w (x ≫ prod.snd)).trans ?_)
          ((Over.w (ρ.loopPoint M h ≫ e)).trans ?_) ?_)
        · exact Spec.map_id _
        · exact Spec.map_id _
        · exact hqx.symm.trans (congrArg e.left hhq.symm)
      rw [← hval h hh]
      congr 1
      rw [← hsnd]
      exact Limits.prod.hom_ext (prod.lift_fst _ _).symm (prod.lift_snd _ _).symm
  exact (hL.subset_of_closedPoints hR fun z hz => (key z hz.2).1 hz.1).antisymm
    (hR.subset_of_closedPoints hL fun z hz => (key z hz.2).2 hz.1)

include hG P hq hlocus in
/-- **Twisted pairs over a part of the base are a product in the embedded product.** -/
theorem preimage_chartEmbedding_twistedPairs [IsOpenImmersion (chartEmbedding D u).left]
    [LocallyOfFiniteType (parameterSpace (k := k) R ⨯ ρ.latticeAmbient (M + N) k).hom]
    {C : Set (ρ.latticeAmbient (M + N) k).left} (hC : IsLocallyClosed C)
    (hCN : C ⊆ closure (ρ.loopClosedPoint (M + N) '' {g | ρ.IsBounded N g}))
    {D₀ : Set (ρ.latticeAmbient M k).left} (hD₀ : IsClosed D₀)
    (hD₀M : D₀ ⊆ closure (ρ.loopClosedPoint M '' {g | ρ.IsBounded M g}))
    {K : Set (ρ.latticeAmbient (M + N) k ⨯ ρ.latticeAmbient (M + N) k).left} (hK : IsClosed K)
    (hpts : ∀ y : LoopGroup k H k, ρ.IsBounded N y → ρ.loopClosedPoint (M + N) y ∈ C →
      ∀ x : baseOver k k ⟶ ρ.latticeAmbient (M + N) k ⨯ ρ.latticeAmbient (M + N) k,
        x ≫ prod.fst = ρ.loopPoint (M + N) y →
        (x.left (IsLocalRing.closedPoint k) ∈ K ↔
          ∃ h : LoopGroup k H k, ρ.IsBounded M h ∧ ρ.loopClosedPoint M h ∈ D₀ ∧
            x = prod.lift (ρ.loopPoint (M + N) y) (ρ.loopPoint (M + N) (y * h)))) :
    (chartEmbedding D u).left ⁻¹'
        ((prod.fst : ρ.latticeAmbient (M + N) k ⨯ ρ.latticeAmbient (M + N) k ⟶ _).left ⁻¹' C ∩ K) =
      (prod.fst : parameterSpace (k := k) R ⨯ ρ.latticeAmbient (M + N) k ⟶ _).left ⁻¹'
          (u.left ⁻¹' C) ∩
        (prod.snd : parameterSpace (k := k) R ⨯ ρ.latticeAmbient (M + N) k ⟶ _).left ⁻¹'
          ((constantGraft D).left '' D₀) := by
  have : IsClosedImmersion (constantGraft D).left := isClosedImmersion_constantGraft D
  have : Mono (chartEmbedding D u) := Over.mono_of_mono_left _
  exact preimage_twistedPairs_of_values ρ hG P (chartEmbedding D u) (chartEmbedding_fst D u) hC
    hCN hD₀ hD₀M hK hpts (exists_loop_chartEmbedding ρ hG P D u hq hlocus)

end SatakeTheory

end
