/-
The nested punctual Hilbert schemes of a plane curve germ as schemes.
-/
import Canon.Lemmas.AlgebraicGeometry.NestedHilbert.Representable
import Canon.Lemmas.PlaneCurve.Truncation
import Canon.Lemmas.FurtherNotions.WeightFiltration.ComplexVariety.Scheme.Pairs
import Canon.Lemmas.FurtherNotions.WeightFiltration.Pairs.Regular

/-!
# The nested punctual Hilbert schemes of a plane curve germ

Let `R = ℂ{x, y}/(f)` be the local ring of a plane curve germ with maximal ideal `𝔪`, and let
`N ≥ l + m`.  A scheme proper over `ℂ` represents the functor of the families of pairs of ideals
`I ⊇ J` of `R` with `𝔪 I ⊆ J` and `𝔪^N ⊆ J`, of colengths `l` and `l + m`.  The spaces of pairs of
ideals in `Canon.PlaneCurve.NestedHilbert` are the spaces of its complex points with the classical
topology.

## Main results

* `PlaneCurve.exists_homeomorph_nestedHilbertSpace`: the space `nestedHilbertSpace f l m`.
* `PlaneCurve.exists_homeomorph_nestedHilbertSpaceAt`: the spaces `nestedHilbertSpaceAt f l m N`.
-/

open Module CategoryTheory AlgebraicGeometry Topology TensorProduct
open StatementNotions.SchemePoints (toHom_injective)
open FurtherTheory.AnalyticPoints (isClosedEmbedding_map)

set_option maxSynthPendingDepth 3
set_option synthInstance.maxHeartbeats 100000

attribute [local instance] Module.Grassmannian.classicalTopology

noncomputable section

namespace Module.Grassmannian

variable {n a b : ℕ}

/-- A pair of subspaces of `ℂ^n` as a complex point of the product of two Grassmannian schemes. -/
def pairAnalyticPoint (W : Grassmannian ℂ (Fin n → ℂ) a × Grassmannian ℂ (Fin n → ℂ) b) :
    analyticPoints (pairScheme n a b) :=
  ⟨pairPoint W, (pairPoint_comp_hom W).trans (by simp)⟩

/-- The classical topology of the pairs of subspaces is that of the complex points. -/
theorem isEmbedding_pairAnalyticPoint :
    IsEmbedding (pairAnalyticPoint (n := n) (a := a) (b := b)) := by
  let S : Set (Grassmannian ℂ (Fin n → ℂ) a × Grassmannian ℂ (Fin n → ℂ) b) := Set.univ
  obtain ⟨e, he, -⟩ := FurtherNotions.exists_homeomorph_reducedSubscheme
    (FurtherNotions.WeightFiltration.isZariskiClosedPair_univ : IsZariskiClosedPair S)
  let i : reducedSubscheme S ⟶ pairScheme n a b := Over.homMk (pairIdeal S).subschemeι rfl
  have : IsClosedImmersion i.left := inferInstanceAs (IsClosedImmersion (pairIdeal S).subschemeι)
  have h : (fun W => FurtherTheory.AnalyticPoints.map i (e ⟨W, trivial⟩)) = pairAnalyticPoint :=
    funext fun W => toHom_injective (he ⟨W, trivial⟩)
  rw [← h]
  exact (isClosedEmbedding_map i).isEmbedding.comp
    (e.isEmbedding.comp (Homeomorph.Set.univ _).symm.isEmbedding)

end Module.Grassmannian

namespace PlaneCurve

open Module.Grassmannian (pairAnalyticPoint isEmbedding_pairAnalyticPoint pairScheme)
open _root_.Grassmannian (pointsEquiv grassmannianEquiv toBase)
open NestedHilbert (IsPair image coordinates)

variable {f : convergentSeries} {l m N : ℕ}

/-- The subspaces of `R/𝔪^N` of nested pairs of ideals, in coordinates. -/
theorem mem_nestedHilbertImage_iff_isPair (hN : l + m ≤ N) {n : ℕ}
    (B : Truncation f N ≃ₗ[ℂ] Fin n → ℂ) {M : LocalRing f → Matrix (Fin n) (Fin n) ℂ}
    (hM : ∀ r x, B (toTruncation f N (r * x)) = (M r).mulVec (B (toTruncation f N x)))
    (W : Grassmannian ℂ (Truncation f N) l × Grassmannian ℂ (Truncation f N) (l + m)) :
    W ∈ nestedHilbertImage f l m N ↔ IsPair M (maximalIdeal f)
      (W.1.toSubmodule.map B.toLinearMap) (W.2.toSubmodule.map B.toLinearMap) := by
  have hmul (r : LocalRing f) (w : Truncation f N) :
      ((M r).map (algebraMap ℂ ℂ)).mulVec (B w) = B (toTruncation f N r * w) := by
    obtain ⟨x, rfl⟩ := toTruncation_surjective f N w
    rw [← map_mul, hM]
    rfl
  have hmem (U : Submodule ℂ (Truncation f N)) (w : Truncation f N) :
      B w ∈ U.map B.toLinearMap ↔ w ∈ U :=
    ⟨fun ⟨_, hw, h⟩ => B.injective h ▸ hw, fun h => ⟨w, h, rfl⟩⟩
  constructor
  · rintro ⟨p, hp, h₁, h₂⟩
    rw [← h₁, ← h₂]
    have hle : truncate f N p.2 ≤ truncate f N p.1 := by
      simp only [truncate_eq_map]
      exact Ideal.map_mono hp.1
    have hmul' (I J : Ideal (LocalRing f)) (r : LocalRing f) (h : ∀ x ∈ I, r * x ∈ J)
        {v} (hv : v ∈ (truncate f N I).map B.toLinearMap) :
        ((M r).map (algebraMap ℂ ℂ)).mulVec v ∈ (truncate f N J).map B.toLinearMap := by
      obtain ⟨w, hw, rfl⟩ := hv
      rw [truncate_eq_map] at hw
      obtain ⟨x, hx, rfl⟩ :=
        (Ideal.mem_map_iff_of_surjective _ (toTruncation_surjective f N)).1 hw
      refine (hmul r _).symm ▸ (hmem _ _).2 ?_
      rw [truncate_eq_map, ← map_mul]
      exact Ideal.mem_map_of_mem _ (h x hx)
    exact ⟨Submodule.map_mono hle,
      fun t ht v hv => hmul' _ _ t (fun x hx => hp.2.1 (Ideal.mul_mem_mul ht hx)) hv,
      fun r v hv => hmul' _ _ r (fun x hx => p.1.mul_mem_left r hx) hv,
      fun r v hv => hmul' _ _ r (fun x hx => p.2.mul_mem_left r hx) hv⟩
  · rintro ⟨hle, h𝔪, -⟩
    rw [mem_nestedHilbertImage_iff hN]
    refine ⟨fun w hw => (hmem _ w).1 (hle ((hmem _ w).2 hw)), fun i w hw => ?_⟩
    have ht : (Ideal.Quotient.mk _ (X i) : LocalRing f) ∈ maximalIdeal f :=
      Ideal.mem_map_of_mem _ (Ideal.subset_span (by fin_cases i <;> simp))
    have := h𝔪 _ ht _ ((hmem _ w).2 hw)
    rwa [hmul, hmem] at this

/-- **The nested pairs seen in `R/𝔪^N` are the complex points of a scheme**, the nested punctual
Hilbert scheme. -/
theorem exists_homeomorph_nestedHilbertImageSpace (hN : l + m ≤ N) :
    ∃ (X : Over (Spec (.of ℂ))) (r : NestedHilbert.functor ℂ (maximalIdeal f) N l (l + m) ≅
        (algSpec (.of ℂ)).rightOp ⋙ yoneda.obj X)
      (e : nestedHilbertImageSpace f l m N ≃ₜ analyticPoints X), IsProper X.hom ∧
      ∀ W q, (r.hom.app (.of ℂ ℂ) q).left = (e W).1 →
        truncate f N (q.1.1.comap Algebra.TensorProduct.includeRight) = W.1.1.toSubmodule ∧
        truncate f N (q.1.2.comap Algebra.TensorProduct.includeRight) = W.1.2.toSubmodule := by
  have := finite_truncation f N
  let n := finrank ℂ (Truncation f N)
  let B := finBasis ℂ (Truncation f N)
  let p : LocalRing f →ₗ[ℂ] Fin n → ℂ :=
    B.equivFun.toLinearMap ∘ₗ (toTruncation f N).toLinearMap
  have hp : Function.Surjective p := B.equivFun.surjective.comp (toTruncation_surjective f N)
  have hpN (x : LocalRing f) : p x = 0 ↔ x ∈ maximalIdeal f ^ N := by
    rw [← ker_toTruncation, RingHom.mem_ker]
    exact B.equivFun.map_eq_zero_iff
  obtain ⟨M, hM⟩ := NestedHilbert.exists_matrix_mul hp hpN
  obtain ⟨Z, i, r, hi, hr⟩ := NestedHilbert.exists_functor_iso hp hpN l (l + m)
  -- the coordinates of subspaces
  have hmem (U : Submodule ℂ (Truncation f N)) (w : Truncation f N) :
      B.equivFun w ∈ U.map B.equivFun.toLinearMap ↔ w ∈ U :=
    ⟨fun ⟨_, hw, h⟩ => B.equivFun.injective h ▸ hw, fun h => ⟨w, h, rfl⟩⟩
  have hT (c : ℕ) : ∃ T : Grassmannian ℂ (Truncation f N) c ≃ₜ Grassmannian ℂ (Fin n → ℂ) c,
      ∀ W, (T W).toSubmodule = W.toSubmodule.map B.equivFun.toLinearMap := by
    obtain ⟨e₁, h₁⟩ := Grassmannian.exists_homeomorph_projectors B c
    obtain ⟨e₂, h₂⟩ := Grassmannian.exists_homeomorph_projectors (Pi.basisFun ℂ (Fin n)) c
    refine ⟨e₁.trans e₂.symm, fun W => Submodule.ext fun x => ?_⟩
    obtain ⟨x, rfl⟩ := B.equivFun.surjective x
    have h := (h₂ (e₂.symm (e₁ W))).2.2 (B.equivFun x)
    rw [e₂.apply_symm_apply] at h
    exact (h.trans ((h₁ W).2.2 x).symm).trans (hmem _ x).symm
  obtain ⟨T₁, hT₁⟩ := hT l
  obtain ⟨T₂, hT₂⟩ := hT (l + m)
  let X : Over (Spec (.of ℂ)) := Over.mk (i ≫ Limits.pullback.fst _ _ ≫ toBase ℂ (Fin n) l)
  let j : X ⟶ pairScheme n l (l + m) := Over.homMk i rfl
  have : IsClosedImmersion j.left := hi
  have hX : IsProper X.hom := inferInstanceAs (IsProper (j.left ≫ (pairScheme n l (l + m)).hom))
  -- the ideals of a pair of subspaces
  have hq (W : nestedHilbertImage f l m N) :
      ∃ q : (NestedHilbert.functor ℂ (maximalIdeal f) N l (l + m)).obj (.of ℂ ℂ),
        image p q.1.1 = (T₁ W.1.1).toSubmodule ∧ image p q.1.2 = (T₂ W.1.2).toSubmodule := by
    have h := (mem_nestedHilbertImage_iff_isPair hN B.equivFun hM W.1).1 W.2
    rw [← hT₁, ← hT₂] at h
    obtain ⟨q, hq, h₁, h₂⟩ := h.exists_isFamily (grassmannianEquiv l (T₁ W.1.1)).2
      (grassmannianEquiv (l + m) (T₂ W.1.2)).2 hp hpN hM
    exact ⟨⟨q, hq⟩, h₁, h₂⟩
  choose q hq₁ hq₂ using hq
  have huniq (W) (q' : (NestedHilbert.functor ℂ (maximalIdeal f) N l (l + m)).obj (.of ℂ ℂ))
      (h₁ : image p q'.1.1 = (T₁ W.1.1).toSubmodule)
      (h₂ : image p q'.1.2 = (T₂ W.1.2).toSubmodule) : q' = q W :=
    Subtype.ext (q'.2.ext (q W).2 hp hpN (h₁.trans (hq₁ W).symm) (h₂.trans (hq₂ W).symm))
  -- the point of a pair of subspaces
  let e (W : nestedHilbertImage f l m N) : analyticPoints X :=
    ⟨(r.hom.app (.of ℂ ℂ) (q W)).left, Over.w (r.hom.app (.of ℂ ℂ) (q W))⟩
  have he (W) : FurtherTheory.AnalyticPoints.map j (e W) =
      pairAnalyticPoint (T₁ W.1.1, T₂ W.1.2) := by
    refine toHom_injective (hr (.of ℂ ℂ) (q W)
      ((pointsEquiv ℂ _ l ℂ).symm (grassmannianEquiv l (T₁ W.1.1)))
      ((pointsEquiv ℂ _ (l + m) ℂ).symm (grassmannianEquiv (l + m) (T₂ W.1.2))) ?_ ?_)
    · rw [Equiv.apply_symm_apply]
      exact (hq₁ W).symm
    · rw [Equiv.apply_symm_apply]
      exact (hq₂ W).symm
  have hemb : IsEmbedding e := (isClosedEmbedding_map j).isEmbedding.of_comp_iff.1 <| by
    rw [show FurtherTheory.AnalyticPoints.map j ∘ e = pairAnalyticPoint ∘ (T₁.prodCongr T₂) ∘
      Subtype.val from funext he]
    exact isEmbedding_pairAnalyticPoint.comp
      ((T₁.prodCongr T₂).isEmbedding.comp IsEmbedding.subtypeVal)
  have hsurj : Function.Surjective e := fun t => by
    let R := (r.app (.of ℂ ℂ)).toEquiv
    let t' : (algSpec (.of ℂ)).obj (.op (.of ℂ ℂ)) ⟶ X := Over.homMk t.1 t.2
    obtain ⟨h₁, h₂, h⟩ := (R.symm t').2.isPair hp hpN hM
    let W : Grassmannian ℂ (Truncation f N) l × Grassmannian ℂ (Truncation f N) (l + m) :=
      (T₁.symm ((grassmannianEquiv l).symm ⟨_, h₁⟩),
        T₂.symm ((grassmannianEquiv (l + m)).symm ⟨_, h₂⟩))
    have hW₁ : (T₁ W.1).toSubmodule = image p (R.symm t').1.1 :=
      congrArg Grassmannian.toSubmodule (T₁.apply_symm_apply _)
    have hW₂ : (T₂ W.2).toSubmodule = image p (R.symm t').1.2 :=
      congrArg Grassmannian.toSubmodule (T₂.apply_symm_apply _)
    have hW : W ∈ nestedHilbertImage f l m N := by
      rw [mem_nestedHilbertImage_iff_isPair hN B.equivFun hM, ← hT₁, ← hT₂, hW₁, hW₂]
      exact h
    refine ⟨⟨W, hW⟩, toHom_injective ?_⟩
    have := huniq ⟨W, hW⟩ (R.symm t') hW₁.symm hW₂.symm
    show (R (q ⟨W, hW⟩)).left = t'.left
    rw [← this, Equiv.apply_symm_apply]
  refine ⟨X, r, (Equiv.ofBijective e ⟨hemb.injective, hsurj⟩).toHomeomorphOfIsInducing
    hemb.isInducing, hX, fun W q' hq' => ?_⟩
  obtain rfl : q' = q W := (r.app (.of ℂ ℂ)).toEquiv.injective (Over.OverMorphism.ext hq')
  have htrunc {I : Ideal (ℂ ⊗[ℂ] LocalRing f)} {U : Submodule ℂ (Truncation f N)}
      (hI : LinearMap.ker (coordinates p ℂ) ≤ I.restrictScalars ℂ)
      (h𝔪 : maximalIdeal f ^ N ≤ I.comap Algebra.TensorProduct.includeRight)
      (hU : image p I = U.map B.equivFun.toLinearMap) :
      truncate f N (I.comap Algebra.TensorProduct.includeRight) = U := by
    ext v
    obtain ⟨x, rfl⟩ := toTruncation_surjective f N v
    have hx : coordinates p ℂ (1 ⊗ₜ x) = p x := funext fun s => by
      rw [NestedHilbert.coordinates_tmul, smul_eq_mul, mul_one]
    rw [toTruncation_mem_truncate_iff h𝔪, Ideal.mem_comap, ← hmem, ← hU]
    exact (NestedHilbert.coordinates_mem_image_iff hI (w := 1 ⊗ₜ x)).symm.trans (by rw [hx]; rfl)
  have h𝔪 := Ideal.map_le_iff_le_comap.1 (q W).2.2.2.1
  obtain ⟨h₁, h₂⟩ := (q W).2.ker_le hp hpN
  exact ⟨htrunc h₁ (h𝔪.trans (Ideal.comap_mono (q W).2.1)) ((hq₁ W).trans (hT₁ _)),
    htrunc h₂ h𝔪 ((hq₂ W).trans (hT₂ _))⟩

/-- **`nestedHilbertSpace f l m` is the space of complex points of the nested punctual Hilbert
scheme**, with the classical topology.  A scheme `X` proper over `ℂ` represents the functor of the
families of pairs of ideals `I ⊇ J` of `R` with `𝔪 I ⊆ J` and `𝔪^(l+m) ⊆ J`, of colengths `l` and
`l + m`, and the point of the space that is given by a pair of ideals is its complex point. -/
theorem exists_homeomorph_nestedHilbertSpace (f : convergentSeries) (l m : ℕ) :
    ∃ (X : Over (Spec (.of ℂ))) (r : NestedHilbert.functor ℂ (maximalIdeal f) (l + m) l (l + m) ≅
        (algSpec (.of ℂ)).rightOp ⋙ yoneda.obj X)
      (e : nestedHilbertSpace f l m ≃ₜ analyticPoints X), IsProper X.hom ∧
      ∀ W q, (r.hom.app (.of ℂ ℂ) q).left = (e W).1 →
        truncate f _ (q.1.1.comap Algebra.TensorProduct.includeRight) = W.1.1.toSubmodule ∧
        truncate f _ (q.1.2.comap Algebra.TensorProduct.includeRight) = W.1.2.toSubmodule :=
  exists_homeomorph_nestedHilbertImageSpace le_rfl

/-- **`nestedHilbertSpaceAt f l m N` is the space of complex points of the nested punctual Hilbert
scheme**, with the classical topology.  For `K = max N (l + m)` a scheme `X` proper over `ℂ`
represents the functor of the families of pairs of ideals `I ⊇ J` of `R` with `𝔪 I ⊆ J` and
`𝔪^K ⊆ J`, of colengths `l` and `l + m`, and the point of the space that is given by a pair of
ideals is its complex point. -/
theorem exists_homeomorph_nestedHilbertSpaceAt (f : convergentSeries) (l m N : ℕ) :
    ∃ (X : Over (Spec (.of ℂ)))
      (r : NestedHilbert.functor ℂ (maximalIdeal f) (max N (l + m)) l (l + m) ≅
        (algSpec (.of ℂ)).rightOp ⋙ yoneda.obj X)
      (e : nestedHilbertSpaceAt f l m N ≃ₜ analyticPoints X), IsProper X.hom ∧
      ∀ W q, (r.hom.app (.of ℂ ℂ) q).left = (e W).1 →
        truncate f _ (q.1.1.comap Algebra.TensorProduct.includeRight) = W.1.1.toSubmodule ∧
        truncate f _ (q.1.2.comap Algebra.TensorProduct.includeRight) = W.1.2.toSubmodule :=
  exists_homeomorph_nestedHilbertImageSpace (le_max_right _ _)

end PlaneCurve
