import Canon.Lemmas.LanglandsSatake.Exact.SectionSquare
import Canon.Lemmas.LanglandsSatake.Fibre.JetGroup
import Canon.Lemmas.LanglandsSatake.Fibre.JetPairs

/-!
# Cartesian squares of the action of the jets

Over the projection `(h, y) ↦ y` from the ambient over the jets, the action and the projection have
one cartesian upper row `(h, g, y) ↦ (g, y)`: with `(h, g, y) ↦ (h, g y)` it lies over the action,
with `(h, g, y) ↦ (h g, y)` over the projection.  Both maps followed by the action are
`(h, g, y) ↦ h g y`.

## Main results

* `SatakeTheory.MainEquivalence.isPullback_familyMap_projection`
* `SatakeTheory.MainEquivalence.exists_jetSquares`
-/

noncomputable section

universe u

open CategoryTheory Limits AlgebraicGeometry LanglandsStatement LanglandsSatake TensorProduct

namespace SatakeTheory.MainEquivalence

variable {k H : Type u} [Field k] [CommRing H] [HopfAlgebra k H]

/-- **The shear of the pairs of jets** takes the first jet to the product and keeps the second. -/
theorem exists_pairShear_includeRight (N : ℕ)
    {Δ : JetAlgebra k H (2 * N) →ₐ[k] JetAlgebra k H (2 * N) ⊗[k] JetAlgebra k H (2 * N)}
    (hΔ : ∀ a, ∀ n < 2 * N, Δ (JetAlgebra.coordinate a n) = PowerSeries.coeff n
      (jetSeriesProduct Algebra.TensorProduct.includeLeft Algebra.TensorProduct.includeRight
        (Coalgebra.comul (R := k) a))) :
    ∃ σ : (JetAlgebra k H (2 * N) ⊗[k] JetAlgebra k H (2 * N)) ≃ₐ[k]
        JetAlgebra k H (2 * N) ⊗[k] JetAlgebra k H (2 * N),
      σ.toAlgHom.comp Algebra.TensorProduct.includeLeft = Δ ∧
        σ.toAlgHom.comp Algebra.TensorProduct.includeRight =
          Algebra.TensorProduct.includeRight := by
  let A := JetAlgebra k H (2 * N)
  obtain ⟨α, hα⟩ := exists_shear_inverse N (C := A ⊗[k] A) Algebra.TensorProduct.includeLeft
    Algebra.TensorProduct.includeRight Δ hΔ
  have h (β : A →ₐ[k] A ⊗[k] A) : ∃ s : A ⊗[k] A →ₐ[k] A ⊗[k] A,
      s.comp Algebra.TensorProduct.includeLeft = β ∧
        s.comp Algebra.TensorProduct.includeRight = Algebra.TensorProduct.includeRight :=
    ⟨Algebra.TensorProduct.lift β Algebra.TensorProduct.includeRight fun _ _ =>
      Commute.all (S := A ⊗[k] A) _ _, AlgHom.ext fun x => by simp, AlgHom.ext fun x => by simp⟩
  obtain ⟨s, hs, hs'⟩ := h Δ
  obtain ⟨t, ht, ht'⟩ := h α
  obtain ⟨h₁, h₂⟩ := hα s t hs hs' ht ht'
  refine ⟨AlgEquiv.ofAlgHom s t (Algebra.TensorProduct.ext ?_ ?_)
    (Algebra.TensorProduct.ext ?_ ?_), hs, hs'⟩
  · rw [AlgHom.comp_assoc, ht, h₂]
    rfl
  · exact AlgHom.ext fun x => (congrArg s (DFunLike.congr_fun ht' x)).trans
      (DFunLike.congr_fun hs' x)
  · rw [AlgHom.comp_assoc, hs, h₁]
    rfl
  · exact AlgHom.ext fun x => (congrArg t (DFunLike.congr_fun hs' x)).trans
      (DFunLike.congr_fun ht' x)

variable (ρ : MatrixRealisation k H) (N : ℕ) {A C : Type u} [CommRing A] [Algebra k A]
  [CommRing C] [Algebra k C] {φ φ' : A →ₐ[k] C}
  (h : IsPullback (Spec.map (CommRingCat.ofHom φ.toRingHom))
    (Spec.map (CommRingCat.ofHom φ'.toRingHom)) (Spec.map (CommRingCat.ofHom (algebraMap k A)))
      (Spec.map (CommRingCat.ofHom (algebraMap k A))))

include h in
/-- **Squares over the projection.** Let `C` parametrise pairs of points of `A`.  A map over the
first points and one over the second form a cartesian square over the projection as soon as they
form a square. -/
theorem isPullback_familyMap_projection
    {D D' : ∀ j, Matrix (ρ.Slots j N) (ρ.Slots j N) C} (hD : ∀ j, ∃ E, D j * E = 1)
    (hD' : ∀ j, ∃ E, D' j * E = 1) (v : familySource ρ A N ⟶ ρ.latticeAmbient N k)
    (hv : familyMap ρ N φ D hD ≫ ρ.ambientProjection N A = familyMap ρ N φ' D' hD' ≫ v) :
    IsPullback (familyMap ρ N φ D hD).left (familyMap ρ N φ' D' hD').left
      (ρ.ambientProjection N A).left v.left := by
  refine IsPullback.of_right ?_ (congrArg Over.Hom.left hv)
    (isPullback_ambientProjection ρ N A).flip
  rw [familyMap_parameter, Over.w v]
  exact (isPullback_familyMap ρ N φ' D' hD').flip.paste_horiz h

/-- The squares of the action and of the projection, for any algebra `C` of pairs of jets with the
shear. -/
theorem exists_jetSquares_of {l r : JetAlgebra k H (2 * N) →ₐ[k] C}
    (h : IsPullback (Spec.map (CommRingCat.ofHom l.toRingHom))
      (Spec.map (CommRingCat.ofHom r.toRingHom))
        (Spec.map (CommRingCat.ofHom (algebraMap k (JetAlgebra k H (2 * N)))))
          (Spec.map (CommRingCat.ofHom (algebraMap k (JetAlgebra k H (2 * N))))))
    {σ : C ≃ₐ[k] C} (hσ : ∀ a, ∀ n < 2 * N, σ (l (JetAlgebra.coordinate a n)) =
      PowerSeries.coeff n (jetSeriesProduct l r (Coalgebra.comul (R := k) a)))
    (hσ' : σ.toAlgHom.comp r = r) :
    ∃ (f a p : familySource ρ C N ⟶ familySource ρ (JetAlgebra k H (2 * N)) N),
      IsPullback a.left f.left (ρ.ambientProjection N (JetAlgebra k H (2 * N))).left
          (ρ.ambientAction N).left ∧
        IsPullback p.left f.left (ρ.ambientProjection N (JetAlgebra k H (2 * N))).left
          (ρ.ambientProjection N (JetAlgebra k H (2 * N))).left ∧
        a ≫ ρ.ambientAction N = p ≫ ρ.ambientAction N := by
  let Δ := σ.toAlgHom.comp l
  have hr (j) : ∃ E, (ρ.jetMatrix j N).map r * E = 1 := by
    obtain ⟨E, hE⟩ := ρ.jetMatrix_rightInverse j N
    exact ⟨E.map r, by rw [← Matrix.map_mul, hE, Matrix.map_one _ (map_zero _) (map_one _)]⟩
  have h1 (j) : ∃ E, (1 : Matrix (ρ.Slots j N) (ρ.Slots j N) C) * E = 1 := ⟨1, one_mul 1⟩
  have hΔ (j) : (ρ.jetMatrix j N).map Δ = (ρ.jetMatrix j N).map r * (ρ.jetMatrix j N).map l :=
    jetMatrix_map_product ρ N l r Δ hσ j
  have hl (j) : ∃ E, (ρ.jetMatrix j N).map r * (ρ.jetMatrix j N).map l * E = 1 := by
    obtain ⟨E, hE⟩ := ρ.jetMatrix_rightInverse j N
    exact ⟨E.map Δ, by
      rw [← hΔ, ← Matrix.map_mul, hE, Matrix.map_one _ (map_zero _) (map_one _)]⟩
  refine ⟨familyMap ρ N r (fun _ => 1) h1, familyMap ρ N l (fun j => (ρ.jetMatrix j N).map r) hr,
    familyMap ρ N Δ (fun _ => 1) h1, isPullback_familyMap_projection ρ N h hr h1 _ ?_,
    isPullback_familyMap_projection ρ N ?_ h1 h1 _ ?_, ?_⟩
  · exact (familyJetMap_ambientProjection ρ N hr).trans
      (familyJetMap_ambientAction ρ N h1 hr fun j => one_mul _).symm
  · have : IsIso (CommRingCat.ofHom σ.toAlgHom.toRingHom) :=
      σ.toRingEquiv.toCommRingCatIso.isIso_hom
    refine h.of_iso (asIso (Spec.map (CommRingCat.ofHom σ.toAlgHom.toRingHom))).symm (Iso.refl _)
      (Iso.refl _) (Iso.refl _) ?_ ?_ (by simp) (by simp)
    · rw [Iso.refl_hom, Category.comp_id, Iso.symm_hom, asIso_inv, IsIso.eq_inv_comp,
        ← Spec.map_comp]
      rfl
    · rw [Iso.refl_hom, Category.comp_id, Iso.symm_hom, asIso_inv, IsIso.eq_inv_comp,
        ← Spec.map_comp]
      exact congrArg (fun f => Spec.map (CommRingCat.ofHom f.toRingHom)) hσ'
  · exact (familyJetMap_ambientProjection ρ N h1).trans (familyJetMap_ambientProjection ρ N h1).symm
  · exact (familyJetMap_ambientAction ρ N hr hl fun j => rfl).trans
      (familyJetMap_ambientAction ρ N h1 hl fun j => (one_mul _).trans (hΔ j)).symm

/-- **The squares of the action and of the projection of the jets** over the projection, with one
composite with the action. -/
theorem exists_jetSquares :
    ∃ (f a p : familySource ρ (JetAlgebra k H (2 * N) ⊗[k] JetAlgebra k H (2 * N)) N ⟶
        familySource ρ (JetAlgebra k H (2 * N)) N),
      IsPullback a.left f.left (ρ.ambientProjection N (JetAlgebra k H (2 * N))).left
          (ρ.ambientAction N).left ∧
        IsPullback p.left f.left (ρ.ambientProjection N (JetAlgebra k H (2 * N))).left
          (ρ.ambientProjection N (JetAlgebra k H (2 * N))).left ∧
        a ≫ ρ.ambientAction N = p ≫ ρ.ambientAction N := by
  obtain ⟨Δ, hΔ⟩ := exists_jet_product
    (C := JetAlgebra k H (2 * N) ⊗[k] JetAlgebra k H (2 * N))
    Algebra.TensorProduct.includeLeft Algebra.TensorProduct.includeRight
  obtain ⟨σ, hσ, hσ'⟩ := exists_pairShear_includeRight N hΔ
  exact exists_jetSquares_of (C := JetAlgebra k H (2 * N) ⊗[k] JetAlgebra k H (2 * N)) ρ N
    (l := Algebra.TensorProduct.includeLeft) (isPullback_SpecMap_of_isPushout _ _ _ _
      (CommRingCat.isPushout_tensorProduct k _ _))
    (fun a n hn => (DFunLike.congr_fun hσ _).trans (hΔ a n hn)) hσ'

end SatakeTheory.MainEquivalence

end
