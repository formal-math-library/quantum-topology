import Canon.Lemmas.ClassicalLanglands.BunG.Isom.Chart
import Canon.Lemmas.ClassicalLanglands.DetCohomology.Multiplicative.Curve
import Canon.Lemmas.MainEquivalence.Reduction.SmoothBundle

/-!
# Torsors under an etale group

Maps of torsors under an etale group lift uniquely along thickenings. So a bundle under an etale
group over a smooth algebra is smooth over the stack of bundles.

## Main results

* `HopfAlgebra.AffineTorsor.Hom.eq_of_lift_eq`: lifts of maps of torsors are unique.
* `ClassicalLanglands.BunG.TwoChartTorsor.hasThickeningLifts_of_formallyUnramified`: families lift.
* `SatakeTheory.MainEquivalence.hasInfinitesimalLifting_of_formallyUnramified`: bundles lift.
-/

noncomputable section

universe u

open CategoryTheory AlgebraicGeometry HopfAlgebra TensorProduct
open ClassicalLanglands ClassicalLanglands.BunG.TwoChartTorsor
open ClassicalLanglands.Picard (TwoChartCurve)
open LanglandsSpectral (exists_hom_lift_of_smooth)
open SatakeTheory.CoarseFunctor.Presentation (restriction)

/-- A torsor under an unramified group is unramified. -/
theorem RightComodule.IsAlgebraCoaction.IsTorsor.formallyUnramified {k H R A : Type*} [CommRing k]
    [CommRing H] [HopfAlgebra k H] [CommRing R] [Algebra k R] [CommRing A] [Algebra k A]
    [Algebra R A] [IsScalarTower k R A] {P : RightComodule k H A} {hP : P.IsAlgebraCoaction}
    (h : hP.IsTorsor R) [Algebra.FormallyUnramified k H] : Algebra.FormallyUnramified R A :=
  have := h.faithfullyFlat
  have : Algebra.FormallyUnramified A (A ⊗[R] A) := .of_equiv h.relShearEquiv.symm
  .of_formallyUnramified_tensorProduct_of_faithfullyFlat A

namespace HopfAlgebra.AffineTorsor

variable {k H B B' B₀ : Type u} [Field k] [CommRing H] [HopfAlgebra k H]
  [Algebra.FormallyUnramified k H] [CommRing B] [Algebra k B] [CommRing B'] [Algebra k B']
  [CommRing B₀] [Algebra k B₀]

/-- The algebra of isomorphisms of two torsors under an unramified group is unramified. -/
theorem formallyUnramified_isom (P Q : AffineTorsor k H B) :
    Algebra.FormallyUnramified B (isom P Q) :=
  have := P.isTorsor.faithfullyFlat
  have := Q.isTorsor.formallyUnramified
  have : Algebra.FormallyUnramified P.A (P.A ⊗[B] isom P Q) :=
    .of_equiv (P.isTorsor.isomTrivialization Q.isTorsor).symm
  .of_formallyUnramified_tensorProduct_of_faithfullyFlat P.A

/-- **Maps of torsors under an unramified group have at most one lift** along a thickening. -/
theorem Hom.eq_of_lift_eq {χ : B →ₐ[k] B'} {π : B' →ₐ[k] B₀}
    (hπ : IsNilpotent (RingHom.ker π.toRingHom)) {U : AffineTorsor k H B} {T : AffineTorsor k H B'}
    {T₀ : AffineTorsor k H B₀} (r : Hom π T T₀) {a a' : Hom χ U T}
    (h : r.toAlgHom.comp a.toAlgHom = r.toAlgHom.comp a'.toAlgHom) : a = a' := by
  obtain ⟨φ, hφ, -⟩ := existsUnique_point a a
  obtain ⟨φ', hφ', -⟩ := existsUnique_point a a'
  have := formallyUnramified_isom U U
  let _ : Algebra B B' := χ.toRingHom.toAlgebra
  let g : isom U U →ₐ[B] B' := { φ.toRingHom with commutes' := point_algebraMap a a hφ }
  let g' : isom U U →ₐ[B] B' := { φ'.toRingHom with commutes' := point_algebraMap a a' hφ' }
  have h₁ (b : isom U U) : π (φ b) = π (φ' b) := injective_algebraMap T₀ <|
    (point_comp hφ r (f' := π.comp χ) (g := r.comp a fun _ ↦ rfl) (g' := r.comp a fun _ ↦ rfl)
      rfl rfl b).trans (point_comp hφ' r (g := r.comp a fun _ ↦ rfl)
        (g' := r.comp a fun _ ↦ rfl) rfl h b).symm
  have h₂ : g = g' := Algebra.FormallyUnramified.ext' π.toRingHom hπ g g' h₁
  refine eq_of_point_eq (h := a) fun b ↦ ?_
  rw [← hφ, ← hφ']
  exact congrArg _ (DFunLike.congr_fun h₂ b)

end HopfAlgebra.AffineTorsor

variable {k H : Type u} [Field k] [CommRing H] [HopfAlgebra k H] [Algebra.Smooth k H]
  [Algebra.FormallyUnramified k H]

/-- **Families under an etale group lift along thickenings** if their algebra does. -/
theorem ClassicalLanglands.BunG.TwoChartTorsor.hasThickeningLifts_of_formallyUnramified
    {C : TwoChartCurve k} {R : Type u} [CommRing R] [Algebra k R] [Algebra.FormallySmooth k R]
    (T : TwoChartTorsor H C R) : T.HasThickeningLifts := by
  intro B B₀ _ _ _ _ p hp hsq E E₀ q φ₀ f
  let φ : R →ₐ[k] B := Algebra.FormallySmooth.liftOfSurjective φ₀ p hp ⟨2, hsq⟩
  have hφ : p.comp φ = φ₀ := Algebra.FormallySmooth.comp_liftOfSurjective φ₀ p hp ⟨2, hsq⟩
  have hs (A : Type u) [CommRing A] [Algebra k A] := surjective_map_id hp A
  have hn (A : Type u) [CommRing A] [Algebra k A] :
      IsNilpotent (RingHom.ker (Algebra.TensorProduct.map p (AlgHom.id k A)).toRingHom) :=
    ⟨2, ker_map_id_sq hp hsq A⟩
  have hχ (A : Type u) [CommRing A] [Algebra k A] (b : R ⊗[k] A) :
      Algebra.TensorProduct.map φ₀ (AlgHom.id k A) b = Algebra.TensorProduct.map p (AlgHom.id k A)
        (Algebra.TensorProduct.map φ (AlgHom.id k A) b) := by
    rw [← AlgHom.comp_apply, ← Algebra.TensorProduct.map_comp, hφ, AlgHom.comp_id]
  obtain ⟨F₀, h₀⟩ := exists_hom_lift_of_smooth q.hom₀ (hs _) (hn _) (hχ _) f.hom₀
  obtain ⟨F₁, h₁⟩ := exists_hom_lift_of_smooth q.hom₁ (hs _) (hn _) (hχ _) f.hom₁
  obtain ⟨F, h⟩ := exists_hom_lift_of_smooth q.homOverlap (hs _) (hn _) (hχ _) f.homOverlap
  have c₀ : F.toAlgHom.comp T.ι₀.toAlgHom = E.ι₀.toAlgHom.comp F₀.toAlgHom := by
    let χ := (Algebra.TensorProduct.map φ (AlgHom.id k C.A)).comp ((C.res₀ R).restrictScalars k)
    refine congrArg AffineTorsor.Hom.toAlgHom (AffineTorsor.Hom.eq_of_lift_eq (hn _) q.homOverlap
      (a := F.comp T.ι₀ (χ := χ) fun _ ↦ rfl) (a' := E.ι₀.comp F₀ fun b ↦ map_res C.i₀ φ b)
      (AlgHom.ext fun a ↦ ?_))
    exact (h _).trans ((DFunLike.congr_fun f.comm₀ a).trans
      ((congrArg E₀.ι₀.toAlgHom (h₀ a)).symm.trans (DFunLike.congr_fun q.comm₀ _).symm))
  have c₁ : F.toAlgHom.comp T.ι₁.toAlgHom = E.ι₁.toAlgHom.comp F₁.toAlgHom := by
    let χ := (Algebra.TensorProduct.map φ (AlgHom.id k C.A)).comp ((C.res₁ R).restrictScalars k)
    refine congrArg AffineTorsor.Hom.toAlgHom (AffineTorsor.Hom.eq_of_lift_eq (hn _) q.homOverlap
      (a := F.comp T.ι₁ (χ := χ) fun _ ↦ rfl) (a' := E.ι₁.comp F₁ fun b ↦ map_res C.i₁ φ b)
      (AlgHom.ext fun a ↦ ?_))
    exact (h _).trans ((DFunLike.congr_fun f.comm₁ a).trans
      ((congrArg E₀.ι₁.toAlgHom (h₁ a)).symm.trans (DFunLike.congr_fun q.comm₁ _).symm))
  exact ⟨φ, ⟨F₀.toAlgHom, F₁.toAlgHom, F.toAlgHom, F₀.map_algebraMap, F₁.map_algebraMap,
    F.map_algebraMap, F₀.isEquivariant, F₁.isEquivariant, F.isEquivariant, c₀, c₁⟩, hφ,
    Prod.ext (AlgHom.ext h₀) (Prod.ext (AlgHom.ext h₁) (AlgHom.ext h))⟩

/-- **Bundles under an etale group over smooth algebras are smooth** over the stack of bundles. -/
theorem SatakeTheory.MainEquivalence.hasInfinitesimalLifting_of_formallyUnramified [IsAlgClosed k]
    {X : Over (Spec (CommRingCat.of k))} [IsSmoothProjectiveCurve X.hom]
    (b : BunPoint X ((Spec (.of H)).asOver (Spec (.of k)))) [Algebra.FormallySmooth k b.algebra] :
    (bunStack X ((Spec (.of H)).asOver (Spec (.of k)))).HasInfinitesimalLifting b := by
  obtain ⟨C⟩ := DetCohomology.nonempty_twoChartCover X.hom
  exact (restriction C b).hasInfinitesimalLifting_iff.2
    (hasThickeningLifts_of_formallyUnramified _)

end
