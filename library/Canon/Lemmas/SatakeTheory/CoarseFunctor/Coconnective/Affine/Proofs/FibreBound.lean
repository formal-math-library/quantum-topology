import Canon.Lemmas.LanglandsTheory.PushAmplitude.Proofs.CodimCharts
import Canon.Lemmas.LanglandsTheory.UnitAssociative.Proofs.SliceDGPoints
import Canon.Lemmas.SatakeTheory.Existence.Values.Proofs.CrystalWindow

/-!
# Chart bounds pass to inverse images along maps with fibres of bounded dimension

Let `T : Z ⟶ Y` be a map of prestacks in groupoids with fibres of dimension at most `r`: a point
of `Z` over a domain of finite type with finite rational fibres has dimension at most that of any
point of `Y` of finite type under which its generic point lies, plus `r`.  If `Y` has algebras of
isomorphisms, a crystal on `Y` that vanishes above `s - d` at the smooth quasi-finite charts of
dimension `d` has an inverse image that vanishes above `s + r - d` at those of `Z`.

## Main results

* `SatakeTheory.HasChartBound.pullback_of_dimension`
-/

universe u

open CategoryTheory Simplicial Opposite SSet DerivedGeometry InfinityCat LanglandsStatement
  LanglandsTheory
open DerivedGeometry.ClassicalPrestack (classicalPointAt deRhamMap dmodPullback)

noncomputable section

namespace SatakeTheory

variable {k : Type u} [Field k] [CharZero k] [IsAlgClosed k] {Z Y : ClassicalPrestack k}

omit [CharZero k] [IsAlgClosed k] in
/-- An extension of the image of a point is the image of an extension. -/
theorem exists_hom_map (T : Z.toBasedCategory ⥤ᵇ Y.toBasedCategory) {z : Z.obj} {y : Y.obj}
    (ψ : T.obj z ⟶ y) :
    ∃ (z' : Z.obj) (χ : z ⟶ z') (e : Y.p.obj y ≅ Z.p.obj z'), Nonempty (y ⟶ T.obj z') ∧
      Z.p.map χ = eqToHom (T.w_obj z).symm ≫ Y.p.map ψ ≫ e.hom := by
  obtain ⟨z', χ, e, hχ⟩ := exists_pushforward z (eqToHom (T.w_obj z).symm ≫ Y.p.map ψ)
  have hχ' : Z.p.map χ = eqToHom (T.w_obj z).symm ≫ Y.p.map ψ ≫ e.inv := by
    rw [← Category.assoc, ← hχ, Category.assoc, e.hom_inv_id, Category.comp_id]
  refine ⟨z', χ, e.symm, ?_, hχ'⟩
  obtain ⟨ω, -, -⟩ := Y.existsUnique_factor ψ (T.map χ) (e.inv ≫ eqToHom (T.w_obj z').symm) (by
    have h := Functor.congr_hom T.w χ
    change Y.p.map (T.map χ) = _ at h
    rw [h, hχ']
    simp)
  exact ⟨ω⟩

/-- **Chart bounds pass to inverse images along maps with fibres of dimension at most `r`.** -/
theorem HasChartBound.pullback_of_dimension (hY : HasIsomorphismAlgebras Y)
    {T : Z.toBasedCategory ⥤ᵇ Y.toBasedCategory} {r : ℕ}
    (hdim : ∀ (a z : Z.obj) (φ : a ⟶ z) (b : Y.obj), IsDomain (Z.p.obj a) →
      Algebra.FiniteType k (Z.p.obj a) → HasFiniteRationalFibres Z a → IsField (Z.p.obj z) →
        Function.Injective (Z.p.map φ).hom → IsDomain (Y.p.obj b) →
          Algebra.FiniteType k (Y.p.obj b) → Nonempty (b ⟶ T.obj z) →
            ringKrullDim (Z.p.obj a) ≤ ringKrullDim (Y.p.obj b) + r)
    {s : ℤ} {K : (Prestack.QCoh Y.deRham : SSet.{u + 1}) _⦋0⦌} (hK : HasChartBound Y s K) :
    HasChartBound Z (s + r) ((dmodPullback T).app _ K) := by
  intro d z hz n hn
  refine valueVanishes_of_models _ (s + r) (fun a hd hft hfin e he R hR y hy φ hφ n hn => ?_) hz hn
  have hv : Prestack.valueTuple Z.deRham ((dmodPullback T).app _ K) y = Prestack.valueTuple Y.deRham
    K ((Prestack.dgPointsMap (deRhamMap T)).app _ y) := Prestack.valueTuple_pullback _ _ _
  rw [hv]
  have hcl := classicalPointAt_dgPointsMap T y
  have hy₁ := (algebra_dgPointsMap (deRhamMap T) y).trans hy
  have hfield := isField_classicalPointAt hR hy
  let x := T.obj (classicalPointAt y)
  let _ : Field (Y.p.obj x) := ((T.w_obj (classicalPointAt y)).symm ▸ hfield : IsField _).toField
  have : Algebra.FiniteType k (Y.p.obj (T.obj a)) := (T.w_obj a).symm ▸ hft
  obtain ⟨L', _, _, g, hL'⟩ := exists_extension_forall hY (Z := ∅)
    (Q := fun y' => ∀ R', (Prestack.dgPoints.algebra Y.deRham).app _ y' = algebraVertex R' →
      IsFieldAlgebra R' → (∃ (z' : Z.obj) (φ' : a ⟶ z'), IsField (Z.p.obj z') ∧
        Function.Injective (Z.p.map φ').hom ∧ Nonempty (classicalPointAt y' ⟶ T.obj z')) →
          ∀ i, ((Prestack.valueTuple Y.deRham K y').obj i).toDGModule.HomologyVanishes n)
    (fun b _ _ hbfin _ L _ _ γ hγ y' φ' ι h R' hy' hR' ⟨z', φ'', hz', hinj, ⟨ω⟩⟩ => by
      have : IsNoetherianRing (Y.p.obj b) := Algebra.FiniteType.isNoetherianRing k _
      obtain ⟨d', hd'⟩ := Algebra.FiniteType.exists_natCast_eq_ringKrullDim k (A := Y.p.obj b)
      have hle := hdim a z' φ'' b hd hft hfin hz' hinj inferInstance inferInstance ⟨φ' ≫ ω⟩
      rw [he, hd'] at hle
      have hle' : e ≤ d' + r := by exact_mod_cast hle
      refine forall_homologyVanishes_of_model K s hK hbfin hd' hR' hy' φ' ?_ (by omega)
      have : Nontrivial (Y.p.obj (classicalPointAt y')) :=
        (isField_classicalPointAt hR' hy').nontrivial
      rw [h]
      exact ι.hom.toRingHom.injective.comp hγ)
    (T.obj a) (fun c hc => hc.elim) _ (Y.p.map (T.map φ)).hom
  obtain ⟨S, ε, y', -, e, -, ψ, -, hobj, -, hS, hy', -, hψ, -⟩ :=
    exists_common_fieldExtension hy₁ hy₁ (eqToHom hcl) (eqToHom hcl) L' g g
  refine (forall_homologyVanishes_iff_of_fieldEdge K e hy₁ hy' hR hS n).2
    (hL' y' (T.map φ ≫ ψ) (ε.hom ≫ eqToHom hobj) ?_ _ hy' hS ?_)
  · rw [Y.p.map_comp, hψ]
    rfl
  · obtain ⟨z', χ, i, hω, hχ⟩ := exists_hom_map T ψ
    have hz' : IsField (Z.p.obj z') :=
      (CommAlgCat.algEquivOfIso i).symm.toMulEquiv.isField (isField_classicalPointAt hS hy')
    refine ⟨z', φ ≫ χ, hz', ?_, hω⟩
    let _ : Field (Z.p.obj (classicalPointAt y)) := hfield.toField
    have : Nontrivial (Z.p.obj z') := hz'.nontrivial
    rw [Z.p.map_comp]
    exact (Z.p.map χ).hom.toRingHom.injective.comp hφ

end SatakeTheory

end
