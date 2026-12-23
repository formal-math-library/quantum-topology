import Canon.Lemmas.LanglandsTheory.CurveLine.CrystalConnection
import Canon.Lemmas.LanglandsTheory.CurveLine.CrystalPointMap
import Canon.Lemmas.SatakeTheory.Values.Proofs.StandardPoints
import Canon.Lemmas.SatakeTheory.Values.ResolvedReduction

/-!
# Bounds at charts along maps of prestacks

A crystal has no homology above `s - d` at the smooth quasi-finite charts of dimension `d` as soon
as pullbacks of it have this property, if each point over a domain of finite type with finite
rational fibres either sees no values of the crystal or lifts, after an extension of the domain of
the same dimension, to the source of one of the pullbacks.  Conversely pullback along a map that
keeps finite rational fibres keeps the bound.  For the bound of coconnective crystals these are the
two steps from a smooth ambient variety to a closed subvariety and from there to a prestack.

## Main results

* `SatakeTheory.valueVanishes_pullback`: bounds pass to pullbacks;
* `SatakeTheory.valueVanishes_of_lifts`: bounds are seen after pullback.
-/

universe u

open CategoryTheory Simplicial Opposite SSet InfinityCat CommDGAlgCat DerivedGeometry
  DerivedGeometry.Prestack LanglandsStatement LanglandsTheory LanglandsTheory.CrystalPoint

noncomputable section

namespace SatakeTheory

variable {k : Type u} [Field k] [CharZero k] {P' P : ClassicalPrestack k}
  (Φ : P'.toBasedCategory ⥤ᵇ P.toBasedCategory)

/-- **Bounds at charts pass to pullbacks** along maps that keep finite rational fibres. -/
theorem valueVanishes_pullback [IsAlgClosed k]
    (hΦ : ∀ a : P'.obj, HasFiniteRationalFibres P' a → HasFiniteRationalFibres P (Φ.obj a))
    {F : (Prestack.QCoh P.deRham : SSet.{u + 1}) _⦋0⦌} {d : ℕ} {n : ℤ}
    (hF : ∀ z, IsSmoothQuasiFiniteChart P d z → ValueVanishes P F z n)
    {z : (Prestack.dgPoints P'.deRham : SSet.{u + 1}) _⦋0⦌} (hz : IsSmoothQuasiFiniteChart P' d z) :
    ValueVanishes P' ((underlyingPullback (ClassicalPrestack.deRhamMap Φ)).app _ F) z n := by
  obtain ⟨w, -, hs, hd, hfin, hdim, hv⟩ := exists_point_of_chart hz
  refine hv _ n (homologyVanishes_pullback_deRhamMap Φ ?_)
  have hs' : Algebra.Smooth k ((mapPoints Φ).obj w).alg := hs
  have hd' : IsDomain ((mapPoints Φ).obj w).alg := hd
  have h := hF _ (isSmoothQuasiFiniteChart_dgPoint (z := (mapPoints Φ).obj w) (hΦ _ hfin) hdim)
  unfold ValueVanishes at h
  rwa [tupleOf_sectionValue] at h

/-- Vanishing of homology is the same at both ends of an arrow of points over fields. -/
theorem forall_homologyVanishes_iff_of_fieldArrow
    (F : (Prestack.QCoh P.deRham : SSet.{u + 1}) _⦋0⦌) {z w : CrystalPoint P} (f : z ⟶ w)
    (hz : IsField z.alg) (hw : IsField w.alg) (n : ℤ) :
    (∀ i, ((valueTuple P.deRham F (dgPoint z)).obj i).toDGModule.HomologyVanishes n) ↔
      ∀ i, ((valueTuple P.deRham F (dgPoint w)).obj i).toDGModule.HomologyVanishes n :=
  let _ : Field z.alg := hz.toField
  let _ : Field w.alg := hw.toField
  forall_homologyVanishes_iff_of_fieldEdge F ((nerve.edgeMk f).map (toDgPoints P))
    (algebra_dgPoint z) (algebra_dgPoint w) (isFieldAlgebra_resolvedAlgebra z.alg)
    (isFieldAlgebra_resolvedAlgebra w.alg) n

/-- **A point over a field is seen after pullback**: where a domain under it lifts, after an
extension, to the source of a pullback, so does the point. -/
theorem exists_fieldPoint_of_lift (F : (Prestack.QCoh P.deRham : SSet.{u + 1}) _⦋0⦌) {a : P.obj}
    {v : CrystalPoint P} (hv : IsField v.alg) (φ : a ⟶ v.pt)
    (hφ : Function.Injective (P.p.map φ).hom) {a' : P'.obj} [IsDomain (P'.p.obj a')]
    (m : a ⟶ Φ.obj a') (hm : Function.Injective (P.p.map m).hom) :
    ∃ (w : CrystalPoint P') (ψ : a' ⟶ w.pt), IsField w.alg ∧
      Function.Injective (P'.p.map ψ).hom ∧
      ∀ n, (∀ i, ((valueTuple P'.deRham ((underlyingPullback
          (ClassicalPrestack.deRhamMap Φ)).app _ F) (dgPoint w)).obj
            i).toDGModule.HomologyVanishes n) →
        ∀ i, ((valueTuple P.deRham F (dgPoint v)).obj i).toDGModule.HomologyVanishes n := by
  let _ : Field v.alg := hv.toField
  let ρ := resolvedReductionOfReduced (k := k) v.alg
  let ι := IsScalarTower.toAlgHom k (P'.p.obj a') (FractionRing (P'.p.obj a'))
  have hι : Function.Injective ι := IsFractionRing.injective _ _
  let γ : P.p.obj a ⟶ v.alg := P.p.map φ ≫ eqToHom v.p_pt ≫ ρ.hom
  let δ : P.p.obj a ⟶ P'.p.obj a' := P.p.map m ≫ eqToHom (Φ.w_obj a')
  obtain ⟨N, _, _, g, h, hgh⟩ := exists_extension_pair γ.hom (ι.comp δ.hom)
    ((CommAlgCat.algEquivOfIso (eqToIso v.p_pt ≪≫ ρ)).injective.comp hφ)
    (hι.comp ((CommAlgCat.algEquivOfIso (eqToIso (Φ.w_obj a'))).injective.comp hm))
  let σ := resolvedReductionOfReduced (CommAlgCat.of k N)
  let f : P'.p.obj a' ⟶ (resolvedReduction k).obj (CommAlgCat.of k N) :=
    CommAlgCat.ofHom (h.comp ι) ≫ σ.inv
  obtain ⟨b', ψ, hψ⟩ := P'.exists_lift a' f
  have hb' : P'.p.obj b' = (resolvedReduction k).obj (CommAlgCat.of k N) :=
    IsHomLift.codomain_eq P'.p f ψ
  have hψ' : P'.p.map ψ = f ≫ eqToHom hb'.symm := by simpa using IsHomLift.fac' P'.p f ψ
  let w' : CrystalPoint P' := ⟨CommAlgCat.of k N, b', hb'⟩
  have hN : IsField (CommAlgCat.of k N) := Field.toIsField N
  refine ⟨w', ψ, hN, ?_, fun j key => ?_⟩
  · rw [hψ']
    exact (CommAlgCat.algEquivOfIso (σ.symm ≪≫ eqToIso hb'.symm)).injective.comp
      (h.toRingHom.injective.comp hι)
  rw [valueTuple_pullback_deRhamMap] at key
  let g' : v.alg ⟶ CommAlgCat.of k N := CommAlgCat.ofHom g
  obtain ⟨b, τ, hb, hτ⟩ := v.exists_pushforward g'
  have hg : γ ≫ g' = δ ≫ CommAlgCat.ofHom (h.comp ι) := CommAlgCat.hom_ext hgh
  have hg' : (resolvedReduction k).map g' = ρ.hom ≫ g' ≫ σ.inv := by
    rw [← Category.assoc, Iso.eq_comp_inv]
    exact resolvedReduction_map_comp g'
  have hΦψ : P.p.map (Φ.map ψ) = eqToHom (Φ.w_obj a') ≫ P'.p.map ψ ≫ eqToHom (Φ.w_obj b').symm :=
    CategoryTheory.Functor.congr_hom Φ.w ψ
  obtain ⟨χ, ⟨hχ, -⟩, -⟩ := P.existsUnique_factor (m ≫ Φ.map ψ) (φ ≫ τ)
    (eqToHom (((Φ.w_obj b').trans hb').trans hb.symm)) (by
      have := congrArg (· ≫ σ.inv ≫ eqToHom hb.symm) hg
      simp only [γ, δ, Category.assoc] at this
      rw [P.p.map_comp, P.p.map_comp φ, hτ, hΦψ, hψ', hg']
      simp only [f, Category.assoc, eqToHom_trans]
      exact this.symm)
  let v₁ : CrystalPoint P := ⟨CommAlgCat.of k N, b, hb⟩
  let τ' : v ⟶ v₁ := ⟨g', τ, hτ⟩
  have hid : eqToHom (((Φ.w_obj b').trans hb').trans hb.symm) = eqToHom ((Φ.w_obj b').trans hb') ≫
      (resolvedReduction k).map (𝟙 (CommAlgCat.of k N)) ≫ eqToHom hb.symm := by
    rw [CategoryTheory.Functor.map_id, Category.id_comp, eqToHom_trans]
  let χ' : (mapPoints Φ).obj w' ⟶ v₁ := ⟨𝟙 (CommAlgCat.of k N), χ, hχ.trans hid⟩
  exact (forall_homologyVanishes_iff_of_fieldArrow F τ' hv hN j).2
    ((forall_homologyVanishes_iff_of_fieldArrow F χ' hN hN j).1 key)

/-- **Bounds at charts are seen after pullback**: it is enough that each point over a domain of
finite type with finite rational fibres lifts, after an extension of the domain, to a source of a
pullback with the bound, or sees no values. -/
theorem valueVanishes_of_lifts [IsAlgClosed k] (F : (Prestack.QCoh P.deRham : SSet.{u + 1}) _⦋0⦌)
    (s : ℤ) (hlift : ∀ a : P.obj, IsDomain (P.p.obj a) → Algebra.FiniteType k (P.p.obj a) →
      HasFiniteRationalFibres P a →
      (∀ (w : CrystalPoint P) (φ : a ⟶ w.pt), IsField w.alg →
        Function.Injective (P.p.map φ).hom → ∀ n i,
          ((valueTuple P.deRham F (dgPoint w)).obj i).toDGModule.HomologyVanishes n) ∨
      ∃ (P' : ClassicalPrestack k) (Φ : P'.toBasedCategory ⥤ᵇ P.toBasedCategory) (a' : P'.obj)
        (m : a ⟶ Φ.obj a'), IsDomain (P'.p.obj a') ∧ Algebra.FiniteType k (P'.p.obj a') ∧
        HasFiniteRationalFibres P' a' ∧ ringKrullDim (P'.p.obj a') = ringKrullDim (P.p.obj a) ∧
        Function.Injective (P.p.map m).hom ∧
        ∀ (d : ℕ) z, IsSmoothQuasiFiniteChart P' d z → ∀ n, s - d < n → ValueVanishes P'
          ((underlyingPullback (ClassicalPrestack.deRhamMap Φ)).app _ F) z n)
    {d : ℕ} {z : (Prestack.dgPoints P.deRham : SSet.{u + 1}) _⦋0⦌}
    (hz : IsSmoothQuasiFiniteChart P d z) {n : ℤ} (hn : s - d < n) : ValueVanishes P F z n := by
  refine valueVanishes_of_models F s (fun a hdom hft hfin e he R hR y hy φ hφ j hj => ?_) hz hn
  obtain ⟨v, μ, hv, -, hvan⟩ := exists_standardPoint hR.2 hy
  have hvf : IsField v.alg := hv ▸ hR.1
  let _ : Field v.alg := hvf.toField
  let _ : Field (P.p.obj (ClassicalPrestack.classicalPointAt y)) :=
    (isField_classicalPointAt hR hy).toField
  have : Nontrivial (P.p.obj v.pt) := (CommAlgCat.algEquivOfIso (eqToIso v.p_pt ≪≫
    resolvedReductionOfReduced (k := k) v.alg)).toEquiv.nontrivial
  have hinj : Function.Injective (P.p.map (φ ≫ μ)).hom := by
    rw [P.p.map_comp]
    exact (P.p.map μ).hom.toRingHom.injective.comp hφ
  refine hvan F j ?_
  obtain hdead | ⟨P', Φ, a', m, hdom', hft', hfin', hdim, hm, hb⟩ := hlift a hdom hft hfin
  · exact hdead v (φ ≫ μ) hvf hinj j
  obtain ⟨w, ψ, hw, hψ, hvw⟩ := exists_fieldPoint_of_lift Φ F hvf (φ ≫ μ) hinj m hm
  let _ : Field w.alg := hw.toField
  have hpt : w.pt = ClassicalPrestack.classicalPointAt (dgPoint w) :=
    (congrArg nerveEquiv (classicalPoints_dgPoint w)).symm
  exact hvw j (forall_homologyVanishes_of_model _ s hb hfin' (hdim.trans he)
    (isFieldAlgebra_resolvedAlgebra w.alg) (algebra_dgPoint w) (ψ ≫ eqToHom hpt) (by
      rw [P'.p.map_comp, eqToHom_map]
      exact (CommAlgCat.algEquivOfIso (eqToIso (congrArg P'.p.obj hpt))).injective.comp hψ) hj)

end SatakeTheory

end
