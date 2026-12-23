import Canon.Lemmas.MainEquivalence.Contraction.PolynomialPushouts
import Canon.Lemmas.MainEquivalence.Contraction.Proofs.MissedChart
import Canon.Lemmas.MainEquivalence.Contraction.RootedCharts
import Canon.Lemmas.MainEquivalence.Kernels.ConstantSquares
import Canon.Lemmas.MainEquivalence.Scaling.LaurentCoordinates
import Canon.Lemmas.SatakeTheory.Existence.Values.SmoothOverReduced

/-!
# Square roots on the inverse image of a contracting chart

Let a point under a contracting chart be the polynomials over an algebra `S`, and let a line with a
generator on the chart have a square root there. Near each point of `S` this is the inverse image of
a root on a contracting chart of the gerbe of square roots.

## Main results

* `SatakeTheory.MainEquivalence.exists_away_square`: generators with a constant square.
* `SatakeTheory.MainEquivalence.exists_contractingChart_of_isPushout`
-/

noncomputable section

universe u

open CategoryTheory DerivedGeometry DerivedGeometry.ClassicalPrestack LanglandsStatement
open SatakeTheory.CoarseFunctor (span_singleton_map_eq_top)
open SatakeTheory.CoarseFunctor.Presentation (IsRootedPoint)
open LanglandsTheory.RootAlgebra (pairing_smul)

attribute [local instance] ContractingChart.commRing ContractingChart.algebra

namespace SatakeTheory.MainEquivalence

section

variable {k : Type u} [CommRing k] {X : ClassicalPrestack k} {L : StackLine X}

/-- The square on a root of a line with a generator, as a pairing with values in functions. -/
theorem exists_pairing (r : SquareRootPoint L) {ω : L.module r.point}
    (hω : Submodule.span (X.p.obj r.point) {ω} = ⊤) :
    ∃ q : r.root →ₗ[X.p.obj r.point] r.root →ₗ[X.p.obj r.point] X.p.obj r.point,
      Function.Surjective (TensorProduct.lift q) ∧ ∀ x y, q x y • ω = r.square x y := by
  let θ : X.p.obj r.point ≃ₗ[X.p.obj r.point] L.module r.point :=
    LinearEquiv.ofBijective (LinearMap.toSpanSingleton _ _ ω)
      ⟨fun _ _ ↦ smul_left_injective_of_span_eq_top hω, fun x ↦
        Submodule.mem_span_singleton.1 (hω ▸ Submodule.mem_top (x := x))⟩
  refine ⟨r.square.compr₂ θ.symm.toLinearMap, ?_, fun x y ↦ θ.apply_symm_apply (r.square x y)⟩
  have h : TensorProduct.lift (r.square.compr₂ θ.symm.toLinearMap) =
    θ.symm.toLinearMap ∘ₗ TensorProduct.lift r.square := TensorProduct.ext' fun _ _ ↦ rfl
  rw [h]
  exact θ.symm.surjective.comp r.square_surjective

/-- A vector whose square is a unit generates a root. -/
theorem span_eq_top_of_isUnit {R N : Type u} [CommRing R] [AddCommGroup N] [Module R N]
    [Module.Invertible R N] {q : N →ₗ[R] N →ₗ[R] R} {m : N} (h : IsUnit (q m m)) :
    Submodule.span R {m} = ⊤ := by
  refine Submodule.eq_top_iff'.2 fun y ↦ ?_
  obtain ⟨u, hu⟩ := h
  refine Submodule.mem_span_singleton.2 ⟨(u⁻¹ : Rˣ) * q m y, ?_⟩
  rw [mul_smul, ← pairing_smul q m m y, ← hu, smul_smul, Units.inv_mul, one_smul]

end

variable {k : Type u} [Field k] {X : ClassicalPrestack k} {L : StackLine X}

/-- The universal root over a contracting chart maps to each root over a base change whose generator
has a constant square. -/
theorem exists_isPushout_squareRoot (c : X.ContractingChart) [IsDomain c.base]
    {ω : L.module c.point} (hω : Submodule.span (X.p.obj c.point) {ω} = ⊤) {S : CommAlgCat.{u} k}
    {κ : CommAlgCat.of k c.base ⟶ S} {r : SquareRootPoint L} {i : c.point ⟶ r.point}
    (e : X.p.obj r.point ≃ₐ[k] MvPolynomial (Fin c.n) S)
    (hC : ∀ x, e ((X.p.map i).hom (c.coordinates.symm (MvPolynomial.C x))) =
      MvPolynomial.C (κ.hom x))
    (hX : ∀ j, e ((X.p.map i).hom (c.coordinates.symm (MvPolynomial.X j))) = MvPolynomial.X j)
    {m : r.root} (hm : Submodule.span (X.p.obj r.point) {m} = ⊤) {v : S} (hv : IsUnit v)
    (hmv : r.square m m = e.symm (MvPolynomial.C v) • L.map i ω) :
    ∃ (c' : (squareRootGerbe L).ContractingChart) (_ : c'.base ≃ₐ[k] LaurentPolynomial c.base)
      (j : c'.point ⟶ r) (κ' : CommAlgCat.of k c'.base ⟶ S)
      (n : c.point ⟶ SquareRootPoint.point (L := L) c'.point),
      IsPushout (CommAlgCat.ofHom c'.projection) κ' ((squareRootGerbe L).p.map j)
        (CommAlgCat.ofHom ((e.symm : MvPolynomial (Fin c.n) S →ₐ[k] X.p.obj r.point).comp
          (IsScalarTower.toAlgHom k S (MvPolynomial (Fin c.n) S)))) ∧
      c'.zeroIdeal = c.zeroIdeal.map (X.p.map n).hom := by
  obtain ⟨c', n, δ, ε, σ, hδ, hsq, hC', hX'⟩ := c.exists_squareRoot_coordinates hω
  obtain ⟨j, ⟨hj, hjδ⟩, -⟩ := hδ.existsUnique (Q := r) i m hm
  let φ : LaurentPolynomial c.base →ₐ[k] S :=
    { LaurentPolynomial.eval₂ κ.hom.toRingHom hv.unit with
      commutes' := fun x ↦ (LaurentPolynomial.eval₂_C _ _ _).trans (κ.hom.commutes x) }
  have hji (x) : (X.p.map j.point).hom ((X.p.map n).hom x) = (X.p.map i).hom x :=
    AlgHom.congr_fun (congrArg CommAlgCat.Hom.hom ((X.p.map_comp _ _).symm.trans
      (congrArg X.p.map hj))) x
  refine ⟨c', ε, j, CommAlgCat.ofHom (φ.comp (ε : c'.base →ₐ[k] LaurentPolynomial c.base)), n, ?_,
    c.zeroIdeal_squareRoot σ hX'⟩
  let e' : (squareRootGerbe L).p.obj r ≃ₐ[k] MvPolynomial (Fin c'.n) S :=
    e.trans ((MvPolynomial.renameEquiv S σ.symm).restrictScalars k)
  refine CommAlgCat.isPushout_of_coordinates c'.coordinates e' (fun s ↦ ?_) (fun x ↦ ?_) fun l ↦ ?_
  · exact (congrArg (MvPolynomial.rename σ.symm) (e.apply_symm_apply _)).trans
      (MvPolynomial.rename_C _ _)
  · refine DFunLike.congr_fun (algHom_ext_of_laurentPolynomial ε
      (φ := ((squareRootGerbe L).p.map j).hom.comp c'.projection)
      (ψ := ((e.symm : MvPolynomial (Fin c.n) S →ₐ[k] X.p.obj r.point).comp
        (IsScalarTower.toAlgHom k S (MvPolynomial (Fin c.n) S))).comp
          (φ.comp (ε : c'.base →ₐ[k] LaurentPolynomial c.base))) (fun s ↦ ?_) ?_) x
    · refine (congrArg (X.p.map j.point).hom (hC' s).symm).trans ((hji _).trans ?_)
      refine (e.symm_apply_eq.2 (hC s).symm).symm.trans ?_
      refine congrArg (fun t ↦ e.symm (MvPolynomial.C t)) ?_
      exact (LaurentPolynomial.eval₂_C _ _ _).symm.trans (congrArg φ (ε.apply_symm_apply _)).symm
    · refine (map_eq_of_square_eq hω hsq j (v := e.symm (MvPolynomial.C v)) ?_).trans ?_
      · rw [hjδ, hj, hmv]
      · refine congrArg (fun t ↦ e.symm (MvPolynomial.C t)) ?_
        refine Eq.trans ?_ (congrArg φ (ε.apply_symm_apply _)).symm
        exact ((LaurentPolynomial.eval₂_T _ _ _).trans (by rw [zpow_one, IsUnit.unit_spec])).symm
  · refine (congrArg (fun t ↦ e' ((X.p.map j.point).hom t)) (hX' l).symm).trans ?_
    refine (congrArg e' (hji _)).trans ((congrArg (MvPolynomial.rename σ.symm) (hX _)).trans ?_)
    rw [MvPolynomial.rename_X, σ.symm_apply_apply]

variable [CharZero k]

/-- **Roots over polynomial rings**: near each point of the zero section a square root of a line
with a generator `ω` has a generator whose square is a function of the coefficients times `ω`. -/
theorem exists_away_square {r : SquareRootPoint L} {σ : Type} [Finite σ] {S : Type u} [CommRing S]
    [Algebra k S] [Algebra.Smooth k S] (e : X.p.obj r.point ≃ₐ[k] MvPolynomial σ S)
    {ω : L.module r.point} (hω : Submodule.span (X.p.obj r.point) {ω} = ⊤) (p : PrimeSpectrum S) :
    ∃ (r' : SquareRootPoint L) (a : r ⟶ r') (u : S)
      (e' : X.p.obj r'.point ≃ₐ[k] MvPolynomial σ (Localization.Away u)) (m : r'.root),
      u ∉ p.asIdeal ∧ (∀ x, e' ((X.p.map a.point).hom x) =
        MvPolynomial.map (algebraMap S (Localization.Away u)) (e x)) ∧
      Submodule.span (X.p.obj r'.point) {m} = ⊤ ∧
      r'.square m m = e'.symm (MvPolynomial.C (algebraMap S _ u)) • L.map a.point ω := by
  have := isReduced_of_smooth k S
  let := Algebra.compHom S (algebraMap ℚ k)
  obtain ⟨q, hq, hqr⟩ := exists_pairing r hω
  obtain ⟨n, hn⟩ := exists_constantCoeff_square_notMem e.toRingEquiv hq p.asIdeal
  set u : S := MvPolynomial.constantCoeff (e.toRingEquiv (q n n)) with hu
  have hl : IsUnit (algebraMap S (Localization.Away u) u) :=
    IsLocalization.Away.algebraMap_isUnit u
  let := Algebra.compHom (Localization.Away u) (algebraMap ℚ k)
  obtain ⟨r', a, i, ha⟩ : ∃ (r' : SquareRootPoint L) (a : r ⟶ r')
      (i : CommAlgCat.of k (MvPolynomial σ (Localization.Away u)) ≅ X.p.obj r'.point),
      X.p.map a.point = CommAlgCat.ofHom ((MvPolynomial.mapAlgHom
        (IsScalarTower.toAlgHom k S (Localization.Away u))).comp
          (e : X.p.obj r.point →ₐ[k] MvPolynomial σ S)) ≫ i.hom :=
    (squareRootGerbe L).exists_lift_iso r _
  let e' : X.p.obj r'.point ≃ₐ[k] MvPolynomial σ (Localization.Away u) :=
    (CommAlgCat.algEquivOfIso i).symm
  have ha' (x) : e' ((X.p.map a.point).hom x) =
      MvPolynomial.map (algebraMap S (Localization.Away u)) (e x) :=
    (congrArg (fun t ↦ e' (t.hom x)) ha).trans
      ((CommAlgCat.algEquivOfIso i).symm_apply_apply _)
  have hω' := span_singleton_map_eq_top L hω a.point
  obtain ⟨q', hq', hqr'⟩ := exists_pairing r' hω'
  have key (x y) : q' (a.root x) (a.root y) = (X.p.map a.point).hom (q x y) := by
    refine smul_left_injective_of_span_eq_top hω' ?_
    rw [hqr', ← a.map_square, ← hqr, L.map_smul]
  obtain ⟨m, hm⟩ := exists_square_eq_C e'.toRingEquiv hq' hl (n := a.root n) (by
    rw [key]
    exact (congrArg MvPolynomial.constantCoeff (ha' _)).trans (MvPolynomial.constantCoeff_map _ _))
  exact ⟨r', a, u, e', m, hn, ha', span_eq_top_of_isUnit (q := q')
    (hm ▸ (hl.map MvPolynomial.C).map e'.toRingEquiv.symm),
    (hqr' m m).symm.trans (congrArg (· • L.map a.point ω) hm)⟩

/-- **Roots on the inverse image of a contracting chart**: smooth locally on the base they are the
inverse image of a contracting chart of the gerbe of square roots. -/
theorem exists_contractingChart_of_isPushout (c : X.ContractingChart) [IsDomain c.base] {m : ℕ}
    (d : CoordinateSystem k c.base (Fin m)) {ω : L.module c.point}
    (hω : Submodule.span (X.p.obj c.point) {ω} = ⊤) {r : SquareRootPoint L} (i : c.point ⟶ r.point)
    {S : CommAlgCat.{u} k} [Algebra.Smooth k S] {κ : CommAlgCat.of k c.base ⟶ S}
    {f : S ⟶ X.p.obj r.point} (h : IsPushout (CommAlgCat.ofHom c.projection) κ (X.p.map i) f)
    (p : PrimeSpectrum S) :
    ∃ (r' : SquareRootPoint L) (a : r ⟶ r') (S' : CommAlgCat.{u} k) (l : S ⟶ S')
      (f' : S' ⟶ X.p.obj r'.point) (c' : (squareRootGerbe L).ContractingChart) (m' : ℕ)
      (_ : CoordinateSystem k c'.base (Fin m')) (j : c'.point ⟶ r')
      (κ' : CommAlgCat.of k c'.base ⟶ S')
      (n : c.point ⟶ SquareRootPoint.point (L := L) c'.point),
      l.hom.toRingHom.Smooth ∧ p ∈ Set.range (PrimeSpectrum.comap l.hom.toRingHom) ∧
      IsPushout f l (X.p.map a.point) f' ∧
      IsPushout (CommAlgCat.ofHom c'.projection) κ' ((squareRootGerbe L).p.map j) f' ∧
      c'.zeroIdeal = c.zeroIdeal.map (X.p.map n).hom := by
  obtain ⟨e, hf, hX⟩ := CommAlgCat.exists_algEquiv_mvPolynomial h
  obtain ⟨r', a, u, e', n, hu, ha, hn, hsq⟩ :=
    exists_away_square e (span_singleton_map_eq_top L hω i) p
  let l : S ⟶ CommAlgCat.of k (Localization.Away u) :=
    CommAlgCat.ofHom (IsScalarTower.toAlgHom k S (Localization.Away u))
  have hai (x) : e' ((X.p.map (i ≫ a.point)).hom x) =
      MvPolynomial.map (algebraMap S (Localization.Away u)) (e ((X.p.map i).hom x)) := by
    rw [X.p.map_comp]
    exact ha _
  have hC' (x) : e' ((X.p.map (i ≫ a.point)).hom (c.coordinates.symm (MvPolynomial.C x))) =
      MvPolynomial.C ((κ ≫ l).hom x) := by
    refine (hai _).trans ((congrArg (fun t ↦ MvPolynomial.map _ (e t))
      (AlgHom.congr_fun (congrArg CommAlgCat.Hom.hom h.w) x)).trans ?_)
    exact (congrArg (MvPolynomial.map _) (hf _)).trans (MvPolynomial.map_C _ _)
  have hX' (x) : e' ((X.p.map (i ≫ a.point)).hom (c.coordinates.symm (MvPolynomial.X x))) =
      MvPolynomial.X x := by
    rw [hai, hX, MvPolynomial.map_X]
  obtain ⟨c', ε, j, κ', n', hP, hz⟩ := exists_isPushout_squareRoot c hω
    (S := .of k (Localization.Away u)) e' hC' hX' hn (IsLocalization.Away.algebraMap_isUnit u)
    (by rw [L.map_comp, hsq])
  obtain ⟨d', -⟩ := d.exists_laurentCoordinates
  obtain ⟨d''⟩ := CoordinateSystem.nonempty_of_algEquiv ε.symm d'
  refine ⟨r', a, _, l, _, c', _, d'', j, κ', n', ?_, ?_, ?_, hP, hz⟩
  · exact RingHom.smooth_algebraMap.2 (.of_isLocalization_Away u)
  · exact (PrimeSpectrum.localization_away_comap_range (Localization.Away u) u).symm ▸ hu
  · have hfe : f = CommAlgCat.ofHom ((e.symm : MvPolynomial (Fin c.n) S →ₐ[k] X.p.obj r.point).comp
        (IsScalarTower.toAlgHom k S (MvPolynomial (Fin c.n) S))) :=
      CommAlgCat.hom_ext (AlgHom.ext fun s ↦ (e.symm_apply_eq.2 (hf s).symm).symm)
    rw [hfe]
    refine CommAlgCat.isPushout_of_coordinates e e' (fun s ↦ e'.apply_symm_apply _) (fun s ↦ ?_)
      fun x ↦ ?_
    · exact e'.injective ((ha _).trans ((congrArg (MvPolynomial.map _) (e.apply_symm_apply _)).trans
        ((MvPolynomial.map_C _ _).trans (e'.apply_symm_apply _).symm)))
    · exact (ha _).trans ((congrArg (MvPolynomial.map _) (e.apply_symm_apply _)).trans
        (MvPolynomial.map_X _ _))

end SatakeTheory.MainEquivalence
end
