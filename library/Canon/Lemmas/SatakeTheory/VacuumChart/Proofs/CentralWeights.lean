import Canon.Lemmas.SatakeTheory.VacuumChart.Proofs.TranslationUnits
import Canon.Lemmas.SatakeTheory.VacuumChart.Proofs.UnitSection

/-!
# Central characters and eigenvalues of the Euler operator

The multiplicative group acts on a chart, and one of its elements `ζ` acts as an element of the
centre of the prestack.  On the modules of a crystal on the chart the element of the centre then
multiplies the eigenvectors of the Euler operator with eigenvalue `ν` by `ζ ^ ν`.  So if it acts on
the crystal by a scalar other than one, the modules are spanned by eigenvectors with `ζ ^ ν ≠ 1`.

## Main results

* `SatakeTheory.CoarseFunctor.Joint.map_centreHom_eigenvector`: the centre acts by powers.
* `SatakeTheory.CoarseFunctor.Joint.closure_eigenvectors_centre`: the eigenvalues.
-/

noncomputable section

universe u

open CategoryTheory DerivedGeometry DerivedGeometry.ClassicalPrestack
open DerivedGeometry.Prestack (isStableCategory_qcoh)
open scoped LaurentPolynomial
open InfinityCat (edgeHoClass)
open InfinityCat.MonoidAction (actEdge)

namespace SatakeTheory.CoarseFunctor.Joint

attribute [local instance] SmoothCrystals.functionsModule

section Scalars

variable {k R : Type u} [Field k] [CommRing R] [Algebra k R]
  {M : ModuleCat.{u} (differentialOperators k R)}

/-- Eigenvectors of an operator are a subspace over the ground field. -/
private theorem smul_sub_eq {D : differentialOperators k R} {n : ℤ} {x y : M}
    (hx : D • x = n • x) (hy : D • y = n • y) (a : k) :
    D • (x - algebraMap k R a • y) = n • (x - algebraMap k R a • y) := by
  have h : D * mulOperator (algebraMap k R a) = mulOperator (algebraMap k R a) * D :=
    Subtype.ext (LinearMap.ext fun b => by
      change D.1 (algebraMap k R a * b) = algebraMap k R a * D.1 b
      rw [← Algebra.smul_def, map_smul, Algebra.smul_def])
  have h1 : D • algebraMap k R a • y = algebraMap k R a • n • y :=
    (mul_smul D (mulOperator (algebraMap k R a)) y).symm.trans
      ((congrArg (· • y) h).trans ((mul_smul _ D y).trans (congrArg (mulOperator _ • ·) hy)))
  rw [smul_sub, smul_sub, hx, h1, smul_comm]

/-- Scalars act on modules over the operators by constant functions. -/
private theorem smul_id_apply (a : k) (x : M) : (a • 𝟙 M : M ⟶ M) x = algebraMap k R a • x := by
  have h : algebraMap k (differentialOperators k R) a = mulOperator (algebraMap k R a) :=
    Subtype.ext (LinearMap.ext fun b => Algebra.smul_def a b)
  exact congrArg (· • x) h

/-- Different scalars act differently on nonzero elements. -/
private theorem eq_zero_of_algebraMap_smul_eq {a b : k} {x : M}
    (h : algebraMap k R a • x = algebraMap k R b • x) (hab : a ≠ b) : x = 0 := by
  have h3 : algebraMap k R (a - b) • x = 0 := by rw [map_sub, sub_smul, h, sub_self]
  exact ((sub_ne_zero.2 hab).isUnit.map (algebraMap k R)).smul_eq_zero.1 h3

end Scalars

variable {k : Type u} [Field k] [CharZero k] {X : ClassicalPrestack k}

/-- The action of an element of the centre on a crystal. -/
abbrev centreHom (β : X.baseCenter) (F : StableHomotopy (isStableCategory_qcoh X.deRham)) :
    F ⟶ F :=
  edgeHoClass (actEdge X.centreAction X.lift_basePoint_centreAction β F.as.as)

variable [∀ (R : Type u) [CommRing R] [Algebra k R],
    HasDerivedCategory.{u} (ModuleCat.{u} (differentialOperators k R))]
  {w w' : X.obj} [Algebra.Smooth k (X.p.obj w)] [Algebra.Smooth k (X.p.obj w')]

section Maps

variable {β : X.baseCenter} {j a : w ⟶ w'} {τ : w' ⟶ w'} (hτ : Function.Bijective (X.p.map τ).hom)
  (hjτ : j ≫ τ = j) (haτ : a ≫ τ = β.1.app w ≫ a) {E E' : (X.p.obj w)[T;T⁻¹] ≃ₐ[k] X.p.obj w'}
  (hj : ∀ r, E (.C r) = (X.p.map j).hom r) (ha : ∀ r, E' (.C r) = (X.p.map a).hom r) {ζ : kˣ}
  (hζ : ∀ n : ℤ, (X.p.map τ).hom (E (.T n)) = (↑(ζ ^ n) : k) • E (.T n))
  {θ : differentialOperators k (X.p.obj w')} (hθ : ∀ r, θ.1 ((X.p.map j).hom r) = 0)
  (hθT : ∀ (n : ℤ) s, θ.1 (E (.T n) * s) = E (.T n) * (n • s + θ.1 s)) (i : ℤ)

include hτ hjτ haτ hj ha hζ hθ hθT

/-- The modules `N` of crystals on the product have translations `v`, and the modules on the chart
map to them by `u`, along the action. A translation multiplies the vectors of a weight by a power
and a common function, and acts on the images of `u` by a common function and the centre. -/
private theorem exists_translation_maps :
    ∃ (N : StableHomotopy (isStableCategory_qcoh X.deRham) →
        ModuleCat.{u} (differentialOperators k (X.p.obj w'))) (v : ∀ F, N F →+ N F)
      (u : ∀ F, (chartCohomology w i).obj F →+ N F) (s s' : X.p.obj w'), ∀ F,
      Function.Injective (v F) ∧ Function.Injective (u F) ∧
      (∀ x, (∀ r : X.p.obj w, r • x = 0 → r = 0) → ∀ s : X.p.obj w', s • u F x = 0 → s = 0) ∧
      (∀ (P : differentialOperators k (X.p.obj w')) (D : differentialOperators k (X.p.obj w)),
          (∀ r, P.1 ((X.p.map a).hom r) = (X.p.map a).hom (D.1 r)) →
            ∀ x, P • u F x = u F (D • x)) ∧
      (∀ {n : ℤ} {z : N F}, θ • z = n • z → v F z = algebraMap k (X.p.obj w') ↑(ζ ^ n) • s • z) ∧
      ∀ x, v F (u F x) = s' • u F ((chartCohomology w i).map (centreHom β F) x) := by
  refine (exists_maps_of_bijective hτ i).elim fun t ht => ?_
  refine (exists_translation_eq_smul hj i ht.1 ht.2.1 hjτ hζ hθ hθT).elim fun s hs => ?_
  have ha1 : chartPull (β.1.app w) ⋙ chartPull a = chartPull a ⋙ chartPull τ :=
    (chartPull_chartPull _ a).trans ((congrArg chartPull haτ.symm).trans
      (chartPull_chartPull a τ).symm)
  have ha2 (r) : (X.p.map τ).hom ((X.p.map a).hom r) = (X.p.map a).hom r := by
    have h := congrArg X.p.map haτ
    rw [X.p.map_comp, X.p.map_comp, β.2 w] at h
    exact congrArg (fun f => f.hom r) h
  refine (exists_chartPull_iso β w).elim fun ν hν => ?_
  refine (exists_units ha i ht.1 ht.2.1 ha1 ν ha2).elim fun u hu => hu.elim fun s' hs' => ?_
  refine (nonempty_chartOperators_iso w).elim fun ε => ?_
  let q : chartCohomology w i ≅ toChart w ⋙ crystalCohomology w i :=
    Functor.isoWhiskerRight ε.symm (DerivedCategory.homologyFunctor _ i)
  let l (F) := (q.app F).toLinearEquiv
  let hT (F) := Functor.congr_obj (toChart_chartPull τ) F
  let hN (F) := Functor.congr_obj (toChart_chartPull a) F
  refine ⟨fun F => (crystalCohomology w' i).obj ((toChart w').obj F),
    fun F => ((crystalCohomology w' i).map (eqToHom (hT F))).hom.toAddMonoidHom.comp (t _),
    fun F => (u _ _ (hN F)).comp (l F).toLinearMap.toAddMonoidHom, s, s', fun F => ⟨?_,
      (hs' _ _ (hN F)).2.1.comp (l F).injective,
      fun x hx => (hs' _ _ (hN F)).2.2.1 _ fun r hr => ?_,
      fun P D hPD x => ?_, fun {n z} hz =>
        hs (Functor.congr_obj (toChart_chartPull j) F) (hT F) hz, fun x => ?_⟩⟩
  · exact (ConcreteCategory.bijective_of_isIso
      ((crystalCohomology w' i).map (eqToHom (hT F)))).1.comp (ht.2.2 _)
  · exact hx r ((l F).map_eq_zero_iff.1 (((l F).map_smul (mulOperator r) x).trans hr))
  · exact ((hs' _ _ (hN F)).1 P D hPD (l F x)).trans
      (congrArg (u _ _ (hN F)) ((l F).map_smul D x).symm)
  · refine ((hs' _ _ (hN F)).2.2.2 (hT F) (Functor.congr_obj (toChart_chartPull (β.1.app w)) F).symm
      _ (hν F.as.as) (l F x)).trans (congrArg (fun z => s' • u _ _ (hN F) z) ?_)
    exact (ConcreteCategory.congr_hom (q.hom.naturality (centreHom β F)) x).symm

/-- The two common functions agree, since they do for the unit crystal. So there are maps from the
modules which are injective on eigenvectors and show that the centre acts by powers. -/
private theorem exists_eigenvector_maps {n : ℕ} (c : CoordinateSystem k (X.p.obj w) (Fin n))
    {D : differentialOperators k (X.p.obj w)}
    (hD : ∀ r, θ.1 ((X.p.map a).hom r) = (X.p.map a).hom (D.1 r)) :
    ∃ (N : StableHomotopy (isStableCategory_qcoh X.deRham) →
        ModuleCat.{u} (differentialOperators k (X.p.obj w')))
      (g : ∀ F, (chartCohomology w i).obj F →+ N F), ∀ F,
      (∀ (r : k) x, g F (algebraMap k (X.p.obj w) r • x) =
        algebraMap k (X.p.obj w') r • g F x) ∧
      ∀ (ν : ℤ) x, D • x = ν • x → (g F x = 0 → x = 0) ∧
        g F ((chartCohomology w i).map (centreHom β F) x) =
          algebraMap k (X.p.obj w') ↑(ζ ^ ν) • g F x := by
  refine (exists_translation_maps hτ hjτ haτ hj ha hζ hθ hθT i).elim fun N h => h.elim fun v h =>
    h.elim fun u h => h.elim fun s h => h.elim fun s' h => ?_
  have h1 (F) {ν : ℤ} {x} (hx : D • x = ν • x) :
      v F (u F x) = algebraMap k (X.p.obj w') ↑(ζ ^ ν) • s • u F x :=
    (h F).2.2.2.2.1 (((h F).2.2.2.1 θ D hD x).trans
      ((congrArg (u F) hx).trans (map_zsmul _ ν x)))
  have h2 : s' = s := by
    have hD1 : D.1 1 = 0 := by
      refine LaurentPolynomial.injective_of_algEquiv ha ((hD 1).symm.trans ?_)
      rw [map_zero, map_one, ← map_one (X.p.map j).hom, hθ]
    refine (exists_unit_section c i).elim fun U h' => h'.elim fun x hx => ?_
    have hU : (chartCohomology w i).map (centreHom β U) x = x := by
      have h' : centreHom β U = 𝟙 U := (hx.1 β).trans (one_smul k (𝟙 U))
      rw [h', CategoryTheory.Functor.map_id]
      rfl
    have h0 : algebraMap k (X.p.obj w') ↑(ζ ^ (0 : ℤ)) = 1 := by simp
    have h3 : s' • u U x = s • u U x := (congrArg (fun z => s' • u U z) hU).symm.trans
      (((h U).2.2.2.2.2 x).symm.trans
        ((h1 U (ν := 0) (((hx.2 D).2 hD1).trans (zero_smul ℤ x).symm)).trans
          ((congrArg (· • s • u U x) h0).trans (one_smul _ _))))
    exact sub_eq_zero.1 ((h U).2.2.1 x (fun r hr => (mul_one r).symm.trans
      ((hx.2 (mulOperator r)).1 hr)) _ ((sub_smul _ _ _).trans (sub_eq_zero.2 h3)))
  subst h2
  refine ⟨N, fun F => (DistribSMul.toAddMonoidHom (N F) s').comp (u F), fun F => ⟨fun r x => ?_,
    fun ν x hx => ⟨fun h0 => ?_, ((h F).2.2.2.2.2 x).symm.trans (h1 F hx)⟩⟩⟩
  · have h3 := (h F).2.2.2.1 (mulOperator (algebraMap k (X.p.obj w') r))
      (mulOperator (algebraMap k (X.p.obj w) r)) (fun t => ?_) x
    · exact (congrArg (s' • ·) h3.symm).trans (smul_comm s' (algebraMap k (X.p.obj w') r) (u F x))
    · exact ((map_mul (X.p.map a).hom _ t).trans
        (congrArg (· * _) ((X.p.map a).hom.commutes r))).symm
  · exact (h F).2.1 ((h F).1 ((h1 F hx).trans ((congrArg (_ • ·) h0).trans
      ((smul_zero _).trans ((congrArg (v F) (map_zero _)).trans (map_zero _)).symm))))

end Maps

variable {n : ℕ} {c : CoordinateSystem k (X.p.obj w) (Fin n)}
  {F : StableHomotopy (isStableCategory_qcoh X.deRham)}

/-- A scalar action of the centre on a crystal is one on its cohomology modules. -/
private theorem map_centreHom_eq_smul (c : CoordinateSystem k (X.p.obj w) (Fin n))
    {β : X.baseCenter} {a : k} (hF : CentreActsBy β F a) {i : ℤ} (x : (chartCohomology w i).obj F) :
    (chartCohomology w i).map (centreHom β F) x = algebraMap k (X.p.obj w) a • x := by
  have := linear_chartCohomology i c
  have h : (chartCohomology w i).map (centreHom β F) = a • 𝟙 ((chartCohomology w i).obj F) := by
    rw [show centreHom β F = a • 𝟙 F from hF, Functor.map_smul, CategoryTheory.Functor.map_id]
  exact (ConcreteCategory.congr_hom h x).trans (smul_id_apply a x)

/-- **The centre acts on eigenvectors** of the Euler operator by powers. -/
theorem map_centreHom_eigenvector (c : CoordinateSystem k (X.p.obj w) (Fin n))
    (s : ClassicalPrestack.Scaling w) {D : differentialOperators k (X.p.obj w)}
    (hD : ∀ m, ∀ r ∈ s.functionWeight m, D.1 r = m • r) {β : X.baseCenter} {ζ : kˣ}
    (hζ : ∀ ⦃y : X.obj⦄ (f : w ⟶ y),
      s.smul (Units.map (algebraMap k (X.p.obj y)) ζ) f = β.1.app w ≫ f)
    {i ν : ℤ} {x : (chartCohomology w i).obj F} (hx : D • x = ν • x) :
    (chartCohomology w i).map (centreHom β F) x = algebraMap k (X.p.obj w) ↑(ζ ^ ν) • x := by
  obtain ⟨w', j, a, E, E', hj, ha, -, hw, t, ht, hta⟩ := s.exists_algEquiv
  obtain ⟨τ, hτ, hjτ, haτ, hτT⟩ := s.exists_translation hζ hj ht hta
  have : Algebra.Smooth k (X.p.obj w') :=
    smooth_of_smooth_map (LaurentPolynomial.smooth_of_algEquiv hj)
  obtain ⟨θ, hθj, hθT, -, hθ⟩ := s.exists_derivation hj hw
  let P : differentialOperators k (X.p.obj w') :=
    ⟨(θ : X.p.obj w' →ₗ[k] X.p.obj w'), 1, Derivation.isDifferentialOperatorLE_one _⟩
  refine (exists_eigenvector_maps hτ hjτ haτ hj ha hτT (θ := P) hθj hθT i c (hθ D.1 hD)).elim
    fun N h => h.elim fun g h => ?_
  let κ := ((chartCohomology w i).map (centreHom β F)).hom
  refine sub_eq_zero.1 (((h F).2 ν _ (smul_sub_eq ((κ.map_smul D x).symm.trans
    ((congrArg κ hx).trans (map_zsmul κ ν x))) hx _)).1 ?_)
  rw [map_sub, (h F).1]
  exact sub_eq_zero.2 ((h F).2 ν x hx).2

/-- **Central characters and eigenvalues**: if the centre acts on a crystal by a scalar other than
one, its modules are spanned by eigenvectors of the Euler operator with `ζ ^ ν ≠ 1`. -/
theorem closure_eigenvectors_centre (s : ClassicalPrestack.Scaling w) {μ : Fin n → ℤ}
    (hμ : ∀ l, c.coord l ∈ s.functionWeight (μ l)) {β : X.baseCenter} {ζ : kˣ}
    (hζ : ∀ ⦃y : X.obj⦄ (f : w ⟶ y),
      s.smul (Units.map (algebraMap k (X.p.obj y)) ζ) f = β.1.app w ≫ f)
    {a : k} (hF : CentreActsBy β F a) (ha : a ≠ 1) (i : ℤ) :
    AddSubgroup.closure {x : (chartCohomology w i).obj F | ∃ ν : ℤ, ζ ^ ν ≠ 1 ∧
      (∑ l, μ l • (mulOperator (k := k) (c.coord l) * c.derivOperator l)) • x = ν • x} = ⊤ := by
  have hD (m) (r) (hr : r ∈ s.functionWeight m) :=
    s.euler_apply (fun i l => c.deriv_coord i l) hμ hr
  refine top_unique ((closure_eigenvectors_operator s hD F i).symm.trans_le
    ((AddSubgroup.closure_le _).2 ?_))
  rintro x ⟨ν, hν⟩
  have h := (map_centreHom_eigenvector c s hD hζ hν).symm.trans (map_centreHom_eq_smul c hF x)
  by_cases hν' : (↑(ζ ^ ν) : k) = a
  · exact AddSubgroup.subset_closure ⟨ν, fun h' => ha (by rw [← hν', h', Units.val_one]), hν⟩
  · exact (eq_zero_of_algebraMap_smul_eq h hν').symm ▸ zero_mem _

end SatakeTheory.CoarseFunctor.Joint

end
