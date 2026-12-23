import Canon.Lemmas.LaurentPolynomial.Units
import Canon.Lemmas.MainEquivalence.Contraction.GeneratedRoots
import Canon.MainEquivalence.ContractingChart
import Mathlib.Algebra.MvPolynomial.Nilpotent

/-!
# Contracting charts of gerbes of square roots

A contracting chart on which a line has a generator gives a contracting chart of the gerbe of square
roots of this line: the universal square root with a generator over it, with twice the weights.

## Main results

* `DerivedGeometry.ClassicalPrestack.ContractingChart.exists_squareRoot`
-/

noncomputable section

universe u

open CategoryTheory LaurentPolynomial LanglandsStatement
open SatakeTheory.CoarseFunctor (span_singleton_map_eq_top)
open SatakeTheory.CoarseFunctor.Presentation (IsRootedPoint)

namespace LaurentPolynomial

/-- The square of the variable gives a homomorphism of Laurent polynomials. -/
theorem exists_map_T_eq_T_two_mul {k A B : Type*} [CommRing k] [CommRing A] [CommRing B]
    [Algebra k A] [Algebra k B] (φ : A →ₐ[k] B) : ∃ ψ : A[T;T⁻¹] →ₐ[k] B[T;T⁻¹], ∀ a n,
      ψ (C a * T n) = C (φ a) * T (2 * n) :=
  ⟨(AddMonoidAlgebra.mapDomainAlgHom k B (AddMonoidHom.mulLeft (2 : ℤ))).comp
    (AddMonoidAlgebra.mapAlgHom ℤ φ), fun a n ↦ by
      rw [← single_eq_C_mul_T, ← single_eq_C_mul_T, AlgHom.comp_apply,
        AddMonoidAlgebra.mapAlgHom_single]
      exact AddMonoidAlgebra.mapDomain_single⟩

/-- The scaling of the variables is the identity at `1`. -/
theorem eval₂_one_aeval_scaling {σ S : Type*} [CommRing S] (w : σ → ℕ) (p : MvPolynomial σ S) :
    eval₂ (RingHom.id (MvPolynomial σ S)) 1
      (MvPolynomial.aeval (fun i ↦ C (MvPolynomial.X i) * T (w i : ℤ)) p) = p := by
  induction p using MvPolynomial.induction_on with
  | C s => rw [MvPolynomial.aeval_C]; exact eval₂_C _ _ _
  | add p q hp hq => rw [map_add, map_add, hp, hq]
  | mul_X p i hp => rw [map_mul, map_mul, hp, MvPolynomial.aeval_X, eval₂_C_mul_T]; simp

/-- The scaling of the variables with twice the weights. -/
theorem map_aeval_scaling {σ S : Type*} [CommRing S] (w : σ → ℕ)
    {φ : MvPolynomial σ S →+* MvPolynomial σ S[T;T⁻¹]}
    {ψ : (MvPolynomial σ S)[T;T⁻¹] →+* (MvPolynomial σ S[T;T⁻¹])[T;T⁻¹]}
    (hψ : ∀ a n, ψ (C a * T n) = C (φ a) * T (2 * n))
    (hC : ∀ s, φ (MvPolynomial.C s) = MvPolynomial.C (C s))
    (hX : ∀ i, φ (MvPolynomial.X i) = MvPolynomial.X i) (p : MvPolynomial σ S) :
    ψ (MvPolynomial.aeval (fun i ↦ C (MvPolynomial.X i) * T (w i : ℤ)) p) =
      MvPolynomial.aeval (fun i ↦ C (MvPolynomial.X i) * T ((2 * w i : ℕ) : ℤ)) (φ p) := by
  induction p using MvPolynomial.induction_on with
  | C s =>
    rw [MvPolynomial.aeval_C, hC, MvPolynomial.aeval_C]
    have h := hψ (MvPolynomial.C s) 0
    rw [mul_zero, T_zero, mul_one, T_zero, mul_one, hC] at h
    exact h
  | add p q hp hq => rw [map_add, map_add, hp, hq, map_add, map_add]
  | mul_X p i hp =>
    rw [map_mul, map_mul, hp, MvPolynomial.aeval_X, hψ, map_mul, map_mul, hX, MvPolynomial.aeval_X,
      Nat.cast_mul, Nat.cast_ofNat]

end LaurentPolynomial

namespace DerivedGeometry.ClassicalPrestack

variable {k : Type u} [CommRing k] {X : ClassicalPrestack k} {L : StackLine X}

/-- **Scaled generators.** Let `f` and `g` be maps to a point over the Laurent polynomials over a
domain, over the constants and over a map that is the identity at `1` and on units. After a change
of `g` over the same map of algebras the images of a generator of a line differ by a power of the
variable. -/
theorem exists_map_eq_T_smul {A : Type u} [CommRing A] [IsDomain A] [Algebra k A] {a y : X.obj}
    (κ : X.p.obj a ≃ₐ[k] A) (e : X.p.obj y ≃ₐ[k] A[T;T⁻¹]) {f g : a ⟶ y}
    (hf : ∀ r, e ((X.p.map f).hom r) = C (κ r))
    (hg : ∀ r, eval₂ (RingHom.id A) 1 (e ((X.p.map g).hom r)) = κ r)
    (hg' : ∀ r, IsUnit r → e ((X.p.map g).hom r) = C (κ r)) {ω : L.module a}
    (hω : Submodule.span (X.p.obj a) {ω} = ⊤) :
    ∃ (h : a ⟶ y) (j : ℤ), X.p.map h = X.p.map g ∧ L.map h ω = e.symm (T j) • L.map f ω := by
  obtain ⟨ρ, hρ⟩ := exists_units_smul_eq (span_singleton_map_eq_top L hω f)
    (span_singleton_map_eq_top L hω g)
  obtain ⟨j, s, hs, hj⟩ := isUnit_iff_exists_C_mul_T.1 (ρ.isUnit.map e)
  have hs' : IsUnit (κ.symm s) := hs.map κ.symm
  let v : A[T;T⁻¹] →ₐ[k] A :=
    { eval₂ (RingHom.id A) 1 with commutes' := fun _ ↦ eval₂_C _ _ _ }
  obtain ⟨z, π, i, hπ⟩ := X.exists_lift_iso y (CommAlgCat.ofHom (v.comp e.toAlgHom))
  obtain ⟨φ, hφ, hgφ⟩ := X.exists_factor (g ≫ π) (𝟙 a)
    (i.inv ≫ CommAlgCat.ofHom κ.symm.toAlgHom) (by
      rw [X.p.map_id, X.p.map_comp, hπ, Category.assoc, Category.assoc, Iso.hom_inv_id_assoc]
      exact CommAlgCat.hom_ext (AlgHom.ext fun r ↦ (κ.symm_apply_eq.2 (hg r)).symm))
  have hπφ (r) : (X.p.map φ).hom ((X.p.map π).hom r) = κ.symm (v (e r)) := by
    rw [hπ, hφ]
    exact congrArg κ.symm ((CommAlgCat.algEquivOfIso i).symm_apply_apply _)
  refine ⟨(f ≫ π ≫ φ) ≫ g, j, ?_, ?_⟩
  · have hθ : X.p.map (f ≫ π ≫ φ) = 𝟙 _ := by
      rw [X.p.map_comp, X.p.map_comp]
      exact CommAlgCat.hom_ext (AlgHom.ext fun r ↦ (hπφ _).trans
        (κ.symm_apply_eq.2 ((congrArg v (hf r)).trans (eval₂_C _ _ _))))
    rw [X.p.map_comp, hθ, Category.id_comp]
  · have hω' : κ.symm s • L.map φ (L.map π (L.map f ω)) = ω := by
      have hs₁ : (X.p.map φ).hom ((X.p.map π).hom ρ) = κ.symm s := by
        rw [hπφ, hj]
        exact congrArg κ.symm ((eval₂_C_mul_T _ _ _ _).trans (by simp))
      rw [← hs₁, ← L.map_smul, ← L.map_smul, hρ, ← L.map_comp, ← L.map_comp, ← Category.assoc, hgφ,
        L.map_id]
    have hsρ : (ρ : X.p.obj y) = (X.p.map g).hom (κ.symm s) * e.symm (T j) := by
      refine e.injective ?_
      rw [hj, map_mul, hg' _ hs', κ.apply_symm_apply, e.apply_symm_apply]
    refine smul_left_cancel (hs'.map (X.p.map g).hom).unit ?_
    rw [Units.smul_def, Units.smul_def, IsUnit.unit_spec, ← mul_smul, ← hsρ, hρ, L.map_comp,
      ← L.map_smul, L.map_comp, L.map_comp, hω']

/-- The scaling of the universal square root, with twice the weights. -/
theorem exists_scaling_squareRoot {n : ℕ} {S : Type u} [CommRing S] [Algebra k S] (w : Fin n → ℕ)
    {a y : X.obj} (κ : X.p.obj a ≃ₐ[k] MvPolynomial (Fin n) S)
    (e : X.p.obj y ≃ₐ[k] (MvPolynomial (Fin n) S)[T;T⁻¹]) {f g : a ⟶ y}
    (hf : ∀ r, e ((X.p.map f).hom r) = C (κ r))
    (hg : ∀ r, e ((X.p.map g).hom r) =
      MvPolynomial.aeval (fun i ↦ C (MvPolynomial.X i) * T (w i : ℤ)) (κ r))
    {ω : L.module a} (hω : Submodule.span (X.p.obj a) {ω} = ⊤) {j : ℤ}
    (hj : L.map g ω = e.symm (T j) • L.map f ω)
    {b : SquareRootPoint L} {m : a ⟶ b.point} {δ : b.root} (hδ : IsRootedPoint m δ)
    (E : X.p.obj b.point ≃ₐ[k] (X.p.obj a)[T;T⁻¹]) (hm : ∀ r, E ((X.p.map m).hom r) = C r)
    (hsq : b.square δ δ = E.symm (T 1) • L.map m ω)
    (ξ : X.p.obj b.point ≃ₐ[k] MvPolynomial (Fin n) S[T;T⁻¹])
    (hC : ∀ s, ξ ((X.p.map m).hom (κ.symm (MvPolynomial.C s))) = MvPolynomial.C (C s))
    (hX : ∀ i, ξ ((X.p.map m).hom (κ.symm (MvPolynomial.X i))) = MvPolynomial.X i)
    (hT : ξ (E.symm (T 1)) = MvPolynomial.C (T 1)) :
    ∃ (Q : SquareRootPoint L)
      (ε : X.p.obj Q.point ≃ₐ[k] (MvPolynomial (Fin n) S[T;T⁻¹])[T;T⁻¹]) (F G : b ⟶ Q), ∀ r,
        ε ((X.p.map F.point).hom r) = C (ξ r) ∧ ε ((X.p.map G.point).hom r) =
          MvPolynomial.aeval (fun i ↦ C (MvPolynomial.X i) * T ((2 * w i : ℕ) : ℤ)) (ξ r) := by
  let φ : MvPolynomial (Fin n) S →ₐ[k] MvPolynomial (Fin n) S[T;T⁻¹] :=
    ξ.toAlgHom.comp ((X.p.map m).hom.comp κ.symm.toAlgHom)
  have hφ (r) : φ (κ r) = ξ ((X.p.map m).hom r) :=
    congrArg (fun r ↦ ξ ((X.p.map m).hom r)) (κ.symm_apply_apply r)
  obtain ⟨ψ, hψ⟩ := exists_map_T_eq_T_two_mul φ
  have hψC (a) : ψ (C a) = C (φ a) := by simpa using hψ a 0
  have hψT (n) : ψ (T n) = T (2 * n) := by simpa using hψ 1 n
  obtain ⟨z, Y, i, hY⟩ := X.exists_lift_iso (S := .of k (MvPolynomial (Fin n) S[T;T⁻¹])[T;T⁻¹]) y
    (CommAlgCat.ofHom (ψ.comp e.toAlgHom))
  let ε := (CommAlgCat.algEquivOfIso i).symm
  have hYr (r) : ε ((X.p.map Y).hom r) = ψ (e r) := by
    rw [hY]
    exact (CommAlgCat.algEquivOfIso i).symm_apply_apply _
  let v : X.p.obj z := ε.symm (T j)
  let u : X.p.obj z := ε.symm (C (MvPolynomial.C (T 1)))
  have hu : IsUnit u := (((isUnit_T 1).map MvPolynomial.C).map C).map ε.symm
  have hv : L.map (g ≫ Y) ω = (v * v) • L.map (f ≫ Y) ω := by
    rw [L.map_comp g, hj, L.map_smul, ← L.map_comp]
    refine congrArg (· • L.map (f ≫ Y) ω) (ε.injective ?_)
    rw [hYr, e.apply_symm_apply, map_mul, AlgEquiv.apply_symm_apply, hψT, two_mul, T_add]
  let Q : SquareRootPoint L := .ofGenerator z (u • L.map (f ≫ Y) ω)
    ((Submodule.span_singleton_smul_eq hu _).trans (span_singleton_map_eq_top L hω _))
  obtain ⟨F, ⟨hF, hF₁⟩, -⟩ := hδ.existsUnique (Q := Q) (f ≫ Y) (1 : X.p.obj z)
    Ideal.span_singleton_one
  obtain ⟨G, ⟨hG, hG₁⟩, -⟩ := hδ.existsUnique (Q := Q) (g ≫ Y) v
    (Ideal.span_singleton_eq_top.2 ((isUnit_T j).map ε.symm))
  have hFT : (X.p.map F.point).hom (E.symm (T 1)) = u :=
    map_eq_of_square_eq hω hsq F ((congrArg₂ (fun x y ↦ Q.square x y) hF₁ hF₁).trans
      ((congrArg (· • u • L.map (f ≫ Y) ω) (one_mul (1 : X.p.obj z))).trans
        ((one_smul _ _).trans (congrArg (fun φ ↦ u • L.map φ ω) hF.symm))))
  have hGT : (X.p.map G.point).hom (E.symm (T 1)) = u :=
    map_eq_of_square_eq hω hsq G ((congrArg₂ (fun x y ↦ Q.square x y) hG₁ hG₁).trans
      ((smul_comm (v * v) u (L.map (f ≫ Y) ω)).trans ((congrArg (u • ·) hv.symm).trans
        (congrArg (fun φ ↦ u • L.map φ ω) hG.symm))))
  have key {h : a ⟶ y} {H : b ⟶ Q} (e' : m ≫ H.point = h ≫ Y) (r) :
      ε ((X.p.map H.point).hom (E.symm (C r))) = ψ (e ((X.p.map h).hom r)) := by
    rw [← hYr, E.symm_apply_eq.2 (hm r).symm]
    exact congrArg ε (AlgHom.congr_fun (congrArg CommAlgCat.Hom.hom ((X.p.map_comp _ _).symm.trans
      ((congrArg X.p.map e').trans (X.p.map_comp _ _)))) r)
  have hξ (r) : φ (κ r) = ξ (E.symm (C r)) :=
    (hφ r).trans (congrArg ξ (E.symm_apply_eq.2 (hm r).symm).symm)
  let σ : MvPolynomial (Fin n) S[T;T⁻¹] →ₐ[S[T;T⁻¹]] (MvPolynomial (Fin n) S[T;T⁻¹])[T;T⁻¹] :=
    MvPolynomial.aeval fun i ↦ C (MvPolynomial.X i) * T ((2 * w i : ℕ) : ℤ)
  refine ⟨Q, ε, F, G, fun r ↦ ⟨?_, ?_⟩⟩
  · refine AlgHom.congr_fun (algHom_ext_of_laurentPolynomial E
      (φ := ε.toAlgHom.comp (X.p.map F.point).hom)
      (ψ := (IsScalarTower.toAlgHom k _ _).comp ξ.toAlgHom) (fun r ↦ ?_) ?_) r
    · exact (key hF r).trans ((congrArg ψ (hf r)).trans ((hψC _).trans (congrArg C (hξ r))))
    · exact (congrArg ε hFT).trans ((ε.apply_symm_apply _).trans (congrArg C hT.symm))
  · refine AlgHom.congr_fun (algHom_ext_of_laurentPolynomial E
      (φ := ε.toAlgHom.comp (X.p.map G.point).hom)
      (ψ := (σ.restrictScalars k).comp ξ.toAlgHom) (fun r ↦ ?_) ?_) r
    · refine (key hG r).trans ((congrArg ψ (hg r)).trans ?_)
      exact (map_aeval_scaling w (φ := φ.toRingHom) (ψ := ψ.toRingHom) hψ hC hX _).trans
        (congrArg σ (hξ r))
    · exact (congrArg ε hGT).trans ((ε.apply_symm_apply _).trans
        ((congrArg σ hT).trans (MvPolynomial.aeval_C _ _)).symm)

section

attribute [local instance] ContractingChart.commRing ContractingChart.algebra

/-- **Contracting charts of gerbes of square roots**, with their coordinates: those of the chart
over the Laurent polynomials, where the square of the generator is the variable. -/
theorem ContractingChart.exists_squareRoot_coordinates (c : X.ContractingChart) [IsDomain c.base]
    {ω : L.module c.point} (hω : Submodule.span (X.p.obj c.point) {ω} = ⊤) :
    ∃ (c' : (squareRootGerbe L).ContractingChart)
      (m : c.point ⟶ SquareRootPoint.point (L := L) c'.point)
      (δ : SquareRootPoint.root (L := L) c'.point) (ε : c'.base ≃ₐ[k] c.base[T;T⁻¹])
      (σ : Fin c'.n ≃ Fin c.n), IsRootedPoint m δ ∧
      SquareRootPoint.square (L := L) c'.point δ δ =
        (show X.p.obj (SquareRootPoint.point (L := L) c'.point) from
          c'.coordinates.symm (MvPolynomial.C (ε.symm (T 1)))) • L.map m ω ∧
      (∀ s, (X.p.map m).hom (c.coordinates.symm (MvPolynomial.C s)) =
        c'.coordinates.symm (MvPolynomial.C (ε.symm (C s)))) ∧
      ∀ i, (X.p.map m).hom (c.coordinates.symm (MvPolynomial.X (σ i))) =
        c'.coordinates.symm (MvPolynomial.X i) := by
  have := c.smooth
  let A := MvPolynomial (Fin c.n) c.base
  obtain ⟨y, e, f, g, hfg⟩ := c.exists_scaling
  obtain ⟨b, m, δ, E, hδ, hm, hsq⟩ := exists_isRootedPoint_laurentPolynomial hω
  let τ : A[T;T⁻¹] ≃ₐ[k] MvPolynomial (Fin c.n) c.base[T;T⁻¹] := AddMonoidAlgebra.commAlgEquiv k
  let ξ : X.p.obj b.point ≃ₐ[k] MvPolynomial (Fin c.n) c.base[T;T⁻¹] :=
    E.trans ((AddMonoidAlgebra.mapAlgEquiv k ℤ c.coordinates).trans τ)
  have hξ (r) : ξ ((X.p.map m).hom r) = τ (C (c.coordinates r)) :=
    congrArg τ ((congrArg _ (hm r)).trans (AddMonoidAlgebra.mapAlgHom_single _ _ _))
  have hξT : ξ (E.symm (T 1)) = MvPolynomial.C (T 1) := by
    refine (congrArg τ ((congrArg _ (E.apply_symm_apply _)).trans
      (AddMonoidAlgebra.mapAlgHom_single _ _ _))).trans ?_
    rw [map_one]
    exact AddMonoidAlgebra.commAlgEquiv_single_single _ _ _
  have hX (i) : ξ ((X.p.map m).hom (c.coordinates.symm (MvPolynomial.X i))) = MvPolynomial.X i :=
    (hξ _).trans ((congrArg (fun p ↦ τ (C p)) (c.coordinates.apply_symm_apply _)).trans
      (AddMonoidAlgebra.commAlgEquiv_single_single _ _ _))
  have hC (s) : ξ ((X.p.map m).hom (c.coordinates.symm (MvPolynomial.C s))) =
      MvPolynomial.C (C s) :=
    (hξ _).trans ((congrArg (fun p ↦ τ (C p)) (c.coordinates.apply_symm_apply _)).trans
      (AddMonoidAlgebra.commAlgEquiv_single_single _ _ _))
  have : Algebra.Smooth k c.base[T;T⁻¹] := by
    have : Algebra.Smooth (Polynomial c.base) c.base[T;T⁻¹] :=
      .of_isLocalization_Away (Polynomial.X : Polynomial c.base)
    have : IsScalarTower k (Polynomial c.base) c.base[T;T⁻¹] :=
      .of_algebraMap_eq fun a ↦ (Polynomial.toLaurent_C _).symm
    have : Algebra.Smooth c.base (Polynomial c.base) := { }
    have := Algebra.Smooth.comp k c.base (Polynomial c.base)
    exact .comp k (Polynomial c.base) c.base[T;T⁻¹]
  let c' : (squareRootGerbe L).ContractingChart :=
    { base := c.base[T;T⁻¹]
      n := c.n
      weight := fun i ↦ 2 * c.weight i
      weight_pos := fun i ↦ Nat.mul_pos two_pos (c.weight_pos i)
      point := b
      coordinates := ξ
      hasInfinitesimalLifting := hδ.hasInfinitesimalLifting c.hasInfinitesimalLifting
      exists_scaling := by
        obtain ⟨g', j, hg', hj⟩ := exists_map_eq_T_smul c.coordinates e (fun r ↦ (hfg r).1) (g := g)
          (fun r ↦ (congrArg _ (hfg r).2).trans (eval₂_one_aeval_scaling _ _)) (fun r hr ↦ by
            obtain ⟨s, -, hs⟩ := MvPolynomial.isUnit_iff_eq_C_of_isReduced.1 (hr.map c.coordinates)
            rw [(hfg r).2, hs]
            exact MvPolynomial.aeval_C _ _) hω
        exact exists_scaling_squareRoot c.weight c.coordinates e (fun r ↦ (hfg r).1)
          (fun r ↦ hg' ▸ (hfg r).2) hω hj hδ E hm hsq ξ hC hX hξT }
  exact ⟨c', m, δ, AlgEquiv.refl, Equiv.refl _, hδ, hsq.trans (congrArg (· • L.map m ω)
    (ξ.symm_apply_eq.2 hξT.symm).symm), fun s ↦ (ξ.symm_apply_eq.2 (hC s).symm).symm,
    fun i ↦ (ξ.symm_apply_eq.2 (hX i).symm).symm⟩

/-- The zero section of a contracting chart of the gerbe with the coordinates of another one. -/
theorem ContractingChart.zeroIdeal_squareRoot (c : X.ContractingChart)
    {c' : (squareRootGerbe L).ContractingChart}
    {m : c.point ⟶ SquareRootPoint.point (L := L) c'.point} (σ : Fin c'.n ≃ Fin c.n)
    (h : ∀ i, (X.p.map m).hom (c.coordinates.symm (MvPolynomial.X (σ i))) =
      c'.coordinates.symm (MvPolynomial.X i)) :
    c'.zeroIdeal = c.zeroIdeal.map (X.p.map m).hom := by
  rw [ContractingChart.zeroIdeal, ContractingChart.zeroIdeal, Ideal.map_span, ← Set.range_comp,
    ← σ.surjective.range_comp]
  exact congrArg (fun v ↦ Ideal.span (Set.range v)) (funext fun i ↦ (h i).symm)

end

/-- **Contracting charts of gerbes of square roots**: the universal square root with a generator
over a contracting chart where the line has a generator. -/
theorem ContractingChart.exists_squareRoot (c : X.ContractingChart) {ω : L.module c.point}
    (h : let _ := c.commRing; IsDomain c.base)
    (hω : Submodule.span (X.p.obj c.point) {ω} = ⊤) :
    ∃ (c' : (squareRootGerbe L).ContractingChart)
      (m : c.point ⟶ SquareRootPoint.point (L := L) c'.point)
      (δ : SquareRootPoint.root (L := L) c'.point), IsRootedPoint m δ ∧
      c'.zeroIdeal = c.zeroIdeal.map (X.p.map m).hom := by
  obtain ⟨c', m, δ, -, σ, hδ, -, -, hX⟩ := c.exists_squareRoot_coordinates hω
  exact ⟨c', m, δ, hδ, c.zeroIdeal_squareRoot σ hX⟩

end DerivedGeometry.ClassicalPrestack

end
