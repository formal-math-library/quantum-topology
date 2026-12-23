import Canon.Lemmas.MainEquivalence.Contraction.ChartVariables
import Canon.Lemmas.MainEquivalence.Truncation.OpenParts
import Canon.Lemmas.MainEquivalence.Truncation.ShrunkChart
import Mathlib.RingTheory.MvPolynomial.Ideal

/-!
# Contracting charts and open parts

The base of a contracting chart may be localised at one function. An open part that meets the zero
section contains the chart over such a smaller base: a point and its limit under the scaling lie in
the same open parts, if the limit does. So contracting steps restrict to open parts.

## Main results

* `DerivedGeometry.ClassicalPrestack.ContractingChart.exists_epi_away`
* `DerivedGeometry.ClassicalPrestack.ContractingChart.exists_restrict`
* `DerivedGeometry.ClassicalPrestack.ContractingChart.iff_of_forall_point`
* `DerivedGeometry.ClassicalPrestack.IsContractingStep.inf`
-/

noncomputable section

universe u

open CategoryTheory LaurentPolynomial

/-- **Contraction**: a polynomial that vanishes at all multiples of a point by a scaling with
positive weights vanishes at its limit, where the variables are zero. -/
theorem MvPolynomial.apply_constantCoeff_eq_zero {K S : Type*} [Field K] [Infinite K] [CommRing S]
    {n : ℕ} {w : Fin n → ℕ} (hw : ∀ i, 0 < w i) (q : MvPolynomial (Fin n) S →+* K)
    {p : MvPolynomial (Fin n) S} (h : ∀ τ : Kˣ, LaurentPolynomial.eval₂ q τ
      (aeval (fun i => LaurentPolynomial.C (X i) * T (w i : ℤ)) p) = 0) :
    q (C (constantCoeff p)) = 0 := by
  let θ : MvPolynomial (Fin n) S →+* Polynomial K :=
    eval₂Hom (Polynomial.C.comp (q.comp C)) fun i => Polynomial.C (q (X i)) * Polynomial.X ^ w i
  let σ : MvPolynomial (Fin n) S →+* (MvPolynomial (Fin n) S)[T;T⁻¹] :=
    (aeval (R := S) fun i => LaurentPolynomial.C (X i) * T (w i : ℤ)).toRingHom
  have h₁ (τ : Kˣ) : (Polynomial.evalRingHom (τ : K)).comp θ =
      (LaurentPolynomial.eval₂ q τ).comp σ :=
    ringHom_ext (fun r => by simp [θ, σ]) fun i => by simp [θ, σ]
  have h₂ : (Polynomial.evalRingHom (0 : K)).comp θ = (q.comp C).comp constantCoeff :=
    ringHom_ext (fun r => by simp [θ]) fun i => by simp [θ, (hw i).ne']
  have h₃ : Polynomial.X * θ p = 0 := Polynomial.funext fun τ => by
    rcases eq_or_ne τ 0 with rfl | hτ
    · simp
    · have h₀ : Polynomial.eval τ (θ p) = 0 :=
        (RingHom.congr_fun (h₁ (Units.mk0 τ hτ)) p).trans (h (Units.mk0 τ hτ))
      rw [Polynomial.eval_mul, h₀, mul_zero, Polynomial.eval_zero]
  have h₄ : θ p = 0 := (mul_eq_zero.1 h₃).resolve_left Polynomial.X_ne_zero
  exact (RingHom.congr_fun h₂ p).symm.trans (by simp [h₄])

namespace DerivedGeometry.ClassicalPrestack

attribute [local instance] ContractingChart.commRing ContractingChart.algebra
  ContractingChart.smooth ContractingChart.smooth_point

variable {k : Type u} [Field k] {X : ClassicalPrestack k}

namespace ContractingChart

variable (c : X.ContractingChart)

attribute [local instance] MvPolynomial.algebraMvPolynomial in
/-- **A contracting chart over a localisation of its base.** -/
theorem exists_epi_away (s : c.base) : ∃ (c' : X.ContractingChart) (g : c.point ⟶ c'.point),
    Epi g ∧ c'.zeroIdeal = c.zeroIdeal.map (X.p.map g).hom ∧
      Nonempty (Localization.Away s ≃ₐ[k] c'.base) ∧
      ∀ {x : X.obj} (f : c.point ⟶ x), (∃ f', g ≫ f' = f) ↔
        IsUnit ((X.p.map f).hom (c.coordinates.symm (MvPolynomial.C s))) := by
  let S := Localization.Away s
  let P := MvPolynomial (Fin c.n) c.base
  let Q := MvPolynomial (Fin c.n) S
  let φ : P →ₐ[k] Q := MvPolynomial.mapAlgHom (IsScalarTower.toAlgHom k c.base S)
  let _ : Algebra (X.p.obj c.point) Q := (φ.comp c.coordinates.toAlgHom).toRingHom.toAlgebra
  have : IsScalarTower k (X.p.obj c.point) Q :=
    IsScalarTower.of_algebraMap_eq fun r => ((φ.comp c.coordinates.toAlgHom).commutes r).symm
  have hloc : IsLocalization.Away (c.coordinates.symm (MvPolynomial.C s)) Q := by
    have h := IsLocalization.isLocalization_of_base_ringEquiv
      ((Submonoid.powers s).map (MvPolynomial.C (σ := Fin c.n))) Q
      c.coordinates.symm.toRingEquiv
    rw [Submonoid.map_powers, Submonoid.map_powers] at h
    exact h
  obtain ⟨b, g, e, hg⟩ := X.exists_lift_iso c.point
    (CommAlgCat.ofHom (IsScalarTower.toAlgHom k (X.p.obj c.point) Q))
  obtain ⟨y, ey, f₀, g₀, hy⟩ := c.exists_scaling
  let ψ : P[T;T⁻¹] →ₐ[k] Q[T;T⁻¹] := AddMonoidAlgebra.mapAlgHom ℤ φ
  obtain ⟨y', t, e', ht⟩ := X.exists_lift_iso y
    (CommAlgCat.ofHom (ψ.comp ey.toAlgHom) : X.p.obj y ⟶ CommAlgCat.of k Q[T;T⁻¹])
  have key (q : P → P[T;T⁻¹]) (q' : Q →ₐ[k] Q[T;T⁻¹]) (h : ∀ p, ψ (q p) = q' (φ p))
      (f : c.point ⟶ y) (hf : ∀ a, ey ((X.p.map f).hom a) = q (c.coordinates a)) :
      ∃ f' : b ⟶ y', ∀ a, (CommAlgCat.algEquivOfIso e').symm ((X.p.map f').hom a) =
        q' ((CommAlgCat.algEquivOfIso e).symm a) := by
    obtain ⟨f', hf', -⟩ := X.exists_factor g (f ≫ t) (e.inv ≫ CommAlgCat.ofHom q' ≫ e'.hom) (by
      rw [Functor.map_comp, ht, hg, Category.assoc, Iso.hom_inv_id_assoc]
      ext r
      refine congrArg e'.hom.hom ?_
      change ψ (ey ((X.p.map f).hom r)) = q' (φ (c.coordinates r))
      rw [hf, h])
    refine ⟨f', fun a => ?_⟩
    rw [hf']
    exact (CommAlgCat.algEquivOfIso e').symm_apply_apply _
  obtain ⟨f', hf'⟩ := key C (IsScalarTower.toAlgHom k Q Q[T;T⁻¹])
    (fun p => AddMonoidAlgebra.mapAlgHom_single φ 0 p) f₀ fun a => (hy a).1
  obtain ⟨g', hg'⟩ := key _ ((MvPolynomial.aeval fun i => C (MvPolynomial.X i) *
    T (c.weight i : ℤ)).restrictScalars k) (mapAlgHom_aeval _ c.weight) g₀ fun a => (hy a).2
  refine ⟨{
    base := S
    smooth := by
      have := Algebra.Smooth.of_isLocalization_Away (R := c.base) (A := S) s
      exact Algebra.Smooth.comp k c.base S
    n := c.n
    weight := c.weight
    weight_pos := c.weight_pos
    point := b
    coordinates := (CommAlgCat.algEquivOfIso e).symm
    hasInfinitesimalLifting := c.hasInfinitesimalLifting.of_isLocalization
      (c.coordinates.symm (MvPolynomial.C s)) e hg
    exists_scaling := ⟨y', (CommAlgCat.algEquivOfIso e').symm, f', g', fun a => ⟨hf' a, hg' a⟩⟩ },
    g, epi_of_isLocalization (c.coordinates.symm (MvPolynomial.C s)) e hg, ?_, ⟨.refl⟩,
    fun f => exists_comp_eq_iff (c.coordinates.symm (MvPolynomial.C s)) e hg f⟩
  have h (i : Fin c.n) : (X.p.map g).hom (c.coordinates.symm (MvPolynomial.X i)) =
      e.hom.hom (MvPolynomial.X i) := by
    rw [hg]
    refine congrArg e.hom.hom ((congrArg φ (c.coordinates.apply_symm_apply _)).trans ?_)
    exact MvPolynomial.map_X _ i
  change Ideal.span (Set.range fun i => e.hom.hom (MvPolynomial.X i)) = Ideal.map _
    (Ideal.span (Set.range fun i => c.coordinates.symm (MvPolynomial.X i)))
  rw [Ideal.map_span, ← Set.range_comp]
  exact congrArg (fun F => Ideal.span (Set.range F)) (funext fun i => (h i).symm)

/-- The same without the uniqueness of maps to points on the smaller chart. -/
theorem exists_away (s : c.base) : ∃ (c' : X.ContractingChart) (g : c.point ⟶ c'.point),
    c'.zeroIdeal = c.zeroIdeal.map (X.p.map g).hom ∧ Nonempty (Localization.Away s ≃+* c'.base) ∧
      ∀ {x : X.obj} (f : c.point ⟶ x), (∃ f', g ≫ f' = f) ↔
        IsUnit ((X.p.map f).hom (c.coordinates.symm (MvPolynomial.C s))) := by
  obtain ⟨c', g, -, hz, ⟨e⟩, hg⟩ := c.exists_epi_away s
  exact ⟨c', g, hz, ⟨e.toRingEquiv⟩, hg⟩

/-- The functions that vanish on the zero section. -/
theorem mem_zeroIdeal_iff (a : X.p.obj c.point) :
    a ∈ c.zeroIdeal ↔ MvPolynomial.constantCoeff (c.coordinates a) = 0 := by
  have h₁ : c.zeroIdeal = (MvPolynomial.idealOfVars (Fin c.n) c.base).comap
      c.coordinates.toRingEquiv := by
    rw [← Ideal.map_symm, Ideal.map_span, ← Set.range_comp]
    rfl
  rw [h₁, Ideal.mem_comap, ← pow_one (MvPolynomial.idealOfVars _ _),
    MvPolynomial.mem_pow_idealOfVars_iff']
  simp [MvPolynomial.constantCoeff_eq, Finsupp.degree_eq_zero_iff]

/-- The limit of a point of a contracting chart outside an open part lies outside it. -/
theorem apply_eq_zero [Infinite k] {W : ObjectProperty X.obj} {I : Ideal (X.p.obj c.point)}
    (hI : ∀ (y : X.obj) (f : c.point ⟶ y), W y ↔ I.map (X.p.map f).hom = ⊤)
    (q : X.p.obj c.point →ₐ[k] k) (hq : ∀ r ∈ I, q r = 0) {r : X.p.obj c.point} (hr : r ∈ I) :
    q (c.coordinates.symm (MvPolynomial.C (MvPolynomial.constantCoeff (c.coordinates r)))) = 0 := by
  obtain ⟨y, e, f₁, g₁, hy⟩ := c.exists_scaling
  let Q : MvPolynomial (Fin c.n) c.base →ₐ[k] k := q.comp c.coordinates.symm.toAlgHom
  refine MvPolynomial.apply_constantCoeff_eq_zero c.weight_pos Q.toRingHom fun τ => ?_
  let E : X.p.obj y →ₐ[k] k :=
    { (LaurentPolynomial.eval₂ Q.toRingHom τ).comp e.toRingEquiv.toRingHom with
      commutes' := fun a => by
        refine (congrArg (LaurentPolynomial.eval₂ Q.toRingHom τ) (e.commutes a)).trans ?_
        exact (eval₂_C _ _ (algebraMap k _ a)).trans (Q.commutes a) }
  obtain ⟨z, t, hz, ht⟩ := exists_point y E
  have hWz : ¬ W z := fun h => by
    obtain ⟨r, hr, hr'⟩ := (map_eq_top_iff hz (f₁ ≫ t) I).1 ((hI z _).1 h)
    have h₁ : E ((X.p.map f₁).hom r) = 0 := by
      refine (congrArg (LaurentPolynomial.eval₂ Q.toRingHom τ) (hy r).1).trans ?_
      refine (eval₂_C _ _ _).trans ?_
      exact (congrArg q (c.coordinates.symm_apply_apply r)).trans (hq r hr)
    rw [Functor.map_comp] at hr'
    exact hr' ((ht _).trans ((congrArg _ h₁).trans (map_zero _)))
  have h₁ : (X.p.map (g₁ ≫ t)).hom r = 0 := by
    by_contra h
    exact hWz ((hI z _).2 ((map_eq_top_iff hz _ I).2 ⟨r, hr, h⟩))
  rw [Functor.map_comp] at h₁
  have h₂ : E ((X.p.map g₁).hom r) = 0 := hz.1 (((ht _).symm.trans h₁).trans (map_zero _).symm)
  exact (congrArg (LaurentPolynomial.eval₂ Q.toRingHom τ) (hy r).2).symm.trans h₂

variable [IsAlgClosed k]

/-- **The points over the ground field decide** which part of a contracting chart lies in an open
part. -/
theorem iff_of_forall_point {U : ObjectProperty X.obj} (hU : X.IsOpenPart U)
    (h : ∀ (x : X.obj) (f : c.point ⟶ x), Function.Bijective (algebraMap k (X.p.obj x)) →
      (U x ↔ c.zeroIdeal.map (X.p.map f).hom = ⊤)) {y : X.obj} (f : c.point ⟶ y) :
    U y ↔ c.zeroIdeal.map (X.p.map f).hom = ⊤ := by
  obtain ⟨I, hI⟩ := hU.exists_ideal c.point
  rw [hI y f]
  exact ⟨map_eq_top_of_forall_point (fun x g hx hg => (h x g hx).1 ((hI x g).2 hg)) f,
    map_eq_top_of_forall_point (fun x g hx hg => (hI x g).1 ((h x g hx).2 hg)) f⟩

/-- **An open part that meets the zero section** contains the contracting chart over a smaller
base. -/
theorem exists_restrict {W : ObjectProperty X.obj} (hW : X.IsOpenPart W) {x : X.obj}
    (hx : Function.Bijective (algebraMap k (X.p.obj x))) (f : c.point ⟶ x)
    (hf : c.zeroIdeal.map (X.p.map f).hom ≠ ⊤) (hWx : W x) :
    ∃ (c' : X.ContractingChart) (g : c.point ⟶ c'.point), W c'.point ∧
      c'.zeroIdeal = c.zeroIdeal.map (X.p.map g).hom ∧ ∃ f' : c'.point ⟶ x, g ≫ f' = f := by
  obtain ⟨I, hI⟩ := hW.exists_ideal c.point
  obtain ⟨i, hi, hfi⟩ := (map_eq_top_iff hx f I).1 ((hI x f).1 hWx)
  let s := MvPolynomial.constantCoeff (c.coordinates i)
  let u := c.coordinates.symm (MvPolynomial.C s)
  have hu : u - i ∈ c.zeroIdeal := (c.mem_zeroIdeal_iff _).2 (by simp [u, s])
  have hfu : (X.p.map f).hom u = (X.p.map f).hom i := by
    rw [← sub_eq_zero, ← map_sub]
    by_contra h
    exact hf ((map_eq_top_iff hx f _).2 ⟨_, hu, h⟩)
  obtain ⟨c', g, hz, -, hg⟩ := c.exists_away s
  refine ⟨c', g, ?_, hz, (hg f).2 (hfu ▸ isUnit_of_bijective hx hfi)⟩
  by_contra hWc
  have hgu : IsUnit ((X.p.map g).hom u) := (hg g).1 ⟨𝟙 _, Category.comp_id _⟩
  have hI' (y : X.obj) (f : c'.point ⟶ y) :
      W y ↔ (I.map (X.p.map g).hom).map (X.p.map f).hom = ⊤ := by
    rw [hI y (g ≫ f), map_comp_eq]
  obtain ⟨q, hq⟩ : ∃ q : X.p.obj c'.point →ₐ[k] k, ∀ r ∈ I.map (X.p.map g).hom, q r = 0 := by
    by_contra! h
    refine hWc ((hI _ g).2 ((Ideal.eq_top_iff_one _).2 ?_))
    obtain ⟨n, hn⟩ := FurtherNotions.WeightFiltration.exists_pow_mem_of_forall_point
      (I := I.map (X.p.map g).hom) (f := 1) fun q hq => by
        obtain ⟨r, hr, hr'⟩ := h q
        exact (hr' (hq r hr)).elim
    rwa [one_pow] at hn
  have h₁ : (X.p.map g).hom u - (X.p.map g).hom i ∈ c'.zeroIdeal := by
    rw [hz, ← map_sub]
    exact Ideal.mem_map_of_mem _ hu
  rw [mem_zeroIdeal_iff, map_sub, map_sub, sub_eq_zero] at h₁
  have h₀ := c'.apply_eq_zero hI' q hq (Ideal.mem_map_of_mem _ hi)
  rw [← h₁] at h₀
  exact ((((hgu.map c'.coordinates).map MvPolynomial.constantCoeff).map MvPolynomial.C).map
    c'.coordinates.symm).map q |>.ne_zero h₀

end ContractingChart

/-- **Contracting steps restrict** to open parts. -/
theorem IsContractingStep.inf [IsAlgClosed k] {U U' W : ObjectProperty X.obj}
    (h : X.IsContractingStep U U') (hU' : X.IsOpenPart U') (hW : X.IsOpenPart W) :
    X.IsContractingStep (U ⊓ W) (U' ⊓ W) where
  le x hx := ⟨h.le x hx.1, hx.2⟩
  exists_chart x hx hx' hn := by
    have hUx : ¬ U x := fun h => hn ⟨h, hx'.2⟩
    obtain ⟨c, hc', ⟨f⟩, hc⟩ := h.exists_chart x hx hx'.1 hUx
    obtain ⟨c', g, hWc, hz, f', -⟩ :=
      c.exists_restrict hW hx f (fun h => hUx ((hc x f).2 h)) hx'.2
    refine ⟨c', ⟨hU'.of_hom g hc', hWc⟩, ⟨f'⟩, fun y t => ?_⟩
    rw [hz, ← map_comp_eq, ← hc]
    exact ⟨fun h => h.1, fun h => ⟨h, hW.of_hom t hWc⟩⟩

end DerivedGeometry.ClassicalPrestack

end
