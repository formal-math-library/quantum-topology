import Canon.AlgebraicGeometry.Variety.RationalCurve
import Mathlib.AlgebraicGeometry.ProjectiveSpectrum.Basic
import Mathlib.RingTheory.MvPolynomial.Homogeneous

universe u

open CategoryTheory AlgebraicGeometry Polynomial LaurentPolynomial HomogeneousLocalization
open scoped DualNumber

namespace NT.Witnesses.AlgebraicGeometry.Variety.RationalCurve

attribute [local instance] MvPolynomial.gradedAlgebra

/-- A ring hom on `MvPolynomial σ k` scaled by `c` on every variable scales a homogeneous
polynomial of degree `m` by `c ^ m`. -/
theorem map_eq_pow_mul_of_isHomogeneous {σ k S : Type*} [CommSemiring k] [CommSemiring S]
    (b₀ b₁ : MvPolynomial σ k →+* S) (c : S)
    (hC : ∀ a, b₁ (MvPolynomial.C a) = b₀ (MvPolynomial.C a))
    (hX : ∀ i, b₁ (MvPolynomial.X i) = c * b₀ (MvPolynomial.X i)) {p : MvPolynomial σ k} {m : ℕ}
    (hp : p.IsHomogeneous m) : b₁ p = c ^ m * b₀ p := by
  classical
  conv_lhs => rw [p.as_sum]
  conv_rhs => rw [p.as_sum]
  rw [map_sum, map_sum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun d hd => ?_
  have hdeg := hp (MvPolynomial.mem_support_iff.mp hd)
  rw [MvPolynomial.monomial_eq, map_mul, map_mul, hC, map_finsuppProd, map_finsuppProd]
  simp only [map_pow, hX, mul_pow]
  rw [Finsupp.prod_mul]
  have hc : (d.prod fun _ e => c ^ e) = c ^ m := by
    rw [Finsupp.prod, Finset.prod_pow_eq_pow_sum, ← hdeg]
    simp [Finsupp.weight_apply, Finsupp.sum]
  simp only [hc]
  ring

variable (k : Type u) [Field k]

/-- The grading of `k[X₀, X₁]` by total degree. -/
noncomputable abbrev grading : ℕ → Submodule k (MvPolynomial (Fin 2) k) :=
  MvPolynomial.homogeneousSubmodule (Fin 2) k

/-- The projective line `ℙ¹_k = Proj k[X₀, X₁]`. -/
noncomputable abbrev P1 : Scheme.{u} := Proj (grading k)

/-- The structure map `ℙ¹_k → Spec k`. -/
noncomputable def P1Hom : P1 k ⟶ Spec (.of k) :=
  Proj.toSpecZero (grading k) ≫ Spec.map (CommRingCat.ofHom (algebraMap k (grading k 0)))

variable {k}

/-- The coordinates `X₀, X₁` have degree one. -/
theorem X_mem (i : Fin 2) : MvPolynomial.X i ∈ grading k 1 :=
  (MvPolynomial.mem_homogeneousSubmodule _ _).2 (MvPolynomial.isHomogeneous_X _ _)

/-- `X₀ X₁` has degree two. -/
theorem X01_mem : (MvPolynomial.X 0 * MvPolynomial.X 1 : MvPolynomial (Fin 2) k) ∈ grading k 2 :=
  SetLike.mul_mem_graded (X_mem 0) (X_mem 1)

/-- The ring map `k[X₀, X₁]_{(g)} → S` induced by `e : k[X₀, X₁] → S` with `e g` a unit. -/
noncomputable def chartHom {S : Type u} [CommRing S] (g : MvPolynomial (Fin 2) k)
    (e : MvPolynomial (Fin 2) k →+* S) (he : IsUnit (e g)) : Away (grading k) g →+* S :=
  (Localization.awayLift e g he).comp (algebraMap (Away (grading k) g) (Localization.Away g))

theorem chartHom_eq {S : Type u} [CommRing S] {g : MvPolynomial (Fin 2) k}
    {e e' : MvPolynomial (Fin 2) k →+* S} (h : e = e') (he : IsUnit (e g)) (he' : IsUnit (e' g)) :
    chartHom g e he = chartHom g e' he' := by
  subst h; rfl

theorem awayLift_comp {S S' : Type u} [CommRing S] [CommRing S'] (g : MvPolynomial (Fin 2) k)
    (e : MvPolynomial (Fin 2) k →+* S) (he : IsUnit (e g)) (ρ : S →+* S') :
    ρ.comp (Localization.awayLift e g he) = Localization.awayLift (ρ.comp e) g (he.map ρ) :=
  IsLocalization.ringHom_ext (Submonoid.powers g) (by
    rw [RingHom.comp_assoc]
    simp only [Localization.awayLift, IsLocalization.Away.lift, IsLocalization.lift_comp])

theorem chartHom_comp {S S' : Type u} [CommRing S] [CommRing S'] (g : MvPolynomial (Fin 2) k)
    (e : MvPolynomial (Fin 2) k →+* S) (he : IsUnit (e g)) (ρ : S →+* S') :
    ρ.comp (chartHom g e he) = chartHom g (ρ.comp e) (he.map ρ) := by
  rw [chartHom, chartHom, ← RingHom.comp_assoc, awayLift_comp]

theorem chartHom_fromZeroRingHom {S : Type u} [CommRing S] (g : MvPolynomial (Fin 2) k)
    (e : MvPolynomial (Fin 2) k →+* S) (he : IsUnit (e g)) (a : grading k 0) :
    chartHom g e he (fromZeroRingHom (grading k) _ a) = e a := by
  simp only [chartHom, RingHom.comp_apply, HomogeneousLocalization.algebraMap_apply]
  have : (fromZeroRingHom (grading k) (Submonoid.powers g) a).val =
      algebraMap _ (Localization.Away g) (a : MvPolynomial (Fin 2) k) := by
    rw [← Localization.mk_one_eq_algebraMap]; rfl
  rw [this]
  simp only [Localization.awayLift, IsLocalization.Away.lift, IsLocalization.lift_eq]

theorem chartHom_awayMap {S : Type u} [CommRing S] {f g x : MvPolynomial (Fin 2) k}
    (hg : g ∈ grading k 1) (hx : x = f * g)
    (b : MvPolynomial (Fin 2) k →+* S) (hb : IsUnit (b x)) (hf : IsUnit (b f)) :
    (chartHom x b hb).comp (awayMap (grading k) hg hx) = chartHom f b hf := by
  ext a
  simp only [chartHom, RingHom.comp_apply, HomogeneousLocalization.algebraMap_apply,
    val_awayMap]
  rw [← RingHom.comp_apply (Localization.awayLift b x hb)]
  congr 1
  refine IsLocalization.ringHom_ext (Submonoid.powers f) ?_
  rw [RingHom.comp_assoc]
  simp only [Localization.awayLift, IsLocalization.Away.lift, IsLocalization.lift_comp]

/-- `γ` on `k[X₀, X₁]_{(X₀X₁)}` does not change when `b` is rescaled by `c` on each variable. -/
theorem chartHom_X01_eq {S : Type u} [CommRing S] (b₀ b₁ : MvPolynomial (Fin 2) k →+* S) (c : S)
    (hC : ∀ a, b₁ (MvPolynomial.C a) = b₀ (MvPolynomial.C a))
    (hX : ∀ i, b₁ (MvPolynomial.X i) = c * b₀ (MvPolynomial.X i))
    (hb₀ : IsUnit (b₀ (MvPolynomial.X 0 * MvPolynomial.X 1)))
    (hb₁ : IsUnit (b₁ (MvPolynomial.X 0 * MvPolynomial.X 1))) :
    chartHom _ b₀ hb₀ = chartHom _ b₁ hb₁ := by
  ext a
  obtain ⟨n, p, hp, rfl⟩ := Away.mk_surjective (grading k) X01_mem a
  obtain ⟨v₀, hv₀⟩ := isUnit_iff_exists_inv.mp hb₀
  obtain ⟨v₁, hv₁⟩ := isUnit_iff_exists_inv.mp hb₁
  simp only [chartHom, RingHom.comp_apply, HomogeneousLocalization.algebraMap_apply, Away.val_mk]
  rw [Localization.awayLift_mk b₀ _ p v₀ hv₀ n, Localization.awayLift_mk b₁ _ p v₁ hv₁ n]
  have hp' := (MvPolynomial.mem_homogeneousSubmodule _ _).1 hp
  have hx : (MvPolynomial.X 0 * MvPolynomial.X 1 : MvPolynomial (Fin 2) k).IsHomogeneous 2 :=
    (MvPolynomial.isHomogeneous_X _ _).mul (MvPolynomial.isHomogeneous_X _ _)
  rw [map_eq_pow_mul_of_isHomogeneous b₀ b₁ c hC hX hp']
  rw [map_eq_pow_mul_of_isHomogeneous b₀ b₁ c hC hX hx] at hv₁
  have hv : v₀ = c ^ 2 * v₁ := by
    linear_combination (-v₀) * hv₁ + (c ^ 2 * v₁) * hv₀
  rw [hv, smul_eq_mul, mul_comm n 2, pow_mul, mul_pow]
  ring

variable (k) in
/-- Chart data of a morphism `ℙ¹_R → ℙ¹_k`: maps `e₀, e₁` of `k[X₀, X₁]` into the two
coordinate rings `R[t]`, `R[s]` inverting `X₀`, resp. `X₁`, whose Laurent images `b₀, b₁` differ
by the scalar `c` on each variable. -/
structure ChartData (R : Type u) [CommRing R] [Algebra k R] where
  /-- The chart `t ≠ ∞`, inverting `X₀`. -/
  e₀ : MvPolynomial (Fin 2) k →+* R[X]
  /-- The chart `s ≠ ∞`, inverting `X₁`. -/
  e₁ : MvPolynomial (Fin 2) k →+* R[X]
  /-- `e₀` on the overlap. -/
  b₀ : MvPolynomial (Fin 2) k →+* R[T;T⁻¹]
  /-- `e₁` on the overlap, `s = t⁻¹`. -/
  b₁ : MvPolynomial (Fin 2) k →+* R[T;T⁻¹]
  /-- The ratio `b₁ / b₀` on the variables. -/
  c : R[T;T⁻¹]
  he₀ : IsUnit (e₀ (MvPolynomial.X 0))
  he₁ : IsUnit (e₁ (MvPolynomial.X 1))
  hb₀ : IsUnit (b₀ (MvPolynomial.X 0 * MvPolynomial.X 1))
  hb₁ : IsUnit (b₁ (MvPolynomial.X 0 * MvPolynomial.X 1))
  hC₀ : ∀ a, e₀ (MvPolynomial.C a) = algebraMap k R[X] a
  hC₁ : ∀ a, e₁ (MvPolynomial.C a) = algebraMap k R[X] a
  hL₀ : toLaurent.comp e₀ = b₀
  hL₁ : ((invert (R := R)).toAlgHom.toRingHom.comp toLaurent).comp e₁ = b₁
  hbC : ∀ a, b₁ (MvPolynomial.C a) = b₀ (MvPolynomial.C a)
  hbX : ∀ i, b₁ (MvPolynomial.X i) = c * b₀ (MvPolynomial.X i)

namespace ChartData

variable {R : Type u} [CommRing R] [Algebra k R] (D : ChartData k R)

/-- The chart `Spec R[t] → ℙ¹_k`. -/
noncomputable def chart₀ : Spec (.of R[X]) ⟶ P1 k :=
  Spec.map (CommRingCat.ofHom (chartHom _ D.e₀ D.he₀)) ≫ Proj.awayι (grading k) _ (X_mem 0) one_pos

/-- The chart `Spec R[s] → ℙ¹_k`. -/
noncomputable def chart₁ : Spec (.of R[X]) ⟶ P1 k :=
  Spec.map (CommRingCat.ofHom (chartHom _ D.e₁ D.he₁)) ≫ Proj.awayι (grading k) _ (X_mem 1) one_pos

theorem chart_over (g : MvPolynomial (Fin 2) k) (hg : g ∈ grading k 1)
    (e : MvPolynomial (Fin 2) k →+* R[X]) (he : IsUnit (e g))
    (hC : ∀ a, e (MvPolynomial.C a) = algebraMap k R[X] a) :
    (Spec.map (CommRingCat.ofHom (chartHom g e he)) ≫ Proj.awayι (grading k) g hg one_pos) ≫
      P1Hom k = Spec.map (CommRingCat.ofHom (algebraMap k R[X])) := by
  rw [P1Hom, Category.assoc, Proj.awayι_toSpecZero_assoc, ← Spec.map_comp, ← Spec.map_comp]
  congr 1
  refine CommRingCat.hom_ext (RingHom.ext fun a => ?_)
  simp only [CommRingCat.hom_comp, CommRingCat.hom_ofHom, RingHom.comp_apply,
    chartHom_fromZeroRingHom, SetLike.GradeZero.coe_algebraMap]
  rw [MvPolynomial.algebraMap_eq, hC]

/-- The morphism `ℙ¹_R → ℙ¹_k` of the chart data. -/
noncomputable def toLineMap : ProjectiveLineMap (P1Hom k) R where
  chart₀ := D.chart₀
  chart₁ := D.chart₁
  chart₀_over := chart_over _ _ _ _ D.hC₀
  chart₁_over := chart_over _ _ _ _ D.hC₁
  glue := by
    have h₀ : Spec.map (CommRingCat.ofHom toLaurent) ≫
        Spec.map (CommRingCat.ofHom (chartHom _ D.e₀ D.he₀)) =
        Spec.map (CommRingCat.ofHom (chartHom _ D.b₀ D.hb₀)) ≫
          Spec.map (CommRingCat.ofHom (awayMap (grading k) (X_mem 1) rfl)) := by
      rw [← Spec.map_comp, ← Spec.map_comp, ← CommRingCat.ofHom_comp, ← CommRingCat.ofHom_comp,
        chartHom_comp, chartHom_awayMap]
      · exact congrArg _ (congrArg _ (chartHom_eq D.hL₀ _ _))
      · exact isUnit_of_mul_isUnit_left (by rw [← map_mul]; exact D.hb₀)
    have h₁ : Spec.map (CommRingCat.ofHom ((invert (R := R)).toAlgHom.toRingHom.comp toLaurent)) ≫
        Spec.map (CommRingCat.ofHom (chartHom _ D.e₁ D.he₁)) =
        Spec.map (CommRingCat.ofHom (chartHom _ D.b₀ D.hb₀)) ≫
          Spec.map (CommRingCat.ofHom (awayMap (grading k) (X_mem 0) (mul_comm _ _))) := by
      rw [← Spec.map_comp, ← Spec.map_comp, ← CommRingCat.ofHom_comp, ← CommRingCat.ofHom_comp,
        chartHom_comp, chartHom_X01_eq D.b₀ D.b₁ D.c D.hbC D.hbX D.hb₀ D.hb₁, chartHom_awayMap]
      · exact congrArg _ (congrArg _ (chartHom_eq D.hL₁ _ _))
      · exact isUnit_of_mul_isUnit_right (by rw [← map_mul]; exact D.hb₁)
    rw [chart₀, chart₁, ← Category.assoc, h₀, Category.assoc, Proj.SpecMap_awayMap_awayι,
      ← Category.assoc, h₁, Category.assoc, Proj.SpecMap_awayMap_awayι]

end ChartData

/-- Precomposing a chart with a ring map of the coordinate ring. -/
theorem map_chart {R R' : Type u} [CommRing R] [CommRing R'] (g : MvPolynomial (Fin 2) k)
    (hg : g ∈ grading k 1) (e : MvPolynomial (Fin 2) k →+* R[X]) (he : IsUnit (e g))
    (e' : MvPolynomial (Fin 2) k →+* R'[X]) (he' : IsUnit (e' g)) (ρ : R[X] →+* R'[X])
    (h : ρ.comp e = e') :
    Spec.map (CommRingCat.ofHom ρ) ≫ Spec.map (CommRingCat.ofHom (chartHom g e he)) ≫
      Proj.awayι (grading k) g hg one_pos =
      Spec.map (CommRingCat.ofHom (chartHom g e' he')) ≫ Proj.awayι (grading k) g hg one_pos := by
  rw [← Category.assoc, ← Spec.map_comp, ← CommRingCat.ofHom_comp, chartHom_comp,
    chartHom_eq h]

/-- `(t⁻¹ - δ t⁻²)(t + δ) = 1` when `δ² = 0`. -/
theorem translate_key {R : Type u} [CommRing R] (δ : R) (hδ : δ * δ = 0) :
    (T (-1) - LaurentPolynomial.C δ * T (-2)) * (T 1 + LaurentPolynomial.C δ) = 1 := by
  have h1 : (T (-1) * T 1 : R[T;T⁻¹]) = 1 := by rw [← T_add]; simp
  have h2 : (T (-2) * T 1 : R[T;T⁻¹]) = T (-1) := by rw [← T_add]; norm_num
  have h3 : (LaurentPolynomial.C δ * LaurentPolynomial.C δ : R[T;T⁻¹]) = 0 := by
    rw [← map_mul, hδ, map_zero]
  linear_combination h1 - LaurentPolynomial.C δ * h2 - T (-2) * h3

variable (k) in
/-- The chart data of `t ↦ t + δ` (so `s ↦ s - δ s²`), for `δ ∈ R` with `δ² = 0`: for `δ = 0` the
identity of `ℙ¹`, for `δ = ε` its first-order deformation along the vector field `∂/∂t`. -/
noncomputable def translate (R : Type u) [CommRing R] [Algebra k R] (δ : R) (hδ : δ * δ = 0) :
    ChartData k R where
  e₀ := MvPolynomial.eval₂Hom (algebraMap k R[X]) ![1, Polynomial.X + Polynomial.C δ]
  e₁ := MvPolynomial.eval₂Hom (algebraMap k R[X])
    ![Polynomial.X - Polynomial.C δ * Polynomial.X ^ 2, 1]
  b₀ := MvPolynomial.eval₂Hom (algebraMap k R[T;T⁻¹]) ![1, T 1 + LaurentPolynomial.C δ]
  b₁ := MvPolynomial.eval₂Hom (algebraMap k R[T;T⁻¹])
    ![T (-1) - LaurentPolynomial.C δ * T (-2), 1]
  c := T (-1) - LaurentPolynomial.C δ * T (-2)
  he₀ := by simp
  he₁ := by simp
  hb₀ := by
    simpa using IsUnit.of_mul_eq_one _ ((mul_comm _ _).trans (translate_key δ hδ))
  hb₁ := by simpa using IsUnit.of_mul_eq_one _ (translate_key δ hδ)
  hC₀ a := by simp
  hC₁ a := by simp
  hL₀ := MvPolynomial.ringHom_ext (fun a => by simp) (fun i => by fin_cases i <;> simp)
  hL₁ := MvPolynomial.ringHom_ext (fun a => by simp) (fun i => by fin_cases i <;> simp)
  hbC a := by simp
  hbX i := by
    fin_cases i
    · simp
    · simpa using (translate_key δ hδ).symm

/-- On the chart `t ≠ ∞`, the curve `t ↦ t + δ` pulls the coordinate `X₁/X₀` back to `t + δ`;
for `δ = 0` this is `t`, so the curve is not constant. -/
theorem translate_chartHom_coord (R : Type u) [CommRing R] [Algebra k R] (δ : R)
    (hδ : δ * δ = 0) :
    chartHom _ (translate k R δ hδ).e₀ (translate k R δ hδ).he₀
      (Away.mk (grading k) (X_mem 0) 1 (MvPolynomial.X 1) (by simpa using X_mem 1)) =
      Polynomial.X + Polynomial.C δ := by
  obtain ⟨v, hv⟩ := isUnit_iff_exists_inv.mp (translate k R δ hδ).he₀
  simp only [chartHom, RingHom.comp_apply, HomogeneousLocalization.algebraMap_apply, Away.val_mk]
  rw [Localization.awayLift_mk _ _ _ v hv 1]
  simp only [translate, MvPolynomial.coe_eval₂Hom, MvPolynomial.eval₂_X] at hv ⊢
  simp_all

variable (k) in
/-- The identity rational curve `ℙ¹_k → ℙ¹_k = Proj k[X₀, X₁]`, on the charts `t = X₁/X₀` and
`s = X₀/X₁`: a line, non-constant. -/
noncomputable def idLine : ProjectiveLineMap (P1Hom k) k :=
  (translate k k 0 (mul_zero 0)).toLineMap

variable (k) in
/-- The first-order deformation `t ↦ t + ε` of the identity curve of `ℙ¹_k`: the global section
`∂/∂t` of `T_{ℙ¹} = 𝒪(2)`, nonzero at `t = 0` and vanishing to order two at `∞`. -/
noncomputable def idLineDeformation : (idLine k).Deformation where
  toProjectiveLineMap := (translate k k[ε] ε DualNumber.eps_mul_eps).toLineMap
  restrict₀ := map_chart _ _ _ _ _ _ _ (MvPolynomial.ringHom_ext
    (fun a => by simp [translate, Polynomial.algebraMap_apply])
    (fun i => by fin_cases i <;> simp [translate]))
  restrict₁ := map_chart _ _ _ _ _ _ _ (MvPolynomial.ringHom_ext
    (fun a => by simp [translate, Polynomial.algebraMap_apply])
    (fun i => by fin_cases i <;> simp [translate]))

/-- The identity rational curve `ℙ¹_ℚ → ℙ¹_ℚ`, `ℙ¹_ℚ = Proj ℚ[X₀, X₁]` (Poonen §9.2.2: a
rational curve `f : ℙ¹ → X`, here `X = ℙ¹`, `f = id`). -/
noncomputable def idLineRat : ProjectiveLineMap (P1Hom ℚ) ℚ := idLine ℚ

/-- The first-order deformation `t ↦ t + ε` of the identity curve of `ℙ¹_ℚ` (the section
`∂/∂t` of `id^*T_{ℙ¹} = 𝒪(2)`, Poonen §9.2.2). -/
noncomputable def idLineRatDeformation : idLineRat.Deformation := idLineDeformation ℚ

end NT.Witnesses.AlgebraicGeometry.Variety.RationalCurve
