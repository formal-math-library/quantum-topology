import Canon.Lemmas.MainEquivalence.Chart.ChartCoordinates
import Canon.Lemmas.MainEquivalence.Chart.ExponentialClasses
import Canon.Lemmas.MainEquivalence.Chart.VacuumForms
import Canon.Lemmas.MainEquivalence.Chart.WeightZeroClasses

/-!
# The vacuum covector on a chart along exponentials

A chart along exponentials has its origin at a bundle with an action of the multiplicative group. A
linear form of weight 2 on the deformations of this bundle gives a covector at the origin. No other
covector whose linear form has weight 2 for a second action agrees with it on the coordinates of
positive weight and in enough of the other directions.

## Main definitions

* `SatakeTheory.CoarseFunctor.ExponentialChart.toTwist`: the bundles at the points where the
  coordinates of weight at most zero vanish.

## Main results

* `SatakeTheory.CoarseFunctor.ExponentialChart.IsAdapted.eq_vacuum`
-/

noncomputable section

open TensorProduct RightComodule
open HopfAlgebra (AffineTorsor)
open ClassicalLanglands.BunG
open ClassicalLanglands.Picard (TwoChartCurve)
open DerivedGeometry (CoordinateSystem)

universe u

namespace SatakeTheory.CoarseFunctor.ExponentialChart

variable {k H : Type u} [Field k] [CharZero k] [CommRing H] [HopfAlgebra k H] {C : TwoChartCurve k}
  {T₀ : TwoChartTorsor H C k} {R : Type u} [CommRing R] [Algebra k R] {d n : ℕ}
  (V : ExponentialChart T₀ R d n)

/-- **The bundle** at the point with coordinates `a` and zero. -/
def twist (a : Fin n → k) : TwoChartTorsor H C k :=
  T₀.twist (paramExp V.toPoint V.derivation a)

variable {V} {q : V.functions →ₐ[k] k}
  (hq : ∀ i, V.weights i ≤ 0 → q (V.coordinates.coord i) = 0)

include hq in
theorem apply_algebraMap_eq (r : R) : q (algebraMap R V.functions r) = V.point r := by
  have h : r - algebraMap k R (V.point r) ∈ Ideal.span (Set.range V.base.coord) := by
    simp [← V.ker_point]
  have h' : Ideal.span (Set.range V.base.coord) ≤
      RingHom.ker (q.toRingHom.comp (algebraMap R V.functions)) := by
    rw [Ideal.span_le]
    rintro _ ⟨i, rfl⟩
    exact (congrArg q (V.coordinates_coord_castAdd i).symm).trans (hq _ (by simp))
  have h₁ : q (algebraMap R V.functions (r - algebraMap k R (V.point r))) = 0 := h' h
  rw [map_sub, map_sub, sub_eq_zero, ← IsScalarTower.algebraMap_apply, AlgHom.commutes] at h₁
  exact h₁

include hq in
/-- Where the coordinates of weight zero vanish the untwisted bundle is the given one. -/
theorem exists_map_eq :
    ∃ g : TwoChartTorsor.Hom q V.total T₀, ∀ a, g.map (V.toTotal.map a) = V.toPoint.map a := by
  obtain ⟨g, hg⟩ := V.toTotal.exists_factor (χ := q)
    (AlgHom.ext fun r ↦ (apply_algebraMap_eq hq r).symm) V.toPoint
  exact ⟨g, fun a ↦ DFunLike.congr_fun (congrArg (fun z ↦ z.2.2) hg) a⟩

/-- **The bundles of the chart at points** where the coordinates of weight at most zero vanish. -/
def toTwist : TwoChartTorsor.Hom q V.bundles (V.twist fun i ↦ q (V.x i)) :=
  twistParamExp _ (exists_map_eq hq).choose_spec V.derivation V.x

/-- Where all coordinates vanish the two maps to the bundle agree. -/
theorem toTwist_map (hx : ∀ i, q (V.x i) = 0) (a : V.total.P) :
    (toTwist hq).map a = V.toOrigin.map a := by
  have h : q = V.origin := by
    refine AlgHom.coe_ringHom_injective (IsLocalization.ringHom_ext (Submonoid.powers V.multiplier)
      (MvPolynomial.ringHom_ext (fun r ↦ ?_) fun i ↦ (hx i).trans (V.origin_x i).symm))
    have h : algebraMap (MvPolynomial (Fin n) R) V.functions (.C r) = algebraMap R V.functions r :=
      (IsScalarTower.algebraMap_apply ..).symm
    exact (congrArg q h).trans ((apply_algebraMap_eq hq r).trans
      ((V.origin_algebraMap r).symm.trans (congrArg V.origin h.symm)))
  subst h
  show (exists_map_eq hq).choose.map a = V.totalToOrigin.map a
  induction a using V.toTotal.homOverlap.induction_on with
  | zero => simp
  | add x y hx hy => simp only [map_add, hx, hy]
  | mul x a =>
    refine (map_mul _ _ _).trans ((congrArg₂ (· * ·) ?_ ?_).trans (map_mul _ _ _).symm)
    · exact ((exists_map_eq hq).choose.homOverlap.map_algebraMap x).trans
        (V.totalToOrigin.homOverlap.map_algebraMap x).symm
    · exact ((exists_map_eq hq).choose_spec a).trans (V.totalToOrigin_map_toTotal a).symm

variable [Algebra.Smooth k H] {μ : H →ₗ[k] k} (hμ : IsNormalizedIntegral μ)
  {e₀ : Module.End k T₀.P₀} {e₁ : Module.End k T₀.P₁} {e : Module.End k T₀.P}
  (he : IsFamilyGrading T₀ e₀ e₁ e) {f l : Module.Dual k (Module.End k T₀.P)}
  (hf : extensions T₀.ι₀ ⊔ extensions T₀.ι₁ ≤ LinearMap.ker f)
  (hfe : ∀ m ≠ 2, weightDerivations T₀.P e m ≤ LinearMap.ker f) {s : ℕ} {t : Fin s → Atiyah T₀}
  {J : Fin s ↪ Fin (d + n)} (hV : V.IsAdapted e f t J)

include hμ he hf hfe hV in
/-- **Covectors that agree with the vacuum.** Let `f` be a linear form of weight 2 on the
deformations of the bundle at the origin, to which the coordinates are adapted. At a point where the
coordinates of weight at most zero vanish let a linear form `l` on the deformations have the values
`ξ` on the classes of the coordinate fields: those of `f` for the coordinates of positive weight,
and zero for those in `J`. If `l` has weight 2 for a vertical derivation `x` of the bundle there
which is that of the action up to terms of positive weight, then the point is the origin and `ξ` is
given by `f`. -/
theorem IsAdapted.eq_vacuum {ξ : Fin (d + n) → k}
    (hξ : ∀ i, 0 < V.weight i → ξ (i.natAdd d) = f (V.pointDerivation i).1) (hξJ : ∀ j, ξ (J j) = 0)
    (hl : extensions (V.twist fun i ↦ q (V.x i)).ι₀ ⊔ extensions (V.twist fun i ↦ q (V.x i)).ι₁ ≤
      LinearMap.ker l)
    (hlξ : ∀ i κ, IsKodairaSpencer (toTwist hq) (V.coordinates.deriv i) κ → l κ = ξ i)
    (hx : (∀ v ∈ verticalDerivations T₀.P, v ∈ e.raising 2 → l v = f v) →
      ∃ x ∈ extensions T₀.ι₀, x ∈ extensions (V.twist fun i ↦ q (V.x i)).ι₁ ∧ x - e ∈ e.raising 1 ∧
        ∀ v ∈ verticalDerivations T₀.P, l (x.commutator v) = 2 * l v) :
    (∀ i, 0 < V.weights i → q (V.coordinates.coord i) = 0) ∧ ∀ i, V.weights i ≤ 0 → ξ i = 0 := by
  classical
  have hη := pointDerivation_mem hV.map_action he.isGrading.mem
  -- classes of the coordinate fields at the origin
  choose θ hθ using fun i ↦ exists_isKodairaSpencer hμ V.toOrigin (V.coordinates.deriv i)
  choose κ₁ hκ₁ hθκ using fun i ↦ exists_sub_mem hV.map_action hμ he (hθ i)
  let a (i : Fin n) := q (V.x i)
  have ha (i : Fin n) (hi : a i ≠ 0) : 0 < V.weight i :=
    not_le.1 fun h ↦ hi ((congrArg q (V.coordinates_coord_natAdd i).symm).trans
      (hq _ (by simpa using h)))
  have ha' (i : Fin n) : q (V.x i) = 0 ∨ (V.pointDerivation i).1 ∈ e.raising 1 :=
    or_iff_not_imp_left.2 fun h ↦ Module.End.raising_anti (by have := ha i h; omega)
      (mem_raising_of_mem_weightDerivations (hη i))
  -- the values at the classes of the coordinates of positive weight
  have hκ₀ (i : Fin n) : ∃ κ ∈ verticalDerivations T₀.P,
      κ - (V.pointDerivation i).1 ∈ e.raising (2 * V.weight i + 1) ∧
        (0 < V.weight i → l κ = f (V.pointDerivation i).1) := by
    have hD : ∀ j, V.coordinates.deriv (i.natAdd d) (V.x j) = if i = j then 1 else 0 := fun j ↦ by
      rw [← coordinates_coord_natAdd, CoordinateSystem.deriv_coord]
      simp
    obtain ⟨κ, h, h'⟩ := exists_isKodairaSpencer_paramExp (exists_map_eq hq).choose_spec
      (η := V.derivation) (c := V.x) he.isGrading (m := 2 * V.weight i)
      (V.deriv_natAdd_algebraMap i) ha' fun j ↦ by
        by_cases hj : i = j
        · subst hj
          exact .inr (mem_raising_of_mem_weightDerivations (hη i))
        · exact .inl (by rw [hD, if_neg hj, map_zero])
    refine ⟨κ, (isKodairaSpencer_iff.1 h).1, ?_, fun hi ↦ (hlξ _ κ h).trans (hξ i hi)⟩
    simp only [hD, apply_ite q, map_one, map_zero, ite_smul, one_smul, zero_smul,
      Finset.sum_ite_eq, Finset.mem_univ, if_true] at h'
    exact h'
  choose κ₀ hκ₀ hκη hκf using hκ₀
  have hθ₀ : (paramExp V.toPoint V.derivation a).toAlgHom.toLinearMap - 1 ∈ e.raising 1 := by
    have h := expWord_sub_mem_raising (e := e) he.isGrading.mem le_rfl
      (L := (List.ofFn fun i ↦ (a i, V.pointDerivation i)).map
        fun p ↦ (p.1 ⊗ₜ[k] (1 : C.A), p.2)) fun p hp ↦ by
        simp only [List.map_ofFn, List.mem_ofFn, Function.comp_apply] at hp
        obtain ⟨i, rfl⟩ := hp
        by_cases hi : a i = 0
        · exact .inl (by simp [hi])
        · exact .inr ⟨_, by have := ha i hi; omega, hη i⟩
    have h' := add_mem (Module.End.raising_anti (by omega) h.2) h.1
    rwa [sub_add_cancel] at h'
  have hlf₂ (v) (hv : v ∈ verticalDerivations T₀.P) (hv₂ : v ∈ e.raising 2) : l v = f v :=
    apply_eq_of_mem_raising he hf hfe hθ₀ hl hη hV.weightDerivations_le hκ₀ hκη hκf hv hv₂
  obtain ⟨x, hx₀, hx₁, hxe, hxl⟩ := hx hlf₂
  have hind (b : Fin n → k) (hb : ∑ i, paramHom T₀.P (b i) • (V.pointDerivation i).1 ∈
      extensions T₀.ι₀ ⊔ extensions T₀.ι₁) : b = 0 := by
    refine funext (Fintype.linearIndependent_iff.1 hV.linearIndependent b ?_)
    have h₁ : ∑ i, b i • (V.pointDerivation i).1 =
        ∑ i, paramHom T₀.P (b i) • (V.pointDerivation i).1 :=
      Finset.sum_congr rfl fun i _ ↦ LinearMap.ext fun a ↦ (Algebra.smul_def _ _).trans
        (congrArg (· * _) (paramHom_algebraMap T₀.P _).symm)
    rw [← h₁] at hb
    simp only [← map_smul, ← map_sum]
    exact (Submodule.Quotient.mk_eq_zero _).2 hb
  have ha₀ : a = 0 := eq_zero_of_twist he hη (fun i hi ↦ by have := ha i hi; omega) hind hx₀ hx₁ hxe
  have ha₁ (i : Fin n) : q (V.x i) = 0 := congrFun ha₀ i
  have hθ₁ (b : T₀.P) : (paramExp V.toPoint V.derivation a).toAlgHom b = b :=
    (map_paramWord (q := .id T₀) (ψ := .id k k) (fun p hp ↦ by
      obtain ⟨i, rfl⟩ := List.mem_ofFn.1 hp
      exact ha₁ i) (.zero T₀) b).1
  have hι {c : Module.End k T₀.P} :
      c ∈ extensions (V.twist fun i ↦ q (V.x i)).ι₁ ↔ c ∈ extensions T₀.ι₁ :=
    ⟨fun ⟨hc, δ, hδ, hr⟩ ↦ ⟨hc, δ, hδ, fun a ↦
      (congrArg c (hθ₁ _).symm).trans ((hr a).trans (hθ₁ _))⟩,
    fun ⟨hc, δ, hδ, hr⟩ ↦ ⟨hc, δ, hδ, fun a ↦
      (congrArg c (hθ₁ _)).trans ((hr a).trans (hθ₁ _).symm)⟩⟩
  have hl₀ : extensions T₀.ι₀ ⊔ extensions T₀.ι₁ ≤ LinearMap.ker l :=
    sup_le (fun c hc ↦ hl (Submodule.mem_sup_left hc))
      fun c hc ↦ hl (Submodule.mem_sup_right (hι.2 hc))
  have hlκ (i : Fin (d + n)) : l (κ₁ i) = ξ i := by
    obtain ⟨h, E₀, E₁, hE, hr⟩ := isKodairaSpencer_iff.1 (hθ i)
    have h₁ := hl₀ (hθκ i)
    rw [LinearMap.mem_ker, map_sub, sub_eq_zero] at h₁
    rw [← h₁]
    exact hlξ i _ (isKodairaSpencer_iff.2 ⟨h, E₀, E₁, hE, fun a ↦ (toTwist_map hq ha₁ _).trans
      ((hr a).trans (congrArg (θ i) (toTwist_map hq ha₁ a).symm))⟩)
  have hlf := fun v ↦ apply_eq_of_commutator he hfe hx₀ (hι.1 hx₁) hxe hxl hlf₂
    (κ := fun j ↦ κ₁ (J j)) (fun j ↦ ⟨_, hκ₁ _⟩) (fun j ↦ (hlκ _).trans (hξJ j))
    (fun r hr h hh h₀ h₁ hj ↦ by
      obtain ⟨c, rfl⟩ := (Submodule.mem_span_range_iff_exists_fun k).1 (hV.mem_span h h₀ h₁
        (Module.End.raising_anti hr (mem_raising_of_mem_weightDerivations hh)))
      refine Finset.sum_eq_zero fun i _ ↦ ?_
      have h₂ := hf (commutator_mem_sup h₀ h₁ (hθκ (J i)))
      rw [LinearMap.mem_ker, map_sub, map_sub, hj i, sub_zero] at h₂
      have h₃ : Module.End.commutator (∑ j, c j • ((t j).map : Module.End k T₀.P)) (θ (J i)) =
          -∑ j, c j • ⁅θ (J i), ((t j).map : Module.End k T₀.P)⁆ := by
        refine (LinearMap.sub_apply _ _ _).trans ?_
        simp only [LinearMap.mulLeft_apply, LinearMap.mulRight_apply, Finset.sum_mul,
          Finset.mul_sum, smul_mul_assoc, mul_smul_comm, LieRing.of_associative_ring_bracket,
          smul_sub, Finset.sum_sub_distrib, neg_sub]
      rw [h₃, map_neg, neg_eq_zero, map_sum, Finset.sum_eq_single i] at h₂
      · rw [map_smul, hV.apply_lie _ _ (hθ _), if_pos rfl, smul_eq_mul, mul_one] at h₂
        rw [h₂, zero_smul]
      · intro j _ hj
        rw [map_smul, hV.apply_lie _ _ (hθ _), if_neg (J.injective.ne hj), smul_zero]
      · simp) (v := v)
  refine ⟨fun i hi ↦ ?_, fun i hi ↦ (hlκ i).symm.trans ((hlf _ (hκ₁ i).1).trans
    (hfe _ (by omega) (hκ₁ i)))⟩
  induction i using Fin.addCases with
  | left i => exact absurd hi (by simp)
  | right i => exact (congrArg q (V.coordinates_coord_natAdd i)).trans (ha₁ i)

end SatakeTheory.CoarseFunctor.ExponentialChart
