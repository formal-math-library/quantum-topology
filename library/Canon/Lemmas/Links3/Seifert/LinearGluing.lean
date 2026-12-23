/-
Linear gluing maps for the solid tori of a Dehn filling, and the orientation of a circle bundle.
-/
import Canon.Lemmas.Links3.Seifert.HoledAnnulusCollar
import Canon.Lemmas.Manifold.Orientation.LocalSign
import Canon.Lemmas.Manifold3.DehnFillingUnique

/-!
# Linear gluing maps

The solid tori of a Dehn filling of the product of a sphere with holes and the circle can be
parametrised in such a way that their gluing maps are linear maps of tori, with any longitudes.  The
inclusion of the product preserves one of the two orientations of an oriented manifold.

## Main results

* `Published3.exists_linear_tubes`: solid tori with linear gluing maps.
* `Published3.exists_positive_bundle`: the orientation of the product.
-/

open Metric Set Topology Manifold3
open scoped Manifold

namespace Published3

variable {M : Type*} [TopologicalSpace M] {n : ℕ}

/-- A linear map of tori of determinant `±1` is a homeomorphism. -/
theorem exists_homeomorph_torus {α β a b : ℤ} (h : IsUnit (α * b - β * a)) :
    ∃ φ : Circle × Circle ≃ₜ Circle × Circle, ∀ u w, φ (u, w) = (u ^ β * w ^ b, u ^ α * w ^ a) := by
  set d := α * b - β * a with hd
  have hd1 : d * d = 1 :=
    (Int.isUnit_iff.1 h).elim (fun h => by rw [h]; rfl) fun h => by rw [h]; rfl
  have hz : ∀ k l : ℤ, Continuous fun x : Circle × Circle => x.1 ^ k * x.2 ^ l := fun k l =>
    (continuous_fst.zpow k).mul (continuous_snd.zpow l)
  have key : ∀ (u w : Circle) (k l k' l' m m' : ℤ),
      (u ^ k * w ^ l) ^ m * (u ^ k' * w ^ l') ^ m' =
        u ^ (k * m + k' * m') * w ^ (l * m + l' * m') :=
    fun u w k l k' l' m m' => by
      simp only [mul_zpow, ← zpow_mul]
      rw [mul_mul_mul_comm, ← zpow_add, ← zpow_add]
  refine ⟨{ toFun := fun x => (x.1 ^ β * x.2 ^ b, x.1 ^ α * x.2 ^ a)
            invFun := fun x => (x.1 ^ (-(a * d)) * x.2 ^ (b * d), x.1 ^ (α * d) * x.2 ^ (-(β * d)))
            left_inv := fun x => Prod.ext ?_ ?_
            right_inv := fun x => Prod.ext ?_ ?_
            continuous_toFun := (hz _ _).prodMk (hz _ _)
            continuous_invFun := (hz _ _).prodMk (hz _ _) }, fun u w => rfl⟩
  · refine (key _ _ _ _ _ _ _ _).trans ?_
    rw [show β * -(a * d) + α * (b * d) = d * d by rw [hd]; ring, hd1,
      show b * -(a * d) + a * (b * d) = 0 by ring, zpow_one, zpow_zero, mul_one]
  · refine (key _ _ _ _ _ _ _ _).trans ?_
    rw [show β * (α * d) + α * -(β * d) = 0 by ring,
      show b * (α * d) + a * -(β * d) = d * d by rw [hd]; ring, hd1, zpow_one, zpow_zero, one_mul]
  · refine (key _ _ _ _ _ _ _ _).trans ?_
    rw [show -(a * d) * β + α * d * b = d * d by rw [hd]; ring, hd1,
      show b * d * β + -(β * d) * b = 0 by ring, zpow_one, zpow_zero, mul_one]
  · refine (key _ _ _ _ _ _ _ _).trans ?_
    rw [show -(a * d) * α + α * d * a = 0 by ring,
      show b * d * α + -(β * d) * a = d * d by rw [hd]; ring, hd1, zpow_one, zpow_zero, one_mul]

/-- The linear map `(u, w) ↦ (u ^ β w ^ b, u ^ α w ^ a)` of determinant `±1` onto the torus over a
boundary circle is a homeomorphism. -/
theorem exists_homeomorph_boundaryTorus (i : Fin (n + 2)) {α β a b : ℤ}
    (h : IsUnit (α * b - β * a)) :
    ∃ φ : Circle × Circle ≃ₜ boundaryTorus n i,
      ∀ u w, (φ (u, w) : holedAnnulus n × Circle) =
        (boundaryCircle n i (u ^ β * w ^ b), u ^ α * w ^ a) := by
  obtain ⟨φ, hφ⟩ := exists_homeomorph_torus h
  let c : Circle × Circle → boundaryTorus n i := fun x =>
    ⟨(boundaryCircle n i x.1, x.2), ⟨x.1, rfl⟩⟩
  have h1 : Continuous fun u => (boundaryCircle n i u : ℂ) := by
    simp only [← collarCircle_one]
    exact (continuous_collarCircle n i).comp (Continuous.prodMk_right 1)
  have hc : Continuous c :=
    (((h1.subtype_mk fun u => (boundaryCircle n i u).2).comp continuous_fst).prodMk
      continuous_snd).subtype_mk _
  have hb : Function.Bijective c := by
    refine ⟨fun x y hxy => ?_, ?_⟩
    · obtain ⟨h2, h3⟩ := Prod.ext_iff.1 (congrArg Subtype.val hxy)
      have h4 := congrArg Subtype.val h2
      simp only [c, ← collarCircle_one] at h4
      exact Prod.ext (collarCircle_inj ⟨le_rfl, by norm_num⟩ ⟨le_rfl, by norm_num⟩ h4).2 h3
    · rintro ⟨⟨z, t⟩, u, hu⟩
      exact ⟨(u, t), Subtype.ext (Prod.ext hu rfl)⟩
  refine ⟨φ.trans (hc.homeoOfEquivCompactToT2 (f := Equiv.ofBijective c hb)), fun u w => ?_⟩
  have := hφ u w
  show (boundaryCircle n i (φ (u, w)).1, (φ (u, w)).2) = _
  rw [this]

/-- The solid tori of a Dehn filling of the product of a sphere with holes and the circle can be
parametrised so that their gluing maps are linear, with given longitudes. -/
theorem exists_linear_tubes {α β a b : Fin (n + 2) → ℤ} (hdet : ∀ i, IsUnit (α i * b i - β i * a i))
    {j : holedAnnulus n × Circle → M}
    (h : IsDehnFillingVia j (boundaryTorus n) fun i u => (boundaryCircle n i (u ^ β i), u ^ α i)) :
    ∃ g : Fin (n + 2) → closedBall (0 : ℂ) 1 × Circle → M,
      IsDehnFillingGluing j g (boundaryTorus n)
        (fun i u => (boundaryCircle n i (u ^ β i), u ^ α i)) ∧
      ∀ i u w, g i (torusToSolidTorus (u, w)) =
        j (boundaryCircle n i (u ^ β i * w ^ b i), u ^ α i * w ^ a i) := by
  obtain ⟨g, hj, hg, hd, hcov, hint, hbd, hmer⟩ := h
  choose φ hφ using fun i => exists_homeomorph_boundaryTorus i (hdet i)
  have hrim : ∀ i, g i '' range torusToSolidTorus = j '' boundaryTorus n i := fun i => by
    rw [range_torusToSolidTorus, hbd]
  have hr : ∀ i, range (j ∘ ((↑) : boundaryTorus n i → holedAnnulus n × Circle)) =
      j '' boundaryTorus n i := fun i => by rw [range_comp, Subtype.range_coe]
  have hψ : ∀ i, ∃ Ψ : closedBall (0 : ℂ) 1 × Circle ≃ₜ closedBall (0 : ℂ) 1 × Circle,
      ∀ x (y : boundaryTorus n i), g i x = j y ↔ Ψ x = torusToSolidTorus ((φ i).symm y) := by
    intro i
    have h1 : range (j ∘ ((↑) : boundaryTorus n i → holedAnnulus n × Circle)) ∩ range (g i) =
        (j ∘ ((↑) : boundaryTorus n i → holedAnnulus n × Circle)) '' univ := by
      rw [image_univ, inter_eq_left, hr, ← hbd]
      exact image_subset_range _ _
    have h2 : range (torusToSolidTorus ∘ (φ i).symm) ∩ range id =
        (torusToSolidTorus ∘ (φ i).symm) '' univ := by
      rw [image_univ, range_id, inter_univ]
    have h3 : g i '' {x | ‖(x.1 : ℂ)‖ = 1} =
        (j ∘ ((↑) : boundaryTorus n i → holedAnnulus n × Circle)) '' univ := by
      rw [image_univ, hr, hbd]
    have h4 : id '' {x : closedBall (0 : ℂ) 1 × Circle | ‖(x.1 : ℂ)‖ = 1} =
        (torusToSolidTorus ∘ (φ i).symm) '' univ := by
      rw [image_univ, image_id, (φ i).symm.surjective.range_comp, range_torusToSolidTorus]
    have h5 : ∀ u, g i (solidTorusMeridian u) =
        (j ∘ ((↑) : boundaryTorus n i → holedAnnulus n × Circle)) (φ i (u, 1)) := fun u => by
      rw [hmer, Function.comp_apply, hφ, one_zpow, one_zpow, mul_one, mul_one]
    have h6 : ∀ u, id (solidTorusMeridian u) = (torusToSolidTorus ∘ (φ i).symm) (φ i (u, 1)) :=
      fun u => by
      rw [Function.comp_apply, Homeomorph.symm_apply_apply, torusToSolidTorus_one]
      rfl
    obtain ⟨Ψ, hΨ, -⟩ := exists_homeomorph_solidTorus_of_meridian
      (hj.isEmbedding.comp IsEmbedding.subtypeVal)
      (isEmbedding_torusToSolidTorus.comp (φ i).symm.isEmbedding) (hg i).isEmbedding IsEmbedding.id
      h1 h2 h3 h4 h5 h6
    exact ⟨Ψ, hΨ⟩
  choose Ψ hΨ using hψ
  have hbdry : ∀ i u w, g i ((Ψ i).symm (torusToSolidTorus (u, w))) =
      j (boundaryCircle n i (u ^ β i * w ^ b i), u ^ α i * w ^ a i) := fun i u w => by
    rw [← hφ]
    refine (hΨ i _ _).2 ?_
    rw [Homeomorph.apply_symm_apply, Homeomorph.symm_apply_apply]
  have hnorm : ∀ i, (Ψ i).symm '' {x | ‖(x.1 : ℂ)‖ = 1} = {x | ‖(x.1 : ℂ)‖ = 1} := fun i => by
    refine (hg i).injective.image_injective ?_
    rw [hbd, ← range_torusToSolidTorus, ← range_comp, ← range_comp, ← hr]
    ext x
    constructor
    · rintro ⟨⟨u, w⟩, rfl⟩
      exact ⟨φ i (u, w), by rw [Function.comp_apply, hφ, ← hbdry]; rfl⟩
    · rintro ⟨y, rfl⟩
      obtain ⟨⟨u, w⟩, rfl⟩ := (φ i).surjective y
      exact ⟨(u, w), by
        rw [Function.comp_apply, Function.comp_apply, Function.comp_apply, hφ, ← hbdry]⟩
  have hrange : ∀ i, range (g i ∘ (Ψ i).symm) = range (g i) := fun i =>
    (Ψ i).symm.surjective.range_comp _
  refine ⟨fun i => g i ∘ (Ψ i).symm, ⟨hj, fun i => (hg i).comp (Ψ i).symm.isClosedEmbedding,
    fun i k hik => ?_, ?_, fun i => ?_, fun i => ?_, fun i u => ?_⟩, hbdry⟩
  · rw [hrange, hrange]
    exact hd i k hik
  · simpa only [hrange] using hcov
  · rw [hrange]
    exact hint i
  · rw [image_comp, hnorm, hbd]
  · have := hbdry i u 1
    rwa [one_zpow, one_zpow, mul_one, mul_one, torusToSolidTorus_one] at this

/-- The first two coordinates of `ℝ³` as a complex number. -/
theorem continuous_complex_mk :
    Continuous fun y : EuclideanSpace ℝ (Fin 3) => (⟨y 0, y 1⟩ : ℂ) := by
  have h : (fun y : EuclideanSpace ℝ (Fin 3) => (⟨y 0, y 1⟩ : ℂ)) =
      fun y => (y 0 : ℂ) + (y 1 : ℂ) * Complex.I :=
    funext fun y => Complex.ext (by simp) (by simp)
  rw [h]
  fun_prop

/-- A map that reverses the orientation of the target preserves the opposite one. -/
theorem hasLocalSign_neg_of_neg_one [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
    [IsManifold (𝓡 3) 1 M] {o : Manifold.Orientation (𝓡 3) M} {f : EuclideanSpace ℝ (Fin 3) → M}
    {y : EuclideanSpace ℝ (Fin 3)} (h : o.HasLocalSign f y (-1)) : (-o).HasLocalSign f y 1 := by
  obtain ⟨A, hA | hA, hop⟩ := h
  · exact absurd hA.1 (by norm_num)
  · exact ⟨A, Or.inl ⟨rfl, hA.2⟩, hop⟩

/-- The inclusion of the product of a sphere with holes and the circle in an oriented 3-manifold
preserves the orientation or preserves the opposite one. -/
theorem exists_positive_bundle [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M] [IsManifold (𝓡 3) 1 M]
    (o : Manifold.Orientation (𝓡 3) M) {j : holedAnnulus n × Circle → M} (hj : Continuous j)
    (hi : Function.Injective j) :
    ∃ f : EuclideanSpace ℝ (Fin 3) → M,
      (∀ y h, f y = j (⟨⟨y 0, y 1⟩, h⟩, Circle.exp (y 2))) ∧
        ((∀ y, ⟨y 0, y 1⟩ ∈ interior (holedAnnulus n) → o.HasLocalSign f y 1) ∨
          ∀ y, ⟨y 0, y 1⟩ ∈ interior (holedAnnulus n) → (-o).HasLocalSign f y 1) := by
  classical
  let q : EuclideanSpace ℝ (Fin 3) → ℂ := fun y => ⟨y 0, y 1⟩
  have hq : Continuous q := continuous_complex_mk
  let f : EuclideanSpace ℝ (Fin 3) → M := fun y =>
    if h : q y ∈ holedAnnulus n then j (⟨q y, h⟩, Circle.exp (y 2)) else j (boundaryCircle n 0 1, 1)
  have hf : ∀ y h, f y = j (⟨⟨y 0, y 1⟩, h⟩, Circle.exp (y 2)) := fun y h => dif_pos h
  let W : Set (EuclideanSpace ℝ (Fin 3)) := {y | q y ∈ interior (holedAnnulus n)}
  have hW : IsOpen W := isOpen_interior.preimage hq
  have hWc : IsPreconnected W := by
    have h : W = (fun x : ℂ × ℝ => !₂[x.1.re, x.1.im, x.2]) ''
        (interior (holedAnnulus n) ×ˢ univ) := by
      ext y
      constructor
      · intro hy
        refine ⟨(q y, y 2), ⟨hy, mem_univ _⟩, ?_⟩
        ext i
        fin_cases i <;> rfl
      · rintro ⟨⟨z, t⟩, ⟨hz, -⟩, rfl⟩
        exact hz
    rw [h]
    exact ((isPreconnected_interior_holedAnnulus n).prod isPreconnected_univ).image _
      (by fun_prop)
  have hfc : ContinuousOn f W := by
    rw [continuousOn_iff_continuous_domRestrict]
    have h : W.domRestrict f = fun y : W =>
        j (⟨q y, interior_subset y.2⟩, Circle.exp (y.1 2)) :=
      funext fun y => hf y (interior_subset y.2)
    rw [h]
    exact hj.comp (by fun_prop)
  -- on slabs of height less than the period the map is injective
  let U : EuclideanSpace ℝ (Fin 3) → Set (EuclideanSpace ℝ (Fin 3)) := fun y =>
    W ∩ {z | |z 2 - y 2| < Real.pi}
  have hU : ∀ y, IsOpen (U y) := fun y => hW.inter (isOpen_lt (by fun_prop) continuous_const)
  have hyU : ∀ y ∈ W, y ∈ U y := fun y hy => ⟨hy, by simp [Real.pi_pos]⟩
  have hUi : ∀ y, InjOn f (U y) := fun y z hz w hw h => by
    rw [hf z (interior_subset hz.1), hf w (interior_subset hw.1)] at h
    obtain ⟨h1, h2⟩ := Prod.ext_iff.1 (hi h)
    obtain ⟨h3, h4⟩ := Complex.ext_iff.1 (congrArg Subtype.val h1)
    obtain ⟨m, hm⟩ := Circle.exp_eq_exp.1 h2
    have h5 : |z 2 - w 2| < 2 * Real.pi := by
      have := abs_sub_le (z 2) (y 2) (w 2)
      have h6 : |z 2 - y 2| < Real.pi := hz.2
      have h7 : |w 2 - y 2| < Real.pi := hw.2
      rw [abs_sub_comm] at h7
      linarith
    have h8 : m = 0 := by
      by_contra hm0
      have h9 : (1 : ℝ) ≤ |(m : ℝ)| := by exact_mod_cast Int.one_le_abs hm0
      rw [hm, add_sub_cancel_left, abs_mul, abs_of_pos Real.two_pi_pos] at h5
      nlinarith [Real.two_pi_pos]
    rw [h8, Int.cast_zero, zero_mul, add_zero] at hm
    ext i
    fin_cases i
    exacts [h3, h4, hm]
  have hopen : ∀ s, IsOpen {y | y ∈ W ∧ o.HasLocalSign f y s} := fun s =>
    isOpen_iff_mem_nhds.2 fun y hy => Filter.inter_mem (hW.mem_nhds hy.1)
      (hy.2.eventually (hU y) (hfc.mono inter_subset_left) (hUi y) (hyU y hy.1))
  refine ⟨f, hf, (hWc.subset_or_subset (hopen 1) (hopen (-1)) ?_ ?_).imp (fun h y hy => (h hy).2)
    fun h y hy => hasLocalSign_neg_of_neg_one (h hy).2⟩
  · rw [Set.disjoint_left]
    intro y hy hy'
    have := hy.2.unique (hU y) (hfc.mono inter_subset_left) (hUi y) (hyU y hy.1) hy'.2
    norm_num at this
  · intro y hy
    obtain ⟨s, hs⟩ := Manifold.Orientation.exists_hasLocalSign (by norm_num) o (hU y)
      (hfc.mono inter_subset_left) (hUi y) (hyU y hy)
    rcases hs.eq_one_or_neg_one with rfl | rfl
    exacts [Or.inl ⟨hy, hs⟩, Or.inr ⟨hy, hs⟩]

end Published3
