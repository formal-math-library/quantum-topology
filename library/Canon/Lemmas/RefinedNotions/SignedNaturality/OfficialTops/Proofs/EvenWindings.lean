/-
A character for which two related families have a hat top is trivial up to signs of the ends.
-/
import Canon.Lemmas.RefinedNotions.SignedNaturality.CircleGroups.Proofs.RelatedTops
import Canon.Lemmas.RefinedNotions.SignedNaturality.CircleGroups.Proofs.SideCorners
import Canon.Lemmas.RefinedNotions.SignedNaturality.CircleGroups.Proofs.TranslateTops
import Canon.Lemmas.RefinedNotions.SignedNaturality.OfficialTops.Proofs.TwistedLenses
import Canon.Lemmas.RefinedNotions.SignedNaturality.OfficialVertices.Proofs.TamedLabels
import Canon.Lemmas.RefinedNotions.SignedNaturality.Tops.Proofs.ModTwoTops
import Canon.Lemmas.RefinedNotions.SignedNaturality.Tops.Proofs.SideTops
import Canon.Lemmas.FurtherProofs.FloerNaturality.Equivalences.Proofs.ChangeInverses

/-!
# Hat tops for twisted signs

Let the absolute signs be twisted by a map of the surface to the circle.  If two related families
have a hat top for the twisted signs, then the map winds evenly round all circles of the first one.
For a third family, a small translate of the first one, the triangles take the hat top to a cycle
that is the top point modulo two.  So the signed numbers of discs from the top point would be
divisible by four before and after the twist, but an odd winding changes one of them by two.

## Main results

* `RefinedNotions.SignedNaturality.four_dvd_discs`: the numbers of discs from the top point.
* `RefinedNotions.SignedNaturality.even_degree_of_isHatTop`: the windings are even.
-/

open Set Function HeegaardFloer FloerAnalysis Finsupp Bruschlinsky
open FurtherTheory.FloerNaturality FurtherTheory.FloerNaturality.Associativity
open FurtherProofs.FloerNaturality
open scoped ENNReal

noncomputable section

namespace RefinedNotions.SignedNaturality

section Algebra

variable {A B C : Type*}

/-- Let `f'` be a chain map that agrees modulo two with a chain map `f` between complexes, the
second of which has even differentials.  If `f'` takes a chain, which is `t` up to even chains and
boundaries, to a cycle, and the image of `t` under `f` is the generator `x` up to a boundary, then
the differential of `x` is divisible by four. -/
theorem four_dvd_of_reduction_eq {f f' : (A →₀ ℤ) →ₗ[ℤ] (C →₀ ℤ)} {d : (A →₀ ℤ) →ₗ[ℤ] (A →₀ ℤ)}
    {δ δ' : (C →₀ ℤ) →ₗ[ℤ] (C →₀ ℤ)} {s t w : A →₀ ℤ} {x : C} {u : ℤˣ}
    (hf : ∀ s, reduction C (f' s) = reduction C (f s)) (hd : ∀ s, δ (f s) = f (d s))
    (hδ : ∀ s, reduction C (δ s) = 0) (hδ' : ∀ s, reduction C (δ' s) = 0)
    (hs : reduction A s = reduction A (t + d w)) (hs0 : δ' (f' s) = 0)
    (ht : f t - u • single x 1 ∈ LinearMap.range δ) (y : C) : 4 ∣ δ' (single x 1) y := by
  obtain ⟨z, hz⟩ := exists_eq_two_smul (s := s - (t + d w)) (by rw [map_sub, hs, sub_self])
  obtain ⟨b, hb⟩ := ht
  have hu : reduction C (u • single x 1) = reduction C (single x 1) := by
    rcases Int.units_eq_one_or u with rfl | rfl
    · rw [one_smul]
    · rw [Units.neg_smul, one_smul, map_neg, ZModModule.neg_eq_self]
  have htwo : ∀ v : C →₀ ℤ, reduction C ((2 : ℤ) • v) = 0 := fun v => by
    rw [two_smul, map_add, ZModModule.add_self]
  have key : reduction C (f' s) = reduction C (single x 1) := by
    rw [hf, ← sub_add_cancel s (t + d w), hz, map_add, map_smul, map_add, htwo, zero_add, map_add,
      map_add, ← hd, hδ, add_zero, ← sub_add_cancel (f t) (u • single x 1), ← hb, map_add, hδ, hu,
      zero_add]
  obtain ⟨v, hv⟩ := exists_eq_two_smul (s := f' s - single x 1) (by rw [map_sub, key, sub_self])
  obtain ⟨v', hv'⟩ := exists_eq_two_smul (hδ' v)
  have e : δ' (single x 1) = -(4 : ℤ) • v' := by
    rw [← sub_sub_cancel (f' s) (single x 1), map_sub, hs0, hv, map_smul, hv']
    module
  exact ⟨-v' y, by rw [e, Finsupp.smul_apply, smul_eq_mul]; ring⟩

/-- The reduction of a product depends on its matrix modulo two only. -/
theorem reduction_productMap_congr [Finite A] [Finite B] [Finite C] {c c' : A → B → C → ℤ}
    (h : ∀ x y v, (c x y v : ZMod 2) = c' x y v) (s : A →₀ ℤ) (t : B →₀ ℤ) :
    reduction C (productMap c s t) = reduction C (productMap c' s t) := by
  have := Fintype.ofFinite A
  have := Fintype.ofFinite B
  refine Finsupp.ext fun v => ?_
  simp only [reduction_apply, productMap_apply, matrixMap_apply, finsum_eq_sum_of_fintype,
    Int.cast_sum, Int.cast_mul, h]

/-- Matrices with even entries vanish modulo two. -/
theorem reduction_matrixMap_eq_zero [Finite A] {c : A → A → ℤ} (h : ∀ x y, (c x y : ZMod 2) = 0)
    (s : A →₀ ℤ) : reduction A (matrixMap c s) = 0 := by
  have := Fintype.ofFinite A
  rw [reduction_matrixMap]
  refine Finsupp.ext fun y => ?_
  simp only [matrixMap_apply, h, mul_zero, finsum_zero, Finsupp.zero_apply]

end Algebra

variable [Fact (1 ≤ (3 : ℝ≥0∞))]

/-- **The discs from the top point**: let the families `i` and `j` have a hat top for the twisted
signs, and let `θ` be a hat top of the families `i` and `l`, whose discs are even in number.  Then
the twisted numbers of discs from `θ` are divisible by four. -/
theorem four_dvd_discs {N : ℕ} {D : MultiDiagram N} {Δ : MultiAnalyticData D} {m : Fin D.k}
    {T : Set (Fin N)} {i j l : Fin N} (hk : D.k = 1) (h : IsSide D m T) (hi : i ∈ T) (hj : j ∈ T)
    (hl : l ∈ T) {hij : i ≠ j} {hjl : j ≠ l} {hil : i ≠ l} {P Q R : D.PathOn}
    (hP : Δ.IsRegularPath 3 i j hij P)
    (hQ : Δ.IsRegularPath 3 j l hjl Q) (hR : Δ.IsRegularPath 3 i l hil R) {W : C(D.Surface, Circle)}
    {s : torsionGenerators D m i j →₀ ℤ}
    (hs : ((absoluteRule _ _).twist (classTwist W {D.curve i})).IsHatTop m P s)
    {θ : torsionGenerators D m i l} (hθ : (absoluteRule _ _).IsHatTop m R (single θ 1))
    (h0 : ∀ x y : D.Generator i l, ((absoluteRule _ _).discs m R x y : ZMod 2) = 0)
    (y : torsionGenerators D m i l) :
    4 ∣ ((absoluteRule _ _).twist (classTwist W {D.curve i})).discs m R θ.1 y.1 := by
  have := (D.pair i j hij).finite_generator
  have := (D.pair j l hjl).finite_generator
  have := (D.pair i l hil).finite_generator
  obtain ⟨K, hK⟩ := exists_trianglePaths hP hQ hR
  obtain ⟨J, e⟩ : ∃ J, J = trianglePaths (D := D) i l P Q R := ⟨_, rfl⟩
  have e₁ : J i j = P := e ▸ trianglePaths_fst P Q R hjl
  have e₂ : J j l = Q := e ▸ trianglePaths_snd P Q R hij
  have e₃ : J i l = R := e ▸ trianglePaths_top P Q R
  rw [← e] at hK
  subst e₁ e₂ e₃
  have hT := hasTops_of_isSide D Δ m T hk h
  obtain ⟨t, ht⟩ := hT.hasHatTop hi hj hP
  obtain ⟨η, hη⟩ := hT.hasHatTop hj hl hQ
  obtain ⟨u, hu⟩ := (hT.hasTopProducts hi hj hl hij hjl hil hP hQ hR hK ht hη).exists_unit hθ
  have H := isProductSetting_torsionGenerators hk Δ h hi hj hl hij hjl hil
  have hσ : (absoluteRule D.Surface D.d).IsLawful m := by
    rw [← SignRule.twist_one (absoluteRule D.Surface D.d)]
    exact isLawful_twist_absoluteRule 1 m
  have hσ' := isLawful_twist_absoluteRule (classTwist W {D.curve i}) m
  have hη' :
      ((absoluteRule _ _).twist (classTwist W {D.curve i})).differential m (J j l) _ η = 0 := by
    rw [differential_twist_eq (iff_of_false (upper_notMem (D.pair i j hij))
      (upper_notMem (D.pair i l hil)))]
    exact hη.map_eq_zero
  obtain ⟨w, hw⟩ := exists_reduction_eq_of_isHatTop hk (h.isAdmissible_pair hij hi hj)
    (h.systemsJoined hk hij hi hj) hP hs
    ((SignRule.twist_one (absoluteRule D.Surface D.d)).symm ▸ ht :
      ((absoluteRule _ _).twist 1).IsHatTop m (J i j) t)
  rw [SignRule.twist_one] at hw
  have e : ((absoluteRule _ _).twist (classTwist W {D.curve i})).differential m (J i l)
      (torsionGenerators D m i l) (single θ 1) y =
        ((absoluteRule _ _).twist (classTwist W {D.curve i})).discs m (J i l) θ.1 y.1 :=
    (matrixMap_single_apply _ _ _ _).trans (one_mul _)
  rw [← e]
  refine four_dvd_of_reduction_eq
    (f := (absoluteRule _ _).upperMap m K (torsionGenerators D m i j) (torsionGenerators D m i l) η)
    (f' := ((absoluteRule _ _).twist (classTwist W {D.curve i})).upperMap m K
      (torsionGenerators D m i j) (torsionGenerators D m i l) η)
    (δ := (absoluteRule _ _).differential m (J i l) (torsionGenerators D m i l))
    (δ' := ((absoluteRule _ _).twist (classTwist W {D.curve i})).differential m (J i l)
      (torsionGenerators D m i l))
    (fun s => reduction_productMap_congr (fun x y v => intCast_finsum_units_mul _ _) s η)
    (hσ.differential_upperMap H hP hQ hR hK hη.map_eq_zero)
    (reduction_matrixMap_eq_zero fun x y => h0 x.1 y.1)
    (reduction_matrixMap_eq_zero fun x y => (intCast_finsum_units_mul _ _).trans (h0 x.1 y.1)) hw ?_
      hu y
  rw [hσ'.differential_upperMap H hP hQ hR hK hη', hs.map_eq_zero, map_zero]

/-- **The numbers of discs** between small translates of one family are even. -/
theorem intCast_discs_eq_zero_of_isWaveTranslate {N : ℕ} {D : MultiDiagram N}
    {Δ : MultiAnalyticData D} {i j l : Fin N} {G : Fin D.d → ℝ × ℝ → D.Surface} {v v' : ℝ × ℝ}
    (H : IsWaveTranslate D G v v' i j l) (hk : D.k = 1) {m : Fin D.k} {hjl : j ≠ l} {Q : D.PathOn}
    (hQ : Δ.IsRegularPath 3 j l hjl Q) (χ : ClassCharacter D.Surface D.d) (x y : D.Generator j l) :
    ((((absoluteRule _ _).twist χ).discs m Q x y : ℤ) : ZMod 2) = 0 := by
  have := (D.pair j l hjl).finite_generator
  exact (intCast_discs hk χ hQ (FlavourLevels.hasDomainAntichain_of_isAdmissible
    (isAdmissible_of_isWaveTranslate hjl H) univ) (mem_univ x) (mem_univ y)).trans
      (DFunLike.congr_fun (LinearMap.congr_fun
        (hatDifferential_eq_zero_of_isWaveTranslate Δ hjl H hk hQ) _) y)

/-- The windings are even round the circles of the first of two related families that have a hat top
for the twisted signs, if a small translate of the first family is there. -/
theorem even_degree_of_isWaveTranslate {N : ℕ} {D : MultiDiagram N} {Δ : MultiAnalyticData D}
    {m : Fin D.k} {T : Set (Fin N)} {i j l o : Fin N} {G : Fin D.d → ℝ × ℝ → D.Surface}
    {v v' : ℝ × ℝ} (ht : IsWaveTranslate D G v v' o i l) (hk : D.k = 1) (h : IsSide D m T)
    (hi : i ∈ T) (hj : j ∈ T) (hl : l ∈ T) {hij : i ≠ j} (hjl : j ≠ l) (hil : i ≠ l)
    {P : D.PathOn} (hP : Δ.IsRegularPath 3 i j hij P) {W : C(D.Surface, Circle)}
    {s : torsionGenerators D m i j →₀ ℤ}
    (hs : ((absoluteRule _ _).twist (classTwist W {D.curve i})).IsHatTop m P s) (k : Fin D.d) :
    Even (degree ⟨D.curve i k, (D.isCurveFamily_curve i).continuous k⟩ (cls W)) := by
  by_contra hW
  rw [Int.not_even_iff_odd] at hW
  obtain ⟨θ, hθ⟩ := exists_topPoint ht hk hil
  obtain ⟨B, -, hwB, hG, -⟩ := ht.marks
  obtain ⟨G', hG', hG0⟩ := Isotopy.exists_isBandPair_wave (D := D.pair i l hil)
    ⟨hG.isBand, hG.eq_of_apply_eq, fun i p hp hp' => hG.notMem i p hp (hwB hp')⟩ ht.lt_one
    ht.lt_one' ht.ne (fun k => congrArg range (congrFun ht.curve_eq k))
    fun k => congrArg range (congrFun ht.curve_eq' k)
  obtain ⟨R, hR, hR4⟩ := INV.exists_and (Δ.pairData i l hil).toNearlySymmetricData
    (Δ.holdsForGenericPath_isRegularPath (p := 3) (by norm_num) ENNReal.ofNat_ne_top hil)
    (holdsForGenericPath_not_four_dvd hG' hk
      (FloerTheory.TriangleEdges.windingSpan_eq_of_areEquivalentFamilies (h.joined i hi l hl)).le
      (mem_singleton _) (upper_notMem (D.pair i l hil)) hW m (Δ.pairData i l hil)
      (hθ.trans (congrArg _ (funext fun k => (hG0 k).symm))) (absoluteRule _ _))
  obtain ⟨y, hy, h4⟩ := hR4 hR.path fun t => isUnit_absoluteRule_disc hR t
  obtain ⟨Q, hQ⟩ := exists_regularPath Δ hjl
  have : Subsingleton (Fin D.k) := by rw [hk]; infer_instance
  have := (D.pair i l hil).finite_generator
  have hθt : θ ∈ torsionGenerators D m i l := mem_torsionGenerators_of_isTopGenerator
    (isTopGenerator_single_of_isWaveTranslate Δ hil ht hk hR hθ m) (θ, ⟨0, mem_Iic.2 le_rfl⟩)
      (by simp)
  have hyt : y ∈ torsionGenerators D m i l := (isClassClosed_torsionGenerators m hil _ _ hy).1 hθt
  have htop :
      (absoluteRule _ _).IsHatTop m R (single (⟨θ, hθt⟩ : torsionGenerators D m i l) 1) := by
    have := isHatTop_single_of_isWaveTranslate (χ := 1) (θ := ⟨θ, hθt⟩) ht hk hR
      (isProductSetting_torsionGenerators hk Δ h hi hj hl hij hjl hil).top hθ
    rw [SignRule.twist_one] at this
    exact this ((hasTops_of_isSide D Δ m T hk h).hasHatTop hi hl hR)
  have e : (absoluteRule _ _).differential m R (torsionGenerators D m i l) (single ⟨θ, hθt⟩ 1)
      ⟨y, hyt⟩ = (absoluteRule _ _).discs m R θ y :=
    (matrixMap_single_apply _ _ _ _).trans (one_mul _)
  rw [htop.map_eq_zero] at e
  refine h4 (dvd_sub ⟨0, e.symm⟩ (four_dvd_discs hk h hi hj hl hP hQ hR hs htop (fun x y => ?_)
    ⟨y, hyt⟩))
  have := intCast_discs_eq_zero_of_isWaveTranslate (m := m) ht hk hR 1 x y
  rwa [SignRule.twist_one] at this

/-- **The windings are even** round the circles of the first of two related families, when these
have a hat top for the twisted signs. -/
theorem even_degree_of_isHatTop {N : ℕ} {D : MultiDiagram N} {Δ : MultiAnalyticData D} {m : Fin D.k}
    {i j o : Fin N} (hk : D.k = 1) (H : IsSide D m {i, j}) {hij : i ≠ j} (hoi : o ≠ i)
    (hoj : o ≠ j) {P : D.PathOn} (hP : Δ.IsRegularPath 3 i j hij P) {W : C(D.Surface, Circle)}
    {s : torsionGenerators D m i j →₀ ℤ}
    (hs : ((absoluteRule _ _).twist (classTwist W {D.curve i})).IsHatTop m P s) (k : Fin D.d) :
    Even (degree ⟨D.curve i k, (D.isCurveFamily_curve i).continuous k⟩ (cls W)) := by
  have he := injective_three hoi hij hoj
  let M := D.face ![o, i, j] he (by norm_num)
  let Γ := Δ.face ![o, i, j] he (by norm_num)
  have H' : IsSide M m {1, 2} := H.face he (by norm_num) fun a ha => by
    rcases ha with rfl | rfl <;> simp
  obtain ⟨G, u, h, Δ', hM, hw, hg, hV⟩ := exists_isMarkedTranslate M 1 Γ
  have hS : IsSide (M.addFamily h) m {1, 2, 3} := H'.addTranslate Γ hk hM h
  have hP' : Γ.IsRegularPath 3 1 2 (by decide) P := ⟨hP.path, hP.regular, hP.regular_reverse⟩
  replace hP' := isRegularPath_of_subset (Δ' := forgetFamily Δ') hg hV hP'
  exact even_degree_of_isWaveTranslate (D := M.addFamily h) (s := s) (i := 1) (j := 2) (l := 3)
    (o := 2) (hij := by decide) (hw 2 (by decide)) hk hS (by simp) (by simp) (by simp)
    (by decide) (by decide) ⟨hP'.path, hP'.regular, hP'.regular_reverse⟩
    ⟨hs.hasOneTorsionClass, hs.exists_isGradedTop⟩ k

end RefinedNotions.SignedNaturality
